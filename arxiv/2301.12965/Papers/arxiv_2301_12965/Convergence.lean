module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2301_12965.Whitening

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Fréchet Differentiability and QMF Convergence Properties (Theorem 3)

Fréchet differentiability of the QMF matrix objective, first-order stationarity of coordinate
minimizers, and stationary-point subsequence convergence (Theorem 3) for Zhai, Chen, and Sun,
*Quadratic Matrix Factorization with Applications to Manifold Learning* (`arXiv:2301.12965v1`),
proved under standard Lean axioms.

## Main declarations

* `liftTLinDeriv`, `qmfLossFDeriv`, `hasFDerivAt_qmfLoss`: directional derivative `DT(Φ)(dΦ)` and
  full Fréchet derivative `D(qmfLoss X)(R, Φ)`.
* `qmfLossFDeriv_fst_eq_zero_of_isMin`, `qmfLossFDeriv_snd_eq_zero_of_isMin`: first-order
  optimality conditions along coordinate minimizers.
* `posDef_of_posSemidef_of_minSingularValue_pos`, `minSingularValue_pos_of_posDef`,
  `tendsto_qmfBestR_of_tendsto_of_minSingularValue_pos`, `theorem_2_subseq`, `theorem_2`,
  `theorem_2_parabolic_witness`: spectral-positivity bridge, continuity of `qmfBestR`, subsequence
  KKT convergence (Theorem 3), and an explicit curved parabolic non-vacuity witness.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), convergence analysis section (Theorem 3).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix Filter Topology

/-! ### 1. Fréchet Differentiability of `qmfLoss` and First-Order Stationarity -/

/-- Directional derivative `DT(Φ)(dΦ)` of the lifted feature matrix `T(Φ)`. -/
def liftTLinDeriv {d m : ℕ} (Φ dΦ : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (FeatureIdx d) (Fin m) ℝ :=
  Matrix.of fun row col ↦ match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) => dΦ i col
    | Sum.inr (Sum.inr ij) => dΦ ij.1.1 col * Φ ij.1.2 col + Φ ij.1.1 col * dΦ ij.1.2 col

/-- Definitional expansion of `liftTLinDeriv`. -/
theorem liftTLinDeriv_def {d m : ℕ} (Φ dΦ : Matrix (Fin d) (Fin m) ℝ) :
    liftTLinDeriv Φ dΦ = Matrix.of fun row col ↦ match row with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl i) => dΦ i col
      | Sum.inr (Sum.inr ij) =>
          dΦ ij.1.1 col * Φ ij.1.2 col + Φ ij.1.1 col * dΦ ij.1.2 col := by rfl

section Diff

open scoped Matrix.Norms.Elementwise

private abbrev ProdSpace (D d m : ℕ) :=
  Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ

private lemma continuous_sum_fin {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) :=
  continuous_finsetSum Finset.univ fun i _ ↦ hf i

private lemma continuous_liftTLinDeriv_right {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) :
    Continuous (fun dΦ : Matrix (Fin d) (Fin m) ℝ ↦ liftTLinDeriv Φ dΦ) := by
  refine continuous_matrix fun row col ↦ ?_
  rcases row with _ | i | ij
  · exact continuous_const
  · exact continuous_id.matrix_elem i col
  · exact ((continuous_id.matrix_elem ij.1.1 col).mul continuous_const).add
      (continuous_const.mul (continuous_id.matrix_elem ij.1.2 col))

/-- Explicit Fréchet derivative `D(qmfLoss X)(R, Φ)` as a continuous linear functional. -/
def qmfLossFDeriv {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    (Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ) →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun p ↦ (-2 : ℝ) * ∑ k : Fin D, ∑ col : Fin m,
          (X - R * liftT Φ) k col * (p.1 * liftT Φ + R * liftTLinDeriv Φ p.2) k col
        map_add' := fun p q ↦ by
          have hlin : ∀ row col, liftTLinDeriv Φ (p.2 + q.2) row col =
              liftTLinDeriv Φ p.2 row col + liftTLinDeriv Φ q.2 row col := fun row col ↦ by
            rcases row with _ | i | ij <;> simp [liftTLinDeriv]; ring
          have hmat : (p.1 + q.1) * liftT Φ + R * liftTLinDeriv Φ (p.2 + q.2) =
              (p.1 * liftT Φ + R * liftTLinDeriv Φ p.2) +
                (q.1 * liftT Φ + R * liftTLinDeriv Φ q.2) := by
            ext k col
            simp only [Matrix.add_apply, Matrix.mul_apply, hlin, add_mul, mul_add,
              Finset.sum_add_distrib]
            ring
          rw [Prod.fst_add, Prod.snd_add, hmat]
          simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c p ↦ by
          have hlin : ∀ row col, liftTLinDeriv Φ (c • p.2) row col =
              c * liftTLinDeriv Φ p.2 row col := fun row col ↦ by
            rcases row with _ | i | ij <;> simp [liftTLinDeriv]; ring
          have hmat : (c • p.1) * liftT Φ + R * liftTLinDeriv Φ (c • p.2) =
              c • (p.1 * liftT Φ + R * liftTLinDeriv Φ p.2) := by
            ext k col
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hlin,
              mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun idx _ ↦ by ring
          rw [Prod.smul_fst, Prod.smul_snd, hmat]
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hsum : (∑ k : Fin D, ∑ col : Fin m, (X - R * liftT Φ) k col *
              (c * (p.1 * liftT Φ + R * liftTLinDeriv Φ p.2) k col)) =
              c * ∑ k : Fin D, ∑ col : Fin m, (X - R * liftT Φ) k col *
                (p.1 * liftT Φ + R * liftTLinDeriv Φ p.2) k col := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ ↦ by ring
          rw [hsum]; ring }
    cont := by
      refine continuous_const.mul (continuous_sum_fin fun k ↦ continuous_sum_fin fun col ↦
        continuous_const.mul ?_)
      exact ((continuous_fst.matrix_mul continuous_const).matrix_elem k col).add
        ((continuous_const.matrix_mul
          ((continuous_liftTLinDeriv_right Φ).comp continuous_snd)).matrix_elem k col) }

/-- Definitional evaluation formula for `qmfLossFDeriv`. -/
@[simp]
theorem qmfLossFDeriv_apply {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ)
    (dR : Matrix (Fin D) (FeatureIdx d) ℝ) (dΦ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLossFDeriv X R Φ (dR, dΦ) =
      (-2 : ℝ) * ∑ k : Fin D, ∑ col : Fin m,
        (X - R * liftT Φ) k col * (dR * liftT Φ + R * liftTLinDeriv Φ dΦ) k col := by rfl

private def coordProdFst {D d m : ℕ} (k : Fin D) (idx : FeatureIdx d) :
    ProdSpace D d m →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun p ↦ p.1 k idx
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    cont := continuous_fst.matrix_elem k idx }

private lemma coordProdFst_apply {D d m : ℕ} (k : Fin D) (idx : FeatureIdx d)
    (p : ProdSpace D d m) : coordProdFst k idx p = p.1 k idx := by rfl

private def coordProdSnd {D d m : ℕ} (i : Fin d) (col : Fin m) :
    ProdSpace D d m →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun p ↦ p.2 i col
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    cont := continuous_snd.matrix_elem i col }

private lemma coordProdSnd_apply {D d m : ℕ} (i : Fin d) (col : Fin m)
    (p : ProdSpace D d m) : coordProdSnd (D := D) i col p = p.2 i col := by rfl

private lemma hasFDerivAt_liftT_entry {D d m : ℕ} (row : FeatureIdx d) (col : Fin m)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    ∃ L : ProdSpace D d m →L[ℝ] ℝ,
      (∀ dR dΦ, L (dR, dΦ) = liftTLinDeriv Φ dΦ row col) ∧
      HasFDerivAt (fun q : ProdSpace D d m ↦ liftT q.2 row col) L (R, Φ) := by
  have hproj : ∀ i, HasFDerivAt (fun q : ProdSpace D d m ↦ q.2 i col)
      (coordProdSnd i col) (R, Φ) := fun i ↦ (coordProdSnd (D := D) i col).hasFDerivAt
  rcases row with i | i | ij
  · exact ⟨0, fun _ _ ↦ rfl, by simpa [liftT_inl] using hasFDerivAt_const (1 : ℝ) (R, Φ)⟩
  · exact ⟨coordProdSnd i col, fun _ _ ↦ rfl, by simpa [liftT_inr_inl] using hproj i⟩
  · refine ⟨Φ ij.1.1 col • coordProdSnd ij.1.2 col + Φ ij.1.2 col • coordProdSnd ij.1.1 col,
        fun dR dΦ ↦ ?_, ?_⟩
    · simp [coordProdSnd_apply, liftTLinDeriv]; ring
    · have hm := (hproj ij.1.1).mul (hproj ij.1.2)
      have heq : (fun q : ProdSpace D d m ↦ liftT q.2 (Sum.inr (Sum.inr ij)) col) =
          (fun q : ProdSpace D d m ↦ q.2 ij.1.1 col) *
            (fun q : ProdSpace D d m ↦ q.2 ij.1.2 col) := by
        ext q; simp [liftT_inr_inr, Psi_apply]
      rw [heq]
      refine hm.congr_fderiv (ContinuousLinearMap.ext fun ⟨dR, dΦ⟩ ↦ ?_)
      rw [add_apply]
      rfl

/-- Full Fréchet differentiability of `(R, Φ) ↦ qmfLoss X R Φ`. -/
theorem hasFDerivAt_qmfLoss {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun p : Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦
      qmfLoss X p.1 p.2) (qmfLossFDeriv X R Φ) (R, Φ) := by
  have heq : (fun p : ProdSpace D d m ↦ qmfLoss X p.1 p.2) =
      fun p ↦ ∑ k : Fin D, ∑ col : Fin m, ((X k col - (p.1 * liftT p.2) k col) ^ 2) := by
    ext p; simp [qmfLoss_def, frobNormSq_def]
  rw [heq]
  choose L hL hLf using fun row col ↦ hasFDerivAt_liftT_entry (D := D) row col R Φ
  have hmul_entry : ∀ k col, ∃ M : ProdSpace D d m →L[ℝ] ℝ,
      (∀ dR dΦ, M (dR, dΦ) = (dR * liftT Φ + R * liftTLinDeriv Φ dΦ) k col) ∧
      HasFDerivAt (fun p : ProdSpace D d m ↦ (p.1 * liftT p.2) k col) M (R, Φ) := by
    intro k col
    let dfidx : FeatureIdx d → ProdSpace D d m →L[ℝ] ℝ := fun idx ↦
      R k idx • L idx col + liftT Φ idx col • coordProdFst k idx
    have hf : ∀ idx, HasFDerivAt (fun p : ProdSpace D d m ↦ p.1 k idx * liftT p.2 idx col)
        (dfidx idx) (R, Φ) := fun idx ↦
      (coordProdFst (D := D) (m := m) k idx).hasFDerivAt.mul (hLf idx col)
    refine ⟨∑ idx : FeatureIdx d, dfidx idx, fun dR dΦ ↦ ?_, ?_⟩
    · simp only [FunLike.coe_sum, Finset.sum_apply, dfidx,
        add_apply, smul_apply, smul_eq_mul,
        hL, coordProdFst_apply, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
      rw [add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _)
        (Finset.sum_congr rfl fun idx _ ↦ rfl)
    · have hprod : (fun p : ProdSpace D d m ↦ (p.1 * liftT p.2) k col) =
          fun p ↦ ∑ idx : FeatureIdx d, p.1 k idx * liftT p.2 idx col := by
        ext p; simp [Matrix.mul_apply]
      rw [hprod]
      exact HasFDerivAt.fun_sum fun idx _ ↦ hf idx
  choose M hM hMf using hmul_entry
  have hsq : ∀ k col, HasFDerivAt
      (fun p : ProdSpace D d m ↦ (X k col - (p.1 * liftT p.2) k col) ^ 2)
      ((2 • (X k col - (R * liftT Φ) k col)) • (-M k col)) (R, Φ) := fun k col ↦ by
    have hsub : HasFDerivAt (fun p : ProdSpace D d m ↦ X k col - (p.1 * liftT p.2) k col)
        (-M k col) (R, Φ) :=
      (hMf k col).const_sub (X k col)
    exact (hsub.pow 2).congr_fderiv (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; rfl)
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin D))) fun k _ ↦
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) fun col _ ↦ hsq k col
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  rcases p with ⟨dR, dΦ⟩
  have hclm_sum : ∀ {ι : Type} [Fintype ι] (f : ι → ProdSpace D d m →L[ℝ] ℝ)
      (q : ProdSpace D d m), (∑ i : ι, f i) q = ∑ i : ι, f i q := fun f q ↦ by
    simp only [FunLike.coe_sum, Finset.sum_apply]
  have htwo : ∀ a : ℝ, (2 : ℕ) • a = (2 : ℝ) * a := fun a ↦ by
    rw [nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : (∑ k : Fin D, ∑ col : Fin m,
        (2 • (X k col - (R * liftT Φ) k col)) • (-M k col)) (dR, dΦ) =
      (-2 : ℝ) * ∑ k : Fin D, ∑ col : Fin m,
        (X - R * liftT Φ) k col * (dR * liftT Φ + R * liftTLinDeriv Φ dΦ) k col := by
    refine (hclm_sum _ (dR, dΦ)).trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.mul_sum _ _ _).symm
    refine (hclm_sum _ (dR, dΦ)).trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun col _ ↦ ?_) (Finset.mul_sum _ _ _).symm
    let a : ℝ := X k col - (R * liftT Φ) k col
    let b : ℝ := (dR * liftT Φ + R * liftTLinDeriv Φ dΦ) k col
    have hc0 : ((2 • a) • (-M k col)) (dR, dΦ) = ((2 : ℕ) • a) * (-M k col (dR, dΦ)) := rfl
    have hc : ((2 : ℕ) • a) * (-M k col (dR, dΦ)) = (2 : ℝ) * a * (-M k col (dR, dΦ)) :=
      congrArg (· * (-M k col (dR, dΦ))) (htwo a)
    have hm : (2 : ℝ) * a * (-M k col (dR, dΦ)) = (2 : ℝ) * a * (-b) :=
      congrArg (fun t ↦ (2 : ℝ) * a * (-t)) (hM k col dR dΦ)
    have hr : (2 : ℝ) * a * (-b) = (-2 : ℝ) * (a * b) := by ring
    exact hc0.trans (hc.trans (hm.trans hr))
  exact h1.trans (qmfLossFDeriv_apply X R Φ dR dΦ).symm

/-- First-order optimality wrt `R`: minimizing `qmfLoss X · Φ''` implies
`D_R(qmfLoss X)(R'', Φ'') = 0`. -/
theorem qmfLossFDeriv_fst_eq_zero_of_isMin {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {R'' : Matrix (Fin D) (FeatureIdx d) ℝ} {Φ'' : Matrix (Fin d) (Fin m) ℝ}
    (hmin : ∀ R0, qmfLoss X R'' Φ'' ≤ qmfLoss X R0 Φ'')
    (dR : Matrix (Fin D) (FeatureIdx d) ℝ) :
    qmfLossFDeriv X R'' Φ'' (dR, 0) = 0 := by
  have hloc : IsLocalMin (fun R0 ↦ qmfLoss X R0 Φ'') R'' := Filter.Eventually.of_forall hmin
  have hcomp : HasFDerivAt (fun R0 ↦ qmfLoss X R0 Φ'')
      ((qmfLossFDeriv X R'' Φ'').comp
        (ContinuousLinearMap.inl ℝ (Matrix (Fin D) (FeatureIdx d) ℝ) (Matrix (Fin d) (Fin m) ℝ)))
      R'' := by
    have hf1 := hasFDerivAt_qmfLoss X R'' Φ''
    have hf2 : HasFDerivAt (fun R0 ↦ (R0, Φ''))
        (ContinuousLinearMap.inl ℝ (Matrix (Fin D) (FeatureIdx d) ℝ) (Matrix (Fin d) (Fin m) ℝ))
        R'' := hasFDerivAt_prodMk_left R'' Φ''
    exact hf1.comp R'' hf2
  have hzero : fderiv ℝ (fun R0 ↦ qmfLoss X R0 Φ'') R'' = 0 := hloc.fderiv_eq_zero
  rw [hcomp.fderiv] at hzero
  have h0 := congrArg (fun L : Matrix (Fin D) (FeatureIdx d) ℝ →L[ℝ] ℝ ↦ L dR) hzero
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, zero_apply] at h0
  exact h0

/-- First-order optimality wrt `Φ`: minimizing `qmfLoss X R' ·` implies
`D_Φ(qmfLoss X)(R', Φ') = 0`. -/
theorem qmfLossFDeriv_snd_eq_zero_of_isMin {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {R' : Matrix (Fin D) (FeatureIdx d) ℝ} {Φ' : Matrix (Fin d) (Fin m) ℝ}
    (hmin : ∀ Ψ', qmfLoss X R' Φ' ≤ qmfLoss X R' Ψ')
    (dΦ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLossFDeriv X R' Φ' (0, dΦ) = 0 := by
  have hloc : IsLocalMin (fun Ψ' ↦ qmfLoss X R' Ψ') Φ' := Filter.Eventually.of_forall hmin
  have hcomp : HasFDerivAt (fun Ψ' ↦ qmfLoss X R' Ψ')
      ((qmfLossFDeriv X R' Φ').comp
        (ContinuousLinearMap.inr ℝ (Matrix (Fin D) (FeatureIdx d) ℝ) (Matrix (Fin d) (Fin m) ℝ)))
      Φ' := by
    have hf1 := hasFDerivAt_qmfLoss X R' Φ'
    have hf2 : HasFDerivAt (fun Ψ' ↦ (R', Ψ'))
        (ContinuousLinearMap.inr ℝ (Matrix (Fin D) (FeatureIdx d) ℝ) (Matrix (Fin d) (Fin m) ℝ))
        Φ' := hasFDerivAt_prodMk_right R' Φ'
    exact hf1.comp Φ' hf2
  have hzero : fderiv ℝ (fun Ψ' ↦ qmfLoss X R' Ψ') Φ' = 0 := hloc.fderiv_eq_zero
  rw [hcomp.fderiv] at hzero
  have h0 := congrArg (fun L : Matrix (Fin d) (Fin m) ℝ →L[ℝ] ℝ ↦ L dΦ) hzero
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, zero_apply] at h0
  exact h0

end Diff

/-! ### 5. Convergence Properties (Theorem 3) and Non-Vacuity Witness -/

/-- A positive-semidefinite square matrix with strictly positive smallest singular value is
positive definite. -/
theorem posDef_of_posSemidef_of_minSingularValue_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hsv : 0 < minSingularValue M) : M.PosDef := by
  have hne : Nonempty ι := by
    by_contra hemp
    have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hemp)
    rw [minSingularValue_def] at hsv
    have hzero := (Matrix.toEuclideanLin M).singularValues_of_finrank_le
      (i := min (Fintype.card ι) (Fintype.card ι) - 1) (by simp [finrank_euclideanSpace, hcard])
    linarith
  have hinj_lin : Function.Injective (Matrix.toEuclideanLin M) := by
    rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos]
    intro i hi
    rw [finrank_euclideanSpace] at hi
    rw [minSingularValue_def, min_self] at hsv
    exact lt_of_lt_of_le hsv
      ((Matrix.toEuclideanLin M).singularValues_antitone (Nat.le_pred_of_lt hi))
  have hinj : Function.Injective M.mulVec := fun u v huv ↦ by
    have h := hinj_lin (a₁ := WithLp.toLp 2 u) (a₂ := WithLp.toLp 2 v) (by
      ext k
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congr_fun huv k)
    exact congrArg WithLp.ofLp h
  exact hM.posDef_iff_mulVec_injective.mpr hinj

/-- A positive-definite matrix over a nonempty index set has strictly positive smallest singular
value. -/
theorem minSingularValue_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : 0 < minSingularValue M := by
  have hinj : Function.Injective (Matrix.toEuclideanLin M) := fun u v huv ↦ by
    have huv' : M.mulVec u.ofLp = M.mulVec v.ofLp := by
      ext k
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congr_fun (congrArg WithLp.ofLp huv) k
    exact congrArg (WithLp.toLp 2) (hM.mulVec_injective huv')
  rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos] at hinj
  rw [minSingularValue_def, min_self]
  exact hinj _ (by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos)

private lemma tendsto_matrix_mul {X l m n : Type*} [Fintype m]
    {F : Filter X} {A : X → Matrix l m ℝ} {B : X → Matrix m n ℝ}
    {A₀ : Matrix l m ℝ} {B₀ : Matrix m n ℝ}
    (hA : Tendsto A F (nhds A₀)) (hB : Tendsto B F (nhds B₀)) :
    Tendsto (fun x ↦ A x * B x) F (nhds (A₀ * B₀)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hA.prodMk_nhds hB)

private lemma tendsto_matrix_transpose {X l m : Type*}
    {F : Filter X} {A : X → Matrix l m ℝ} {A₀ : Matrix l m ℝ} (hA : Tendsto A F (nhds A₀)) :
    Tendsto (fun x ↦ (A x)ᵀ) F (nhds A₀ᵀ) :=
  continuous_id.matrix_transpose.continuousAt.tendsto.comp hA

/-- Continuity of `qmfBestR X ·` at any `Φ₀` where `T(Φ₀) T(Φ₀)ᵀ` has `σ_min > 0`. -/
theorem tendsto_qmfBestR_of_tendsto_of_minSingularValue_pos {D d m : ℕ}
    (X : Matrix (Fin D) (Fin m) ℝ) {Φs : ℕ → Matrix (Fin d) (Fin m) ℝ}
    {Φ₀ : Matrix (Fin d) (Fin m) ℝ} (hΦs : Tendsto Φs atTop (nhds Φ₀))
    (hsv : 0 < minSingularValue (liftT Φ₀ * (liftT Φ₀)ᵀ)) :
    Tendsto (fun j ↦ qmfBestR X (Φs j)) atTop
      (nhds (X * (liftT Φ₀)ᵀ * (liftT Φ₀ * (liftT Φ₀)ᵀ)⁻¹)) := by
  let S : ℕ → Matrix (FeatureIdx d) (FeatureIdx d) ℝ := fun j ↦ liftT (Φs j) * (liftT (Φs j))ᵀ
  let S₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ := liftT Φ₀ * (liftT Φ₀)ᵀ
  have hS₀_psd : S₀.PosSemidef := by
    simpa [S₀, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (liftT Φ₀)
  have hdet₀ : S₀.det ≠ 0 := (posDef_of_posSemidef_of_minSingularValue_pos hS₀_psd hsv).det_pos.ne'
  have hT_lim : Tendsto (fun j ↦ liftT (Φs j)) atTop (nhds (liftT Φ₀)) :=
    (continuous_liftT d m).continuousAt.tendsto.comp hΦs
  have hT_t_lim : Tendsto (fun j ↦ (liftT (Φs j))ᵀ) atTop (nhds (liftT Φ₀)ᵀ) :=
    tendsto_matrix_transpose hT_lim
  have hS_lim : Tendsto S atTop (nhds S₀) := tendsto_matrix_mul hT_lim hT_t_lim
  have hdet_ev : ∀ᶠ j in atTop, (S j).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hS_lim).eventually_ne hdet₀
  have hinv_at : ContinuousAt (Inv.inv : Matrix (FeatureIdx d) (FeatureIdx d) ℝ → _) S₀ :=
    continuousAt_matrix_inv S₀ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet₀)
  have hfull : Tendsto (fun j ↦ X * (liftT (Φs j))ᵀ * (S j)⁻¹) atTop
      (nhds (X * (liftT Φ₀)ᵀ * S₀⁻¹)) :=
    tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hT_t_lim)
      (hinv_at.tendsto.comp hS_lim)
  refine hfull.congr' ?_
  filter_upwards [hdet_ev] with j hj
  have hSj_psd : (S j).PosSemidef := by
    simpa [S, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (liftT (Φs j))
  rw [qmfBestR_def, covariancePseudoInverse_of_posDef (hSj_psd.posDef_iff_det_ne_zero.mpr hj)]

/-- First part of **Theorem 3**: subsequence convergence of `R_{t_j+1}` and
`R_{t_j}`, and global optimality of `Φ̃**` for `R**`. -/
theorem theorem_2_subseq {D d m : ℕ} {X : Matrix (Fin D) (Fin m) ℝ}
    {R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ}
    {Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsQMFAlgSeq X R Φtilde Φ) {t : ℕ → ℕ} (ht_pos : ∀ j, 1 ≤ t j)
    {ΦStar ΦStarStar ΦtildeStarStar : Matrix (Fin d) (Fin m) ℝ}
    (hΦ : Tendsto (Φ ∘ t) atTop (nhds ΦStar))
    (hΦ_prev : Tendsto (fun j ↦ Φ (t j - 1)) atTop (nhds ΦStarStar))
    (hΦtilde : Tendsto (Φtilde ∘ t) atTop (nhds ΦtildeStarStar))
    (hsv1 : 0 < minSingularValue (liftT ΦStar * (liftT ΦStar)ᵀ))
    (hsv2 : 0 < minSingularValue (liftT ΦStarStar * (liftT ΦStarStar)ᵀ)) :
    let RStar := X * (liftT ΦStar)ᵀ * (liftT ΦStar * (liftT ΦStar)ᵀ)⁻¹
    let RStarStar := X * (liftT ΦStarStar)ᵀ * (liftT ΦStarStar * (liftT ΦStarStar)ᵀ)⁻¹
    Tendsto (fun j ↦ R (t j + 1)) atTop (nhds RStar) ∧
    Tendsto (fun j ↦ R (t j)) atTop (nhds RStarStar) ∧
    ∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
      qmfLoss X RStarStar ΦtildeStarStar ≤ qmfLoss X RStarStar Ψ' := by
  intro RStar RStarStar
  have hR1 : Tendsto (fun j ↦ R (t j + 1)) atTop (nhds RStar) :=
    (tendsto_qmfBestR_of_tendsto_of_minSingularValue_pos X hΦ hsv1).congr'
      (Eventually.of_forall fun j ↦ by
        have hstep := ((isQMFAlgSeq_iff X R Φtilde Φ).mp hseq (t j + 1) (by omega)).1
        simpa [Nat.add_sub_cancel] using hstep.symm)
  have hR2 : Tendsto (fun j ↦ R (t j)) atTop (nhds RStarStar) :=
    (tendsto_qmfBestR_of_tendsto_of_minSingularValue_pos X hΦ_prev hsv2).congr'
      (Eventually.of_forall fun j ↦
        ((isQMFAlgSeq_iff X R Φtilde Φ).mp hseq (t j) (ht_pos j)).1.symm)
  have hmin : ∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
      qmfLoss X RStarStar ΦtildeStarStar ≤ qmfLoss X RStarStar Ψ' := fun Ψ' ↦ by
    have hc1 : ContinuousAt (fun p : Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦
        qmfLoss X p.1 p.2) (RStarStar, ΦtildeStarStar) := (continuous_qmfLoss X).continuousAt
    have hc2 : ContinuousAt (fun p : Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦
        qmfLoss X p.1 p.2) (RStarStar, Ψ') := (continuous_qmfLoss X).continuousAt
    refine le_of_tendsto_of_tendsto (hc1.tendsto.comp (hR2.prodMk_nhds hΦtilde))
      (hc2.tendsto.comp (hR2.prodMk_nhds tendsto_const_nhds)) (Eventually.of_forall fun j ↦ ?_)
    exact ((isQMFAlgSeq_iff X R Φtilde Φ).mp hseq (t j) (ht_pos j)).2.1 Ψ'
  exact ⟨hR1, hR2, hmin⟩

/-- **Theorem 3**: under strict positivity of `σ_min(T(Φ*) T(Φ*)ᵀ)` and
`σ_min(T(Φ**) T(Φ**)ᵀ)` plus the quadratic growth condition, any convergent
subsequence satisfies `Φ** = Φ̃** = Φ*`, `R** = R*`, `IsFeasiblePhi Φ*`, and `(R*, Φ*)` is a
first-order stationary (KKT) point of the QMF objective. -/
theorem theorem_2 {D d m : ℕ} {X : Matrix (Fin D) (Fin m) ℝ}
    {R : ℕ → Matrix (Fin D) (FeatureIdx d) ℝ}
    {Φtilde Φ : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsQMFAlgSeq X R Φtilde Φ) {t : ℕ → ℕ}
    (ht_mono : StrictMono t) (ht_pos : ∀ j, 1 ≤ t j)
    {ΦStar ΦStarStar ΦtildeStarStar : Matrix (Fin d) (Fin m) ℝ}
    (hΦ : Tendsto (Φ ∘ t) atTop (nhds ΦStar))
    (hΦ_prev : Tendsto (fun j ↦ Φ (t j - 1)) atTop (nhds ΦStarStar))
    (hΦtilde : Tendsto (Φtilde ∘ t) atTop (nhds ΦtildeStarStar))
    (hsv1 : 0 < minSingularValue (liftT ΦStar * (liftT ΦStar)ᵀ))
    (hsv2 : 0 < minSingularValue (liftT ΦStarStar * (liftT ΦStarStar)ᵀ))
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_bound : γ * frobNormSq (ΦStarStar - ΦtildeStarStar) ≤
      qmfLoss X (X * (liftT ΦStarStar)ᵀ * (liftT ΦStarStar * (liftT ΦStarStar)ᵀ)⁻¹) ΦStarStar -
      qmfLoss X (X * (liftT ΦStarStar)ᵀ * (liftT ΦStarStar * (liftT ΦStarStar)ᵀ)⁻¹)
        ΦtildeStarStar) :
    let RStar := X * (liftT ΦStar)ᵀ * (liftT ΦStar * (liftT ΦStar)ᵀ)⁻¹
    let RStarStar := X * (liftT ΦStarStar)ᵀ * (liftT ΦStarStar * (liftT ΦStarStar)ᵀ)⁻¹
    Tendsto (fun j ↦ R (t j + 1)) atTop (nhds RStar) ∧
    Tendsto (fun j ↦ R (t j)) atTop (nhds RStarStar) ∧
    (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
      qmfLoss X RStarStar ΦtildeStarStar ≤ qmfLoss X RStarStar Ψ') ∧
    ΦStarStar = ΦtildeStarStar ∧ ΦtildeStarStar = ΦStar ∧
    RStarStar = RStar ∧ IsFeasiblePhi ΦStar ∧
    (∀ dR dΦ, qmfLossFDeriv X RStar ΦStar (dR, dΦ) = 0) := by
  intro RStar RStarStar
  obtain ⟨hR1, hR2, hmin_star⟩ := theorem_2_subseq hseq ht_pos hΦ hΦ_prev hΦtilde hsv1 hsv2
  obtain ⟨L, _, hL1, hL2⟩ := exists_tendsto_qmfLoss_seq hseq
  have ht_ge : ∀ j, t 0 + j ≤ t j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => exact Nat.le_trans (by omega) (ht_mono (Nat.lt_succ_self j))
  have ht_sub_ge : ∀ j ≥ 1, 1 ≤ t j - 1 := fun j hj ↦ by
    have := ht_ge j; have := ht_pos 0; omega
  have ht_sub_tendsto : Tendsto (fun j ↦ t j - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun j hj ↦ by
      have := ht_ge j; have := ht_pos 0; omega⟩
  have hloss_prev : Tendsto (fun j ↦ qmfLoss X (R (t j)) (Φ (t j - 1))) atTop (nhds L) := by
    refine (hL1.comp ht_sub_tendsto).congr' (Eventually.of_forall fun j ↦ ?_)
    dsimp [Function.comp_def]; rw [Nat.sub_add_cancel (ht_pos j)]
  have hloss_tilde : Tendsto (fun j ↦ qmfLoss X (R (t j)) (Φtilde (t j))) atTop (nhds L) := by
    refine (hL2.comp ht_sub_tendsto).congr' (Eventually.of_forall fun j ↦ ?_)
    dsimp [Function.comp_def]; rw [Nat.sub_add_cancel (ht_pos j)]
  have hc_prev : ContinuousAt (fun p : Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦
      qmfLoss X p.1 p.2) (RStarStar, ΦStarStar) := (continuous_qmfLoss X).continuousAt
  have hc_tilde : ContinuousAt (fun p : Matrix (Fin D) (FeatureIdx d) ℝ × Matrix (Fin d) (Fin m) ℝ ↦
      qmfLoss X p.1 p.2) (RStarStar, ΦtildeStarStar) := (continuous_qmfLoss X).continuousAt
  have hloss_eq : qmfLoss X RStarStar ΦStarStar = qmfLoss X RStarStar ΦtildeStarStar :=
    (tendsto_nhds_unique (hc_prev.tendsto.comp (hR2.prodMk_nhds hΦ_prev)) hloss_prev).trans
      (tendsto_nhds_unique (hc_tilde.tendsto.comp (hR2.prodMk_nhds hΦtilde)) hloss_tilde).symm
  have hΦeq1 : ΦStarStar = ΦtildeStarStar := by
    have h0 : γ * frobNormSq (ΦStarStar - ΦtildeStarStar) ≤ 0 := by
      calc γ * frobNormSq (ΦStarStar - ΦtildeStarStar)
          ≤ qmfLoss X RStarStar ΦStarStar - qmfLoss X RStarStar ΦtildeStarStar := hγ_bound
        _ = 0 := by rw [hloss_eq, sub_self]
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp
      (le_antisymm (nonpos_of_mul_nonpos_right h0 hγ_pos) (frobNormSq_nonneg _)))
  have hSS_psd : (liftT ΦStarStar * (liftT ΦStarStar)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (liftT ΦStarStar)
  have hΦSS_pd : (ΦStarStar * ΦStarStarᵀ).PosDef := by
    have hsub : ΦStarStar * ΦStarStarᵀ =
        (liftT ΦStarStar * (liftT ΦStarStar)ᵀ).submatrix
          (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) := by ext i k; simp [Matrix.mul_apply]
    rw [hsub]
    exact (posDef_of_posSemidef_of_minSingularValue_pos hSS_psd hsv2).submatrix
      (Sum.inr_injective.comp Sum.inl_injective)
  have hΦ_prev_ones : ∀ j ≥ 1, Φ (t j - 1) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := fun j hj ↦ by
    rw [((isQMFAlgSeq_iff X R Φtilde Φ).mp hseq (t j - 1) (ht_sub_ge j hj)).2.2]
    exact whitenMat_mul_center_mulVec_ones _
  have hΦ_prev_idem : ∀ j ≥ 1,
      (Φ (t j - 1) * (Φ (t j - 1))ᵀ) * (Φ (t j - 1) * (Φ (t j - 1))ᵀ) =
        Φ (t j - 1) * (Φ (t j - 1))ᵀ := fun j hj ↦ by
    rw [((isQMFAlgSeq_iff X R Φtilde Φ).mp hseq (t j - 1) (ht_sub_ge j hj)).2.2]
    exact (whitenMat_mul_center_idem _).2.1
  have hSS_ones : ΦStarStar *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    tendsto_nhds_unique ((continuous_id.matrix_mulVec continuous_const).continuousAt.tendsto.comp
      hΦ_prev) (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with j hj; exact (hΦ_prev_ones j hj).symm))
  have hSS_idem : (ΦStarStar * ΦStarStarᵀ) * (ΦStarStar * ΦStarStarᵀ) = ΦStarStar * ΦStarStarᵀ := by
    have hP_lim : Tendsto (fun j ↦ Φ (t j - 1) * (Φ (t j - 1))ᵀ) atTop
        (nhds (ΦStarStar * ΦStarStarᵀ)) :=
      tendsto_matrix_mul hΦ_prev (tendsto_matrix_transpose hΦ_prev)
    exact tendsto_nhds_unique (tendsto_matrix_mul hP_lim hP_lim) (hP_lim.congr' (by
      filter_upwards [eventually_ge_atTop 1] with j hj; exact (hΦ_prev_idem j hj).symm))
  have hidem_inv : ∀ {M : Matrix (Fin d) (Fin d) ℝ}, M * M = M → M.det ≠ 0 → M = 1 :=
    fun {M} hM hdet ↦ by
      have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      calc M = M⁻¹ * (M * M) := by rw [← Matrix.mul_assoc, nonsing_inv_mul M hu, Matrix.one_mul]
        _ = M⁻¹ * M := by rw [hM]
        _ = 1 := nonsing_inv_mul M hu
  have hSS_one : ΦStarStar * ΦStarStarᵀ = 1 :=
    hidem_inv hSS_idem hΦSS_pd.det_pos.ne'
  have hprev_feas_ev : ∀ᶠ j in atTop, IsFeasiblePhi (Φ (t j - 1)) := by
    have hP_lim : Tendsto (fun j ↦ Φ (t j - 1) * (Φ (t j - 1))ᵀ) atTop
        (nhds (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      simpa [hSS_one] using tendsto_matrix_mul hΦ_prev (tendsto_matrix_transpose hΦ_prev)
    have hdet_ev : ∀ᶠ j in atTop, (Φ (t j - 1) * (Φ (t j - 1))ᵀ).det ≠ 0 :=
      (continuous_id.matrix_det.continuousAt.tendsto.comp hP_lim).eventually_ne (by simp)
    filter_upwards [eventually_ge_atTop 1, hdet_ev] with j hj hdet
    exact (isFeasiblePhi_iff _).mpr ⟨hidem_inv (hΦ_prev_idem j hj) hdet, hΦ_prev_ones j hj⟩
  have hS_tilde_ev : ∀ᶠ j in atTop, (Φtilde (t j) * centerMat m * (Φtilde (t j))ᵀ).PosDef := by
    have hcenter : ΦtildeStarStar * centerMat m * ΦtildeStarStarᵀ = 1 := by
      have hcm : ΦtildeStarStar * centerMat m = ΦtildeStarStar := by
        ext i c
        have h1 := congrFun (congrFun (mul_centerMat_eq_sub_mean ΦtildeStarStar) i) c
        have hsum0 : ∑ k : Fin m, ΦtildeStarStar i k = 0 := by
          have h1 := congr_fun hSS_ones i
          rw [hΦeq1] at h1
          simpa [mulVec, dotProduct] using h1
        simpa [Matrix.sub_apply, Matrix.replicateCol_apply, hsum0] using h1
      rw [hcm, ← hΦeq1, hSS_one]
    have hlim : Tendsto (fun j ↦ Φtilde (t j) * centerMat m * (Φtilde (t j))ᵀ) atTop
        (nhds (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      simpa [hcenter] using tendsto_matrix_mul
        (tendsto_matrix_mul hΦtilde (tendsto_const_nhds (x := centerMat m)))
        (tendsto_matrix_transpose hΦtilde)
    have hdet_ev : ∀ᶠ j in atTop, (Φtilde (t j) * centerMat m * (Φtilde (t j))ᵀ).det ≠ 0 :=
      (continuous_id.matrix_det.continuousAt.tendsto.comp hlim).eventually_ne (by simp)
    filter_upwards [hdet_ev] with j hdet
    exact (posSemidef_centerCov (Φtilde (t j))).posDef_iff_det_ne_zero.mpr hdet
  have hΦeq2 : ΦtildeStarStar = ΦStar := by
    have hprocrustes : ∀ᶠ j in atTop,
        frobNormSq (Φ (t j) - Φtilde (t j)) ≤ frobNormSq (Φ (t j - 1) - Φtilde (t j)) := by
      filter_upwards [hS_tilde_ev, hprev_feas_ev] with j hSj hprev
      rw [((isQMFAlgSeq_iff X R Φtilde Φ).mp hseq (t j) (ht_pos j)).2.2]
      exact frobNormSq_whitenMat_le hSj hprev
    have hlhs := continuous_frobNormSq.continuousAt.tendsto.comp (hΦ.sub hΦtilde)
    have hrhs : Tendsto (fun j ↦ frobNormSq (Φ (t j - 1) - Φtilde (t j))) atTop (nhds 0) := by
      have h0 : frobNormSq (ΦStarStar - ΦtildeStarStar) = 0 := by
        rw [hΦeq1, sub_self, frobNormSq_zero]
      rw [← h0]
      exact continuous_frobNormSq.continuousAt.tendsto.comp (hΦ_prev.sub hΦtilde)
    have hfn := le_antisymm (le_of_tendsto_of_tendsto hlhs hrhs hprocrustes) (frobNormSq_nonneg _)
    exact (sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hfn)).symm
  have hReq : RStarStar = RStar := by simp [RStar, RStarStar, hΦeq1, hΦeq2]
  have hfeas : IsFeasiblePhi ΦStar := by
    rw [← hΦeq2, ← hΦeq1]; exact (isFeasiblePhi_iff _).mpr ⟨hSS_one, hSS_ones⟩
  have hderiv : ∀ dR dΦ, qmfLossFDeriv X RStar ΦStar (dR, dΦ) = 0 := fun dR dΦ ↦ by
    have hminR : ∀ R0, qmfLoss X RStar ΦStar ≤ qmfLoss X R0 ΦStar := fun R0 ↦ by
      have hS1_psd : (liftT ΦStar * (liftT ΦStar)ᵀ).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_self_mul_conjTranspose (liftT ΦStar)
      have hR_eq : RStar = qmfBestR X ΦStar := by
        rw [qmfBestR_def, covariancePseudoInverse_of_posDef
          (posDef_of_posSemidef_of_minSingularValue_pos hS1_psd hsv1)]
      rw [hR_eq]; exact qmfLoss_qmfBestR_le X R0 ΦStar
    have hminPhi : ∀ Ψ', qmfLoss X RStar ΦStar ≤ qmfLoss X RStar Ψ' := by
      simpa [hΦeq1, hΦeq2, hReq] using hmin_star
    have hsum : qmfLossFDeriv X RStar ΦStar (dR, dΦ) =
        qmfLossFDeriv X RStar ΦStar (dR, 0) + qmfLossFDeriv X RStar ΦStar (0, dΦ) := by
      rw [← ContinuousLinearMap.map_add]; simp
    rw [hsum, qmfLossFDeriv_fst_eq_zero_of_isMin X hminR dR,
      qmfLossFDeriv_snd_eq_zero_of_isMin X hminPhi dΦ, add_zero]
  exact ⟨hR1, hR2, hmin_star, hΦeq1, hΦeq2, hReq, hfeas, hderiv⟩

/-- Explicit curved parabolic non-vacuity witness (`D = 2, d = 1, m = 4`, `f(τ) = (τ, τ^2)`)
satisfying `IsFeasiblePhi Φ₀`, `unpackQ R₀ ≠ 0`, `σ_min(T(Φ₀) T(Φ₀)ᵀ) > 0`, global strong
convexity `∀ Ψ', 1 * frobNormSq (Ψ' - Φ₀) ≤ qmfLoss X R₀ Ψ' - qmfLoss X R₀ Φ₀`, and all
hypotheses of `theorem_2` for the constant stationary sequence. -/
theorem theorem_2_parabolic_witness :
    let Φ₀ : Matrix (Fin 1) (Fin 4) ℝ :=
      Matrix.of ![![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0, 0]]
    let B₀ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦
      if k = 0 then 0 else !![1]
    let R₀ : Matrix (Fin 2) (FeatureIdx 1) ℝ :=
      packR 0 (Matrix.of ![![1], ![0]]) (tensorToQuadMat B₀)
    let X : Matrix (Fin 2) (Fin 4) ℝ := R₀ * liftT Φ₀
    IsFeasiblePhi Φ₀ ∧ unpackQ R₀ ≠ 0 ∧
    0 < minSingularValue (liftT Φ₀ * (liftT Φ₀)ᵀ) ∧
    (∀ Ψ' : Matrix (Fin 1) (Fin 4) ℝ,
      1 * frobNormSq (Ψ' - Φ₀) ≤ qmfLoss X R₀ Ψ' - qmfLoss X R₀ Φ₀) ∧
    IsQMFAlgSeq X (fun _ ↦ R₀) (fun _ ↦ Φ₀) (fun _ ↦ Φ₀) := by
  intro Φ₀ B₀ R₀ X
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsq_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← one_div, ← sq]; exact hsq2
  have hfeas : IsFeasiblePhi Φ₀ := by
    rw [isFeasiblePhi_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp [Φ₀, Matrix.transpose_apply]; linarith [hsq_mul]
    · ext i
      fin_cases i
      simp [Φ₀, mulVec, dotProduct, Fin.sum_univ_four]
  have hQne : unpackQ R₀ ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 1) ⟨(0, 0), le_rfl⟩
    dsimp only [R₀] at h1
    rw [unpackQ_packR] at h1
    simp [B₀] at h1
  have hTT_pd : (liftT Φ₀ * (liftT Φ₀)ᵀ).PosDef := by
    have hpsd : (liftT Φ₀ * (liftT Φ₀)ᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose (liftT Φ₀)
    refine hpsd.posDef_iff_mulVec_injective.mpr ?_
    intro u v huv
    have huv0 : (liftT Φ₀)ᵀ *ᵥ (u - v) = 0 := by
      have h0 : (liftT Φ₀ * (liftT Φ₀)ᵀ) *ᵥ (u - v) = 0 := by
        rw [mulVec_sub, huv, sub_self]
      have hquad := congrArg (dotProduct (u - v)) h0
      rw [dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at hquad
      exact (vecL2NormSq_eq_zero_iff _).mp (by rwa [vecL2NormSq_eq_dotProduct])
    have hcol : ∀ c : Fin 4, u ⬝ᵥ (fun r ↦ liftT Φ₀ r c) = v ⬝ᵥ (fun r ↦ liftT Φ₀ r c) :=
      fun c ↦ sub_eq_zero.mp (by
        have hc := congr_fun huv0 c
        rw [mulVec, dotProduct] at hc
        change (∑ r, liftT Φ₀ r c * (u - v) r) = 0 at hc
        change (∑ r, u r * liftT Φ₀ r c) - ∑ r, v r * liftT Φ₀ r c = 0
        rw [← Finset.sum_sub_distrib]
        simpa [sub_mul, mul_sub, mul_comm] using hc)
    let q0 : QuadIdx 1 := ⟨(0, 0), le_rfl⟩
    have hq_uniq : ∀ q : QuadIdx 1, q = q0 := fun ⟨⟨a, b⟩, _⟩ ↦
      Subtype.ext (Prod.ext (Fin.eq_zero a) (Fin.eq_zero b))
    have hexp : ∀ w : FeatureIdx 1 → ℝ, ∀ c : Fin 4,
        w ⬝ᵥ (fun r ↦ liftT Φ₀ r c) = w (Sum.inl 0) + w (Sum.inr (Sum.inl 0)) * Φ₀ 0 c +
          w (Sum.inr (Sum.inr q0)) * (Φ₀ 0 c * Φ₀ 0 c) := fun w c ↦ by
      rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_one]
      have hqsum : (∑ q : QuadIdx 1, w (Sum.inr (Sum.inr q)) *
          liftT Φ₀ (Sum.inr (Sum.inr q)) c) =
          w (Sum.inr (Sum.inr q0)) * (Φ₀ 0 c * Φ₀ 0 c) := by
        rw [Finset.sum_eq_single q0 (fun q _ hq ↦ absurd (hq_uniq q) hq)
          (fun h ↦ absurd (Finset.mem_univ q0) h)]
        simp [q0]
      simp only [liftT_inl, liftT_inr_inl, mul_one, hqsum, add_assoc]
    have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
    rw [hexp u 0, hexp v 0] at hc0
    rw [hexp u 1, hexp v 1] at hc1
    rw [hexp u 2, hexp v 2] at hc2
    have hΦ0 : Φ₀ 0 0 = 1 / Real.sqrt 2 := rfl
    have hΦ1 : Φ₀ 0 1 = -(1 / Real.sqrt 2) := rfl
    have hΦ2 : Φ₀ 0 2 = 0 := rfl
    rw [hΦ2] at hc2
    have hlin0 : u (Sum.inl 0) = v (Sum.inl 0) := by linarith
    rw [hΦ0, hlin0] at hc0
    rw [hΦ1, hlin0] at hc1
    have hq0 : u (Sum.inr (Sum.inr q0)) = v (Sum.inr (Sum.inr q0)) := by
      have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by simpa [sq] using hsq2
      nlinarith [hc0, hc1, this]
    have hl0 : u (Sum.inr (Sum.inl 0)) = v (Sum.inr (Sum.inl 0)) := by
      have hr2 : (1 / Real.sqrt 2) ≠ 0 := by positivity
      have hmul : (u (Sum.inr (Sum.inl 0)) - v (Sum.inr (Sum.inl 0))) * (1 / Real.sqrt 2) = 0 := by
        linarith [hc0, hq0]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hr2)
    ext idx
    rcases idx with i | i | q
    · rw [Fin.eq_zero i]; exact hlin0
    · rw [Fin.eq_zero i]; exact hl0
    · rw [hq_uniq q]; exact hq0
  have hsv : 0 < minSingularValue (liftT Φ₀ * (liftT Φ₀)ᵀ) :=
    minSingularValue_pos_of_posDef hTT_pd
  have hsc : ∀ Ψ' : Matrix (Fin 1) (Fin 4) ℝ,
      1 * frobNormSq (Ψ' - Φ₀) ≤ qmfLoss X R₀ Ψ' - qmfLoss X R₀ Φ₀ := fun Ψ' ↦ by
    have hloss0 : qmfLoss X R₀ Φ₀ = 0 := by simp [X, qmfLoss_def]
    rw [hloss0, sub_zero, one_mul, qmfLoss_def, frobNormSq_def, frobNormSq_def]
    rw [Finset.sum_comm (f := fun i col ↦ ((Ψ' - Φ₀) i col) ^ 2)]
    rw [Finset.sum_comm (f := fun k col ↦ ((X - R₀ * liftT Ψ') k col) ^ 2)]
    refine Finset.sum_le_sum fun col _ ↦ ?_
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.sub_apply]
    let q0 : QuadIdx 1 := ⟨(0, 0), le_rfl⟩
    have hq_uniq : ∀ q : QuadIdx 1, q = q0 := fun ⟨⟨a, b⟩, _⟩ ↦
      Subtype.ext (Prod.ext (Fin.eq_zero a) (Fin.eq_zero b))
    have hrow0 : ∀ Ψ : Matrix (Fin 1) (Fin 4) ℝ, (R₀ * liftT Ψ) 0 col = Ψ 0 col := fun Ψ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_one]
      have hq0 : (∑ q : QuadIdx 1, R₀ 0 (Sum.inr (Sum.inr q)) *
          liftT Ψ (Sum.inr (Sum.inr q)) col) = 0 := by
        rw [Finset.sum_eq_single q0 (fun q _ hq ↦ absurd (hq_uniq q) hq)
          (fun h ↦ absurd (Finset.mem_univ q0) h)]
        dsimp only [R₀]
        rw [packR_inr_inr]
        simp [B₀]
      rw [hq0, add_zero]
      dsimp only [R₀]
      rw [packR_inl, packR_inr_inl]
      simp
    have hx0 : X 0 col = Φ₀ 0 col := by change (R₀ * liftT Φ₀) 0 col = Φ₀ 0 col; exact hrow0 Φ₀
    rw [hx0, hrow0 Ψ']
    nlinarith [sq_nonneg (X 1 col - (R₀ * liftT Ψ') 1 col)]
  have halg : IsQMFAlgSeq X (fun _ ↦ R₀) (fun _ ↦ Φ₀) (fun _ ↦ Φ₀) := by
    rw [isQMFAlgSeq_iff]
    intro t _
    have hcm : Φ₀ * centerMat 4 = Φ₀ := by
      ext i j
      have h1 := congrFun (congrFun (mul_centerMat_eq_sub_mean Φ₀) i) j
      have hsum0 : ∑ c : Fin 4, Φ₀ i c = 0 := by fin_cases i; simp [Φ₀, Fin.sum_univ_four]
      simpa [Matrix.sub_apply, Matrix.replicateCol_apply, hsum0] using h1
    refine ⟨?_, fun Ψ' ↦ ?_, ?_⟩
    · rw [qmfBestR_def, covariancePseudoInverse_of_posDef hTT_pd]
      have hdet : IsUnit (liftT Φ₀ * (liftT Φ₀)ᵀ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hTT_pd.isUnit
      calc R₀ = R₀ * ((liftT Φ₀ * (liftT Φ₀)ᵀ) * (liftT Φ₀ * (liftT Φ₀)ᵀ)⁻¹) := by
            rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = (R₀ * liftT Φ₀) * (liftT Φ₀)ᵀ * (liftT Φ₀ * (liftT Φ₀)ᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc]
    · have h0 : qmfLoss X R₀ Φ₀ = 0 := by simp [X, qmfLoss_def]
      rw [h0]; exact qmfLoss_nonneg X R₀ Ψ'
    · have hS : Φ₀ * centerMat 4 * Φ₀ᵀ = 1 := by
        rw [hcm, ((isFeasiblePhi_iff Φ₀).mp hfeas).1]
      have hw : whitenMat Φ₀ = 1 := by
        open scoped MatrixOrder in
        rw [whitenMat_def, hS, covariancePseudoInverse_of_posDef (by
          rw [posDef_iff_dotProduct_mulVec]
          refine ⟨isHermitian_one, fun x hx ↦ ?_⟩
          simp only [one_mulVec, star_trivial]
          by_contra hle; push Not at hle
          have h0 : x ⬝ᵥ x = 0 := le_antisymm hle (dotProduct_self_star_nonneg x)
          exact hx (dotProduct_self_eq_zero.mp h0)), inv_one, CFC.sqrt_one]
      rw [hw, Matrix.one_mul, hcm]
  exact ⟨hfeas, hQne, hsv, hsc, halg⟩

end Papers.arxiv_2301_12965
