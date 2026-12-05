module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.UcoGramian

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Time-Uniform Differential Riccati Equation Bounds and Sharpness Counterexamples

Lean 4 formalization of the time-uniform lower and upper quadratic-form bounds
$\underline{s} I \preceq S(t) \preceq \overline{s} I$ for the continuous-time Differential
Riccati Equation (DRE) `\eqref{eq:DRE_CF}` of Theorem 1 Part (a) and Appendix A.1(a) in Nicola
Mimmo and Matteo Zanzi, *High-Performance Motorbike Lean Angle Estimation* (`arXiv:2302.06265`),
proved unconditionally under standard Lean axioms, together with counterexamples demonstrating
necessity of the non-vanishing quaternion norm and uniform measurement covariance upper bound.

## Main declarations

- **Theorem 1 Part (a) DRE time-uniform bounds**:
  `Papers.«arxiv-2302.06265».riccatiSol_upper_bound`,
  `Papers.«arxiv-2302.06265».riccatiSol_lower_bound`,
  `Papers.«arxiv-2302.06265».theorem1_dre_bounds`.
- **Sharpness counterexamples for omitted uniform hypotheses**:
  `Papers.«arxiv-2302.06265».not_dreLowerBound_of_zeroQuat`,
  `Papers.«arxiv-2302.06265».not_dreUpperBound_of_unboundedRinv`.

## Source correspondence

- Theorem 1 (`\label{Theorem:DREBounds}`, lines 385–390) and Appendix A.1(a)
  (`\label{sec:ProofOfTheorem1}`, lines 1243–1245): `riccatiSol_upper_bound`,
  `riccatiSol_lower_bound`, `theorem1_dre_bounds`.
- Section 2 / Appendix A.1(a) sharpness remarks (`\hat{q}(t) \ne 0` and uniform upper bound on
  $R^{-1}(t)$): `not_dreLowerBound_of_zeroQuat`, `not_dreUpperBound_of_unboundedRinv`.

## Formalization Notes

- None in the mathematical statements formalized in this module; see
  `Papers/arxiv-2302.06265/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix InnerProductSpace

private lemma continuousOn_vecEntry {ι : Type*} {f : ℝ → ι → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (i : ι) : ContinuousOn (fun t => f t i) s :=
  (continuous_apply i).comp_continuousOn hf

private lemma continuousOn_matEntry {ι₁ ι₂ : Type*} {f : ℝ → ι₁ → ι₂ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (i : ι₁) (j : ι₂) : ContinuousOn (fun t => f t i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

private lemma dot_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma two_mul_dot_le_add_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    2 * (u ⬝ᵥ v) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (u - v) := dot_self_nonneg (u - v)
  have hid : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
    simp only [dotProduct, Pi.sub_apply]
    have hsum : ∑ i : ι, (u i - v i) * (u i - v i) =
        ∑ i : ι, (u i * u i + v i * v i - 2 * (u i * v i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

private lemma two_mul_dot_le_weighted {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (u v : ι → ℝ) :
    2 * (u ⬝ᵥ v) ≤ c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) := by
  have hnn : 0 ≤ (c • u - v) ⬝ᵥ (c • u - v) := dot_self_nonneg (c • u - v)
  have hid : (c • u - v) ⬝ᵥ (c • u - v) =
      c * (c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) - 2 * (u ⬝ᵥ v)) := by
    calc (c • u - v) ⬝ᵥ (c • u - v)
        = ∑ i : ι, (c * u i - v i) * (c * u i - v i) := rfl
      _ = ∑ i : ι, c * (c * (u i * u i) + (1 / c) * (v i * v i) - 2 * (u i * v i)) :=
          Finset.sum_congr rfl fun i _ => by field_simp [hc.ne']; ring
      _ = c * ∑ i : ι, (c * (u i * u i) + (1 / c) * (v i * v i) - 2 * (u i * v i)) :=
          (Finset.mul_sum _ _ _).symm
      _ = c * (c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) - 2 * (u ⬝ᵥ v)) := by
          simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hid] at hnn
  have hpos := nonneg_of_mul_nonneg_right hnn hc
  linarith

private lemma dot_sq_le_dot_mul_dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  by_cases hu : u ⬝ᵥ u = 0
  · have hu0 : u = 0 := funext fun i => by
      have hle : u i ^ 2 ≤ u ⬝ᵥ u := by
        simpa [dotProduct, sq] using
          Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hu) (sq_nonneg _))
    simp [hu0]
  · have hupos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dot_self_nonneg u) (Ne.symm hu)
    let t : ℝ := (u ⬝ᵥ v) / (u ⬝ᵥ u)
    have hnn : 0 ≤ (v - t • u) ⬝ᵥ (v - t • u) := dot_self_nonneg (v - t • u)
    have hid : (v - t • u) ⬝ᵥ (v - t • u) =
        v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : ι, (v i - t * u i) * (v i - t * u i)
          = ∑ i : ι, (v i * v i - 2 * t * (u i * v i) + t ^ 2 * (u i * u i)) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : ι, v i * v i) - 2 * t * (∑ i : ι, u i * v i) +
              t ^ 2 * (∑ i : ι, u i * u i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hid] at hnn
    have hmul : 0 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u)) :=
      mul_nonneg hupos.le hnn
    have hsimp : (u ⬝ᵥ u) * (v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u)) =
        (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
      dsimp [t]
      field_simp [hupos.ne']
      ring
    linarith

private abbrev StateIdx := Fin 3 ⊕ Fin 4
private abbrev StateSpace := EuclideanSpace ℝ StateIdx

private def matToOpCLM : (StateIdx → StateIdx → ℝ) →L[ℝ] (StateSpace →L[ℝ] StateSpace) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun M₁ M₂ => map_add (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ))
        (Matrix.of M₁) (Matrix.of M₂)
      map_smul' := fun r M => map_smul (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ))
        r (Matrix.of M) }

private lemma matToOpCLM_apply (M : Matrix StateIdx StateIdx ℝ) :
    matToOpCLM M = Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ) M := rfl

private lemma continuousOn_observerJacobian {yg : ℝ → Fin 3 → ℝ} {xHat : ℝ → StateIdx → ℝ}
    {s : Set ℝ} (hyg : ContinuousOn yg s) (hxHat : ContinuousOn xHat s) :
    ContinuousOn (fun t i j => observerJacobian (yg t) (xHat t) i j) s := by
  rw [continuousOn_pi]; intro i
  rw [continuousOn_pi]; intro j
  rcases i with i | i <;> rcases j with j | j
  · simp [continuousOn_const]
  · simp [continuousOn_const]
  · fin_cases i <;> fin_cases j <;>
      simp only [observerJacobian_apply₂₁, quatKinMat_apply, Function.comp_apply] <;>
      fun_prop
  · fin_cases i <;> fin_cases j <;>
      simp only [observerJacobian_apply₂₂, omegaQuatMat_apply, Pi.sub_apply,
        Function.comp_apply] <;>
      fun_prop

private lemma continuousOn_observerNoiseMatrix {xHat : ℝ → StateIdx → ℝ} {s : Set ℝ}
    (hxHat : ContinuousOn xHat s) :
    ContinuousOn (fun t i j => observerNoiseMatrix (xHat t) i j) s := by
  rw [continuousOn_pi]; intro i
  rw [continuousOn_pi]; intro j
  rcases i with i | i <;> rcases j with (j | j) | (j | j)
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
      observerNoiseMatrix3_def, continuousOn_const]
  · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
      observerNoiseMatrix3_def, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · fin_cases i <;> fin_cases j <;>
      simp only [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
        observerNoiseMatrix3_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inl, Pi.neg_apply, quatKinMat_apply,
        Function.comp_apply] <;>
      fun_prop
  · fin_cases i <;> fin_cases j <;>
      simp only [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
        observerNoiseMatrix3_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inr, Function.comp_apply] <;>
      fun_prop

private lemma observerJacobian_mulVec_dot_self_le {qMax ωMax : ℝ} (_hqMax : 0 ≤ qMax)
    (_hωMax : 0 ≤ ωMax)
    {yg : Fin 3 → ℝ} {xHat : Fin 3 ⊕ Fin 4 → ℝ}
    (hq : (xHat ∘ Sum.inr) ⬝ᵥ (xHat ∘ Sum.inr) ≤ qMax ^ 2)
    (hω : (yg - xHat ∘ Sum.inl) ⬝ᵥ (yg - xHat ∘ Sum.inl) ≤ ωMax ^ 2)
    (v : Fin 3 ⊕ Fin 4 → ℝ) :
    (observerJacobian yg xHat *ᵥ v) ⬝ᵥ (observerJacobian yg xHat *ᵥ v) ≤
      ((qMax ^ 2 + ωMax ^ 2) / 2) * (v ⬝ᵥ v) := by
  let vb := v ∘ Sum.inl
  let vq := v ∘ Sum.inr
  let qHat := xHat ∘ Sum.inr
  let ωHat := yg - xHat ∘ Sum.inl
  let a := quatKinMat qHat *ᵥ vb
  let b := omegaQuatMat ωHat *ᵥ vq
  have hsplit : observerJacobian yg xHat *ᵥ v = Sum.elim (0 : Fin 3 → ℝ) (-a + b) := by
    ext idx
    rcases idx with i | i <;>
      simp [observerJacobian_def, a, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vb, vq,
        qHat, ωHat]
  rw [hsplit]
  have hdot : (Sum.elim (0 : Fin 3 → ℝ) (-a + b)) ⬝ᵥ (Sum.elim (0 : Fin 3 → ℝ) (-a + b)) =
      (-a + b) ⬝ᵥ (-a + b) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hdot]
  have h2 := two_mul_dot_le_add_sq (-a) b
  have hexp : (-a + b) ⬝ᵥ (-a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b (-a)]
    simp only [neg_dotProduct, dotProduct_neg, neg_neg] at h2 ⊢
    linarith
  have ha : a ⬝ᵥ a ≤ (qMax ^ 2 / 4) * (vb ⬝ᵥ vb) := by
    dsimp [a]; rw [quatKinMat_mulVec_dot_self]
    exact mul_le_mul_of_nonneg_right (by linarith) (dot_self_nonneg _)
  have hb : b ⬝ᵥ b ≤ (ωMax ^ 2 / 4) * (vq ⬝ᵥ vq) := by
    dsimp [b]; rw [← quatKinMat_mulVec_eq_omegaQuatMat_mulVec, quatKinMat_mulVec_dot_self]
    calc ((vq ⬝ᵥ vq) / 4) * (ωHat ⬝ᵥ ωHat)
        ≤ ((vq ⬝ᵥ vq) / 4) * ωMax ^ 2 :=
          mul_le_mul_of_nonneg_left hω (div_nonneg (dot_self_nonneg vq) (by norm_num))
      _ = (ωMax ^ 2 / 4) * (vq ⬝ᵥ vq) := by ring
  have hv : v ⬝ᵥ v = vb ⬝ᵥ vb + vq ⬝ᵥ vq := by
    simp [dotProduct, Fintype.sum_sum_type, vb, vq]
  rw [hv]
  nlinarith [dot_self_nonneg vb, dot_self_nonneg vq]

private lemma observerNoiseMatrix_transpose_mulVec_dot_self_ge
    (xHat : Fin 3 ⊕ Fin 4 → ℝ) (v : Fin 3 ⊕ Fin 4 → ℝ) :
    v ⬝ᵥ v ≤ ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ⬝ᵥ ((observerNoiseMatrix xHat)ᵀ *ᵥ v) := by
  let u := (observerNoiseMatrix xHat)ᵀ *ᵥ v
  have hu_inl : ∀ idx : Fin 3 ⊕ Fin 4, u (Sum.inl idx) = v idx := fun idx => by
    simp [u, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hu_split : u ⬝ᵥ u =
      (u ∘ Sum.inl) ⬝ᵥ (u ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (u ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have h1 : (u ∘ Sum.inl) ⬝ᵥ (u ∘ Sum.inl) = v ⬝ᵥ v := by
    simp [dotProduct, hu_inl]
  have h2 : 0 ≤ (u ∘ Sum.inr) ⬝ᵥ (u ∘ Sum.inr) := dot_self_nonneg _
  linarith

private lemma noiseGram_lower {q0 : ℝ} (hq0 : 0 ≤ q0)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (xHat : Fin 3 ⊕ Fin 4 → ℝ) (v : Fin 3 ⊕ Fin 4 → ℝ) :
    q0 * (v ⬝ᵥ v) ≤
      v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) := by
  have hquad : v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) =
      ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ ((observerNoiseMatrix xHat)ᵀ *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hquad]
  exact (mul_le_mul_of_nonneg_left
    (observerNoiseMatrix_transpose_mulVec_dot_self_ge xHat v) hq0).trans (hQ_lo _)

private lemma observerNoiseMatrix_transpose_mulVec_dot_self_bounds {qMax : ℝ} (_hqMax : 0 ≤ qMax)
    {xHat : Fin 3 ⊕ Fin 4 → ℝ}
    (hq : (xHat ∘ Sum.inr) ⬝ᵥ (xHat ∘ Sum.inr) ≤ qMax ^ 2)
    (v : Fin 3 ⊕ Fin 4 → ℝ) :
    v ⬝ᵥ v ≤ ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ⬝ᵥ ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ∧
      ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ⬝ᵥ ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ≤
        (1 + (9 / 4) * qMax ^ 2) * (v ⬝ᵥ v) := by
  let u := (observerNoiseMatrix xHat)ᵀ *ᵥ v
  let vq := v ∘ Sum.inr
  let qHat := xHat ∘ Sum.inr
  have hu_inl : ∀ idx : Fin 3 ⊕ Fin 4, u (Sum.inl idx) = v idx := fun idx => by
    simp [u, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hu_inr_inl : ∀ j : Fin 3, u (Sum.inr (Sum.inl j)) = (-(quatKinMat qHat)ᵀ *ᵥ vq) j :=
    fun j => by
      simp [u, observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
        observerNoiseMatrix3_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vq, qHat]
  have hu_inr_inr : ∀ k : Fin 2, u (Sum.inr (Sum.inr k)) = qHat ⬝ᵥ vq := fun k => by
    simp [u, observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
      observerNoiseMatrix3_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vq, qHat]
  have hu_split : u ⬝ᵥ u =
      v ⬝ᵥ v +
        ((-(quatKinMat qHat)ᵀ *ᵥ vq) ⬝ᵥ (-(quatKinMat qHat)ᵀ *ᵥ vq)) +
        2 * (qHat ⬝ᵥ vq) ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, hu_inl, hu_inr_inl, hu_inr_inr, Fin.sum_univ_two]
    ring
  have h1_nn : 0 ≤ (-(quatKinMat qHat)ᵀ *ᵥ vq) ⬝ᵥ (-(quatKinMat qHat)ᵀ *ᵥ vq) := dot_self_nonneg _
  have h2_nn : 0 ≤ 2 * (qHat ⬝ᵥ vq) ^ 2 := by positivity
  refine ⟨by linarith [hu_split], ?_⟩
  have h1_le : (-(quatKinMat qHat)ᵀ *ᵥ vq) ⬝ᵥ (-(quatKinMat qHat)ᵀ *ᵥ vq) ≤
      (qMax ^ 2 / 4) * (vq ⬝ᵥ vq) := by
    have hquad : (-(quatKinMat qHat)ᵀ *ᵥ vq) ⬝ᵥ (-(quatKinMat qHat)ᵀ *ᵥ vq) =
        vq ⬝ᵥ ((quatKinMat qHat * (quatKinMat qHat)ᵀ) *ᵥ vq) := by
      rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_neg, neg_neg,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [hquad, quatKinMat_mul_transpose, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hvq_proj : vq ⬝ᵥ (Matrix.vecMulVec qHat qHat *ᵥ vq) = (qHat ⬝ᵥ vq) ^ 2 := by
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_four]; ring
    rw [hvq_proj]
    nlinarith [sq_nonneg (qHat ⬝ᵥ vq), dot_self_nonneg vq]
  have h2_le : 2 * (qHat ⬝ᵥ vq) ^ 2 ≤ 2 * qMax ^ 2 * (vq ⬝ᵥ vq) := by
    have hcs := dot_sq_le_dot_mul_dot qHat vq
    nlinarith [dot_self_nonneg vq]
  have hvq_le : vq ⬝ᵥ vq ≤ v ⬝ᵥ v := by
    have hv : v ⬝ᵥ v = (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + vq ⬝ᵥ vq := by
      simp [dotProduct, Fintype.sum_sum_type, vq]
    linarith [dot_self_nonneg (v ∘ Sum.inl)]
  rw [hu_split]
  nlinarith

private lemma noiseGram_bounds {q0 q1 qMax : ℝ} (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hqMax : 0 ≤ qMax)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQsym : Q.IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hQ_hi : ∀ u, u ⬝ᵥ (Q *ᵥ u) ≤ q1 * (u ⬝ᵥ u))
    {xHat : Fin 3 ⊕ Fin 4 → ℝ}
    (hq : (xHat ∘ Sum.inr) ⬝ᵥ (xHat ∘ Sum.inr) ≤ qMax ^ 2) :
    IsMatBound (observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ)
      q0 (q1 * (1 + (9 / 4) * qMax ^ 2)) := by
  rw [isMatBound_iff]
  refine ⟨?_, fun v => ?_⟩
  · have hsym : (observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ)ᵀ =
        observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQsym.eq,
        Matrix.mul_assoc]
    exact hsym
  · have hquad : v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) =
        ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ ((observerNoiseMatrix xHat)ᵀ *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hquad]
    obtain ⟨hu_lo, hu_hi⟩ := observerNoiseMatrix_transpose_mulVec_dot_self_bounds hqMax hq v
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hu_lo hq0).trans (hQ_lo _)
    · exact (hQ_hi _).trans ((mul_le_mul_of_nonneg_left hu_hi hq1).trans_eq (by ring))

private lemma monotoneOn_of_hasDerivWithinAt_nonneg_Icc {a b : ℝ} (_hab : a ≤ b)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g' t) (Set.Icc a b) t)
    (hg' : ∀ t ∈ Set.Icc a b, 0 ≤ g' t) :
    MonotoneOn g (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (hg t ht).continuousWithinAt)
    (fun t ht => ((hg t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
    fun t ht => by
      rw [(((hg t (interior_subset ht)).mono interior_subset).hasDerivAt
        (isOpen_interior.mem_nhds ht)).deriv]
      exact hg' t (interior_subset ht)

private def dreUpperConst (lam q0 rInvMax qMax ωMax s0Max : ℝ) : ℝ :=
  s0Max + (2 + (qMax ^ 2 + ωMax ^ 2)) / (lam * q0) + rInvMax + 1

private lemma riccatiSol_upper_bound_explicit {T lam q0 rInvMax qMax ωMax s0Max : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hrInvMax : 0 ≤ rInvMax)
    (hqMax : 0 ≤ qMax) (hωMax : 0 ≤ ωMax) (hs0Max : 0 ≤ s0Max)
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Icc 0 T)) (hRinv : ContinuousOn Rinv (Set.Icc 0 T))
    (hxHat : ContinuousOn xHat (Set.Icc 0 T))
    (hQsym : Q.IsSymm) (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hRsym : ∀ t ∈ Set.Icc 0 T, (Rinv t).IsSymm)
    (hR_bounds : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ,
      0 ≤ w ⬝ᵥ (Rinv t *ᵥ w) ∧ w ⬝ᵥ (Rinv t *ᵥ w) ≤ rInvMax * (w ⬝ᵥ w))
    (hq_hi : ∀ t ∈ Set.Icc 0 T, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2)
    (hω_hi : ∀ t ∈ Set.Icc 0 T,
      (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2)
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Icc 0 T))
    (hS0sym : (S 0).IsSymm)
    (hS0_bounds : ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
      0 ≤ v ⬝ᵥ (S 0 *ᵥ v) ∧ v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) :
    0 < dreUpperConst lam q0 rInvMax qMax ωMax s0Max ∧
      ∀ t ∈ Set.Icc 0 T, ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
        v ⬝ᵥ (S t *ᵥ v) ≤ dreUpperConst lam q0 rInvMax qMax ωMax s0Max * (v ⬝ᵥ v) := by
  let aSq : ℝ := (qMax ^ 2 + ωMax ^ 2) / 2
  have haSq : 0 ≤ aSq := by positivity
  have hsMax : 0 < dreUpperConst lam q0 rInvMax qMax ωMax s0Max := by
    dsimp [dreUpperConst]; positivity
  refine ⟨hsMax, fun t ht v => ?_⟩
  have hS_psd := isSymm_nonneg_of_isRiccatiSolOn hyg hRinv hxHat hlam.le hQsym
    (fun u => (mul_nonneg hq0.le (dot_self_nonneg u)).trans (hQ_lo u))
    hRsym (fun τ hτ w => (hR_bounds τ hτ w).1) hS hS0sym (fun u => (hS0_bounds u).1)
  have hquad_ineq : ∀ {a b : ℝ} (hsub : Set.Icc a b ⊆ Set.Icc 0 T)
      {z : ℝ → Fin 3 ⊕ Fin 4 → ℝ} {z' : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
      (hz : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt z (z' τ) (Set.Icc a b) τ)
      (τ : ℝ) (hτ : τ ∈ Set.Icc a b),
      HasDerivWithinAt (fun σ => z σ ⬝ᵥ (S σ *ᵥ z σ))
        (2 * ((S τ *ᵥ z τ) ⬝ᵥ (z' τ - observerJacobian (yg τ) (xHat τ) *ᵥ z τ)) -
          lam * ((S τ *ᵥ z τ) ⬝ᵥ
            ((observerNoiseMatrix (xHat τ) * Q * (observerNoiseMatrix (xHat τ))ᵀ) *ᵥ
              (S τ *ᵥ z τ))) +
          (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ)))
        (Set.Icc a b) τ ∧
      (2 * ((S τ *ᵥ z τ) ⬝ᵥ (z' τ - observerJacobian (yg τ) (xHat τ) *ᵥ z τ)) -
        lam * ((S τ *ᵥ z τ) ⬝ᵥ
          ((observerNoiseMatrix (xHat τ) * Q * (observerNoiseMatrix (xHat τ))ᵀ) *ᵥ
            (S τ *ᵥ z τ))) +
        (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ))) ≤
        (1 / (lam * q0)) *
            ((z' τ - observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ⬝ᵥ
              (z' τ - observerJacobian (yg τ) (xHat τ) *ᵥ z τ)) +
          rInvMax * (z τ ⬝ᵥ z τ) := by
    intro a b hsub z z' hz τ hτ
    have hτT := hsub hτ
    refine ⟨hasDerivWithinAt_riccati_quadForm
      (((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS τ hτT).mono hsub)
      (hS_psd τ hτT).1 (hz τ hτ), ?_⟩
    have hc_pos : 0 < lam * q0 := mul_pos hlam hq0
    have hyoung := two_mul_dot_le_weighted hc_pos (S τ *ᵥ z τ)
      (z' τ - observerJacobian (yg τ) (xHat τ) *ᵥ z τ)
    have hQ_noise := noiseGram_lower hq0.le hQ_lo (xHat τ) (S τ *ᵥ z τ)
    have hlamQ : lam * (q0 * ((S τ *ᵥ z τ) ⬝ᵥ (S τ *ᵥ z τ))) ≤
        lam * ((S τ *ᵥ z τ) ⬝ᵥ
          ((observerNoiseMatrix (xHat τ) * Q * (observerNoiseMatrix (xHat τ))ᵀ) *ᵥ
            (S τ *ᵥ z τ))) :=
      mul_le_mul_of_nonneg_left hQ_noise hlam.le
    have hR_le : (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ)) ≤
        rInvMax * (z τ ⬝ᵥ z τ) := by
      have h1 := (hR_bounds τ hτT (observerOutputMatrix *ᵥ z τ)).2
      have h2 : (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (observerOutputMatrix *ᵥ z τ) ≤ z τ ⬝ᵥ z τ := by
        have hv : z τ ⬝ᵥ z τ = (z τ ∘ Sum.inl) ⬝ᵥ (z τ ∘ Sum.inl) +
            (z τ ∘ Sum.inr) ⬝ᵥ (z τ ∘ Sum.inr) := by
          simp [dotProduct, Fintype.sum_sum_type]
        simp only [observerOutputMatrix_mulVec]
        linarith [dot_self_nonneg (z τ ∘ Sum.inl)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hrInvMax)
    linarith
  by_cases ht1 : t ≤ 1
  · let Cslope : ℝ := (aSq / (lam * q0) + rInvMax) * (v ⬝ᵥ v)
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg_Icc ht.1
      (fun τ hτ => ((hasDerivAt_id τ).const_mul Cslope).hasDerivWithinAt.sub
        (hquad_ineq hsub (fun σ _ => (hasDerivAt_const σ v).hasDerivWithinAt) τ hτ).1)
      (fun τ hτ => by
        have hτT := hsub hτ
        have hd := (hquad_ineq hsub (fun σ _ => (hasDerivAt_const σ v).hasDerivWithinAt) τ hτ).2
        have hA := observerJacobian_mulVec_dot_self_le hqMax hωMax (hq_hi τ hτT) (hω_hi τ hτT) v
        have hzero_sub : ((0 : Fin 3 ⊕ Fin 4 → ℝ) - observerJacobian (yg τ) (xHat τ) *ᵥ v) ⬝ᵥ
            ((0 : Fin 3 ⊕ Fin 4 → ℝ) - observerJacobian (yg τ) (xHat τ) *ᵥ v) =
            (observerJacobian (yg τ) (xHat τ) *ᵥ v) ⬝ᵥ (observerJacobian (yg τ) (xHat τ) *ᵥ v) := by
          simp
        rw [hzero_sub] at hd
        have h1 : (1 / (lam * q0)) *
            ((observerJacobian (yg τ) (xHat τ) *ᵥ v) ⬝ᵥ (observerJacobian (yg τ) (xHat τ) *ᵥ v)) ≤
            (aSq / (lam * q0)) * (v ⬝ᵥ v) := by
          calc (1 / (lam * q0)) *
                ((observerJacobian (yg τ) (xHat τ) *ᵥ v) ⬝ᵥ (observerJacobian (yg τ) (xHat τ) *ᵥ v))
              ≤ (1 / (lam * q0)) * (aSq * (v ⬝ᵥ v)) :=
                mul_le_mul_of_nonneg_left hA (by positivity)
            _ = (aSq / (lam * q0)) * (v ⬝ᵥ v) := by ring
        dsimp [Cslope]; linarith)
    have hle := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [Pi.sub_apply, id_eq, mul_zero, zero_sub] at hle
    have hS0 := (hS0_bounds v).2
    have ht_le : t * Cslope ≤ 1 * Cslope :=
      mul_le_mul_of_nonneg_right ht1 (by dsimp [Cslope]; positivity [dot_self_nonneg v])
    have htc : Cslope * t ≤ Cslope := by rw [mul_comm]; simpa using ht_le
    have hdiv : aSq / (lam * q0) ≤ (2 + (qMax ^ 2 + ωMax ^ 2)) / (lam * q0) :=
      div_le_div_of_nonneg_right (by dsimp [aSq]; linarith [sq_nonneg qMax, sq_nonneg ωMax])
        (mul_pos hlam hq0).le
    have hslope : Cslope ≤ ((2 + (qMax ^ 2 + ωMax ^ 2)) / (lam * q0) + rInvMax) * (v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right (by linarith) (dot_self_nonneg v)
    have hv_nn : 0 ≤ v ⬝ᵥ v := dot_self_nonneg v
    have hrhs : dreUpperConst lam q0 rInvMax qMax ωMax s0Max * (v ⬝ᵥ v) =
        s0Max * (v ⬝ᵥ v) + ((2 + (qMax ^ 2 + ωMax ^ 2)) / (lam * q0) + rInvMax) * (v ⬝ᵥ v) +
          v ⬝ᵥ v := by
      dsimp [dreUpperConst]; ring
    rw [hrhs]
    linarith [hle, hS0, htc, hslope, hv_nn]
  · push Not at ht1
    let a : ℝ := t - 1
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hat : a ≤ t := by dsimp [a]; linarith
    have hsub : Set.Icc a t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha0 ht.2
    let z : ℝ → Fin 3 ⊕ Fin 4 → ℝ := fun τ => (τ - a) • v
    have hz : ∀ τ ∈ Set.Icc a t, HasDerivWithinAt z v (Set.Icc a t) τ := fun τ _ => by
      have hd : HasDerivAt z ((1 : ℝ) • v) τ := ((hasDerivAt_id τ).sub_const a).smul_const v
      simpa using hd.hasDerivWithinAt
    let Cslope : ℝ := ((2 + 2 * aSq) / (lam * q0) + rInvMax) * (v ⬝ᵥ v)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg_Icc hat
      (fun τ hτ => ((hasDerivAt_id τ).const_mul Cslope).hasDerivWithinAt.sub
        (hquad_ineq hsub hz τ hτ).1)
      (fun τ hτ => by
        have hτT := hsub hτ
        have hd := (hquad_ineq hsub hz τ hτ).2
        have hτa0 : 0 ≤ τ - a := sub_nonneg.mpr hτ.1
        have hτa1 : τ - a ≤ 1 := by dsimp [a] at hτ; linarith [hτ.2]
        have hz_dot : z τ ⬝ᵥ z τ ≤ v ⬝ᵥ v := by
          have h1 : z τ ⬝ᵥ z τ = (τ - a) ^ 2 * (v ⬝ᵥ v) := by
            simp only [z, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
          rw [h1]
          simpa using mul_le_mul_of_nonneg_right
            (show (τ - a) ^ 2 ≤ 1 by nlinarith) (dot_self_nonneg v)
        have hdiff_dot : (v - observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ⬝ᵥ
            (v - observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ≤ (2 + 2 * aSq) * (v ⬝ᵥ v) := by
          have h2 := two_mul_dot_le_add_sq v (-(observerJacobian (yg τ) (xHat τ) *ᵥ z τ))
          have hexp : (v - observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ⬝ᵥ
              (v - observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ≤
              2 * (v ⬝ᵥ v) +
                2 * ((observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ⬝ᵥ
                  (observerJacobian (yg τ) (xHat τ) *ᵥ z τ)) := by
            rw [sub_eq_add_neg, add_dotProduct, dotProduct_add, dotProduct_add,
              dotProduct_comm (-(observerJacobian (yg τ) (xHat τ) *ᵥ z τ)) v]
            simp only [neg_dotProduct, dotProduct_neg, neg_neg] at h2 ⊢
            linarith
          have hA : (observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ⬝ᵥ
              (observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ≤ aSq * (v ⬝ᵥ v) :=
            (observerJacobian_mulVec_dot_self_le hqMax hωMax (hq_hi τ hτT) (hω_hi τ hτT)
              (z τ)).trans (mul_le_mul_of_nonneg_left hz_dot haSq)
          linarith
        have h1 : (1 / (lam * q0)) *
            ((v - observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ⬝ᵥ
              (v - observerJacobian (yg τ) (xHat τ) *ᵥ z τ)) ≤
            ((2 + 2 * aSq) / (lam * q0)) * (v ⬝ᵥ v) := by
          calc (1 / (lam * q0)) *
                ((v - observerJacobian (yg τ) (xHat τ) *ᵥ z τ) ⬝ᵥ
                  (v - observerJacobian (yg τ) (xHat τ) *ᵥ z τ))
              ≤ (1 / (lam * q0)) * ((2 + 2 * aSq) * (v ⬝ᵥ v)) :=
                mul_le_mul_of_nonneg_left hdiff_dot (by positivity)
            _ = ((2 + 2 * aSq) / (lam * q0)) * (v ⬝ᵥ v) := by ring
        have hC1 : Cslope * 1 = Cslope := mul_one Cslope
        have hR : rInvMax * (z τ ⬝ᵥ z τ) ≤ rInvMax * (v ⬝ᵥ v) :=
          mul_le_mul_of_nonneg_left hz_dot hrInvMax
        dsimp [Cslope] at hC1 ⊢
        linarith)
    have hle := hmono ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat
    have hza : z a = 0 := by simp [z]
    have hzt : z t = v := by simp [z, a]
    simp only [Pi.sub_apply, id_eq] at hle
    rw [hza, hzt, Matrix.mulVec_zero, dotProduct_zero, sub_zero] at hle
    have hta : t - a = 1 := by dsimp [a]; ring
    have hCeq : Cslope * (t - a) = Cslope := by rw [hta, mul_one]
    have hCeq' : Cslope * t - Cslope * a = Cslope := by rw [← mul_sub, hCeq]
    have heq : 2 + 2 * aSq = 2 + (qMax ^ 2 + ωMax ^ 2) := by dsimp [aSq]; ring
    have hdiv : (2 + 2 * aSq) / (lam * q0) = (2 + (qMax ^ 2 + ωMax ^ 2)) / (lam * q0) := by
      rw [heq]
    have hrhs : dreUpperConst lam q0 rInvMax qMax ωMax s0Max * (v ⬝ᵥ v) =
        s0Max * (v ⬝ᵥ v) + Cslope + v ⬝ᵥ v := by
      dsimp [dreUpperConst, Cslope]; rw [hdiv]; ring
    rw [hrhs]
    linarith [hle, hCeq', mul_nonneg hs0Max (dot_self_nonneg v), dot_self_nonneg v]

/-- **DRE time-uniform upper bound (Theorem 1 Part (a), upper half)**: for any horizon $T \ge 0$,
any solution $S$ of `\eqref{eq:DRE_CF}` on $[0, T]$ with $\lambda > 0$, $Q \succeq q_0 I \succ 0$,
$0 \preceq R^{-1}(t) \preceq r_{\max}^{-1} I$, $\|\hat{q}(t)\|_2 \le q_{\max}$,
$\|y_g(t) - \hat{\bar{b}}_g(t)\|_2 \le \omega_{\max}$, and $0 \preceq S(0) \preceq s_{0,\max} I$
satisfies $S(t) \preceq \overline{s} I$ for all $t \in [0, T]$ with an explicit constant
$\overline{s} > 0$ independent of $T$. -/
theorem riccatiSol_upper_bound {T lam q0 rInvMax qMax ωMax s0Max : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hrInvMax : 0 ≤ rInvMax)
    (hqMax : 0 ≤ qMax) (hωMax : 0 ≤ ωMax) (hs0Max : 0 ≤ s0Max)
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Icc 0 T)) (hRinv : ContinuousOn Rinv (Set.Icc 0 T))
    (hxHat : ContinuousOn xHat (Set.Icc 0 T))
    (hQsym : Q.IsSymm) (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hRsym : ∀ t ∈ Set.Icc 0 T, (Rinv t).IsSymm)
    (hR_bounds : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ,
      0 ≤ w ⬝ᵥ (Rinv t *ᵥ w) ∧ w ⬝ᵥ (Rinv t *ᵥ w) ≤ rInvMax * (w ⬝ᵥ w))
    (hq_hi : ∀ t ∈ Set.Icc 0 T, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2)
    (hω_hi : ∀ t ∈ Set.Icc 0 T,
      (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2)
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Icc 0 T))
    (hS0sym : (S 0).IsSymm)
    (hS0_bounds : ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
      0 ≤ v ⬝ᵥ (S 0 *ᵥ v) ∧ v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) :
    ∃ sMax > 0, ∀ t ∈ Set.Icc 0 T, ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
      v ⬝ᵥ (S t *ᵥ v) ≤ sMax * (v ⬝ᵥ v) := by
  obtain ⟨h1, h2⟩ := riccatiSol_upper_bound_explicit hlam hq0 hrInvMax hqMax hωMax hs0Max
    hyg hRinv hxHat hQsym hQ_lo hRsym hR_bounds hq_hi hω_hi hS hS0sym hS0_bounds
  exact ⟨_, h1, h2⟩

private def dreLowerConst (C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max : ℝ) : ℝ :=
  let aSq := (qMax ^ 2 + ωMax ^ 2) / 2
  let qtildeMax := q1 * (1 + (9 / 4) * qMax ^ 2)
  let sMax := dreUpperConst lam q0 rInvMax qMax ωMax s0Max
  let mSq := 2 * aSq + 2 * lam ^ 2 * qtildeMax ^ 2 * sMax ^ 2
  min (s0Min * Real.exp (-(1 + mSq) * δ)) (1 / max (C1 / rInvMin) (C2 * lam * qtildeMax))

private lemma riccatiSol_lower_bound_explicit
    {T δ lam q0 q1 rInvMin rInvMax qMin qMax ωMax s0Min s0Max C1 C2 : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hq0 : 0 < q0) (hq1 : q0 ≤ q1)
    (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hqMin : 0 < qMin) (hqMax : qMin ≤ qMax) (hωMax : 0 ≤ ωMax)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max)
    (hC1 : 0 < C1) (hC2 : 0 < C2)
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Icc 0 T)) (hRinv : ContinuousOn Rinv (Set.Icc 0 T))
    (hxHat : ContinuousOn xHat (Set.Icc 0 T))
    (hQsym : Q.IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hQ_hi : ∀ u, u ⬝ᵥ (Q *ᵥ u) ≤ q1 * (u ⬝ᵥ u))
    (hRsym : ∀ t ∈ Set.Icc 0 T, (Rinv t).IsSymm)
    (hR_lo : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, rInvMin * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Rinv t *ᵥ w))
    (hR_hi : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, w ⬝ᵥ (Rinv t *ᵥ w) ≤ rInvMax * (w ⬝ᵥ w))
    (hq_hi : ∀ t ∈ Set.Icc 0 T, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2)
    (hω_hi : ∀ t ∈ Set.Icc 0 T,
      (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2)
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Icc 0 T))
    (hS0sym : (S 0).IsSymm)
    (hS0_lo : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v))
    (hS0_hi : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v))
    (huco : ∀ {a b : ℝ} {w z : ℝ → Fin 3 ⊕ Fin 4 → ℝ},
      0 ≤ a → b ≤ T → b - a = δ →
      ContinuousOn w (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b,
        HasDerivWithinAt z (observerJacobian (yg t) (xHat t) *ᵥ z t + w t) (Set.Icc a b) t) →
      z b ⬝ᵥ z b ≤
        C1 * (∫ t in a..b, (observerOutputMatrix *ᵥ z t) ⬝ᵥ (observerOutputMatrix *ᵥ z t)) +
        C2 * (∫ t in a..b, w t ⬝ᵥ w t)) :
    0 < dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max ∧
      ∀ t ∈ Set.Icc 0 T, ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
        dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max * (v ⬝ᵥ v) ≤
          v ⬝ᵥ (S t *ᵥ v) := by
  have hq1_pos : 0 < q1 := hq0.trans_le hq1
  have hqMax0 : 0 ≤ qMax := (hqMin.trans_le hqMax).le
  have hs0Max0 : 0 ≤ s0Max := (hs0Min.trans_le hs0Max).le
  have hrInvMax0 : 0 ≤ rInvMax := (hrInvMin.trans_le hrInvMax).le
  obtain ⟨hsMax, hS_upper⟩ := riccatiSol_upper_bound_explicit
    hlam hq0 hrInvMax0 hqMax0 hωMax hs0Max0
    hyg hRinv hxHat hQsym hQ_lo hRsym
    (fun t ht w =>
      ⟨(mul_nonneg hrInvMin.le (dot_self_nonneg w)).trans (hR_lo t ht w), hR_hi t ht w⟩)
    hq_hi hω_hi hS hS0sym
    (fun v => ⟨(mul_nonneg hs0Min.le (dot_self_nonneg v)).trans (hS0_lo v), hS0_hi v⟩)
  have hS_psd := isSymm_nonneg_of_isRiccatiSolOn hyg hRinv hxHat hlam.le hQsym
    (fun u => (mul_nonneg hq0.le (dot_self_nonneg u)).trans (hQ_lo u))
    hRsym (fun t ht w => (mul_nonneg hrInvMin.le (dot_self_nonneg w)).trans (hR_lo t ht w))
    hS hS0sym (fun v => (mul_nonneg hs0Min.le (dot_self_nonneg v)).trans (hS0_lo v))
  let aSq : ℝ := (qMax ^ 2 + ωMax ^ 2) / 2
  let qtildeMax : ℝ := q1 * (1 + (9 / 4) * qMax ^ 2)
  let sMax : ℝ := dreUpperConst lam q0 rInvMax qMax ωMax s0Max
  let mSq : ℝ := 2 * aSq + 2 * lam ^ 2 * qtildeMax ^ 2 * sMax ^ 2
  let K_uco : ℝ := max (C1 / rInvMin) (C2 * lam * qtildeMax)
  have haSq : 0 ≤ aSq := by positivity
  have hqtildeMax : 0 < qtildeMax := by positivity
  have hmSq : 0 ≤ mSq := by positivity
  have hK_uco : 0 < K_uco := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hsMin : 0 < dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max := by
    dsimp [dreLowerConst]
    exact lt_min (by positivity) (by positivity)
  refine ⟨hsMin, fun t ht v => ?_⟩
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  let clamp0T : ℝ → ℝ := fun τ => max 0 (min τ T)
  have hclamp_cont : Continuous clamp0T := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ τ : ℝ, clamp0T τ ∈ Set.Icc 0 T := fun τ =>
    ⟨le_max_left _ _, max_le hT0 (min_le_right _ _)⟩
  have hclamp_eq : ∀ {τ : ℝ}, τ ∈ Set.Icc 0 T → clamp0T τ = τ := fun hτ => by
    simp only [clamp0T, min_eq_left hτ.2, max_eq_right hτ.1]
  let Qtilde : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ := fun τ =>
    observerNoiseMatrix (xHat τ) * Q * (observerNoiseMatrix (xHat τ))ᵀ
  let M_mat : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ := fun τ =>
    observerJacobian (yg τ) (xHat τ) + lam • (Qtilde τ * S τ)
  let M_op : ℝ → StateSpace →L[ℝ] StateSpace := fun τ => matToOpCLM (M_mat (clamp0T τ))
  have hG_cont := continuousOn_observerNoiseMatrix hxHat
  have hQtilde_cont : ContinuousOn (fun τ i j => Qtilde τ i j) (Set.Icc 0 T) := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    simp only [Qtilde, Matrix.mul_apply, Matrix.transpose_apply]
    refine continuousOn_finsetSum _ fun k _ => ?_
    refine (continuousOn_finsetSum _ fun l _ => ?_).mul (continuousOn_matEntry hG_cont j k)
    exact (continuousOn_matEntry hG_cont i l).mul continuousOn_const
  have hS_cont : ContinuousOn (fun τ i j => S τ i j) (Set.Icc 0 T) :=
    fun τ hτ => ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS τ hτ).continuousWithinAt
  have hJ_cont := continuousOn_observerJacobian hyg hxHat
  have hM_mat_cont : ContinuousOn (fun τ i j => M_mat τ i j) (Set.Icc 0 T) := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    simp only [M_mat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    refine (continuousOn_matEntry hJ_cont i j).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => ?_))
    exact (continuousOn_matEntry hQtilde_cont i k).mul (continuousOn_matEntry hS_cont k j)
  have hM_op_cont : Continuous M_op :=
    matToOpCLM.continuous.comp (hM_mat_cont.comp_continuous hclamp_cont hclamp_mem)
  let ofLpCLM : StateSpace →L[ℝ] (StateIdx → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := WithLp.ofLp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let z_eucl : ℝ → StateSpace := fun τ => TauCeti.linearPropagator M_op τ t (WithLp.toLp 2 v)
  let z : ℝ → Fin 3 ⊕ Fin 4 → ℝ := fun τ => WithLp.ofLp (z_eucl τ)
  have hz_t : z t = v := by
    simp [z, z_eucl, TauCeti.linearPropagator_self hM_op_cont t]
  have hz_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivAt z (M_mat τ *ᵥ z τ) τ := fun τ hτ => by
    have hd1 := TauCeti.hasDerivAt_linearPropagator_apply hM_op_cont t (WithLp.toLp 2 v) τ
    have hd2 := ofLpCLM.hasFDerivAt.comp_hasDerivAt τ hd1
    refine hd2.congr_deriv ?_
    change WithLp.ofLp (M_op τ (z_eucl τ)) = M_mat τ *ᵥ z τ
    dsimp [M_op]
    rw [hclamp_eq hτ, matToOpCLM_apply, Matrix.ofLp_toEuclideanCLM]
  have hQtilde_bnds : ∀ τ ∈ Set.Icc 0 T, IsMatBound (Qtilde τ) q0 qtildeMax := fun τ hτ =>
    noiseGram_bounds hq0.le hq1_pos.le hqMax0 hQsym hQ_lo hQ_hi (hq_hi τ hτ)
  have hquad_deriv : ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun σ => z σ ⬝ᵥ (S σ *ᵥ z σ))
        (lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))) +
          (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ)))
        (Set.Icc 0 T) τ := fun τ hτ => by
    have hd := hasDerivWithinAt_riccati_quadForm
      ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS τ hτ) (hS_psd τ hτ).1
      (hz_deriv τ hτ).hasDerivWithinAt
    refine hd.congr_deriv ?_
    have hdiff : M_mat τ *ᵥ z τ - observerJacobian (yg τ) (xHat τ) *ᵥ z τ =
        lam • (Qtilde τ *ᵥ (S τ *ᵥ z τ)) := by
      dsimp [M_mat]
      rw [Matrix.add_mulVec, add_sub_cancel_left, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    rw [hdiff, dotProduct_smul, smul_eq_mul]
    dsimp [Qtilde]
    ring
  have hquad_deriv_nonneg : ∀ τ ∈ Set.Icc 0 T,
      0 ≤ lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))) +
        (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ)) := fun τ hτ => by
    have hQt := (isMatBound_iff _ _ _).mp (hQtilde_bnds τ hτ)
    have h1 : 0 ≤ lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))) :=
      mul_nonneg hlam.le ((mul_nonneg hq0.le (dot_self_nonneg _)).trans (hQt.2 (S τ *ᵥ z τ)).1)
    have h2 : 0 ≤ (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ)) :=
      (mul_nonneg hrInvMin.le (dot_self_nonneg _)).trans
        (hR_lo τ hτ (observerOutputMatrix *ᵥ z τ))
    linarith
  by_cases htδ : t ≤ δ
  · have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hquad_mono := monotoneOn_of_hasDerivWithinAt_nonneg_Icc ht.1
      (fun τ hτ => (hquad_deriv τ (hsub hτ)).mono hsub)
      (fun τ hτ => hquad_deriv_nonneg τ (hsub hτ))
    have hS_t_ge_0 : z 0 ⬝ᵥ (S 0 *ᵥ z 0) ≤ v ⬝ᵥ (S t *ᵥ v) := by
      have h := hquad_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
      dsimp only at h
      rwa [hz_t] at h
    have hM_sq_bound : ∀ τ ∈ Set.Icc 0 T, ∀ u : Fin 3 ⊕ Fin 4 → ℝ,
        (M_mat τ *ᵥ u) ⬝ᵥ (M_mat τ *ᵥ u) ≤ mSq * (u ⬝ᵥ u) := fun τ hτ u => by
      have hsplit : M_mat τ *ᵥ u =
          observerJacobian (yg τ) (xHat τ) *ᵥ u + lam • (Qtilde τ *ᵥ (S τ *ᵥ u)) := by
        dsimp [M_mat]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      rw [hsplit]
      have h2 := two_mul_dot_le_add_sq (observerJacobian (yg τ) (xHat τ) *ᵥ u)
        (lam • (Qtilde τ *ᵥ (S τ *ᵥ u)))
      have hexp : (observerJacobian (yg τ) (xHat τ) *ᵥ u + lam • (Qtilde τ *ᵥ (S τ *ᵥ u))) ⬝ᵥ
          (observerJacobian (yg τ) (xHat τ) *ᵥ u + lam • (Qtilde τ *ᵥ (S τ *ᵥ u))) ≤
          2 * ((observerJacobian (yg τ) (xHat τ) *ᵥ u) ⬝ᵥ
            (observerJacobian (yg τ) (xHat τ) *ᵥ u)) +
          2 * (lam ^ 2 * ((Qtilde τ *ᵥ (S τ *ᵥ u)) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ u)))) := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_comm (lam • (Qtilde τ *ᵥ (S τ *ᵥ u))) _]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h2 ⊢
        linarith
      have hA := observerJacobian_mulVec_dot_self_le hqMax0 hωMax (hq_hi τ hτ) (hω_hi τ hτ) u
      have hQt := (isMatBound_iff _ _ _).mp (hQtilde_bnds τ hτ)
      have hQ1 := dot_self_apply_le_of_isMatBound hQt.1
        (fun w => (mul_nonneg hq0.le (dot_self_nonneg w)).trans (hQt.2 w).1)
        (fun w => (hQt.2 w).2) (S τ *ᵥ u)
      have hQ2 := (hQt.2 (S τ *ᵥ u)).2
      have hS1 := dot_self_apply_le_of_isMatBound (hS_psd τ hτ).1 (hS_psd τ hτ).2
        (hS_upper τ hτ) u
      have hS2 := hS_upper τ hτ u
      have hQS : (Qtilde τ *ᵥ (S τ *ᵥ u)) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ u)) ≤
          qtildeMax ^ 2 * (sMax ^ 2 * (u ⬝ᵥ u)) := by
        calc (Qtilde τ *ᵥ (S τ *ᵥ u)) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ u))
            ≤ qtildeMax * ((S τ *ᵥ u) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ u))) := hQ1
          _ ≤ qtildeMax * (qtildeMax * ((S τ *ᵥ u) ⬝ᵥ (S τ *ᵥ u))) :=
              mul_le_mul_of_nonneg_left hQ2 hqtildeMax.le
          _ ≤ qtildeMax * (qtildeMax * (sMax * (u ⬝ᵥ (S τ *ᵥ u)))) := by
              dsimp only [sMax]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1 hqtildeMax.le)
                hqtildeMax.le
          _ ≤ qtildeMax * (qtildeMax * (sMax * (sMax * (u ⬝ᵥ u)))) := by
              dsimp only [sMax]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS2 hsMax.le) hqtildeMax.le)
                hqtildeMax.le
          _ = qtildeMax ^ 2 * (sMax ^ 2 * (u ⬝ᵥ u)) := by ring
      dsimp [mSq, aSq] at *
      nlinarith [sq_nonneg lam]
    let c_exp : ℝ := 1 + mSq
    have hexp_mono := monotoneOn_of_hasDerivWithinAt_nonneg_Icc ht.1
      (fun τ hτ => by
        have hτT := hsub hτ
        have hz2 : HasDerivWithinAt (fun σ => z σ ⬝ᵥ z σ)
            (2 * (z τ ⬝ᵥ (M_mat τ *ᵥ z τ))) (Set.Icc 0 t) τ := by
          have hd := hasDerivWithinAt_dotProduct_mulVec
            (S := fun _ => (1 : Matrix StateIdx StateIdx ℝ))
            (S' := 0)
            (hasDerivAt_const τ (fun i j => (1 : Matrix StateIdx StateIdx ℝ) i j)).hasDerivWithinAt
            Matrix.isSymm_one
            ((hz_deriv τ hτT).hasDerivWithinAt.mono hsub)
          simp only [Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, add_zero] at hd
          exact hd
        have he : HasDerivWithinAt (fun σ => -Real.exp (-c_exp * σ))
            (c_exp * Real.exp (-c_exp * τ)) (Set.Icc 0 t) τ := by
          have hd := ((Real.hasDerivAt_exp (-c_exp * τ)).comp τ
            ((hasDerivAt_id τ).const_mul (-c_exp))).neg
          exact hd.hasDerivWithinAt.congr_deriv (by ring)
        exact he.mul hz2)
      (fun τ hτ => by
        have hτT := hsub hτ
        have h2 := two_mul_dot_le_add_sq (z τ) (M_mat τ *ᵥ z τ)
        have hM := hM_sq_bound τ hτT (z τ)
        have hinner : 0 ≤ c_exp * (z τ ⬝ᵥ z τ) - 2 * (z τ ⬝ᵥ (M_mat τ *ᵥ z τ)) := by
          dsimp [c_exp]; linarith
        have hexp_pos : 0 < Real.exp (-c_exp * τ) := Real.exp_pos _
        nlinarith [dot_self_nonneg (z τ)])
    have hexp_le := hexp_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp only [Pi.mul_apply] at hexp_le
    simp only [mul_zero, Real.exp_zero, hz_t] at hexp_le
    have hz0_ge : Real.exp (-c_exp * δ) * (v ⬝ᵥ v) ≤ z 0 ⬝ᵥ z 0 := by
      have h1 : Real.exp (-c_exp * t) * (v ⬝ᵥ v) ≤ z 0 ⬝ᵥ z 0 := by
        linarith [neg_one_mul (z 0 ⬝ᵥ z 0)]
      have hexp_mono_δ : Real.exp (-c_exp * δ) ≤ Real.exp (-c_exp * t) :=
        Real.exp_le_exp.mpr (by dsimp [c_exp]; nlinarith)
      exact (mul_le_mul_of_nonneg_right hexp_mono_δ (dot_self_nonneg v)).trans h1
    have hsMin_le :
        dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max ≤
          s0Min * Real.exp (-c_exp * δ) :=
      min_le_left _ _
    calc dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max * (v ⬝ᵥ v)
        ≤ (s0Min * Real.exp (-c_exp * δ)) * (v ⬝ᵥ v) :=
          mul_le_mul_of_nonneg_right hsMin_le (dot_self_nonneg v)
      _ = s0Min * (Real.exp (-c_exp * δ) * (v ⬝ᵥ v)) := by ring
      _ ≤ s0Min * (z 0 ⬝ᵥ z 0) := mul_le_mul_of_nonneg_left hz0_ge hs0Min.le
      _ ≤ z 0 ⬝ᵥ (S 0 *ᵥ z 0) := hS0_lo (z 0)
      _ ≤ v ⬝ᵥ (S t *ᵥ v) := hS_t_ge_0
  · push Not at htδ
    let a : ℝ := t - δ
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hat : a < t := by dsimp [a]; linarith
    have hsub : Set.Icc a t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha0 ht.2
    let w : ℝ → Fin 3 ⊕ Fin 4 → ℝ := fun τ => lam • (Qtilde τ *ᵥ (S τ *ᵥ z τ))
    have hz_cont : ContinuousOn z (Set.Icc a t) := fun τ hτ =>
      (hz_deriv τ (hsub hτ)).continuousAt.continuousWithinAt
    have hw_cont : ContinuousOn w (Set.Icc a t) := by
      rw [continuousOn_pi]; intro i
      simp only [w, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
      refine (continuousOn_matEntry (hQtilde_cont.mono hsub) i j).mul
        (continuousOn_finsetSum _ fun k _ => ?_)
      exact (continuousOn_matEntry (hS_cont.mono hsub) j k).mul (continuousOn_vecEntry hz_cont k)
    have hta_eq : t - a = δ := by dsimp [a]; ring
    have huco_at := huco ha0 ht.2 hta_eq hw_cont
      (fun τ hτ => ((hz_deriv τ (hsub hτ)).hasDerivWithinAt.mono hsub).congr_deriv (by
        dsimp [M_mat, w]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]))
    rw [hz_t] at huco_at
    let f_obs : ℝ → ℝ := fun τ => (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (observerOutputMatrix *ᵥ z τ)
    let f_w : ℝ → ℝ := fun τ => w τ ⬝ᵥ w τ
    let g_deriv : ℝ → ℝ := fun τ =>
      lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))) +
        (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ))
    have hf_obs_cont : ContinuousOn f_obs (Set.Icc a t) :=
      continuousOn_finsetSum _ fun i _ => by
        simp only [observerOutputMatrix_mulVec, Function.comp_apply]
        exact (continuousOn_vecEntry hz_cont (Sum.inr i)).mul
          (continuousOn_vecEntry hz_cont (Sum.inr i))
    have hf_w_cont : ContinuousOn f_w (Set.Icc a t) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hw_cont i).mul (continuousOn_vecEntry hw_cont i)
    have hg_cont : ContinuousOn g_deriv (Set.Icc a t) := by
      dsimp [g_deriv]
      simp only [observerOutputMatrix_mulVec]
      simp only [dotProduct, Matrix.mulVec, Function.comp_apply]
      have hRinv_sub : ContinuousOn (fun τ (i j : Fin 4) => Rinv τ i j) (Set.Icc a t) :=
        hRinv.mono hsub
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)).add
        (continuousOn_finsetSum _ fun i _ => ?_)
      · refine (continuousOn_finsetSum _ fun j _ =>
          (continuousOn_matEntry (hS_cont.mono hsub) i j).mul
            (continuousOn_vecEntry hz_cont j)).mul
          (continuousOn_finsetSum _ fun j _ =>
            (continuousOn_matEntry (hQtilde_cont.mono hsub) i j).mul
              (continuousOn_finsetSum _ fun k _ =>
                (continuousOn_matEntry (hS_cont.mono hsub) j k).mul
                  (continuousOn_vecEntry hz_cont k)))
      · exact (continuousOn_vecEntry hz_cont (Sum.inr i)).mul
          (continuousOn_finsetSum _ fun j _ =>
            (continuousOn_matEntry hRinv_sub i j).mul
              (continuousOn_vecEntry hz_cont (Sum.inr j)))
    have hpt_le : ∀ τ ∈ Set.Icc a t, C1 * f_obs τ + C2 * f_w τ ≤ K_uco * g_deriv τ := by
      intro τ hτ
      have hτT := hsub hτ
      have hobs1 : C1 * f_obs τ ≤ (C1 / rInvMin) *
          ((observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ))) := by
        have hR := hR_lo τ hτT (observerOutputMatrix *ᵥ z τ)
        have hdiv : C1 * f_obs τ = (C1 / rInvMin) * (rInvMin * f_obs τ) := by
          field_simp [hrInvMin.ne']
        rw [hdiv]
        exact mul_le_mul_of_nonneg_left hR (by positivity)
      have hQt := (isMatBound_iff _ _ _).mp (hQtilde_bnds τ hτT)
      have hw1 : C2 * f_w τ ≤ (C2 * lam * qtildeMax) *
          (lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ)))) := by
        have hQ1 := dot_self_apply_le_of_isMatBound hQt.1
          (fun u => (mul_nonneg hq0.le (dot_self_nonneg u)).trans (hQt.2 u).1)
          (fun u => (hQt.2 u).2) (S τ *ᵥ z τ)
        have hfw : f_w τ =
            lam ^ 2 * ((Qtilde τ *ᵥ (S τ *ᵥ z τ)) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))) := by
          dsimp [f_w, w]; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        rw [hfw]
        calc C2 * (lam ^ 2 * ((Qtilde τ *ᵥ (S τ *ᵥ z τ)) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))))
            ≤ C2 * (lam ^ 2 * (qtildeMax * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ))))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hQ1 (sq_nonneg lam)) hC2.le
          _ = (C2 * lam * qtildeMax) * (lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ)))) := by
              ring
      have hK1 : (C1 / rInvMin) *
          ((observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ))) ≤
          K_uco * ((observerOutputMatrix *ᵥ z τ) ⬝ᵥ (Rinv τ *ᵥ (observerOutputMatrix *ᵥ z τ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          ((mul_nonneg hrInvMin.le (dot_self_nonneg _)).trans
            (hR_lo τ hτT (observerOutputMatrix *ᵥ z τ)))
      have hK2 : (C2 * lam * qtildeMax) *
          (lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ)))) ≤
          K_uco * (lam * ((S τ *ᵥ z τ) ⬝ᵥ (Qtilde τ *ᵥ (S τ *ᵥ z τ)))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg hlam.le ((mul_nonneg hq0.le (dot_self_nonneg _)).trans
            (hQt.2 (S τ *ᵥ z τ)).1))
      dsimp [g_deriv]
      linarith
    have hint_le : C1 * (∫ τ in a..t, f_obs τ) + C2 * (∫ τ in a..t, f_w τ) ≤
        K_uco * (∫ τ in a..t, g_deriv τ) := by
      have i_obs : IntervalIntegrable f_obs MeasureTheory.volume a t := by
        rw [← Set.uIcc_of_le hat.le] at hf_obs_cont; exact hf_obs_cont.intervalIntegrable
      have i_w : IntervalIntegrable f_w MeasureTheory.volume a t := by
        rw [← Set.uIcc_of_le hat.le] at hf_w_cont; exact hf_w_cont.intervalIntegrable
      have i_g : IntervalIntegrable g_deriv MeasureTheory.volume a t := by
        rw [← Set.uIcc_of_le hat.le] at hg_cont; exact hg_cont.intervalIntegrable
      have hm := intervalIntegral.integral_mono_on hat.le
        ((i_obs.const_mul C1).add (i_w.const_mul C2)) (i_g.const_mul K_uco) hpt_le
      rw [intervalIntegral.integral_add (i_obs.const_mul C1) (i_w.const_mul C2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hm
      exact hm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le
      (fun τ hτ => (hquad_deriv τ (hsub hτ)).continuousWithinAt.mono hsub)
      (fun τ hτ => (hquad_deriv τ (hsub (Set.Ioo_subset_Icc_self hτ))).hasDerivAt
        (Icc_mem_nhds (ha0.trans_lt (lt_of_le_of_lt le_rfl hτ.1)) (hτ.2.trans_le ht.2)))
      (by
        change IntervalIntegrable g_deriv MeasureTheory.volume a t
        rw [← Set.uIcc_of_le hat.le] at hg_cont
        exact hg_cont.intervalIntegrable)
    rw [hz_t] at hftc
    have hSa_nn : 0 ≤ z a ⬝ᵥ (S a *ᵥ z a) := (hS_psd a (hsub ⟨le_rfl, hat.le⟩)).2 (z a)
    have hint_g : ∫ τ in a..t, g_deriv τ ≤ v ⬝ᵥ (S t *ᵥ v) := by
      have hftc' : ∫ τ in a..t, g_deriv τ = v ⬝ᵥ (S t *ᵥ v) - z a ⬝ᵥ (S a *ᵥ z a) := hftc
      linarith
    have hv_le : v ⬝ᵥ v ≤ K_uco * (v ⬝ᵥ (S t *ᵥ v)) := by
      have hmul := mul_le_mul_of_nonneg_left hint_g hK_uco.le
      dsimp [f_obs, f_w] at hint_le
      linarith
    have hsMin_le :
        dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max ≤ 1 / K_uco :=
      min_le_right _ _
    calc dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max * (v ⬝ᵥ v)
        ≤ (1 / K_uco) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hsMin_le (dot_self_nonneg v)
      _ ≤ (1 / K_uco) * (K_uco * (v ⬝ᵥ (S t *ᵥ v))) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = v ⬝ᵥ (S t *ᵥ v) := by field_simp [hK_uco.ne']

/-- **DRE time-uniform lower bound (Theorem 1 Part (a), lower half)**: for any horizon $T \ge 0$,
any solution $S$ of `\eqref{eq:DRE_CF}` on $[0, T]$ under the UCO conditions on sliding windows of
length $\delta > 0$, $\lambda > 0$, $q_0 I \preceq Q \preceq q_1 I$,
$r_{\min}^{-1} I \preceq R^{-1}(t) \preceq r_{\max}^{-1} I$, and
$s_{0,\min} I \preceq S(0) \preceq s_{0,\max} I$ satisfies $\underline{s} I \preceq S(t)$ for all
$t \in [0, T]$ with an explicit constant $\underline{s} > 0$ independent of $T$. -/
theorem riccatiSol_lower_bound {T δ lam q0 q1 rInvMin rInvMax qMin qMax ωMax s0Min s0Max : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hq0 : 0 < q0) (hq1 : q0 ≤ q1)
    (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hqMin : 0 < qMin) (hqMax : qMin ≤ qMax) (hωMax : 0 ≤ ωMax)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max)
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Icc 0 T)) (hRinv : ContinuousOn Rinv (Set.Icc 0 T))
    (hxHat : ContinuousOn xHat (Set.Icc 0 T))
    (hQsym : Q.IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hQ_hi : ∀ u, u ⬝ᵥ (Q *ᵥ u) ≤ q1 * (u ⬝ᵥ u))
    (hRsym : ∀ t ∈ Set.Icc 0 T, (Rinv t).IsSymm)
    (hR_lo : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, rInvMin * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Rinv t *ᵥ w))
    (hR_hi : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, w ⬝ᵥ (Rinv t *ᵥ w) ≤ rInvMax * (w ⬝ᵥ w))
    (hq_lo : ∀ t ∈ Set.Icc 0 T, qMin ^ 2 ≤ (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr))
    (hq_hi : ∀ t ∈ Set.Icc 0 T, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2)
    (hω_hi : ∀ t ∈ Set.Icc 0 T,
      (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2)
    (hq_var : ∀ a b, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → b - a ≤ δ →
      ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ⬝ᵥ
        ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ≤ (qMin / 2) ^ 2)
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Icc 0 T))
    (hS0sym : (S 0).IsSymm)
    (hS0_lo : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v))
    (hS0_hi : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) :
    ∃ sMin > 0, ∀ t ∈ Set.Icc 0 T, ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
      sMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S t *ᵥ v) := by
  obtain ⟨C1, hC1, C2, hC2, huco_all⟩ := uco_gramian_lower_bound hδ hqMin hqMax hωMax
  obtain ⟨h1, h2⟩ := riccatiSol_lower_bound_explicit hδ hlam hq0 hq1 hrInvMin hrInvMax
    hqMin hqMax hωMax hs0Min hs0Max hC1 hC2 hyg hRinv hxHat hQsym hQ_lo hQ_hi hRsym hR_lo hR_hi
    hq_hi hω_hi hS hS0sym hS0_lo hS0_hi fun {a b w z} ha0 hbT hba hw hz => by
      have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha0 hbT
      have hab : a ≤ b := by linarith
      exact huco_all hba (hyg.mono hsub) (hxHat.mono hsub) hw hz
        (fun τ hτ => hq_lo τ (hsub hτ)) (fun τ hτ => hq_hi τ (hsub hτ))
        (fun τ hτ => hω_hi τ (hsub hτ))
        (fun τ hτ => hq_var τ b (hsub hτ) (hsub ⟨hab, le_rfl⟩) hτ.2 (by linarith [hτ.1]))
  exact ⟨_, h1, h2⟩

/-- **Horizon-uniform DRE spectral bounds on finite intervals**: the uniform constants
$0 < \underline{s} \le \overline{s}$ produced by `riccatiSol_lower_bound` and
`riccatiSol_upper_bound` depend only on the structural bounds
$(\delta, \lambda, q_0, q_1, r_{\min}^{-1}, r_{\max}^{-1}, q_{\min}, q_{\max}, \omega_{\max},
s_{0,\min}, s_{0,\max})$ and hold uniformly across all finite horizons $T \ge 0$ and trajectories
verifying the UCO hypotheses on $[0, T]$. -/
theorem riccatiSol_bounds_of_Icc_uniform
    {δ lam q0 q1 rInvMin rInvMax qMin qMax ωMax s0Min s0Max : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hq0 : 0 < q0) (hq1 : q0 ≤ q1)
    (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hqMin : 0 < qMin) (hqMax : qMin ≤ qMax) (hωMax : 0 ≤ ωMax)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQsym : Q.IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hQ_hi : ∀ u, u ⬝ᵥ (Q *ᵥ u) ≤ q1 * (u ⬝ᵥ u)) :
    ∃ sMin > 0, ∃ sMax > 0, sMin ≤ sMax ∧ ∀ {T : ℝ} {yg : ℝ → Fin 3 → ℝ}
      {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
      {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ},
      0 ≤ T → ContinuousOn yg (Set.Icc 0 T) → ContinuousOn Rinv (Set.Icc 0 T) →
      ContinuousOn xHat (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, (Rinv t).IsSymm) →
      (∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, rInvMin * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Rinv t *ᵥ w)) →
      (∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, w ⬝ᵥ (Rinv t *ᵥ w) ≤ rInvMax * (w ⬝ᵥ w)) →
      (∀ t ∈ Set.Icc 0 T, qMin ^ 2 ≤ (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr)) →
      (∀ t ∈ Set.Icc 0 T, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2) →
      (∀ t ∈ Set.Icc 0 T, (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2) →
      (∀ a b, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → b - a ≤ δ →
        ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ⬝ᵥ
          ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ≤ (qMin / 2) ^ 2) →
      IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Icc 0 T) →
      (S 0).IsSymm →
      (∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v)) →
      (∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) →
      ∀ t ∈ Set.Icc 0 T, IsMatBound (S t) sMin sMax := by
  obtain ⟨C1, hC1, C2, hC2, huco_all⟩ := uco_gramian_lower_bound hδ hqMin hqMax hωMax
  let sMin := dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max
  let sMax := dreUpperConst lam q0 rInvMax qMax ωMax s0Max
  have hqMax0 : 0 ≤ qMax := (hqMin.trans_le hqMax).le
  have hs0Max0 : 0 ≤ s0Max := (hs0Min.trans_le hs0Max).le
  have hrInvMax0 : 0 ≤ rInvMax := (hrInvMin.trans_le hrInvMax).le
  have hsMin : 0 < sMin := by
    dsimp [sMin, dreLowerConst]
    exact lt_min (by positivity) (by
      have hq1_pos : 0 < q1 := hq0.trans_le hq1
      positivity)
  have hsMax : 0 < sMax := by dsimp [sMax, dreUpperConst]; positivity
  have hsMin_le : sMin ≤ sMax := by
    let aSq := (qMax ^ 2 + ωMax ^ 2) / 2
    let qtildeMax := q1 * (1 + (9 / 4) * qMax ^ 2)
    let mSq := 2 * aSq + 2 * lam ^ 2 * qtildeMax ^ 2 * sMax ^ 2
    have hexp_le1 : Real.exp (-(1 + mSq) * δ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have haSq : 0 ≤ aSq := by dsimp [aSq]; positivity
        have hmSq : 0 ≤ mSq := by dsimp [mSq]; positivity
        nlinarith)
    have h1 : sMin ≤ s0Min * Real.exp (-(1 + mSq) * δ) := min_le_left _ _
    have h2 : s0Min * Real.exp (-(1 + mSq) * δ) ≤ s0Min := by
      simpa using mul_le_mul_of_nonneg_left hexp_le1 hs0Min.le
    have h3 : s0Max ≤ sMax := by dsimp [sMax, dreUpperConst]; linarith [show
      0 ≤ (2 + (qMax ^ 2 + ωMax ^ 2)) / (lam * q0) + rInvMax + 1 by positivity]
    exact h1.trans (h2.trans (hs0Max.trans h3))
  refine ⟨sMin, hsMin, sMax, hsMax, hsMin_le, fun {T yg Rinv xHat S} hT hyg hRinv hxHat
      hRsym hR_lo hR_hi hq_lo hq_hi hω_hi hq_var hS hS0sym hS0_lo hS0_hi t ht => ?_⟩
  have hS_psd := isSymm_nonneg_of_isRiccatiSolOn hyg hRinv hxHat hlam.le hQsym
    (fun u => (mul_nonneg hq0.le (dot_self_nonneg u)).trans (hQ_lo u))
    hRsym (fun τ hτ w => (mul_nonneg hrInvMin.le (dot_self_nonneg w)).trans (hR_lo τ hτ w))
    hS hS0sym (fun v => (mul_nonneg hs0Min.le (dot_self_nonneg v)).trans (hS0_lo v))
  have hup := (riccatiSol_upper_bound_explicit (T := T) hlam hq0 hrInvMax0 hqMax0 hωMax hs0Max0
    hyg hRinv hxHat hQsym hQ_lo hRsym
    (fun τ hτ w => ⟨(mul_nonneg hrInvMin.le (dot_self_nonneg w)).trans (hR_lo τ hτ w),
      hR_hi τ hτ w⟩)
    hq_hi hω_hi hS hS0sym
    (fun v => ⟨(mul_nonneg hs0Min.le (dot_self_nonneg v)).trans (hS0_lo v), hS0_hi v⟩)).2
  have hlo := (riccatiSol_lower_bound_explicit (T := T) hδ hlam hq0 hq1 hrInvMin hrInvMax
    hqMin hqMax hωMax hs0Min hs0Max hC1 hC2 hyg hRinv hxHat hQsym hQ_lo hQ_hi hRsym hR_lo hR_hi
    hq_hi hω_hi hS hS0sym hS0_lo hS0_hi fun {a b w z} ha0 hbT hba hw hz => by
      have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha0 hbT
      have hab : a ≤ b := by linarith
      exact huco_all hba (hyg.mono hsub) (hxHat.mono hsub) hw hz
        (fun τ hτ => hq_lo τ (hsub hτ)) (fun τ hτ => hq_hi τ (hsub hτ))
        (fun τ hτ => hω_hi τ (hsub hτ))
        (fun τ hτ => hq_var τ b (hsub hτ) (hsub ⟨hab, le_rfl⟩) hτ.2 (by linarith [hτ.1]))).2
  exact (isMatBound_iff (S t) sMin sMax).mpr ⟨(hS_psd t ht).1, fun v => ⟨hlo t ht v, hup t ht v⟩⟩

/-- **Theorem 1 Part (a) (Global time-uniform DRE spectral bounds)**: along any trajectory
$(\hat{x}(t), y_g(t))$ on $[0, \infty)$ satisfying the UCO conditions on sliding windows of length
$\delta > 0$, with $\lambda > 0$, $q_0 I \preceq Q \preceq q_1 I$,
$r_{\min}^{-1} I \preceq R^{-1}(t) \preceq r_{\max}^{-1} I$, and
$s_{0,\min} I \preceq S(0) \preceq s_{0,\max} I$, every solution $S(t)$ of `\eqref{eq:DRE_CF}` on
$[0, \infty)$ satisfies $\underline{s} I \preceq S(t) \preceq \overline{s} I$ for all $t \ge 0$
with uniform constants $0 < \underline{s} \le \overline{s}$. -/
theorem theorem1_dre_bounds {δ lam q0 q1 rInvMin rInvMax qMin qMax ωMax s0Min s0Max : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hq0 : 0 < q0) (hq1 : q0 ≤ q1)
    (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hqMin : 0 < qMin) (hqMax : qMin ≤ qMax) (hωMax : 0 ≤ ωMax)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max)
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Ici 0)) (hRinv : ContinuousOn Rinv (Set.Ici 0))
    (hxHat : ContinuousOn xHat (Set.Ici 0))
    (hQsym : Q.IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hQ_hi : ∀ u, u ⬝ᵥ (Q *ᵥ u) ≤ q1 * (u ⬝ᵥ u))
    (hRsym : ∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm)
    (hR_lo : ∀ t ∈ Set.Ici (0 : ℝ), ∀ w : Fin 4 → ℝ, rInvMin * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Rinv t *ᵥ w))
    (hR_hi : ∀ t ∈ Set.Ici (0 : ℝ), ∀ w : Fin 4 → ℝ, w ⬝ᵥ (Rinv t *ᵥ w) ≤ rInvMax * (w ⬝ᵥ w))
    (hq_lo : ∀ t ∈ Set.Ici (0 : ℝ), qMin ^ 2 ≤ (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr))
    (hq_hi : ∀ t ∈ Set.Ici (0 : ℝ), (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2)
    (hω_hi : ∀ t ∈ Set.Ici (0 : ℝ),
      (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2)
    (hq_var : ∀ a b, a ∈ Set.Ici (0 : ℝ) → b ∈ Set.Ici (0 : ℝ) → a ≤ b → b - a ≤ δ →
      ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ⬝ᵥ
        ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ≤ (qMin / 2) ^ 2)
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0))
    (hS0sym : (S 0).IsSymm)
    (hS0_lo : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v))
    (hS0_hi : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) :
    ∃ sMin > 0, ∃ sMax > 0, ∀ t ∈ Set.Ici (0 : ℝ), ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
      sMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S t *ᵥ v) ∧ v ⬝ᵥ (S t *ᵥ v) ≤ sMax * (v ⬝ᵥ v) := by
  obtain ⟨C1, hC1, C2, hC2, huco_all⟩ := uco_gramian_lower_bound hδ hqMin hqMax hωMax
  have hqMax0 : 0 < qMax := hqMin.trans_le hqMax
  have hs0Max0 : 0 < s0Max := hs0Min.trans_le hs0Max
  have hrInvMax0 : 0 < rInvMax := hrInvMin.trans_le hrInvMax
  let sMin := dreLowerConst C1 C2 δ lam q0 q1 rInvMin rInvMax qMax ωMax s0Min s0Max
  let sMax := dreUpperConst lam q0 rInvMax qMax ωMax s0Max
  have hsMax : 0 < sMax := by dsimp [sMax, dreUpperConst]; positivity
  have huco_Ici : ∀ {T a b : ℝ} {w z : ℝ → Fin 3 ⊕ Fin 4 → ℝ},
      0 ≤ a → b ≤ T → b - a = δ →
      ContinuousOn w (Set.Icc a b) →
      (∀ τ ∈ Set.Icc a b,
        HasDerivWithinAt z (observerJacobian (yg τ) (xHat τ) *ᵥ z τ + w τ) (Set.Icc a b) τ) →
      z b ⬝ᵥ z b ≤
        C1 * (∫ τ in a..b, (observerOutputMatrix *ᵥ z τ) ⬝ᵥ (observerOutputMatrix *ᵥ z τ)) +
        C2 * (∫ τ in a..b, w τ ⬝ᵥ w τ) := fun {T a b w z} ha0 hbT hba hw hz => by
    have hsub0 : Set.Icc a b ⊆ Set.Ici 0 := fun τ hτ => ha0.trans hτ.1
    have hab : a ≤ b := by linarith
    exact huco_all hba (hyg.mono hsub0) (hxHat.mono hsub0) hw hz
      (fun τ hτ => hq_lo τ (hsub0 hτ)) (fun τ hτ => hq_hi τ (hsub0 hτ))
      (fun τ hτ => hω_hi τ (hsub0 hτ))
      (fun τ hτ => hq_var τ b (hsub0 hτ) (hsub0 ⟨hab, le_rfl⟩) hτ.2 (by linarith [hτ.1]))
  have hsMin : 0 < sMin := (riccatiSol_lower_bound_explicit (T := 0)
    hδ hlam hq0 hq1 hrInvMin hrInvMax hqMin hqMax hωMax hs0Min hs0Max hC1 hC2
    (hyg.mono Set.Icc_subset_Ici_self) (hRinv.mono Set.Icc_subset_Ici_self)
    (hxHat.mono Set.Icc_subset_Ici_self) hQsym hQ_lo hQ_hi
    (fun τ hτ => hRsym τ hτ.1) (fun τ hτ => hR_lo τ hτ.1) (fun τ hτ => hR_hi τ hτ.1)
    (fun τ hτ => hq_hi τ hτ.1) (fun τ hτ => hω_hi τ hτ.1)
    (hS.mono Set.Icc_subset_Ici_self) hS0sym hS0_lo hS0_hi huco_Ici).1
  refine ⟨sMin, hsMin, sMax, hsMax, fun t ht v => ?_⟩
  have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hup_t := (riccatiSol_upper_bound_explicit (T := t)
    hlam hq0 hrInvMax0.le hqMax0.le hωMax hs0Max0.le
    (hyg.mono hsub) (hRinv.mono hsub) (hxHat.mono hsub) hQsym hQ_lo
    (fun τ hτ => hRsym τ (hsub hτ))
    (fun τ hτ w => ⟨(mul_nonneg hrInvMin.le (dot_self_nonneg w)).trans (hR_lo τ (hsub hτ) w),
      hR_hi τ (hsub hτ) w⟩)
    (fun τ hτ => hq_hi τ (hsub hτ)) (fun τ hτ => hω_hi τ (hsub hτ))
    (hS.mono hsub) hS0sym
    (fun u => ⟨(mul_nonneg hs0Min.le (dot_self_nonneg u)).trans (hS0_lo u), hS0_hi u⟩)).2
  have hlo_t := (riccatiSol_lower_bound_explicit (T := t)
    hδ hlam hq0 hq1 hrInvMin hrInvMax hqMin hqMax hωMax hs0Min hs0Max hC1 hC2
    (hyg.mono hsub) (hRinv.mono hsub) (hxHat.mono hsub) hQsym hQ_lo hQ_hi
    (fun τ hτ => hRsym τ (hsub hτ)) (fun τ hτ => hR_lo τ (hsub hτ))
    (fun τ hτ => hR_hi τ (hsub hτ)) (fun τ hτ => hq_hi τ (hsub hτ))
    (fun τ hτ => hω_hi τ (hsub hτ)) (hS.mono hsub) hS0sym hS0_lo hS0_hi huco_Ici).2
  exact ⟨hlo_t t ⟨ht, le_rfl⟩ v, hup_t t ⟨ht, le_rfl⟩ v⟩

/-! ### Sharpness counterexamples for omitted uniform hypotheses -/

/-- **Counterexample 1 (Necessity of $\hat{q}(t) \ne 0$)**: along $\hat{x}(t) \equiv 0$,
$y_g(t) \equiv 0$, $\lambda = 1$, $Q = I_{12}$, $R^{-1}(t) \equiv I_4$, $S(0) = I_7$, the exact DRE
solution $S(t) = \mathtt{blkdiag}((1 + t)^{-1} I_3, I_4)$ satisfies $S(t) \succ 0$ for all $t \ge 0$
yet has $\lambda_{\min}(S(t)) = (1 + t)^{-1} \to 0$ as $t \to \infty$, falsifying any uniform
positive lower bound $\underline{s} I \preceq S(t)$. -/
theorem not_dreLowerBound_of_zeroQuat :
    ∃ S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ,
      S 0 = 1 ∧
      IsRiccatiSolOn (fun _ => 0) 1 1 (fun _ => 1) (fun _ => 0) S (Set.Ici 0) ∧
      ¬ ∃ sMin > 0, ∀ t ∈ Set.Ici (0 : ℝ), ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
        sMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S t *ᵥ v) := by
  let S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ := fun t =>
    Matrix.fromBlocks ((1 + t)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
      (1 : Matrix (Fin 4) (Fin 4) ℝ)
  refine ⟨S, ?_, ?_, ?_⟩
  · ext idx1 idx2
    rcases idx1 with i | i <;> rcases idx2 with j | j <;> simp [S, Matrix.one_apply]
  · rw [isRiccatiSolOn_iff]
    have hA0 : observerJacobian 0 0 = 0 := by
      ext a b
      rcases a with a | a <;> rcases b with b | b
      · simp
      · simp
      · fin_cases a <;> fin_cases b <;> simp [quatKinMat_apply]
      · fin_cases a <;> fin_cases b <;> simp [omegaQuatMat_apply]
    have hG0 : observerNoiseMatrix 0 *
        (1 : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2))
          ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ) *
        (observerNoiseMatrix 0)ᵀ = 1 := by
      ext a b
      have hG_inr : ∀ r : Fin 3 ⊕ Fin 2, observerNoiseMatrix 0 a (Sum.inr r) = 0 := by
        rintro (r | r) <;> rcases a with a | a
        · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
            observerNoiseMatrix3_def]
        · fin_cases a <;> fin_cases r <;>
            simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
              observerNoiseMatrix3_def, quatKinMat_apply]
        · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
            observerNoiseMatrix3_def]
        · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
            observerNoiseMatrix3_def]
      rw [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.transpose_apply, observerNoiseMatrix_apply_inl, hG_inr, Matrix.one_apply]
    have hH0 : observerOutputMatrixᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) * observerOutputMatrix =
        Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [show 0 ≤ t from ht]
    have hinv : HasDerivAt (fun τ => (1 + τ)⁻¹) (-((1 + t) ^ 2)⁻¹) t :=
      (((hasDerivAt_id t).const_add (1 : ℝ)).inv ht1).congr_deriv (by dsimp only [id_eq]; ring)
    have hS_deriv : HasDerivAt (fun τ idx1 idx2 => S τ idx1 idx2)
        (fun idx1 idx2 =>
          (Matrix.fromBlocks ((-((1 + t) ^ 2)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 0 :
            Matrix StateIdx StateIdx ℝ) idx1 idx2) t := by
      rw [hasDerivAt_pi]; intro idx1
      rw [hasDerivAt_pi]; intro idx2
      rcases idx1 with i | i <;> rcases idx2 with j | j
      · by_cases hij : i = j
        · subst hij
          simpa [S, Matrix.one_apply] using hinv
        · simpa [S, Matrix.one_apply, hij] using hasDerivAt_const t (0 : ℝ)
      · simpa [S] using hasDerivAt_const t (0 : ℝ)
      · simpa [S] using hasDerivAt_const t (0 : ℝ)
      · simpa [S] using hasDerivAt_const t ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
    refine hS_deriv.hasDerivWithinAt.congr_deriv ?_
    have hGq_assoc : S t * observerNoiseMatrix 0 *
        (1 : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2))
          ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ) *
        (observerNoiseMatrix 0)ᵀ * S t =
        S t * (observerNoiseMatrix 0 * (1 : Matrix _ _ ℝ) * (observerNoiseMatrix 0)ᵀ) * S t := by
      simp only [Matrix.mul_assoc]
    rw [riccatiRhs_def, hA0, Matrix.mul_zero, Matrix.transpose_zero, Matrix.zero_mul,
      neg_zero, sub_zero, zero_sub, hGq_assoc, hG0, hH0, one_smul, Matrix.mul_one]
    have hSS : S t * S t = Matrix.fromBlocks (((1 + t)⁻¹ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      dsimp [S]
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_smul, smul_smul, sq]
    rw [hSS]
    ext idx1 idx2
    rcases idx1 with i | i <;> rcases idx2 with j | j
    · by_cases hij : i = j <;> simp [hij, inv_pow]
    · simp
    · simp
    · simp
  · rintro ⟨sMin, hsMin, hbound⟩
    let v : Fin 3 ⊕ Fin 4 → ℝ := Sum.elim ![1, 0, 0] 0
    have hv_dot : v ⬝ᵥ v = 1 := by
      simp [v, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
    let t : ℝ := 1 / sMin
    have ht : t ∈ Set.Ici (0 : ℝ) := by dsimp [t]; exact one_div_nonneg.mpr hsMin.le
    have hSt : v ⬝ᵥ (S t *ᵥ v) = (1 + t)⁻¹ := by
      simp [S, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
        Matrix.one_apply]
    have hle := hbound t ht v
    rw [hv_dot, hSt, mul_one] at hle
    have h1t : 0 < 1 + t := by dsimp [t]; positivity [hsMin]
    rw [le_inv_comm₀ hsMin h1t] at hle
    have hlt : sMin⁻¹ < 1 + t := by dsimp [t]; rw [← one_div]; linarith
    linarith

/-- **Counterexample 2 (Necessity of uniform lower bound $R(t) \succeq r_{\min} I$)**: with
$R(t) = (t + 1)^{-2} I_4 \succ 0$ (so $R^{-1}(t) = (t + 1)^2 I_4$), $\hat{x}(t) \equiv (0, e_1)$,
$y_g(t) \equiv 0$, $\lambda = 1$, $Q = I_{12}$, and $S(0) = I_7$, no solution $S(t)$ of
`\eqref{eq:DRE_CF}` on $[0, \infty)$ can admit a time-uniform upper bound
$S(t) \preceq \overline{s} I$. -/
theorem not_dreUpperBound_of_unboundedRinv
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hS0 : S 0 = 1)
    (hS : IsRiccatiSolOn (fun _ => 0) 1 1
      (fun t => ((t + 1) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
      (fun _ => Sum.elim 0 ![1, 0, 0, 0]) S (Set.Ici 0)) :
    ¬ ∃ sMax > 0, ∀ t ∈ Set.Ici (0 : ℝ), ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
      v ⬝ᵥ (S t *ᵥ v) ≤ sMax * (v ⬝ᵥ v) := by
  rintro ⟨sMax, hsMax, hbound⟩
  let q1 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let xHat0 : Fin 3 ⊕ Fin 4 → ℝ := Sum.elim 0 q1
  let v : Fin 3 ⊕ Fin 4 → ℝ := Sum.elim 0 q1
  have hq1_dot : q1 ⬝ᵥ q1 = 1 := by simp [q1, dotProduct, Fin.sum_univ_four]
  have hv_dot : v ⬝ᵥ v = 1 := by
    simp only [v, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add]
    exact hq1_dot
  have hAv : observerJacobian 0 xHat0 *ᵥ v = 0 := by
    ext idx
    rcases idx with i | i <;>
      fin_cases i <;>
      simp [xHat0, v, q1, observerJacobian_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_four, quatKinMat_apply, omegaQuatMat_apply]
  have hHv : observerOutputMatrix *ᵥ v = q1 := by
    ext i; simp [v, observerOutputMatrix_mulVec]
  let T : ℝ := 3 * ((13 / 4) * sMax ^ 2 + sMax + 1)
  have hT_pos : 1 ≤ T := by dsimp [T]; nlinarith [sq_nonneg sMax]
  have hT0 : 0 ≤ T := by linarith
  have hsub : Set.Icc 0 T ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hRinv_cont : ContinuousOn
      (fun t => ((t + 1) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (Set.Icc 0 T) := by
    change ContinuousOn (fun t i j => (((t + 1) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j)
      (Set.Icc 0 T)
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    simp only [Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hS_psd := isSymm_nonneg_of_isRiccatiSolOn
    continuousOn_const hRinv_cont continuousOn_const zero_le_one Matrix.isSymm_one
    (fun u => by rw [Matrix.one_mulVec]; exact dot_self_nonneg u)
    (fun _ _ => by ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm])
    (fun t _ w => by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (sq_nonneg (t + 1)) (dot_self_nonneg w))
    (hS.mono hsub)
    (by rw [hS0]; exact Matrix.isSymm_one)
    (fun u => by rw [hS0, Matrix.one_mulVec]; exact dot_self_nonneg u)
  let c_loss : ℝ := (13 / 4) * sMax ^ 2
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg_Icc hT0
    (fun τ hτ => by
      have hd := hasDerivWithinAt_riccati_quadForm
        (yg := fun _ => 0) (lam := 1) (Q := 1)
        (Rinv := fun t => ((t + 1) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
        (xHat := fun _ => Sum.elim 0 ![1, 0, 0, 0])
        ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp (hS.mono hsub) τ hτ) (hS_psd τ hτ).1
        (hasDerivAt_const τ v).hasDerivWithinAt
      have hlin : HasDerivWithinAt (fun σ => (σ + 1) ^ 3 / 3 - c_loss * σ)
          ((τ + 1) ^ 2 - c_loss) (Set.Icc 0 T) τ := by
        have h1 := ((((hasDerivAt_id τ).add_const (1 : ℝ)).fun_pow 3).div_const 3).sub
          ((hasDerivAt_id τ).const_mul c_loss)
        exact h1.hasDerivWithinAt.congr_deriv (by dsimp only [id_eq]; ring)
      exact hd.sub hlin)
    (fun τ hτ => by
      have hSτ := hS_psd τ hτ
      have hS_sq : (S τ *ᵥ v) ⬝ᵥ (S τ *ᵥ v) ≤ sMax ^ 2 := by
        have h1 := dot_self_apply_le_of_isMatBound hSτ.1 hSτ.2 (hbound τ (hsub hτ)) v
        have h2 := hbound τ (hsub hτ) v
        rw [hv_dot, mul_one] at h2
        nlinarith [sq_nonneg sMax]
      have hng := (isMatBound_iff _ _ _).mp (noiseGram_bounds
        (xHat := Sum.elim 0 ![1, 0, 0, 0]) zero_le_one zero_le_one zero_le_one
        Matrix.isSymm_one (fun u => by rw [Matrix.one_mulVec, one_mul])
        (fun u => by rw [Matrix.one_mulVec, one_mul])
        (by simp [dotProduct, Fin.sum_univ_four]))
      have hQ_noise : ((S τ *ᵥ v) ⬝ᵥ
          ((observerNoiseMatrix (Sum.elim (0 : Fin 3 → ℝ) ![1, 0, 0, 0]) *
              (1 : Matrix _ _ ℝ) *
              (observerNoiseMatrix (Sum.elim (0 : Fin 3 → ℝ) ![1, 0, 0, 0]))ᵀ) *ᵥ
            (S τ *ᵥ v))) ≤ c_loss := by
        have hbnd := (hng.2 (S τ *ᵥ v)).2
        dsimp [c_loss]
        nlinarith
      have hR_term : (observerOutputMatrix *ᵥ v) ⬝ᵥ
          ((((τ + 1) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ (observerOutputMatrix *ᵥ v)) =
          (τ + 1) ^ 2 := by
        rw [hHv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hq1_dot,
          mul_one]
      have hAv' : observerJacobian 0 (Sum.elim (0 : Fin 3 → ℝ) ![1, 0, 0, 0]) *ᵥ v = 0 := hAv
      rw [zero_sub, hAv', neg_zero, dotProduct_zero, mul_zero, one_mul, hR_term]
      linarith)
  have hle := hmono ⟨le_rfl, hT0⟩ ⟨hT0, le_rfl⟩ hT0
  simp only [Pi.sub_apply, zero_add, one_pow, mul_zero, sub_zero, hS0, Matrix.one_mulVec,
    hv_dot] at hle
  have hST := hbound T (hsub ⟨hT0, le_rfl⟩) v
  rw [hv_dot, mul_one] at hST
  have hpoly : sMax < 1 + ((T + 1) ^ 3 / 3 - c_loss * T) - 1 / 3 := by
    have hcube : T ^ 2 ≤ (T + 1) ^ 3 := by nlinarith
    have hT_eq : T / 3 = c_loss + sMax + 1 := by dsimp [T, c_loss]; ring
    nlinarith
  linarith

end

end Papers.arxiv_2302_06265

end
