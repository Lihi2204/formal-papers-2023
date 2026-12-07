module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuangdai Leng, Mallikarjun Shankar, Jeyan
   Thiyagalingam, "Zero Coordinate Shift: Whetted Automatic Differentiation for Physics-informed
   Operator Learning", arXiv:2311.00860 (v3), https://arxiv.org/abs/2311.00860v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00860.Defs
public import Papers.arxiv_2311_00860.HigherOrder
public import Papers.arxiv_2311_00860.MultiDimPDE
public import PaperLib.NumericalAnalysis.DeepOperator.Defs
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat

import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Zero Coordinate Shift: Canonical DeepONet Instantiation and Benchmark PDE Operators

Formalization under standard Lean axioms of the canonical `DeepOperator.DeepONet` instantiation
(with `Real.tanh` activation, multi-layer branch/trunk networks, and concrete non-vacuity
witnesses) together with all five partial differential equation benchmarks from Section 3
(`\label{sec:scaling}` and `\label{sec:op}`, Eqs. 15–20) of Leng, Shankar, and Thiyagalingam:

1. **Canonical `DeepOperator.DeepONet` ZCS theorems**: `deepONetScalarField`,
   `contDiff_deepONetScalarField`, `zcs_deepONet_evalScalar_tanh_laplacian`,
   `zcs_deepONet_evalScalar_tanh_nonlinearPDE`, and the concrete multi-layer witness
   `witnessMultiLayerDeepONet` (`witnessMultiLayerDeepONet_zcs_verified`).
2. **Arbitrary-order `P` linear scaling PDE (`\label{eq:scaling}`, Eq. 15)**:
   `directionalSumDeriv`, `scalingLinearPDE`, and `zcs2D_scalingLinearPDE`.
3. **One-component reaction–diffusion PDE (Eq. 16)**:
   `reactionDiffusionPDE` and `zcs2D_reactionDiffusionPDE`.
4. **Viscous Burgers' equation (Eq. 17)**:
   `burgersPDE` and `zcs2D_burgersPDE`.
5. **Fourth-order Kirchhoff–Love plate equation and Navier solution (Eqs. 18–19)**:
   `biharmonic2D`, `biharmonic2D_eq_tauCeti_biharmonic`, `zcs2D_biharmonic`,
   `kirchhoffSource`, `kirchhoffExactSol`, `kirchhoffExactSol_eq_source_div`, and
   `zcs2D_kirchhoffExactSol_eq_source_div`.
6. **2-D incompressible Stokes system (`\label{eq:stokes}`, Eq. 20)**:
   `stokesMomentumX`, `stokesMomentumY`, `stokesContinuity`, and `zcs2D_stokesSystem`.

## Main declarations

* `Papers.arxiv_2311_00860.deepONetScalarField`,
  `Papers.arxiv_2311_00860.contDiff_deepONetScalarField`,
  `Papers.arxiv_2311_00860.zcs_deepONet_evalScalar_tanh_laplacian`,
  `Papers.arxiv_2311_00860.zcs_deepONet_evalScalar_tanh_nonlinearPDE`,
  `Papers.arxiv_2311_00860.witnessMultiLayerDeepONet`,
  `Papers.arxiv_2311_00860.witnessMultiLayerDeepONet_zcs_verified`.
* `Papers.arxiv_2311_00860.directionalSumDeriv`,
  `Papers.arxiv_2311_00860.scalingLinearPDE`,
  `Papers.arxiv_2311_00860.zcs2D_scalingLinearPDE`.
* `Papers.arxiv_2311_00860.reactionDiffusionPDE`,
  `Papers.arxiv_2311_00860.zcs2D_reactionDiffusionPDE`,
  `Papers.arxiv_2311_00860.burgersPDE`,
  `Papers.arxiv_2311_00860.zcs2D_burgersPDE`.
* `Papers.arxiv_2311_00860.biharmonic2D`,
  `Papers.arxiv_2311_00860.biharmonic2D_eq_tauCeti_biharmonic`,
  `Papers.arxiv_2311_00860.zcs2D_biharmonic`,
  `Papers.arxiv_2311_00860.kirchhoffSource`,
  `Papers.arxiv_2311_00860.kirchhoffExactSol`,
  `Papers.arxiv_2311_00860.kirchhoffExactSol_eq_source_div`,
  `Papers.arxiv_2311_00860.zcs2D_kirchhoffExactSol_eq_source_div`.
* `Papers.arxiv_2311_00860.stokesMomentumX`,
  `Papers.arxiv_2311_00860.stokesMomentumY`,
  `Papers.arxiv_2311_00860.stokesContinuity`,
  `Papers.arxiv_2311_00860.zcs2D_stokesSystem`.

## Source correspondence

* Section 3.1 (`\label{sec:scaling}`, `eq:scaling`, Eq. 15),
  `main.tex` lines 385–402.
* Section 3.2 (`\label{sec:op}`, Eqs. 16–20, `eq:stokes`),
  `main.tex` lines 411–468.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00860

section SharedHelpers

variable {ιp ιx : Type*} {P F : Type*}

private lemma update_sum_eq' [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [AddCommGroup F] [Module ℝ F] (a : ιp × ιx → ℝ) (D : ιp × ιx → F)
    (i : ιp) (j : ιx) (t : ℝ) :
    ∑ k : ιp × ιx, Function.update a (i, j) t k • D k =
      t • D (i, j) + (∑ k : ιp × ιx, a k • D k - a (i, j) • D (i, j)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)), Function.update_self]
  have hrest :
      ∑ k ∈ Finset.univ.erase (i, j), Function.update a (i, j) t k • D k =
      ∑ k ∈ Finset.univ.erase (i, j), a k • D k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j))]; abel

private lemma zcs2D_op_hasDerivAt' [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (L : (ℝ × ℝ → F) → F) (D : (ℝ × ℝ → F) → ℝ → ℝ → F)
    (hL : ∀ a', L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a' z.1 z.2) =
      ∑ k : ιp × ιx, a' k • D (f (p k.1)) (x k.2) (y k.2)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) s) z.1 z.2))
      (D (f (p i)) (x j) (y j)) t := by
  let Dk : ιp × ιx → F := fun k ↦ D (f (p k.1)) (x k.2) (y k.2)
  have hfun : (fun s : ℝ ↦
      L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) s) z.1 z.2)) =
      fun s : ℝ ↦ s • Dk (i, j) + (∑ k, a k • Dk k - a (i, j) • Dk (i, j)) :=
    funext fun s ↦ (hL _).trans (update_sum_eq' a Dk i j s)
  rw [hfun]
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (Dk (i, j))).add_const _

private lemma iteratedDeriv_two_mul_constDeriv' {A B : ℝ → ℝ} {a' b' t₀ : ℝ}
    (hA : ∀ t, HasDerivAt A a' t) (hB : ∀ t, HasDerivAt B b' t) :
    iteratedDeriv (2 : ℕ) (fun t ↦ A t * B t) t₀ = 2 * (a' * b') := by
  have hd1 : deriv (fun t ↦ A t * B t) = fun t ↦ a' * B t + A t * b' :=
    funext fun t ↦ ((hA t).mul (hB t)).deriv
  have hd2 : HasDerivAt (fun t ↦ a' * B t + A t * b') (a' * b' + a' * b') t₀ :=
    ((hB t₀).const_mul a').add ((hA t₀).mul_const b')
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]; ring

end SharedHelpers

section DeepONetZCS

/-- Scalar 2D spatial field `(x, y) ↦ D.evalScalar Real.tanh g_enc (WithLp.toLp 2 ![x, y])`
induced by a `Real.tanh`-activated `DeepOperator.DeepONet` with `trunkInDim = 2` and
`outDim = 1`. -/
noncomputable def deepONetScalarField {branchInDim latentPerCoord : ℕ}
    (D : DeepOperator.DeepONet branchInDim 2 1 latentPerCoord)
    (g_enc : Fin branchInDim → ℝ) (xy : ℝ × ℝ) : ℝ :=
  D.evalScalar Real.tanh g_enc (WithLp.toLp 2 ![xy.1, xy.2])

@[simp]
lemma deepONetScalarField_apply {branchInDim latentPerCoord : ℕ}
    (D : DeepOperator.DeepONet branchInDim 2 1 latentPerCoord)
    (g_enc : Fin branchInDim → ℝ) (xy : ℝ × ℝ) :
    deepONetScalarField D g_enc xy =
      D.evalScalar Real.tanh g_enc (WithLp.toLp 2 ![xy.1, xy.2]) := by rfl

lemma deepONetScalarField_def {branchInDim latentPerCoord : ℕ}
    (D : DeepOperator.DeepONet branchInDim 2 1 latentPerCoord)
    (g_enc : Fin branchInDim → ℝ) :
    deepONetScalarField D g_enc =
      fun xy ↦ D.evalScalar Real.tanh g_enc (WithLp.toLp 2 ![xy.1, xy.2]) := by rfl

/-- Smoothness (`C^∞`) of the 2D scalar field induced by any `Real.tanh`-activated
`DeepOperator.DeepONet`. -/
theorem contDiff_deepONetScalarField {branchInDim latentPerCoord : ℕ}
    (D : DeepOperator.DeepONet branchInDim 2 1 latentPerCoord)
    (g_enc : Fin branchInDim → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (deepONetScalarField D g_enc) := by
  have hpi : ContDiff ℝ n (fun xy : ℝ × ℝ ↦ (![xy.1, xy.2] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun k ↦ by fin_cases k <;> [exact contDiff_fst; exact contDiff_snd]
  exact (D.contDiff_evalScalar_tanh g_enc).comp ((PiLp.contDiff_toLp (p := 2)).comp hpi)

/-- Exactness and Algorithm 1 equivalence of ZCS for the 2D Laplacian of any
`Real.tanh`-activated `DeepOperator.DeepONet`. -/
theorem zcs_deepONet_evalScalar_tanh_laplacian {ιp ιx : Type*} [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] {branchInDim latentPerCoord : ℕ}
    (D : DeepOperator.DeepONet branchInDim 2 1 latentPerCoord)
    (g_enc : ιp → Fin branchInDim → ℝ) (x y : ιx → ℝ) (i : ιp) (j : ιx) :
    zcsLaplacianAlgorithm (deepONetScalarField D) g_enc x y i j =
      loopLaplacianAlgorithm (deepONetScalarField D) g_enc x y i j ∧
    zcsLaplacianAlgorithm (deepONetScalarField D) g_enc x y i j =
      partialXX (deepONetScalarField D (g_enc i)) (x j) (y j) +
        partialYY (deepONetScalarField D (g_enc i)) (x j) (y j) := by
  have hdiff : ∀ i', ContDiff ℝ 2 (deepONetScalarField D (g_enc i')) :=
    fun i' ↦ contDiff_deepONetScalarField D (g_enc i')
  exact ⟨zcsLaplacianAlgorithm_eq_loopLaplacianAlgorithm _ g_enc x y i j hdiff,
    zcsLaplacianAlgorithm_eq_laplacian _ g_enc x y i j hdiff⟩

/-- Collected linear + quadratic ZCS recovery of `exampleNonlinearPDE2D` for any
`Real.tanh`-activated `DeepOperator.DeepONet`. -/
theorem zcs_deepONet_evalScalar_tanh_nonlinearPDE {ιp ιx : Type*} [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] {branchInDim latentPerCoord : ℕ}
    (D : DeepOperator.DeepONet branchInDim 2 1 latentPerCoord)
    (g_enc : ιp → Fin branchInDim → ℝ) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) :
    deriv (fun t ↦ partialX (fun z : ℝ × ℝ ↦
          zcsOmega2D (deepONetScalarField D) g_enc x y (Function.update a (i, j) t) z.1 z.2) 0 0 +
        partialY (fun z : ℝ × ℝ ↦
          zcsOmega2D (deepONetScalarField D) g_enc x y (Function.update a (i, j) t) z.1 z.2) 0 0 +
        partialXY (fun z : ℝ × ℝ ↦
          zcsOmega2D (deepONetScalarField D) g_enc x y (Function.update a (i, j) t) z.1 z.2) 0 0)
        (a (i, j)) +
      (1 / 2 : ℝ) * iteratedDeriv (2 : ℕ) (fun t ↦ partialX (fun z : ℝ × ℝ ↦
          zcsOmega2D (deepONetScalarField D) g_enc x y (Function.update a (i, j) t) z.1 z.2) 0 0 *
        partialY (fun z : ℝ × ℝ ↦
          zcsOmega2D (deepONetScalarField D) g_enc x y (Function.update a (i, j) t) z.1 z.2) 0 0 +
        partialXX (fun z : ℝ × ℝ ↦
          zcsOmega2D (deepONetScalarField D) g_enc x y (Function.update a (i, j) t) z.1 z.2) 0 0 *
        partialYY (fun z : ℝ × ℝ ↦
          zcsOmega2D (deepONetScalarField D) g_enc x y (Function.update a (i, j) t) z.1 z.2) 0 0)
        (a (i, j)) =
      exampleNonlinearPDE2D (deepONetScalarField D (g_enc i)) (x j) (y j) :=
  zcs2D_exampleNonlinearPDE_collected (deepONetScalarField D) g_enc x y a i j
    fun i' ↦ contDiff_deepONetScalarField D (g_enc i')

private def witnessIdLayer2 : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩

/-- Concrete multi-layer `DeepOperator.DeepONet` (`branchInDim = 2`, `trunkInDim = 2`,
`outDim = 1`, `latentPerCoord = 2`) whose branch and trunk subnetworks each contain `1` hidden
layer of width `2` (`nodeDepth = 3`). -/
def witnessMultiLayerDeepONet : DeepOperator.DeepONet 2 2 1 2 where
  branch := ⟨2, 2, NeuralNetwork.ANNChain.cons witnessIdLayer2
    (NeuralNetwork.ANNChain.single witnessIdLayer2)⟩
  trunk := ⟨2, 2, NeuralNetwork.ANNChain.cons witnessIdLayer2
    (NeuralNetwork.ANNChain.single witnessIdLayer2)⟩
  branch_inDim := rfl
  trunk_inDim := rfl
  branch_outDim := rfl
  trunk_outDim := rfl

private def witnessMultiParams : Fin 2 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![0, 1]

private def witnessMultiCollocX : Fin 2 → ℝ
  | 0 => 0
  | 1 => 1

private def witnessMultiCollocY : Fin 2 → ℝ
  | 0 => 0
  | 1 => 1

private lemma witnessMultiLayerDeepONet_eval_p0 (xy : ℝ × ℝ) :
    deepONetScalarField witnessMultiLayerDeepONet (witnessMultiParams 0) xy =
      Real.tanh 1 * Real.tanh xy.1 := by
  rw [deepONetScalarField_apply, DeepOperator.DeepONet.evalScalar_def, Fin.sum_univ_two]
  have hb0 : witnessMultiLayerDeepONet.branchEval Real.tanh (witnessMultiParams 0) 0 =
      Real.tanh 1 := by
    simp [DeepOperator.DeepONet.branchEval_def, witnessMultiLayerDeepONet, witnessIdLayer2,
      witnessMultiParams, Matrix.mulVec, dotProduct]
  have hb1 : witnessMultiLayerDeepONet.branchEval Real.tanh (witnessMultiParams 0) 1 = 0 := by
    simp [DeepOperator.DeepONet.branchEval_def, witnessMultiLayerDeepONet, witnessIdLayer2,
      witnessMultiParams, Matrix.mulVec, dotProduct]
  have ht0 : witnessMultiLayerDeepONet.trunkEval Real.tanh (WithLp.toLp 2 ![xy.1, xy.2]) 0 =
      Real.tanh xy.1 := by
    simp [DeepOperator.DeepONet.trunkEval_def, witnessMultiLayerDeepONet, witnessIdLayer2,
      Matrix.mulVec, dotProduct]
  rw [hb0, hb1, ht0, zero_mul, add_zero]

private lemma iteratedDeriv_two_tanh_one_ne_zero :
    iteratedDeriv (2 : ℕ) Real.tanh 1 ≠ 0 := by
  have hd1 : deriv Real.tanh = fun y : ℝ ↦ 1 - Real.tanh y ^ 2 :=
    funext fun y ↦ by rw [Real.deriv_tanh, Real.one_sub_tanh_sq]
  have hsq : HasDerivAt (fun y : ℝ ↦ Real.tanh y ^ 2)
      (1 / Real.cosh 1 ^ 2 * Real.tanh 1 + Real.tanh 1 * (1 / Real.cosh 1 ^ 2)) 1 := by
    have hmul : HasDerivAt (fun y : ℝ ↦ Real.tanh y * Real.tanh y)
        (1 / Real.cosh 1 ^ 2 * Real.tanh 1 + Real.tanh 1 * (1 / Real.cosh 1 ^ 2)) 1 :=
      (Real.hasDerivAt_tanh 1).mul (Real.hasDerivAt_tanh 1)
    simpa only [sq] using hmul
  have hd2 : HasDerivAt (fun y : ℝ ↦ 1 - Real.tanh y ^ 2)
      (0 - (1 / Real.cosh 1 ^ 2 * Real.tanh 1 + Real.tanh 1 * (1 / Real.cosh 1 ^ 2))) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hsq
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
  have ht1 : 0 < Real.tanh 1 := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
  have hc1 : 0 < 1 / Real.cosh 1 ^ 2 := div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos 1))
  linarith [mul_pos ht1 hc1, mul_pos hc1 ht1]

/-- Joint non-vacuity and ZCS verification on `witnessMultiLayerDeepONet`: multi-layer
(`hiddenLength ≥ 1`), strictly positive layer dimensions (`HasPosDims`), `M = 2` distinct
parameters, `N = 2` distinct collocation points, spatial non-constancy, nonzero ZCS Laplacian,
Algorithm 1 equivalence, and nonlinear 2D PDE ZCS agreement. -/
theorem witnessMultiLayerDeepONet_zcs_verified (a : Fin 2 × Fin 2 → ℝ) (i : Fin 2) (j : Fin 2) :
    ∃ (p_fam : Fin 2 → Fin 2 → ℝ) (x y : Fin 2 → ℝ),
      1 ≤ witnessMultiLayerDeepONet.branch.hiddenLength ∧
      1 ≤ witnessMultiLayerDeepONet.trunk.hiddenLength ∧
      witnessMultiLayerDeepONet.branch.HasPosDims ∧
      witnessMultiLayerDeepONet.trunk.HasPosDims ∧
      p_fam 0 ≠ p_fam 1 ∧
      (x 0, y 0) ≠ (x 1, y 1) ∧
      deepONetScalarField witnessMultiLayerDeepONet (p_fam 0) (1, 1) ≠
        deepONetScalarField witnessMultiLayerDeepONet (p_fam 0) (0, 0) ∧
      zcsLaplacianAlgorithm (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y 0 1 ≠ 0 ∧
      zcsLaplacianAlgorithm (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y i j =
        loopLaplacianAlgorithm (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y i j ∧
      deriv (fun t ↦ partialX (fun z : ℝ × ℝ ↦
            zcsOmega2D (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y
              (Function.update a (i, j) t) z.1 z.2) 0 0 +
          partialY (fun z : ℝ × ℝ ↦
            zcsOmega2D (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y
              (Function.update a (i, j) t) z.1 z.2) 0 0 +
          partialXY (fun z : ℝ × ℝ ↦
            zcsOmega2D (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y
              (Function.update a (i, j) t) z.1 z.2) 0 0)
          (a (i, j)) +
        (1 / 2 : ℝ) * iteratedDeriv (2 : ℕ) (fun t ↦ partialX (fun z : ℝ × ℝ ↦
            zcsOmega2D (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y
              (Function.update a (i, j) t) z.1 z.2) 0 0 *
          partialY (fun z : ℝ × ℝ ↦
            zcsOmega2D (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y
              (Function.update a (i, j) t) z.1 z.2) 0 0 +
          partialXX (fun z : ℝ × ℝ ↦
            zcsOmega2D (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y
              (Function.update a (i, j) t) z.1 z.2) 0 0 *
          partialYY (fun z : ℝ × ℝ ↦
            zcsOmega2D (deepONetScalarField witnessMultiLayerDeepONet) p_fam x y
              (Function.update a (i, j) t) z.1 z.2) 0 0)
          (a (i, j)) =
        exampleNonlinearPDE2D
          (deepONetScalarField witnessMultiLayerDeepONet (p_fam i)) (x j) (y j) := by
  have ht1 : 0 < Real.tanh 1 := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
  refine ⟨witnessMultiParams, witnessMultiCollocX, witnessMultiCollocY,
    by simp [witnessMultiLayerDeepONet], by simp [witnessMultiLayerDeepONet],
    by simp [witnessMultiLayerDeepONet], by simp [witnessMultiLayerDeepONet], ?_, ?_, ?_, ?_,
    (zcs_deepONet_evalScalar_tanh_laplacian witnessMultiLayerDeepONet witnessMultiParams
      witnessMultiCollocX witnessMultiCollocY i j).1,
    zcs_deepONet_evalScalar_tanh_nonlinearPDE witnessMultiLayerDeepONet witnessMultiParams
      witnessMultiCollocX witnessMultiCollocY a i j⟩
  · intro hp
    have h0 := congrFun hp 0
    simp [witnessMultiParams] at h0
  · intro hq
    have h0 := congrArg Prod.fst hq
    simp [witnessMultiCollocX] at h0
  · rw [witnessMultiLayerDeepONet_eval_p0 (1, 1), witnessMultiLayerDeepONet_eval_p0 (0, 0)]
    simp only [Real.tanh_zero, mul_zero]
    exact (mul_pos ht1 ht1).ne'
  · rw [(zcs_deepONet_evalScalar_tanh_laplacian witnessMultiLayerDeepONet witnessMultiParams
      witnessMultiCollocX witnessMultiCollocY 0 1).2]
    have hfn : deepONetScalarField witnessMultiLayerDeepONet (witnessMultiParams 0) =
        fun xy : ℝ × ℝ ↦ Real.tanh 1 * Real.tanh xy.1 :=
      funext witnessMultiLayerDeepONet_eval_p0
    rw [hfn, partialXX_apply, partialYY_apply]
    simp only [witnessMultiCollocX, witnessMultiCollocY, iteratedDeriv_const]
    rw [iteratedDeriv_const_mul (Real.tanh 1) Real.contDiff_tanh.contDiffAt]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, add_zero]
    exact mul_ne_zero ht1.ne' iteratedDeriv_two_tanh_one_ne_zero

end DeepONetZCS

section ScalingLinearPDE

variable {ιp ιx : Type*} {P : Type*}

/-- Directional derivative `(∂/∂x + ∂/∂y)^k u (x, y)` of arbitrary order `k : ℕ`, expressed via the
1D diagonal slice `s ↦ u (x + s, y + s)` at `s = 0` (`\label{eq:scaling}`, Eq. 15). -/
noncomputable def directionalSumDeriv (k : ℕ) (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv k (fun s : ℝ ↦ u (x + s, y + s)) 0

@[simp]
lemma directionalSumDeriv_apply (k : ℕ) (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    directionalSumDeriv k u x y = iteratedDeriv k (fun s : ℝ ↦ u (x + s, y + s)) 0 := by rfl

lemma directionalSumDeriv_def (k : ℕ) (u : ℝ × ℝ → ℝ) :
    directionalSumDeriv k u =
      fun x y ↦ iteratedDeriv k (fun s : ℝ ↦ u (x + s, y + s)) 0 := by rfl

/-- Order `0` directional derivative equals `u(x, y)`. -/
lemma directionalSumDeriv_zero (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    directionalSumDeriv 0 u x y = u (x, y) := by simp

/-- Order `1` directional derivative equals `u_x(x, y) + u_y(x, y)` for `C¹` functions. -/
lemma directionalSumDeriv_one {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    directionalSumDeriv 1 u x y = partialX u x y + partialY u x y := by
  rw [directionalSumDeriv_apply, iteratedDeriv_one, partialX_apply, partialY_apply]
  have hd := hu.differentiable one_ne_zero
  have hdiag : HasDerivAt (fun s : ℝ ↦ (x + s, y + s)) ((1 : ℝ), (1 : ℝ)) (0 : ℝ) :=
    ((hasDerivAt_id (0 : ℝ)).const_add x).prodMk ((hasDerivAt_id (0 : ℝ)).const_add y)
  have hhd : HasFDerivAt u (fderiv ℝ u (x, y)) (x + 0, y + 0) := by
    simpa only [add_zero] using (hd (x, y)).hasFDerivAt
  have hcomp := hhd.comp_hasDerivAt (0 : ℝ) hdiag
  have hsliceX : HasDerivAt (fun ξ : ℝ ↦ (ξ, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hsliceY : HasDerivAt (fun η : ℝ ↦ (x, η)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hx := ((hd (x, y)).hasFDerivAt.comp_hasDerivAt x hsliceX).deriv
  have hy := ((hd (x, y)).hasFDerivAt.comp_hasDerivAt y hsliceY).deriv
  change deriv (u ∘ fun s ↦ (x + s, y + s)) 0 =
    deriv (u ∘ fun ξ ↦ (ξ, y)) x + deriv (u ∘ Prod.mk x) y
  rw [hcomp.deriv, hx, hy, ← (fderiv ℝ u (x, y)).map_add]
  congr 1; ext <;> simp

/-- Linear scaling PDE operator `∑_{k=0}^P (∂/∂x + ∂/∂y)^k u (x, y)` of arbitrary differential
order `P : ℕ` (`\label{eq:scaling}`, Eq. 15). -/
noncomputable def scalingLinearPDE (P : ℕ) (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P + 1), directionalSumDeriv k u x y

@[simp]
lemma scalingLinearPDE_apply (P : ℕ) (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    scalingLinearPDE P u x y =
      ∑ k ∈ Finset.range (P + 1), directionalSumDeriv k u x y := by rfl

lemma scalingLinearPDE_def (P : ℕ) (u : ℝ × ℝ → ℝ) :
    scalingLinearPDE P u =
      fun x y ↦ ∑ k ∈ Finset.range (P + 1), directionalSumDeriv k u x y := by rfl

private lemma directionalSumDeriv_zcsOmega2D [Fintype ιp] [Fintype ιx]
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ) (k : ℕ)
    (hdiff : ∀ i', ContDiff ℝ k (f (p i'))) :
    iteratedDeriv k (fun s : ℝ ↦ zcsOmega2D f p x y a s s) 0 =
      ∑ ij : ιp × ιx, a ij • directionalSumDeriv k (f (p ij.1)) (x ij.2) (y ij.2) := by
  simp_rw [zcsOmega2D_apply]
  rw [iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [iteratedDeriv_fun_const_smul_field, directionalSumDeriv_apply]
  · intro ij _
    have hdiag : ContDiff ℝ k (fun s : ℝ ↦ f (p ij.1) (x ij.2 + s, y ij.2 + s)) :=
      (hdiff ij.1).comp ((contDiff_const.add contDiff_id).prodMk (contDiff_const.add contDiff_id))
    exact (hdiag.const_smul (a ij)).contDiffAt

/-- ZCS recovery of the arbitrary-order `P` linear scaling PDE (`\label{eq:scaling}`, Eq. 15)
via a single first derivative with respect to `a_{ij}` at `(z_x, z_y) = (0, 0)`. -/
theorem zcs2D_scalingLinearPDE [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (ord : ℕ) (hdiff : ∀ i', ContDiff ℝ ord (f (p i'))) :
    deriv (fun t : ℝ ↦ ∑ k ∈ Finset.range (ord + 1),
        iteratedDeriv k (fun s : ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) t) s s) 0)
        (a (i, j)) =
      scalingLinearPDE ord (f (p i)) (x j) (y j) := by
  have hk : ∀ k ∈ Finset.range (ord + 1),
      HasDerivAt (fun t : ℝ ↦
          iteratedDeriv k (fun s : ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) t) s s) 0)
        (directionalSumDeriv k (f (p i)) (x j) (y j)) (a (i, j)) := by
    intro k hkmem
    have hle : (k : WithTop ℕ∞) ≤ (ord : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hkmem)
    exact zcs2D_op_hasDerivAt' f p x y a i j
      (fun u ↦ iteratedDeriv k (fun s : ℝ ↦ u (s, s)) 0)
      (directionalSumDeriv k)
      (fun a' ↦ directionalSumDeriv_zcsOmega2D f p x y a' k fun i' ↦ (hdiff i').of_le hle)
      (a (i, j))
  have hsum : (∑ k ∈ Finset.range (ord + 1), fun t : ℝ ↦
      iteratedDeriv k (fun s : ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) t) s s) 0) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (ord + 1),
        iteratedDeriv k (fun s : ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) t) s s) 0 :=
    funext fun t ↦ Finset.sum_apply t _ _
  rw [scalingLinearPDE_apply, ← hsum]
  exact (HasDerivAt.sum hk).deriv

end ScalingLinearPDE

section ReactionDiffusionAndBurgers

variable {ιp ιx : Type*} {P : Type*}

private lemma partialY_zcsOmega2D' [Fintype ιp] [Fintype ιx]
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 1 (f (p i'))) :
    partialY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • partialY (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [partialY_apply]; simp_rw [zcsOmega2D_apply, add_zero, smul_eq_mul]; rw [deriv_fun_sum]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hslice : DifferentiableAt ℝ (fun η : ℝ ↦ f (p ij.1) (x ij.2, y ij.2 + η)) 0 :=
      ((hdiff ij.1).comp (contDiff_const.prodMk
        (contDiff_const.add contDiff_id))).differentiable one_ne_zero 0
    rw [deriv_const_mul _ hslice,
      deriv_comp_const_add (fun η ↦ f (p ij.1) (x ij.2, η)) (y ij.2) 0,
      add_zero, partialY_apply]
  · exact fun ij _ ↦ (((hdiff ij.1).comp (contDiff_const.prodMk
      (contDiff_const.add contDiff_id))).differentiable one_ne_zero 0).const_mul (a ij)

private lemma partialX_zcsOmega2D' [Fintype ιp] [Fintype ιx]
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 1 (f (p i'))) :
    partialX (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • partialX (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [partialX_apply]; simp_rw [zcsOmega2D_apply, add_zero, smul_eq_mul]; rw [deriv_fun_sum]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hslice : DifferentiableAt ℝ (fun ξ : ℝ ↦ f (p ij.1) (x ij.2 + ξ, y ij.2)) 0 :=
      ((hdiff ij.1).comp ((contDiff_const.add contDiff_id).prodMk
        contDiff_const)).differentiable one_ne_zero 0
    rw [deriv_const_mul _ hslice,
      deriv_comp_const_add (fun ξ ↦ f (p ij.1) (ξ, y ij.2)) (x ij.2) 0,
      add_zero, partialX_apply]
  · exact fun ij _ ↦ (((hdiff ij.1).comp ((contDiff_const.add contDiff_id).prodMk
      contDiff_const)).differentiable one_ne_zero 0).const_mul (a ij)

private lemma partialXX_zcsOmega2D' [Fintype ιp] [Fintype ιx]
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    partialXX (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • partialXX (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [partialXX_apply]; simp_rw [zcsOmega2D_apply, add_zero, smul_eq_mul]
  rw [iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_const_add 2 (fun ξ ↦ f (p ij.1) (ξ, y ij.2)) (x ij.2)) 0,
      add_zero, partialXX_apply]
  · exact fun ij _ ↦ (((hdiff ij.1).comp ((contDiff_const.add contDiff_id).prodMk
      contDiff_const)).const_smul (a ij)).contDiffAt

/-- One-component reaction–diffusion PDE residual `u_t - D u_{xx} + k u^2 - f(x)`
(Section 3.2, Eq. 16). -/
noncomputable def reactionDiffusionPDE (D k : ℝ) (src : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialY u x t - D * partialXX u x t + k * (u (x, t)) ^ 2 - src x

@[simp]
lemma reactionDiffusionPDE_apply (D k : ℝ) (src : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    reactionDiffusionPDE D k src u x t =
      partialY u x t - D * partialXX u x t + k * (u (x, t)) ^ 2 - src x := by rfl

lemma reactionDiffusionPDE_def (D k : ℝ) (src : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    reactionDiffusionPDE D k src u =
      fun x t ↦ partialY u x t - D * partialXX u x t + k * (u (x, t)) ^ 2 - src x := by rfl

/-- ZCS evaluation of the one-component reaction–diffusion PDE (Section 3.2, Eq. 16). -/
theorem zcs2D_reactionDiffusionPDE [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] (D k : ℝ) (src : ℝ → ℝ)
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    deriv (fun τ : ℝ ↦
        partialY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0 -
        D * partialXX (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0) (a (i, j)) +
      (1 / 2 : ℝ) * iteratedDeriv (2 : ℕ) (fun τ : ℝ ↦
        k * (zcsOmega2D f p x y (Function.update a (i, j) τ) 0 0) ^ 2) (a (i, j)) -
      src (x j) =
      reactionDiffusionPDE D k src (f (p i)) (x j) (y j) := by
  have h1 : ∀ i', ContDiff ℝ 1 (f (p i')) := fun i' ↦ (hdiff i').of_le one_le_two
  have hY := zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialY u 0 0) partialY
    (fun a' ↦ partialY_zcsOmega2D' f p x y a' h1) (a (i, j))
  have hXX := zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialXX u 0 0) partialXX
    (fun a' ↦ partialXX_zcsOmega2D' f p x y a' hdiff) (a (i, j))
  have hlin : deriv (fun τ : ℝ ↦
      partialY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0 -
      D * partialXX (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0) (a (i, j)) =
      partialY (f (p i)) (x j) (y j) - D * partialXX (f (p i)) (x j) (y j) :=
    (hY.sub (hXX.const_mul D)).deriv
  have hU : ∀ τ : ℝ, HasDerivAt
      (fun s : ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) s) 0 0)
      (f (p i) (x j, y j)) τ := fun τ ↦ by
    simpa [zcsShiftField2D_apply] using
      zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ u (0, 0)) (fun u ξ η ↦ u (ξ, η))
        (fun a' ↦ by simp [zcsOmega2D_apply]) τ
  have hquad : iteratedDeriv (2 : ℕ) (fun τ : ℝ ↦
      k * (zcsOmega2D f p x y (Function.update a (i, j) τ) 0 0) ^ 2) (a (i, j)) =
      k * (2 * (f (p i) (x j, y j) * f (p i) (x j, y j))) := by
    simp_rw [sq]
    rw [iteratedDeriv_const_mul_field k _, iteratedDeriv_two_mul_constDeriv' hU hU]
  rw [hlin, hquad, reactionDiffusionPDE_apply]; ring

/-- Viscous Burgers' PDE residual `u_t + u u_x - ν u_{xx}` (Section 3.2, Eq. 17). -/
noncomputable def burgersPDE (ν : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialY u x t + u (x, t) * partialX u x t - ν * partialXX u x t

@[simp]
lemma burgersPDE_apply (ν : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    burgersPDE ν u x t =
      partialY u x t + u (x, t) * partialX u x t - ν * partialXX u x t := by rfl

lemma burgersPDE_def (ν : ℝ) (u : ℝ × ℝ → ℝ) :
    burgersPDE ν u =
      fun x t ↦ partialY u x t + u (x, t) * partialX u x t - ν * partialXX u x t := by rfl

/-- ZCS evaluation of the viscous Burgers' equation (Section 3.2, Eq. 17). -/
theorem zcs2D_burgersPDE [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (ν : ℝ) (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    deriv (fun τ : ℝ ↦
        partialY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0 -
        ν * partialXX (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0) (a (i, j)) +
      (1 / 2 : ℝ) * iteratedDeriv (2 : ℕ) (fun τ : ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) τ) 0 0 *
        partialX (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0) (a (i, j)) =
      burgersPDE ν (f (p i)) (x j) (y j) := by
  have h1 : ∀ i', ContDiff ℝ 1 (f (p i')) := fun i' ↦ (hdiff i').of_le one_le_two
  have hY := zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialY u 0 0) partialY
    (fun a' ↦ partialY_zcsOmega2D' f p x y a' h1) (a (i, j))
  have hXX := zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialXX u 0 0) partialXX
    (fun a' ↦ partialXX_zcsOmega2D' f p x y a' hdiff) (a (i, j))
  have hlin : deriv (fun τ : ℝ ↦
      partialY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0 -
      ν * partialXX (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0) (a (i, j)) =
      partialY (f (p i)) (x j) (y j) - ν * partialXX (f (p i)) (x j) (y j) :=
    (hY.sub (hXX.const_mul ν)).deriv
  have hU : ∀ τ : ℝ, HasDerivAt
      (fun s : ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) s) 0 0)
      (f (p i) (x j, y j)) τ := fun τ ↦ by
    simpa [zcsShiftField2D_apply] using
      zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ u (0, 0)) (fun u ξ η ↦ u (ξ, η))
        (fun a' ↦ by simp [zcsOmega2D_apply]) τ
  have hX : ∀ τ : ℝ, HasDerivAt
      (fun s : ℝ ↦ partialX (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) s) z.1 z.2) 0 0)
      (partialX (f (p i)) (x j) (y j)) τ := fun τ ↦
    zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialX u 0 0) partialX
      (fun a' ↦ partialX_zcsOmega2D' f p x y a' h1) τ
  rw [hlin, iteratedDeriv_two_mul_constDeriv' hU hX, burgersPDE_apply]; ring

end ReactionDiffusionAndBurgers

section KirchhoffLovePlate

variable {ιp ιx : Type*} {P : Type*}

/-- Fourth-order 2D biharmonic operator `∂⁴u/∂x⁴ + 2 ∂⁴u/(∂x²∂y²) + ∂⁴u/∂y⁴`
(Section 3.2, Eq. 18). -/
noncomputable def biharmonic2D (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv (4 : ℕ) (fun ξ : ℝ ↦ u (ξ, y)) x +
    2 * iteratedDeriv (2 : ℕ) (fun ξ : ℝ ↦ iteratedDeriv (2 : ℕ) (fun η : ℝ ↦ u (ξ, η)) y) x +
    iteratedDeriv (4 : ℕ) (fun η : ℝ ↦ u (x, η)) y

@[simp]
lemma biharmonic2D_apply (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    biharmonic2D u x y = iteratedDeriv (4 : ℕ) (fun ξ : ℝ ↦ u (ξ, y)) x +
      2 * iteratedDeriv (2 : ℕ) (fun ξ : ℝ ↦ iteratedDeriv (2 : ℕ) (fun η : ℝ ↦ u (ξ, η)) y) x +
      iteratedDeriv (4 : ℕ) (fun η : ℝ ↦ u (x, η)) y := by rfl

lemma biharmonic2D_def (u : ℝ × ℝ → ℝ) :
    biharmonic2D u = fun x y ↦ iteratedDeriv (4 : ℕ) (fun ξ : ℝ ↦ u (ξ, y)) x +
      2 * iteratedDeriv (2 : ℕ) (fun ξ : ℝ ↦ iteratedDeriv (2 : ℕ) (fun η : ℝ ↦ u (ξ, η)) y) x +
      iteratedDeriv (4 : ℕ) (fun η : ℝ ↦ u (x, η)) y := by rfl

private noncomputable def ofEuclid2CLM' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod (EuclideanSpace.proj (𝕜 := ℝ) 0) (EuclideanSpace.proj (𝕜 := ℝ) 1)

private lemma partialDeriv_zero_comp_ofEuclid2 {w : ℝ × ℝ → ℝ} (hw : Differentiable ℝ w) :
    PaperLib.Analysis.PDE.partialDeriv 0 (fun v : EuclideanSpace ℝ (Fin 2) ↦ w (v 0, v 1)) =
      fun v ↦ partialX w (v 0) (v 1) :=
  funext fun v ↦ by
    have hv : WithLp.toLp 2 ![v 0, v 1] = v := by ext k; fin_cases k <;> rfl
    calc PaperLib.Analysis.PDE.partialDeriv 0 (fun z ↦ w (z 0, z 1)) v
        = PaperLib.Analysis.PDE.partialDeriv 0 (fun z ↦ w (z 0, z 1))
            (WithLp.toLp 2 ![v 0, v 1]) := by
          rw [hv]
      _ = partialX w (v 0) (v 1) := (partialX_eq_tauCeti_partialDeriv hw (v 0) (v 1)).symm

private lemma partialDeriv_one_comp_ofEuclid2 {w : ℝ × ℝ → ℝ} (hw : Differentiable ℝ w) :
    PaperLib.Analysis.PDE.partialDeriv 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ w (v 0, v 1)) =
      fun v ↦ partialY w (v 0) (v 1) :=
  funext fun v ↦ by
    have hv : WithLp.toLp 2 ![v 0, v 1] = v := by ext k; fin_cases k <;> rfl
    calc PaperLib.Analysis.PDE.partialDeriv 1 (fun z ↦ w (z 0, z 1)) v
        = PaperLib.Analysis.PDE.partialDeriv 1 (fun z ↦ w (z 0, z 1))
            (WithLp.toLp 2 ![v 0, v 1]) := by
          rw [hv]
      _ = partialY w (v 0) (v 1) := (partialY_eq_tauCeti_partialDeriv hw (v 0) (v 1)).symm

private lemma contDiff_partialX_uncurry {n m : WithTop ℕ∞} {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ n w) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ partialX w p.1 p.2) := by
  have hpos : (0 : WithTop ℕ∞) < n :=
    lt_of_lt_of_le (by norm_num) ((le_add_of_nonneg_left zero_le).trans hm)
  have hd := hw.differentiable hpos.ne'
  have hfun : (fun p : ℝ × ℝ ↦ partialX w p.1 p.2) = fun p ↦ fderiv ℝ w p (1, 0) :=
    funext fun p ↦ by
      rw [partialX_apply]
      have hslice : HasDerivAt (fun ξ : ℝ ↦ (ξ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hd p).hasFDerivAt.comp_hasDerivAt p.1 hslice).deriv
  rw [hfun]
  exact (hw.fderiv_right hm).clm_apply contDiff_const

private lemma contDiff_partialY_uncurry {n m : WithTop ℕ∞} {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ n w) (hm : m + 1 ≤ n) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ partialY w p.1 p.2) := by
  have hpos : (0 : WithTop ℕ∞) < n :=
    lt_of_lt_of_le (by norm_num) ((le_add_of_nonneg_left zero_le).trans hm)
  have hd := hw.differentiable hpos.ne'
  have hfun : (fun p : ℝ × ℝ ↦ partialY w p.1 p.2) = fun p ↦ fderiv ℝ w p (0, 1) :=
    funext fun p ↦ by
      rw [partialY_apply]
      have hslice : HasDerivAt (fun η : ℝ ↦ (p.1, η)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((hd p).hasFDerivAt.comp_hasDerivAt p.2 hslice).deriv
  rw [hfun]
  exact (hw.fderiv_right hm).clm_apply contDiff_const

private lemma iteratedDeriv_four_eq_partialX {u : ℝ × ℝ → ℝ} (x y : ℝ) :
    iteratedDeriv (4 : ℕ) (fun ξ : ℝ ↦ u (ξ, y)) x =
      partialX (fun p : ℝ × ℝ ↦ partialX (fun q : ℝ × ℝ ↦
        partialX (fun r : ℝ × ℝ ↦ partialX u r.1 r.2) q.1 q.2) p.1 p.2) x y := by
  have h1 : ∀ η, (fun ξ ↦ partialX u ξ η) = deriv (fun ξ ↦ u (ξ, η)) :=
    fun η ↦ funext fun ξ ↦ partialX_apply u ξ η
  have h2 : ∀ η, (fun ξ ↦ partialX (fun r ↦ partialX u r.1 r.2) ξ η) =
      iteratedDeriv (2 : ℕ) (fun ξ ↦ u (ξ, η)) := fun η ↦ by
    ext ξ; rw [partialX_apply, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one, ← h1]
  have h3 : ∀ η, (fun ξ ↦ partialX (fun q ↦ partialX (fun r ↦ partialX u r.1 r.2) q.1 q.2) ξ η) =
      iteratedDeriv (3 : ℕ) (fun ξ ↦ u (ξ, η)) := fun η ↦ by
    ext ξ; rw [partialX_apply, show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, ← h2]
  rw [partialX_apply, h3, show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ]

private lemma iteratedDeriv_four_eq_partialY {u : ℝ × ℝ → ℝ} (x y : ℝ) :
    iteratedDeriv (4 : ℕ) (fun η : ℝ ↦ u (x, η)) y =
      partialY (fun p : ℝ × ℝ ↦ partialY (fun q : ℝ × ℝ ↦
        partialY (fun r : ℝ × ℝ ↦ partialY u r.1 r.2) q.1 q.2) p.1 p.2) x y := by
  have h1 : ∀ ξ, (fun η ↦ partialY u ξ η) = deriv (fun η ↦ u (ξ, η)) :=
    fun ξ ↦ funext fun η ↦ partialY_apply u ξ η
  have h2 : ∀ ξ, (fun η ↦ partialY (fun r ↦ partialY u r.1 r.2) ξ η) =
      iteratedDeriv (2 : ℕ) (fun η ↦ u (ξ, η)) := fun ξ ↦ by
    ext η; rw [partialY_apply, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one, ← h1]
  have h3 : ∀ ξ, (fun η ↦ partialY (fun q ↦ partialY (fun r ↦ partialY u r.1 r.2) q.1 q.2) ξ η) =
      iteratedDeriv (3 : ℕ) (fun η ↦ u (ξ, η)) := fun ξ ↦ by
    ext η; rw [partialY_apply, show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, ← h2]
  rw [partialY_apply, h3, show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ]

private lemma iteratedDeriv_two_two_eq_partialXXYY {u : ℝ × ℝ → ℝ} (x y : ℝ) :
    iteratedDeriv (2 : ℕ) (fun ξ : ℝ ↦ iteratedDeriv (2 : ℕ) (fun η : ℝ ↦ u (ξ, η)) y) x =
      partialX (fun p : ℝ × ℝ ↦ partialX (fun q : ℝ × ℝ ↦
        partialY (fun r : ℝ × ℝ ↦ partialY u r.1 r.2) q.1 q.2) p.1 p.2) x y := by
  have hyy : (fun q : ℝ × ℝ ↦ partialY (fun r ↦ partialY u r.1 r.2) q.1 q.2) =
      fun q : ℝ × ℝ ↦ iteratedDeriv (2 : ℕ) (fun η ↦ u (q.1, η)) q.2 := by
    ext ⟨ξ, η⟩
    rw [partialY_apply, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp_rw [partialY_apply]
  rw [hyy, partialX_apply, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [partialX_apply]

/-- Agreement of the 2D biharmonic operator `biharmonic2D u x y` on `ℝ × ℝ` with
`TauCeti.PDE.biharmonic` on `EuclideanSpace ℝ (Fin 2)` via
`TauCeti.PDE.biharmonic_eq_sum_fourthGrad`. -/
theorem biharmonic2D_eq_tauCeti_biharmonic {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u) (x y : ℝ) :
    biharmonic2D u x y =
      PaperLib.Analysis.PDE.biharmonic (fun v : EuclideanSpace ℝ (Fin 2) ↦ u (v 0, v 1))
        (WithLp.toLp 2 ![x, y]) := by
  let uE : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ u (v 0, v 1)
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have huE : ContDiff ℝ 4 uE := hu.comp ofEuclid2CLM'.contDiff
  rw [PaperLib.Analysis.PDE.biharmonic_eq_sum_fourthGrad huE.contDiffAt, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h10 : PaperLib.Analysis.PDE.partialDeriv 0 uE = fun v ↦ partialX u (v 0) (v 1) :=
    partialDeriv_zero_comp_ofEuclid2 (hu.differentiable (by norm_num))
  have h11 : PaperLib.Analysis.PDE.partialDeriv 1 uE = fun v ↦ partialY u (v 0) (v 1) :=
    partialDeriv_one_comp_ofEuclid2 (hu.differentiable (by norm_num))
  have huX : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ partialX u p.1 p.2) :=
    contDiff_partialX_uncurry hu (by norm_num)
  have huY : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ partialY u p.1 p.2) :=
    contDiff_partialY_uncurry hu (by norm_num)
  have h200 : PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 0 uE) =
      fun v ↦ partialX (fun p ↦ partialX u p.1 p.2) (v 0) (v 1) := by
    rw [h10]; exact partialDeriv_zero_comp_ofEuclid2 (huX.differentiable (by norm_num))
  have h211 : PaperLib.Analysis.PDE.partialDeriv 1 (PaperLib.Analysis.PDE.partialDeriv 1 uE) =
      fun v ↦ partialY (fun p ↦ partialY u p.1 p.2) (v 0) (v 1) := by
    rw [h11]; exact partialDeriv_one_comp_ofEuclid2 (huY.differentiable (by norm_num))
  have huXX : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ partialX (fun q ↦ partialX u q.1 q.2) p.1 p.2) :=
    contDiff_partialX_uncurry huX (by norm_num)
  have huYY : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ partialY (fun q ↦ partialY u q.1 q.2) p.1 p.2) :=
    contDiff_partialY_uncurry huY (by norm_num)
  have h3000 : PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 0
      (PaperLib.Analysis.PDE.partialDeriv 0 uE)) =
      fun v ↦ partialX (fun p ↦ partialX (fun q ↦ partialX u q.1 q.2) p.1 p.2) (v 0) (v 1) := by
    rw [h200]; exact partialDeriv_zero_comp_ofEuclid2 (huXX.differentiable (by norm_num))
  have h3111 : PaperLib.Analysis.PDE.partialDeriv 1 (PaperLib.Analysis.PDE.partialDeriv 1
      (PaperLib.Analysis.PDE.partialDeriv 1 uE)) =
      fun v ↦ partialY (fun p ↦ partialY (fun q ↦ partialY u q.1 q.2) p.1 p.2) (v 0) (v 1) := by
    rw [h211]; exact partialDeriv_one_comp_ofEuclid2 (huYY.differentiable (by norm_num))
  have h3011 : PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 1
      (PaperLib.Analysis.PDE.partialDeriv 1 uE)) =
      fun v ↦ partialX (fun p ↦ partialY (fun q ↦ partialY u q.1 q.2) p.1 p.2) (v 0) (v 1) := by
    rw [h211]; exact partialDeriv_zero_comp_ofEuclid2 (huYY.differentiable (by norm_num))
  have huXXX : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      partialX (fun q ↦ partialX (fun r ↦ partialX u r.1 r.2) q.1 q.2) p.1 p.2) :=
    contDiff_partialX_uncurry huXX (by norm_num)
  have huYYY : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      partialY (fun q ↦ partialY (fun r ↦ partialY u r.1 r.2) q.1 q.2) p.1 p.2) :=
    contDiff_partialY_uncurry huYY (by norm_num)
  have huXYY : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      partialX (fun q ↦ partialY (fun r ↦ partialY u r.1 r.2) q.1 q.2) p.1 p.2) :=
    contDiff_partialX_uncurry huYY (by norm_num)
  have hf0000 : PaperLib.Analysis.PDE.fourthGrad uE v₀ 0 0 0 0 =
      iteratedDeriv (4 : ℕ) (fun ξ ↦ u (ξ, y)) x := by
    rw [PaperLib.Analysis.PDE.fourthGrad_apply, h3000,
      partialDeriv_zero_comp_ofEuclid2 (huXXX.differentiable one_ne_zero),
      iteratedDeriv_four_eq_partialX x y]; rfl
  have hf1111 : PaperLib.Analysis.PDE.fourthGrad uE v₀ 1 1 1 1 =
      iteratedDeriv (4 : ℕ) (fun η ↦ u (x, η)) y := by
    rw [PaperLib.Analysis.PDE.fourthGrad_apply, h3111,
      partialDeriv_one_comp_ofEuclid2 (huYYY.differentiable one_ne_zero),
      iteratedDeriv_four_eq_partialY x y]; rfl
  have hf0011 : PaperLib.Analysis.PDE.fourthGrad uE v₀ 0 0 1 1 =
      iteratedDeriv (2 : ℕ) (fun ξ ↦ iteratedDeriv (2 : ℕ) (fun η ↦ u (ξ, η)) y) x := by
    rw [PaperLib.Analysis.PDE.fourthGrad_apply, h3011,
      partialDeriv_zero_comp_ofEuclid2 (huXYY.differentiable one_ne_zero),
      iteratedDeriv_two_two_eq_partialXXYY x y]; rfl
  have hcomm10 : PaperLib.Analysis.PDE.partialDeriv 1 (PaperLib.Analysis.PDE.partialDeriv 0 uE) =
      PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 1 uE) :=
    funext fun v ↦
      PaperLib.Analysis.PDE.partialDeriv_comm (huE.contDiffAt.of_le (by norm_num)) 1 0
  have hf1100 : PaperLib.Analysis.PDE.fourthGrad uE v₀ 1 1 0 0 =
      PaperLib.Analysis.PDE.fourthGrad uE v₀ 0 0 1 1 := by
    simp only [PaperLib.Analysis.PDE.fourthGrad_apply]
    have hstep1 : PaperLib.Analysis.PDE.partialDeriv 1 (PaperLib.Analysis.PDE.partialDeriv 0
        (PaperLib.Analysis.PDE.partialDeriv 0 uE)) =
        PaperLib.Analysis.PDE.partialDeriv 0
          (PaperLib.Analysis.PDE.partialDeriv 1 (PaperLib.Analysis.PDE.partialDeriv 0 uE)) :=
      funext fun v ↦ PaperLib.Analysis.PDE.partialDeriv_comm
        ((PaperLib.Analysis.PDE.ContDiffAt.partialDeriv
          huE.contDiffAt (m := 3) (by norm_num) 0).of_le (by norm_num)) 1 0
    have hstep1b : PaperLib.Analysis.PDE.partialDeriv 1 (PaperLib.Analysis.PDE.partialDeriv 0
        (PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 1 uE))) =
        PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 1
          (PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 1 uE))) :=
      funext fun v ↦ PaperLib.Analysis.PDE.partialDeriv_comm
        (PaperLib.Analysis.PDE.ContDiffAt.partialDeriv
          (PaperLib.Analysis.PDE.ContDiffAt.partialDeriv
            huE.contDiffAt (m := 3) (by norm_num) 1)
          (m := 2) (by norm_num) 0) 1 0
    have hstep2 : PaperLib.Analysis.PDE.partialDeriv 1 (PaperLib.Analysis.PDE.partialDeriv 0
        (PaperLib.Analysis.PDE.partialDeriv 1 uE)) =
        PaperLib.Analysis.PDE.partialDeriv 0
          (PaperLib.Analysis.PDE.partialDeriv 1 (PaperLib.Analysis.PDE.partialDeriv 1 uE)) :=
      funext fun v ↦ PaperLib.Analysis.PDE.partialDeriv_comm
        ((PaperLib.Analysis.PDE.ContDiffAt.partialDeriv
          huE.contDiffAt (m := 3) (by norm_num) 1).of_le (by norm_num)) 1 0
    rw [hstep1, hcomm10, hstep1b, hstep2]
  rw [biharmonic2D_apply, hf1100, hf0000, hf1111, hf0011]; ring

private lemma biharmonic2D_zcsOmega2D [Fintype ιp] [Fintype ιx]
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 4 (f (p i'))) :
    biharmonic2D (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • biharmonic2D (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [biharmonic2D_apply]
  have hxxxx : iteratedDeriv (4 : ℕ) (fun ξ ↦ zcsOmega2D f p x y a ξ 0) 0 =
      ∑ ij : ιp × ιx, a ij * iteratedDeriv (4 : ℕ) (fun ξ ↦ f (p ij.1) (ξ, y ij.2)) (x ij.2) := by
    simp_rw [zcsOmega2D_apply, add_zero, smul_eq_mul]; rw [iteratedDeriv_fun_sum]
    · exact Finset.sum_congr rfl fun ij _ ↦ by
        rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_add 4
          (fun ξ ↦ f (p ij.1) (ξ, y ij.2)) (x ij.2)) 0, add_zero]
    · exact fun ij _ ↦ (((hdiff ij.1).comp ((contDiff_const.add contDiff_id).prodMk
        contDiff_const)).const_smul (a ij)).contDiffAt
  have hyyyy : iteratedDeriv (4 : ℕ) (fun η ↦ zcsOmega2D f p x y a 0 η) 0 =
      ∑ ij : ιp × ιx, a ij * iteratedDeriv (4 : ℕ) (fun η ↦ f (p ij.1) (x ij.2, η)) (y ij.2) := by
    simp_rw [zcsOmega2D_apply, add_zero, smul_eq_mul]; rw [iteratedDeriv_fun_sum]
    · exact Finset.sum_congr rfl fun ij _ ↦ by
        rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_add 4
          (fun η ↦ f (p ij.1) (x ij.2, η)) (y ij.2)) 0, add_zero]
    · exact fun ij _ ↦ (((hdiff ij.1).comp (contDiff_const.prodMk
        (contDiff_const.add contDiff_id))).const_smul (a ij)).contDiffAt
  have hinner : ∀ ξ : ℝ, iteratedDeriv (2 : ℕ) (fun η ↦ zcsOmega2D f p x y a ξ η) 0 =
      ∑ ij : ιp × ιx,
        a ij * iteratedDeriv (2 : ℕ) (fun η ↦ f (p ij.1) (x ij.2 + ξ, η)) (y ij.2) := by
    intro ξ; simp_rw [zcsOmega2D_apply, smul_eq_mul]; rw [iteratedDeriv_fun_sum]
    · exact Finset.sum_congr rfl fun ij _ ↦ by
        rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_add 2
          (fun η ↦ f (p ij.1) (x ij.2 + ξ, η)) (y ij.2)) 0, add_zero]
    · exact fun ij _ ↦ ((((hdiff ij.1).of_le (by norm_num)).comp (contDiff_const.prodMk
        (contDiff_const.add contDiff_id))).const_smul (a ij)).contDiffAt
  have hreg_yy : ∀ i', ContDiff ℝ 2
      (fun p' : ℝ × ℝ ↦ iteratedDeriv (2 : ℕ) (fun η ↦ f (p i') (p'.1, η)) p'.2) := by
    intro i'
    have hfun : (fun p' : ℝ × ℝ ↦ iteratedDeriv (2 : ℕ) (fun η ↦ f (p i') (p'.1, η)) p'.2) =
        fun p' ↦ partialY (fun q ↦ partialY (f (p i')) q.1 q.2) p'.1 p'.2 := by
      ext ⟨ξ, η⟩
      rw [partialY_apply, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      simp_rw [partialY_apply]
    rw [hfun]
    have h1 : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ partialY (f (p i')) q.1 q.2) :=
      contDiff_partialY_uncurry (m := 3) (hdiff i') (by norm_num)
    exact contDiff_partialY_uncurry (m := 2) h1 (by norm_num)
  have hxxyy : iteratedDeriv (2 : ℕ) (fun ξ ↦ iteratedDeriv (2 : ℕ)
      (fun η ↦ zcsOmega2D f p x y a ξ η) 0) 0 =
      ∑ ij : ιp × ιx, a ij * iteratedDeriv (2 : ℕ) (fun ξ ↦
        iteratedDeriv (2 : ℕ) (fun η ↦ f (p ij.1) (ξ, η)) (y ij.2)) (x ij.2) := by
    simp_rw [hinner]; rw [iteratedDeriv_fun_sum]
    · exact Finset.sum_congr rfl fun ij _ ↦ by
        rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_add 2
          (fun ξ ↦ iteratedDeriv (2 : ℕ) (fun η ↦ f (p ij.1) (ξ, η)) (y ij.2)) (x ij.2)) 0,
          add_zero]
    · exact fun ij _ ↦ (((hreg_yy ij.1).comp ((contDiff_const.add contDiff_id).prodMk
        contDiff_const)).const_smul (a ij)).contDiffAt
  rw [hxxxx, hxxyy, hyyyy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [biharmonic2D_apply, smul_eq_mul]; ring

/-- Fourth-order ZCS recovery of `biharmonic2D` (Section 3.2, Eq. 18). -/
theorem zcs2D_biharmonic [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 4 (f (p i'))) :
    deriv (fun τ : ℝ ↦ biharmonic2D (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2) 0 0) (a (i, j)) =
      biharmonic2D (f (p i)) (x j) (y j) :=
  (zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ biharmonic2D u 0 0) biharmonic2D
    (fun a' ↦ biharmonic2D_zcsOmega2D f p x y a' hdiff) (a (i, j))).deriv

/-- Bi-trigonometric source term `q(x, y)` for the Kirchhoff–Love plate benchmark
(Section 3.2, Eq. 19). -/
noncomputable def kirchhoffSource (c : ℕ → ℕ → ℝ) (R S : ℕ) (x y : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
    c r s * Real.sin ((r : ℝ) * Real.pi * x) * Real.sin ((s : ℝ) * Real.pi * y)

@[simp]
lemma kirchhoffSource_apply (c : ℕ → ℕ → ℝ) (R S : ℕ) (x y : ℝ) :
    kirchhoffSource c R S x y = ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
      c r s * Real.sin ((r : ℝ) * Real.pi * x) * Real.sin ((s : ℝ) * Real.pi * y) := by rfl

lemma kirchhoffSource_def (c : ℕ → ℕ → ℝ) (R S : ℕ) :
    kirchhoffSource c R S = fun x y ↦ ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
      c r s * Real.sin ((r : ℝ) * Real.pi * x) * Real.sin ((s : ℝ) * Real.pi * y) := by rfl

/-- Navier analytical deflection `u(x, y)` for the simply supported square Kirchhoff–Love plate
(Section 3.2, Eqs. 18–19). -/
noncomputable def kirchhoffExactSol (D : ℝ) (c : ℕ → ℕ → ℝ) (R S : ℕ) (xy : ℝ × ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
    (c r s / (D * (((r : ℝ) * Real.pi) ^ 2 + ((s : ℝ) * Real.pi) ^ 2) ^ 2)) *
      Real.sin ((r : ℝ) * Real.pi * xy.1) * Real.sin ((s : ℝ) * Real.pi * xy.2)

@[simp]
lemma kirchhoffExactSol_apply (D : ℝ) (c : ℕ → ℕ → ℝ) (R S : ℕ) (xy : ℝ × ℝ) :
    kirchhoffExactSol D c R S xy = ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
      (c r s / (D * (((r : ℝ) * Real.pi) ^ 2 + ((s : ℝ) * Real.pi) ^ 2) ^ 2)) *
        Real.sin ((r : ℝ) * Real.pi * xy.1) * Real.sin ((s : ℝ) * Real.pi * xy.2) := by rfl

lemma kirchhoffExactSol_def (D : ℝ) (c : ℕ → ℕ → ℝ) (R S : ℕ) :
    kirchhoffExactSol D c R S = fun xy : ℝ × ℝ ↦
      ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
        (c r s / (D * (((r : ℝ) * Real.pi) ^ 2 + ((s : ℝ) * Real.pi) ^ 2) ^ 2)) *
          Real.sin ((r : ℝ) * Real.pi * xy.1) * Real.sin ((s : ℝ) * Real.pi * xy.2) := by rfl

/-- Smoothness (`C^∞`) of the Navier analytical plate deflection. -/
theorem contDiff_kirchhoffExactSol (D : ℝ) (c : ℕ → ℕ → ℝ) (R S : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (kirchhoffExactSol D c R S) := by
  rw [kirchhoffExactSol_def]
  exact ContDiff.sum fun r _ ↦ ContDiff.sum fun s _ ↦
    (contDiff_const.mul (contDiff_const.mul contDiff_fst).sin).mul
      (contDiff_const.mul contDiff_snd).sin

private lemma iteratedDeriv_two_sin_mul (α t : ℝ) :
    iteratedDeriv (2 : ℕ) (fun ξ ↦ Real.sin (α * ξ)) t = -(α ^ 2 * Real.sin (α * t)) := by
  rw [congrFun (iteratedDeriv_comp_const_mul (n := 2) Real.contDiff_sin α) t,
    show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_sin 1]
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.one_apply, pow_one, neg_mul, one_mul]; ring

private lemma iteratedDeriv_four_sin_mul (α t : ℝ) :
    iteratedDeriv (4 : ℕ) (fun ξ ↦ Real.sin (α * ξ)) t = α ^ 4 * Real.sin (α * t) := by
  rw [congrFun (iteratedDeriv_comp_const_mul (n := 4) Real.contDiff_sin α) t,
    show (4 : ℕ) = 2 * 2 from rfl, Real.iteratedDeriv_even_sin 2]; simp

private lemma iteratedDeriv_sin_double_sum (n : ℕ) (B γ : ℕ → ℕ → ℝ) (R S : ℕ) (t : ℝ) :
    iteratedDeriv n (fun ξ : ℝ ↦ ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
      B r s * Real.sin (γ r s * ξ)) t =
      ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
        B r s * iteratedDeriv n (fun ξ ↦ Real.sin (γ r s * ξ)) t := by
  rw [iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iteratedDeriv_fun_sum]
    · exact Finset.sum_congr rfl fun s _ ↦ iteratedDeriv_const_mul_field (B r s) _
    · exact fun s _ ↦ (contDiff_const.mul (contDiff_const.mul contDiff_id).sin).contDiffAt
  · exact fun r _ ↦ (ContDiff.sum fun s _ ↦
      contDiff_const.mul (contDiff_const.mul contDiff_id).sin).contDiffAt

/-- The Navier bi-trigonometric deflection satisfies the fourth-order Germain–Lagrange PDE
`∂⁴u/∂x⁴ + 2 ∂⁴u/(∂x²∂y²) + ∂⁴u/∂y⁴ = q / D` everywhere (Section 3.2, Eq. 18). -/
theorem kirchhoffExactSol_eq_source_div {D : ℝ} (hD : 0 < D) (c : ℕ → ℕ → ℝ) (R S : ℕ)
    (x y : ℝ) :
    biharmonic2D (kirchhoffExactSol D c R S) x y = kirchhoffSource c R S x y / D := by
  rw [biharmonic2D_apply, kirchhoffSource_apply]
  let A : ℕ → ℕ → ℝ := fun r s ↦
    c r s / (D * (((r : ℝ) * Real.pi) ^ 2 + ((s : ℝ) * Real.pi) ^ 2) ^ 2)
  have hsolX : (fun ξ ↦ kirchhoffExactSol D c R S (ξ, y)) = fun ξ ↦
      ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
        (A r s * Real.sin ((s : ℝ) * Real.pi * y)) * Real.sin ((r : ℝ) * Real.pi * ξ) := by
    ext ξ; rw [kirchhoffExactSol_apply]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by dsimp [A]; ring
  have hsolY : ∀ x', (fun η ↦ kirchhoffExactSol D c R S (x', η)) = fun η ↦
      ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
        (A r s * Real.sin ((r : ℝ) * Real.pi * x')) * Real.sin ((s : ℝ) * Real.pi * η) :=
    fun x' ↦ funext fun η ↦ kirchhoffExactSol_apply D c R S (x', η)
  have hxxxx : iteratedDeriv (4 : ℕ) (fun ξ ↦ kirchhoffExactSol D c R S (ξ, y)) x =
      ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S, A r s * ((r : ℝ) * Real.pi) ^ 4 *
        Real.sin ((r : ℝ) * Real.pi * x) * Real.sin ((s : ℝ) * Real.pi * y) := by
    rw [hsolX, iteratedDeriv_sin_double_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [iteratedDeriv_four_sin_mul]; ring
  have hyyyy : iteratedDeriv (4 : ℕ) (fun η ↦ kirchhoffExactSol D c R S (x, η)) y =
      ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S, A r s * ((s : ℝ) * Real.pi) ^ 4 *
        Real.sin ((r : ℝ) * Real.pi * x) * Real.sin ((s : ℝ) * Real.pi * y) := by
    rw [hsolY x, iteratedDeriv_sin_double_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [iteratedDeriv_four_sin_mul]; ring
  have hyy_fn : (fun ξ ↦ iteratedDeriv (2 : ℕ) (fun η ↦ kirchhoffExactSol D c R S (ξ, η)) y) =
      fun ξ ↦ ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S,
        (-(A r s * ((s : ℝ) * Real.pi) ^ 2 * Real.sin ((s : ℝ) * Real.pi * y))) *
          Real.sin ((r : ℝ) * Real.pi * ξ) := by
    ext ξ; rw [hsolY ξ, iteratedDeriv_sin_double_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [iteratedDeriv_two_sin_mul]; ring
  have hxxyy : iteratedDeriv (2 : ℕ)
      (fun ξ ↦ iteratedDeriv (2 : ℕ) (fun η ↦ kirchhoffExactSol D c R S (ξ, η)) y) x =
      ∑ r ∈ Finset.Icc 1 R, ∑ s ∈ Finset.Icc 1 S, A r s * ((r : ℝ) * Real.pi) ^ 2 *
        ((s : ℝ) * Real.pi) ^ 2 * Real.sin ((r : ℝ) * Real.pi * x) *
          Real.sin ((s : ℝ) * Real.pi * y) := by
    rw [hyy_fn, iteratedDeriv_sin_double_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [iteratedDeriv_two_sin_mul]; ring
  rw [hxxxx, hxxyy, hyyyy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hrpos : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hspos : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
  have h1 : 0 < (r : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have h2 : 0 < (s : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
  have hden : D * (((r : ℝ) * Real.pi) ^ 2 + ((s : ℝ) * Real.pi) ^ 2) ^ 2 ≠ 0 :=
    (mul_pos hD (pow_pos (by positivity) 2)).ne'
  dsimp only [A]; field_simp [hD.ne', hden]; ring

/-- Homogeneous bottom boundary condition `u(x, 0) = 0` for `kirchhoffExactSol`. -/
theorem kirchhoffExactSol_bc_bottom (D : ℝ) (c : ℕ → ℕ → ℝ) (R S : ℕ) (x : ℝ) :
    kirchhoffExactSol D c R S (x, 0) = 0 := by simp [kirchhoffExactSol_apply]

/-- Homogeneous top boundary condition `u(x, 1) = 0` for `kirchhoffExactSol`. -/
theorem kirchhoffExactSol_bc_top (D : ℝ) (c : ℕ → ℕ → ℝ) (R S : ℕ) (x : ℝ) :
    kirchhoffExactSol D c R S (x, 1) = 0 := by
  simp [kirchhoffExactSol_apply, Real.sin_nat_mul_pi]

/-- Homogeneous left boundary condition `u(0, y) = 0` for `kirchhoffExactSol`. -/
theorem kirchhoffExactSol_bc_left (D : ℝ) (c : ℕ → ℕ → ℝ) (R S : ℕ) (y : ℝ) :
    kirchhoffExactSol D c R S (0, y) = 0 := by simp [kirchhoffExactSol_apply]

/-- Homogeneous right boundary condition `u(1, y) = 0` for `kirchhoffExactSol`. -/
theorem kirchhoffExactSol_bc_right (D : ℝ) (c : ℕ → ℕ → ℝ) (R S : ℕ) (y : ℝ) :
    kirchhoffExactSol D c R S (1, y) = 0 := by
  simp [kirchhoffExactSol_apply, Real.sin_nat_mul_pi]

/-- Concrete non-vacuity check on the Kirchhoff–Love plate (`D = 0.01`, `R = S = 1`, `c = 1`). -/
theorem kirchhoffExactSol_nondegenerate_example :
    kirchhoffExactSol (1 / 100 : ℝ) (fun _ _ ↦ 1) 1 1 (1 / 2, 1 / 2) ≠ 0 ∧
    biharmonic2D (kirchhoffExactSol (1 / 100 : ℝ) (fun _ _ ↦ 1) 1 1) (1 / 2) (1 / 2) = 100 := by
  have hsin : Real.sin (Real.pi * 2⁻¹) = 1 := by
    rw [← one_div, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hval : kirchhoffExactSol (1 / 100 : ℝ) (fun _ _ ↦ 1) 1 1 (1 / 2, 1 / 2) =
      1 / ((1 / 100 : ℝ) * (Real.pi ^ 2 + Real.pi ^ 2) ^ 2) := by
    simp [kirchhoffExactSol_apply, hsin]
  refine ⟨by rw [hval]; have := Real.pi_pos; positivity, ?_⟩
  rw [kirchhoffExactSol_eq_source_div (by norm_num)]; simp [kirchhoffSource_apply, hsin]

/-- ZCS fourth-order biharmonic evaluation applied to `kirchhoffExactSol` recovers `q / D` at
`(x_j, y_j)` (Section 3.2, Eqs. 18–19). -/
theorem zcs2D_kirchhoffExactSol_eq_source_div [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] {D : ℝ} (hD : 0 < D)
    (c : ιp → ℕ → ℕ → ℝ) (R S : ℕ) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) :
    deriv (fun τ : ℝ ↦ biharmonic2D (fun z : ℝ × ℝ ↦
        zcsOmega2D (fun i' ↦ kirchhoffExactSol D (c i') R S)
          id x y (Function.update a (i, j) τ) z.1 z.2) 0 0) (a (i, j)) =
      kirchhoffSource (c i) R S (x j) (y j) / D := by
  rw [zcs2D_biharmonic (fun i' ↦ kirchhoffExactSol D (c i') R S) id x y a i j
    fun i' ↦ contDiff_kirchhoffExactSol D (c i') R S]
  exact kirchhoffExactSol_eq_source_div hD (c i) R S (x j) (y j)

end KirchhoffLovePlate

section StokesSystem

variable {ιp ιx : Type*} {P : Type*}

/-- Horizontal momentum residual `μ (u_{xx} + u_{yy}) - p_x` of the 2-D incompressible Stokes
system for a vector field `(u, v, p) : ℝ × ℝ → ℝ × ℝ × ℝ` (`\label{eq:stokes}`, Eq. 20). -/
noncomputable def stokesMomentumX (μ : ℝ) (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) (x y : ℝ) : ℝ :=
  μ * (partialXX (fun z ↦ (uvp z).1) x y + partialYY (fun z ↦ (uvp z).1) x y) -
    partialX (fun z ↦ (uvp z).2.2) x y

@[simp]
lemma stokesMomentumX_apply (μ : ℝ) (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) (x y : ℝ) :
    stokesMomentumX μ uvp x y =
      μ * (partialXX (fun z ↦ (uvp z).1) x y + partialYY (fun z ↦ (uvp z).1) x y) -
        partialX (fun z ↦ (uvp z).2.2) x y := by rfl

lemma stokesMomentumX_def (μ : ℝ) (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) :
    stokesMomentumX μ uvp = fun x y ↦
      μ * (partialXX (fun z ↦ (uvp z).1) x y + partialYY (fun z ↦ (uvp z).1) x y) -
        partialX (fun z ↦ (uvp z).2.2) x y := by rfl

/-- Vertical momentum residual `μ (v_{xx} + v_{yy}) - p_y` of the 2-D incompressible Stokes
system for a vector field `(u, v, p) : ℝ × ℝ → ℝ × ℝ × ℝ` (`\label{eq:stokes}`, Eq. 20). -/
noncomputable def stokesMomentumY (μ : ℝ) (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) (x y : ℝ) : ℝ :=
  μ * (partialXX (fun z ↦ (uvp z).2.1) x y + partialYY (fun z ↦ (uvp z).2.1) x y) -
    partialY (fun z ↦ (uvp z).2.2) x y

@[simp]
lemma stokesMomentumY_apply (μ : ℝ) (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) (x y : ℝ) :
    stokesMomentumY μ uvp x y =
      μ * (partialXX (fun z ↦ (uvp z).2.1) x y + partialYY (fun z ↦ (uvp z).2.1) x y) -
        partialY (fun z ↦ (uvp z).2.2) x y := by rfl

lemma stokesMomentumY_def (μ : ℝ) (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) :
    stokesMomentumY μ uvp = fun x y ↦
      μ * (partialXX (fun z ↦ (uvp z).2.1) x y + partialYY (fun z ↦ (uvp z).2.1) x y) -
        partialY (fun z ↦ (uvp z).2.2) x y := by rfl

/-- Incompressibility (continuity) residual `u_x + v_y` of the 2-D Stokes system for a vector
field `(u, v, p) : ℝ × ℝ → ℝ × ℝ × ℝ` (`\label{eq:stokes}`, Eq. 20). -/
noncomputable def stokesContinuity (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) (x y : ℝ) : ℝ :=
  partialX (fun z ↦ (uvp z).1) x y + partialY (fun z ↦ (uvp z).2.1) x y

@[simp]
lemma stokesContinuity_apply (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) (x y : ℝ) :
    stokesContinuity uvp x y =
      partialX (fun z ↦ (uvp z).1) x y + partialY (fun z ↦ (uvp z).2.1) x y := by rfl

lemma stokesContinuity_def (uvp : ℝ × ℝ → ℝ × ℝ × ℝ) :
    stokesContinuity uvp = fun x y ↦
      partialX (fun z ↦ (uvp z).1) x y + partialY (fun z ↦ (uvp z).2.1) x y := by rfl

private lemma partialX_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {u : ℝ × ℝ → F} (hu : Differentiable ℝ u) (x y : ℝ) :
    partialX (fun z ↦ L (u z)) x y = L (partialX u x y) := by
  rw [partialX_apply, partialX_apply]
  have hd : DifferentiableAt ℝ (fun ξ ↦ u (ξ, y)) x :=
    (hu (x, y)).comp x ((differentiableAt_id).prodMk (differentiableAt_const y))
  exact (L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

private lemma partialY_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {u : ℝ × ℝ → F} (hu : Differentiable ℝ u) (x y : ℝ) :
    partialY (fun z ↦ L (u z)) x y = L (partialY u x y) := by
  rw [partialY_apply, partialY_apply]
  have hd : DifferentiableAt ℝ (fun η ↦ u (x, η)) y :=
    (hu (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)
  exact (L.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt).deriv

private lemma partialXX_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) (x y : ℝ) :
    partialXX (fun z ↦ L (u z)) x y = L (partialXX u x y) := by
  rw [partialXX_apply, partialXX_apply]
  have h1 : deriv (fun ξ ↦ L (u (ξ, y))) = fun ξ ↦ L (deriv (fun ξ' ↦ u (ξ', y)) ξ) :=
    funext fun ξ ↦ by
      have hd : DifferentiableAt ℝ (fun ξ' ↦ u (ξ', y)) ξ :=
        ((hu.differentiable (by norm_num)) (ξ, y)).comp ξ
          (differentiableAt_id.prodMk (differentiableAt_const y))
      exact (L.hasFDerivAt.comp_hasDerivAt ξ hd.hasDerivAt).deriv
  have hd2 : DifferentiableAt ℝ (fun ξ ↦ deriv (fun ξ' ↦ u (ξ', y)) ξ) x := by
    have hcd : ContDiff ℝ 1 (fun ξ ↦ partialX u ξ y) := contDiff_partialX_slice hu
    simpa only [partialX_apply] using hcd.differentiable one_ne_zero x
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1,
    iteratedDeriv_succ, iteratedDeriv_one]
  exact (L.hasFDerivAt.comp_hasDerivAt x hd2.hasDerivAt).deriv
where
  contDiff_partialX_slice {w : ℝ × ℝ → F} (hw : ContDiff ℝ 2 w) :
      ContDiff ℝ 1 (fun ξ ↦ partialX w ξ y) := by
    have hd := hw.differentiable (by norm_num)
    have hfun : (fun ξ ↦ partialX w ξ y) = fun ξ ↦ fderiv ℝ w (ξ, y) (1, 0) :=
      funext fun ξ ↦ by
        rw [partialX_apply]
        have hslice : HasDerivAt (fun ξ' : ℝ ↦ (ξ', y)) ((1 : ℝ), (0 : ℝ)) ξ :=
          (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ y)
        exact ((hd (ξ, y)).hasFDerivAt.comp_hasDerivAt ξ hslice).deriv
    rw [hfun]
    exact ((hw.fderiv_right le_rfl).clm_apply contDiff_const).comp
      (contDiff_id.prodMk contDiff_const)

private lemma partialYY_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) (x y : ℝ) :
    partialYY (fun z ↦ L (u z)) x y = L (partialYY u x y) := by
  rw [partialYY_apply, partialYY_apply]
  have h1 : deriv (fun η ↦ L (u (x, η))) = fun η ↦ L (deriv (fun η' ↦ u (x, η')) η) :=
    funext fun η ↦ by
      have hd : DifferentiableAt ℝ (fun η' ↦ u (x, η')) η :=
        ((hu.differentiable (by norm_num)) (x, η)).comp η
          ((differentiableAt_const x).prodMk differentiableAt_id)
      exact (L.hasFDerivAt.comp_hasDerivAt η hd.hasDerivAt).deriv
  have hd2 : DifferentiableAt ℝ (fun η ↦ deriv (fun η' ↦ u (x, η')) η) y := by
    have hcd : ContDiff ℝ 1 (fun η ↦ partialY u x η) := contDiff_partialY_slice hu
    simpa only [partialY_apply] using hcd.differentiable one_ne_zero y
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1,
    iteratedDeriv_succ, iteratedDeriv_one]
  exact (L.hasFDerivAt.comp_hasDerivAt y hd2.hasDerivAt).deriv
where
  contDiff_partialY_slice {w : ℝ × ℝ → F} (hw : ContDiff ℝ 2 w) :
      ContDiff ℝ 1 (fun η ↦ partialY w x η) := by
    have hd := hw.differentiable (by norm_num)
    have hfun : (fun η ↦ partialY w x η) = fun η ↦ fderiv ℝ w (x, η) (0, 1) :=
      funext fun η ↦ by
        rw [partialY_apply]
        have hslice : HasDerivAt (fun η' : ℝ ↦ (x, η')) ((0 : ℝ), (1 : ℝ)) η :=
          (hasDerivAt_const η x).prodMk (hasDerivAt_id η)
        exact ((hd (x, η)).hasFDerivAt.comp_hasDerivAt η hslice).deriv
    rw [hfun]
    exact ((hw.fderiv_right le_rfl).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)

private noncomputable def clmU : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private noncomputable def clmV : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private noncomputable def clmP : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Simultaneous vector-valued ZCS evaluation of the 2-D incompressible Stokes system
(`stokesMomentumX`, `stokesMomentumY`, `stokesContinuity`) from a single vector-valued
scalarized root `zcsOmega2D f p x y` (`\label{eq:stokes}`, Eq. 20). -/
theorem zcs2D_stokesSystem [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (μ : ℝ) (f : P → ℝ × ℝ → ℝ × ℝ × ℝ) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    let ω : ℝ → ℝ × ℝ → ℝ × ℝ × ℝ := fun τ z ↦
      zcsOmega2D f p x y (Function.update a (i, j) τ) z.1 z.2
    deriv (fun τ : ℝ ↦
      (μ * ((partialXX (ω τ) 0 0).1 + (partialYY (ω τ) 0 0).1) -
          (partialX (ω τ) 0 0).2.2,
       μ * ((partialXX (ω τ) 0 0).2.1 + (partialYY (ω τ) 0 0).2.1) -
          (partialY (ω τ) 0 0).2.2,
       (partialX (ω τ) 0 0).1 + (partialY (ω τ) 0 0).2.1)) (a (i, j)) =
      (stokesMomentumX μ (f (p i)) (x j) (y j),
       stokesMomentumY μ (f (p i)) (x j) (y j),
       stokesContinuity (f (p i)) (x j) (y j)) := by
  intro ω
  have h1 : ∀ i', ContDiff ℝ 1 (f (p i')) := fun i' ↦ (hdiff i').of_le one_le_two
  have hX_vec : ∀ τ, HasDerivAt (fun s ↦ partialX (ω s) 0 0)
      (partialX (f (p i)) (x j) (y j)) τ := fun τ ↦
    zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialX u 0 0) partialX
      (fun a' ↦ by
        rw [partialX_apply]; simp_rw [zcsOmega2D_apply, add_zero]
        rw [deriv_fun_sum]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          have hd : DifferentiableAt ℝ (fun ξ ↦ f (p ij.1) (x ij.2 + ξ, y ij.2)) 0 :=
            (((h1 ij.1).differentiable one_ne_zero) (x ij.2 + 0, y ij.2)).comp 0
              (((differentiableAt_const (x ij.2)).add differentiableAt_id).prodMk
                (differentiableAt_const (y ij.2)))
          rw [deriv_fun_const_smul (a' ij) hd,
            deriv_comp_const_add (fun ξ ↦ f (p ij.1) (ξ, y ij.2)) (x ij.2) 0,
            add_zero, partialX_apply]
        · intro ij _
          have hd : DifferentiableAt ℝ (fun ξ ↦ f (p ij.1) (x ij.2 + ξ, y ij.2)) 0 :=
            (((h1 ij.1).differentiable one_ne_zero) (x ij.2 + 0, y ij.2)).comp 0
              (((differentiableAt_const (x ij.2)).add differentiableAt_id).prodMk
                (differentiableAt_const (y ij.2)))
          exact hd.const_smul (a' ij)) τ
  have hY_vec : ∀ τ, HasDerivAt (fun s ↦ partialY (ω s) 0 0)
      (partialY (f (p i)) (x j) (y j)) τ := fun τ ↦
    zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialY u 0 0) partialY
      (fun a' ↦ by
        rw [partialY_apply]; simp_rw [zcsOmega2D_apply, add_zero]
        rw [deriv_fun_sum]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          have hd : DifferentiableAt ℝ (fun η ↦ f (p ij.1) (x ij.2, y ij.2 + η)) 0 :=
            (((h1 ij.1).differentiable one_ne_zero) (x ij.2, y ij.2 + 0)).comp 0
              ((differentiableAt_const (x ij.2)).prodMk
                ((differentiableAt_const (y ij.2)).add differentiableAt_id))
          rw [deriv_fun_const_smul (a' ij) hd,
            deriv_comp_const_add (fun η ↦ f (p ij.1) (x ij.2, η)) (y ij.2) 0,
            add_zero, partialY_apply]
        · intro ij _
          have hd : DifferentiableAt ℝ (fun η ↦ f (p ij.1) (x ij.2, y ij.2 + η)) 0 :=
            (((h1 ij.1).differentiable one_ne_zero) (x ij.2, y ij.2 + 0)).comp 0
              ((differentiableAt_const (x ij.2)).prodMk
                ((differentiableAt_const (y ij.2)).add differentiableAt_id))
          exact hd.const_smul (a' ij)) τ
  have hXX_vec : ∀ τ, HasDerivAt (fun s ↦ partialXX (ω s) 0 0)
      (partialXX (f (p i)) (x j) (y j)) τ := fun τ ↦
    zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialXX u 0 0) partialXX
      (fun a' ↦ by
        rw [partialXX_apply]; simp_rw [zcsOmega2D_apply, add_zero]; rw [iteratedDeriv_fun_sum]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [iteratedDeriv_fun_const_smul_field, congrFun (iteratedDeriv_comp_const_add 2
            (fun ξ ↦ f (p ij.1) (ξ, y ij.2)) (x ij.2)) 0, add_zero, partialXX_apply]
        · exact fun ij _ ↦ (((hdiff ij.1).comp ((contDiff_const.add contDiff_id).prodMk
            contDiff_const)).const_smul (a' ij)).contDiffAt) τ
  have hYY_vec : ∀ τ, HasDerivAt (fun s ↦ partialYY (ω s) 0 0)
      (partialYY (f (p i)) (x j) (y j)) τ := fun τ ↦
    zcs2D_op_hasDerivAt' f p x y a i j (fun u ↦ partialYY u 0 0) partialYY
      (fun a' ↦ by
        rw [partialYY_apply]; simp_rw [zcsOmega2D_apply, add_zero]; rw [iteratedDeriv_fun_sum]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [iteratedDeriv_fun_const_smul_field, congrFun (iteratedDeriv_comp_const_add 2
            (fun η ↦ f (p ij.1) (x ij.2, η)) (y ij.2)) 0, add_zero, partialYY_apply]
        · exact fun ij _ ↦ (((hdiff ij.1).comp (contDiff_const.prodMk
            (contDiff_const.add contDiff_id))).const_smul (a' ij)).contDiffAt) τ
  have hfi_diff : Differentiable ℝ (f (p i)) := (hdiff i).differentiable (by norm_num)
  have hXu := clmU.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hX_vec (a (i, j)))
  have hXv := clmV.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hX_vec (a (i, j)))
  have hXp := clmP.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hX_vec (a (i, j)))
  have hYv := clmV.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hY_vec (a (i, j)))
  have hYp := clmP.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hY_vec (a (i, j)))
  have hXXu := clmU.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hXX_vec (a (i, j)))
  have hXXv := clmV.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hXX_vec (a (i, j)))
  have hYYu := clmU.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hYY_vec (a (i, j)))
  have hYYv := clmV.hasFDerivAt.comp_hasDerivAt (a (i, j)) (hYY_vec (a (i, j)))
  have hmomX := ((hXXu.add hYYu).const_mul μ).sub hXp
  have hmomY := ((hXXv.add hYYv).const_mul μ).sub hYp
  have hcont := hXu.add hYv
  have hall : HasDerivAt (fun τ : ℝ ↦
      (μ * ((partialXX (ω τ) 0 0).1 + (partialYY (ω τ) 0 0).1) -
          (partialX (ω τ) 0 0).2.2,
       μ * ((partialXX (ω τ) 0 0).2.1 + (partialYY (ω τ) 0 0).2.1) -
          (partialY (ω τ) 0 0).2.2,
       (partialX (ω τ) 0 0).1 + (partialY (ω τ) 0 0).2.1))
      (μ * (clmU (partialXX (f (p i)) (x j) (y j)) + clmU (partialYY (f (p i)) (x j) (y j))) -
          clmP (partialX (f (p i)) (x j) (y j)),
       μ * (clmV (partialXX (f (p i)) (x j) (y j)) + clmV (partialYY (f (p i)) (x j) (y j))) -
          clmP (partialY (f (p i)) (x j) (y j)),
       clmU (partialX (f (p i)) (x j) (y j)) + clmV (partialY (f (p i)) (x j) (y j)))
      (a (i, j)) := hmomX.prodMk (hmomY.prodMk hcont)
  rw [hall.deriv, stokesMomentumX_apply, stokesMomentumY_apply, stokesContinuity_apply,
    ← partialX_clm_comp clmU hfi_diff, ← partialX_clm_comp clmP hfi_diff,
    ← partialY_clm_comp clmV hfi_diff, ← partialY_clm_comp clmP hfi_diff,
    ← partialXX_clm_comp clmU (hdiff i), ← partialXX_clm_comp clmV (hdiff i),
    ← partialYY_clm_comp clmU (hdiff i), ← partialYY_clm_comp clmV (hdiff i)]
  rfl

end StokesSystem

end Papers.arxiv_2311_00860

end
