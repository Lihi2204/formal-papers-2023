module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Zelig, Shai Dekel, "Numerical Methods
   For PDEs Over Manifolds Using Spectral Physics Informed Neural Networks", arXiv:2302.05322
   (v1), https://arxiv.org/abs/2302.05322. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.TorusMultiplier
public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.TanhApproximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.TanhFunctionApprox
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2302_05322.HeatTimeStepping
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Spectral PINN Reconstruction Block, Periodic Sobolev Truncation, and End-to-End Heat Bounds

Formalization of the 1D heat-equation spectral reconstruction block, periodic Sobolev truncation
error, end-to-end spectral PINN approximation, and training losses from Yuval Zelig and Shai
Dekel, *Numerical Methods For PDEs Over Manifolds Using Spectral Physics Informed Neural Networks*
(`arXiv:2302.05322v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Exact reconstruction operator & approximation**: `heatReconstructOp`, `heatReconstructOp_def`,
  `heatReconstructOp_apply`, `abs_heatReconstructOp_sub_le`, `abs_heatReconstructOp_sub_x_le`,
  `thm3_reconstruction_approx`, `contDiff_thm3_network`.
- **1D Periodic Sobolev $W_2^r([0, 1])$ & Heat Solution**: `IsOddSinePeriodic`,
  `sobolevDerivEnergy`, `heatSineCoeff`, `abs_heatSineCoeff_le_one`, `heatSolutionL2`,
  `heatTruncL2`, `liftIocToTorusLp`, `heatTruncL2_eq_liftIocToTorusLp`,
  `norm_heatSolutionL2_sub_heatTruncL2_le`, `nnRealizeL2`.
- **End-to-end approximation & `r = 0` counterexample**: `thm4_spectral_pinn_heat_approx_of_pos`,
  `thm4_spectral_pinn_heat_approx`, `thm4_r_zero_counterexample`.
- **Training setup & witnesses**: `initSpaceW20`, `heatInitialSampleVec`, `heatInitialDataLoss`,
  `heatDifferentialResidual`, `heatDifferentialLoss`, `heatInitialDataLoss_exact_zero`,
  `heatDifferentialLoss_exact_zero`, `initSpaceW20_witness`,
  `thm3_reconstruction_approx_concrete`, `thm4_spectral_pinn_heat_approx_concrete`.

## Source correspondence

- Section 4.1 (`W_{20}`): `initSpaceW20`,
  `heatInitialSampleVec`, `heatInitialDataLoss`, `heatDifferentialResidual`,
  `heatDifferentialLoss`.
- `\label{thm:3}` and Appendix proof: `heatReconstructOp`, `thm3_reconstruction_approx`,
  `contDiff_thm3_network`.
- Sobolev space $W_2^r([0, 1])$, and Appendix proof: `IsOddSinePeriodic`,
  `sobolevDerivEnergy`, `heatSolutionL2`, `heatTruncL2`,
  `norm_heatSolutionL2_sub_heatTruncL2_le`, `thm4_spectral_pinn_heat_approx`,
  `thm4_spectral_pinn_heat_approx_of_pos`.

## Formalization Notes

- In `arXiv:2302.05322v1`, `\label{thm:4}` states `r ∈ ℕ`, whereas its Appendix proof explicitly
  requires `r ≥ 1`. At `r = 0`, the truncation error `‖u - u_K‖_{L²}` does not decay with `K`:
  `thm4_r_zero_counterexample` constructs an explicit odd-sine function `f` with
  `sobolevDerivEnergy f ≤ 1` whose truncation error strictly exceeds `1 / 2` for every cutoff `K`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal Matrix Polynomial Real

namespace Papers.arxiv_2302_05322

/-! ### Section 1: Exact Reconstruction Operator and Approximation Bound -/

section ReconstructionAndThm3

open NeuralNetwork

/-- Exact 1D heat-equation spectral reconstruction operator `\mathcal{R}`: maps
`(a₁, ..., a_K, x)` to `∑_{k=1}^K a_k sin(2π k x)` with `k = i.1 + 1`. -/
def heatReconstructOp (K : ℕ) (a : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin K, a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x)

lemma heatReconstructOp_def (K : ℕ) (a : Fin K → ℝ) (x : ℝ) :
    heatReconstructOp K a x =
      ∑ k : Fin K, a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x) := rfl

@[simp, grind =]
lemma heatReconstructOp_apply (K : ℕ) (a : Fin K → ℝ) (x : ℝ) :
    heatReconstructOp K a x =
      ∑ k : Fin K, a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x) := rfl

/-- Lipschitz stability of `heatReconstructOp` in the coefficient vector under the `ℓ^∞` norm. -/
theorem abs_heatReconstructOp_sub_le (K : ℕ) (a b : Fin K → ℝ) (x : ℝ) {δ : ℝ}
    (hδ : ∀ k : Fin K, |a k - b k| ≤ δ) :
    |heatReconstructOp K a x - heatReconstructOp K b x| ≤ (K : ℝ) * δ := by
  rw [heatReconstructOp_apply, heatReconstructOp_apply, ← Finset.sum_sub_distrib]
  calc |∑ k : Fin K, (a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x) -
          b k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x))|
      ≤ ∑ k : Fin K, |a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x) -
          b k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin K, δ := Finset.sum_le_sum fun k _ ↦ by
        rw [← sub_mul, abs_mul]
        calc |a k - b k| * |Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x)|
            ≤ |a k - b k| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ ≤ δ := by linarith [hδ k]
    _ = (K : ℝ) * δ := by simp

/-- Lipschitz stability of `heatReconstructOp` in the spatial variable `x`. -/
theorem abs_heatReconstructOp_sub_x_le (K : ℕ) (a : Fin K → ℝ) (x y : ℝ) {M : ℝ}
    (hM : ∀ k : Fin K, |a k| ≤ M) :
    |heatReconstructOp K a x - heatReconstructOp K a y| ≤
      2 * Real.pi * (K : ℝ) ^ 2 * M * |x - y| := by
  by_cases hK : K = 0
  · subst hK; simp [heatReconstructOp_apply]
  have hM_nn : 0 ≤ M := (abs_nonneg (a ⟨0, Nat.pos_of_ne_zero hK⟩)).trans (hM ⟨0, _⟩)
  rw [heatReconstructOp_apply, heatReconstructOp_apply, ← Finset.sum_sub_distrib]
  calc |∑ k : Fin K, (a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x) -
          a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * y))|
      ≤ ∑ k : Fin K, |a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x) -
          a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin K, (2 * Real.pi * (K : ℝ) * M * |x - y|) := Finset.sum_le_sum fun k _ ↦ by
        rw [← mul_sub, abs_mul]
        have hsin := Real.abs_sin_sub_sin_le
          (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x) (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * y)
        have harg : |2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x -
            2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * y| =
            2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * |x - y| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt
        calc |a k| * |Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x) -
                Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * y)|
            ≤ M * (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * |x - y|) :=
              mul_le_mul (hM k) (hsin.trans_eq harg) (abs_nonneg _) hM_nn
          _ ≤ M * (2 * Real.pi * (K : ℝ) * |x - y|) := by gcongr
          _ = 2 * Real.pi * (K : ℝ) * M * |x - y| := by ring
    _ = 2 * Real.pi * (K : ℝ) ^ 2 * M * |x - y| := by simp; ring

private lemma coordProj_row_nz_le_one (d : ℕ) (idx : Fin d) (r : Fin 1) :
    ∑ j : Fin d, nzInd ((Matrix.of fun (_ : Fin 1) (j : Fin d) ↦
      if j = idx then (1 : ℝ) else 0) r j) ≤ 1 := by
  rw [Finset.sum_eq_single idx]
  · simp [nzInd_le_one]
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ idx)).elim

private lemma coordProj_mulVec {d : ℕ} (idx : Fin d) (x : Fin d → ℝ) :
    (Matrix.of fun (_ : Fin 1) (j : Fin d) ↦
      if j = idx then (1 : ℝ) else 0).mulVec x = fun _ ↦ x idx := by
  ext i; fin_cases i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ idx)).elim

private lemma natCast_ceil_le_add_one {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x + 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · exact (Nat.ceil_lt_add_one hx).le

private lemma log_le_one_add_sq (u : ℝ) : Real.log u ≤ 1 + (Real.log u) ^ 2 := by
  nlinarith [sq_nonneg (Real.log u - 1)]

private lemma sum_fin_succ_le_sq (K : ℕ) :
    ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
  calc ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ)
      ≤ ∑ _k : Fin K, (K : ℝ) := Finset.sum_le_sum fun k _ ↦ by exact_mod_cast k.isLt
    _ = (K : ℝ) ^ 2 := by simp; ring

/-- Uniform `Real.tanh`-MLP approximation of the spectral reconstruction operator
`heatReconstructOp`: for any `A > 0`, there exists `C > 0` such that for every `K ≥ 1` and
`0 < ε < 1`, there exists a depth-`4` network `Φ : NeuralNetwork.ANN` with `Φ.inDim = K + 1`,
`Φ.outDim = 1`, nonzero parameter count `≤ C * (K² + K * log²(K / ε))`, and sup-norm error `≤ ε`
on `[-A, A]^K × [0, 1]`. -/
theorem thm3_reconstruction_approx {A : ℝ} (hA : 0 < A) :
    ∃ C > 0, ∀ (K : ℕ), 1 ≤ K → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ Φ : NeuralNetwork.ANN, ∃ hin : Φ.inDim = K + 1, ∃ hout : Φ.outDim = 1,
        Φ.length = 4 ∧
        (Φ.nonzeroParamCount : ℝ) ≤
          C * ((K : ℝ) ^ 2 + (K : ℝ) * (Real.log ((K : ℝ) * ε⁻¹)) ^ 2) ∧
        ∀ (a : Fin K → ℝ) (x : ℝ), (∀ k, a k ∈ Set.Icc (-A) A) → x ∈ Set.Icc (0 : ℝ) 1 →
          |Φ.realizeAt Real.tanh hin hout (Fin.snoc a x) 0 -
            heatReconstructOp K a x| ≤ ε := by
  classical
  let log2 : ℝ := Real.log 2
  have hlog2 : 0 < log2 := Real.log_pos (by norm_num)
  let A₀_c : ℝ := 3 * (2 * Real.pi / log2)
  let B₀_c : ℝ := 3 * (1 / log2)
  let C₀_c : ℝ := 3 * ((Real.log (16 * (A + 1))) / log2 + 1) + 23 + 3 * (1 / log2)
  have h16A : 0 ≤ Real.log (16 * (A + 1)) := Real.log_nonneg (by linarith)
  refine ⟨A₀_c + B₀_c + C₀_c, by dsimp [A₀_c, B₀_c, C₀_c]; positivity, fun K hK ε hε0 hε1 ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let δ_s : ℝ := ε / (4 * (A + 1) * (K : ℝ))
  let δ_a : ℝ := ε / (4 * (K : ℝ))
  let δ_m : ℝ := ε / 4
  have hδs_pos : 0 < δ_s := by positivity
  have hδa_pos : 0 < δ_a := by positivity
  let Wa : Fin K → Matrix (Fin 1) (Fin (K + 1)) ℝ :=
    fun k ↦ Matrix.of fun _ j ↦ if j = k.castSucc then 1 else 0
  let Wx : Matrix (Fin 1) (Fin (K + 1)) ℝ :=
    Matrix.of fun _ j ↦ if j = Fin.last K then 1 else 0
  obtain ⟨A₀, hinA₀, houtA₀, hlenA₀, _, hparamA₀, happroxA₀⟩ :=
    exists_tanh_ann_approx_polynomial (a := -A) (b := A) (by linarith) Polynomial.X hδa_pos
  rw [Polynomial.natDegree_X] at hparamA₀
  let A_net : Fin K → ANN := fun k ↦ A₀.comp (ANN.matrixANN (Wa k)) (by rw [hinA₀]; rfl)
  have hlenA : ∀ k, (A_net k).length = 2 := fun k ↦ by
    change (A₀.comp (ANN.matrixANN (Wa k)) _).length = 2
    rw [ANN.length_comp, hlenA₀, ANN.length_matrixANN]
  have hnnzA : ∀ k, (A_net k).nonzeroParamCount ≤ 7 := fun k ↦
    (ANN.nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one A₀ (Wa k) _
      (coordProj_row_nz_le_one (K + 1) k.castSucc)).trans
      (A₀.nonzeroParamCount_le_paramCount.trans (by omega))
  let ω : Fin K → ℝ := fun k ↦ 2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ)
  have hexS : ∀ k : Fin K, ∃ Φs : ANN, ∃ hins : Φs.inDim = 1, ∃ houts : Φs.outDim = 1,
      Φs.length = 2 ∧ Φs.paramCount ≤ 3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |Φs.realizeAt Real.tanh hins houts (fun _ ↦ x) 0 - Real.sin (ω k * x)| < δ_s :=
    fun k ↦ exists_tanh_ann_approx_sin (by positivity) hδs_pos
  let S₀ : Fin K → ANN := fun k ↦ Classical.choose (hexS k)
  let hinS₀ : ∀ k, (S₀ k).inDim = 1 := fun k ↦ Classical.choose (Classical.choose_spec (hexS k))
  let houtS₀ : ∀ k, (S₀ k).outDim = 1 :=
    fun k ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hexS k)))
  have hS₀ : ∀ k, (S₀ k).length = 2 ∧
      (S₀ k).paramCount ≤ 3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |(S₀ k).realizeAt Real.tanh (hinS₀ k) (houtS₀ k) (fun _ ↦ x) 0 - Real.sin (ω k * x)| <
          δ_s :=
    fun k ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hexS k)))
  let S_net : Fin K → ANN := fun k ↦ (S₀ k).comp (ANN.matrixANN Wx) (by rw [hinS₀ k]; rfl)
  have hlenS : ∀ k, (S_net k).length = 2 := fun k ↦ by
    change ((S₀ k).comp (ANN.matrixANN Wx) _).length = 2
    rw [ANN.length_comp, (hS₀ k).1, ANN.length_matrixANN]
  have hnnzS : ∀ k,
      (S_net k).nonzeroParamCount ≤ 3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4 := fun k ↦
    (ANN.nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one (S₀ k) Wx _
      (coordProj_row_nz_le_one (K + 1) (Fin.last K))).trans
      ((S₀ k).nonzeroParamCount_le_paramCount.trans (hS₀ k).2.1)
  let Dom : Set (Fin (K + 1) → ℝ) :=
    {z | (∀ k : Fin K, z k.castSucc ∈ Set.Icc (-A) A) ∧ z (Fin.last K) ∈ Set.Icc (0 : ℝ) 1}
  have hA_eval : ∀ k (z : Fin (K + 1) → ℝ),
      (A_net k).realizeAt Real.tanh rfl houtA₀ z 0 =
        A₀.realizeAt Real.tanh hinA₀ houtA₀ (fun _ ↦ z k.castSucc) 0 := fun k z ↦ by
    have hcomp := congrFun (ANN.realizeAt_comp A₀ (ANN.matrixANN (Wa k)) (by rw [hinA₀]; rfl)
      Real.tanh rfl rfl hinA₀ houtA₀ z) 0
    have hmat : (ANN.matrixANN (Wa k)).realizeAt Real.tanh rfl rfl z = fun _ ↦ z k.castSucc :=
      (ANN.realize_matrixANN (Wa k) Real.tanh z).trans (coordProj_mulVec k.castSucc z)
    exact hcomp.trans (congrArg (fun v ↦ A₀.realizeAt Real.tanh hinA₀ houtA₀ v 0) hmat)
  have hS_eval : ∀ k (z : Fin (K + 1) → ℝ),
      (S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0 =
        (S₀ k).realizeAt Real.tanh (hinS₀ k) (houtS₀ k) (fun _ ↦ z (Fin.last K)) 0 := fun k z ↦ by
    have hcomp := congrFun (ANN.realizeAt_comp (S₀ k) (ANN.matrixANN Wx) (by rw [hinS₀ k]; rfl)
      Real.tanh rfl rfl (hinS₀ k) (houtS₀ k) z) 0
    have hmat : (ANN.matrixANN Wx).realizeAt Real.tanh rfl rfl z = fun _ ↦ z (Fin.last K) :=
      (ANN.realize_matrixANN Wx Real.tanh z).trans (coordProj_mulVec (Fin.last K) z)
    exact hcomp.trans
      (congrArg (fun v ↦ (S₀ k).realizeAt Real.tanh (hinS₀ k) (houtS₀ k) v 0) hmat)
  have hδa_le1 : δ_a ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hδs_le1 : δ_s ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hbdA : ∀ k, ∀ z ∈ Dom, |(A_net k).realizeAt Real.tanh rfl houtA₀ z 0| ≤ A + 1 := by
    intro k z hz; rw [hA_eval k z]
    have ha := happroxA₀ (z k.castSucc) (hz.1 k); rw [Polynomial.eval_X] at ha
    have htri := abs_add_le (A₀.realizeAt Real.tanh hinA₀ houtA₀ (fun _ ↦ z k.castSucc) 0 -
      z k.castSucc) (z k.castSucc)
    rw [sub_add_cancel] at htri; linarith [abs_le.mpr (hz.1 k)]
  have hbdS : ∀ k, ∀ z ∈ Dom, |(S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0| ≤ 2 := by
    intro k z hz; rw [hS_eval k z]
    have hs := (hS₀ k).2.2 (z (Fin.last K)) hz.2
    have htri := abs_add_le ((S₀ k).realizeAt Real.tanh (hinS₀ k) (houtS₀ k)
      (fun _ ↦ z (Fin.last K)) 0 - Real.sin (ω k * z (Fin.last K)))
      (Real.sin (ω k * z (Fin.last K)))
    rw [sub_add_cancel] at htri; linarith [Real.abs_sin_le_one (ω k * z (Fin.last K))]
  obtain ⟨Φ, hinΦ, houtΦ, hlenΦ, hnnzΦ, happroxΦ⟩ :=
    exists_tanh_ann_approx_parallel_mul_sum A_net S_net (fun _ ↦ rfl) (fun _ ↦ houtA₀) hlenA
      (fun _ ↦ rfl) houtS₀ hlenS Dom (fun _ ↦ A + 1) (fun _ ↦ 2) hbdA hbdS
      (by positivity : 0 < δ_m)
  refine ⟨Φ, hinΦ, houtΦ, hlenΦ, ?_, fun a x ha hx ↦ ?_⟩
  · have hnnz_cast : (Φ.nonzeroParamCount : ℝ) ≤
        ∑ k : Fin K, ((3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4 : ℕ) + 19 : ℝ) := by
      have h1 : Φ.nonzeroParamCount ≤
          ∑ k : Fin K, ((3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4) + 19) := by
        have hsum_le : ∑ k : Fin K,
            ((A_net k).nonzeroParamCount + (S_net k).nonzeroParamCount + 11) ≤
            ∑ k : Fin K, ((3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4) + 18) :=
          Finset.sum_le_sum fun k _ ↦ by have := hnnzA k; have := hnnzS k; omega
        have hcard : 1 ≤ ∑ _k : Fin K, (1 : ℕ) := by simp [hK]
        have hsplit : ∑ k : Fin K, ((3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4) + 19) =
            (∑ k : Fin K, ((3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4) + 18)) +
              ∑ _k : Fin K, (1 : ℕ) := by rw [← Finset.sum_add_distrib]
        exact hnnzΦ.trans (by omega)
      exact_mod_cast h1
    have hKinv_ge1 : 1 ≤ (K : ℝ) * ε⁻¹ := by nlinarith [(one_lt_inv₀ hε0).mpr hε1]
    have hlog_eq : Real.log (4 / δ_s) = Real.log (16 * (A + 1)) + Real.log ((K : ℝ) * ε⁻¹) := by
      have heq : (4 : ℝ) / δ_s = (16 * (A + 1)) * ((K : ℝ) * ε⁻¹) := by
        dsimp [δ_s]; field_simp [hε0.ne', hK_pos.ne']; ring
      rw [heq, Real.log_mul (by positivity) (by positivity)]
    have hterm_le : ∀ k : Fin K,
        ((3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4 : ℕ) + 19 : ℝ) ≤
          A₀_c * ((k.1 + 1 : ℕ) : ℝ) + B₀_c * (Real.log ((K : ℝ) * ε⁻¹)) ^ 2 + C₀_c := fun k ↦ by
      have harg_nn : 0 ≤ (ω k + Real.log (4 / δ_s)) / log2 := by
        rw [hlog_eq]
        exact div_nonneg (add_nonneg (by positivity)
          (add_nonneg h16A (Real.log_nonneg hKinv_ge1))) hlog2.le
      have hceil_le := natCast_ceil_le_add_one harg_nn
      have hlog_sq := log_le_one_add_sq ((K : ℝ) * ε⁻¹)
      rw [show ((3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4 : ℕ) + 19 : ℝ) =
          3 * (⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ : ℝ) + 23 by push_cast; ring]
      have h1 : (⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ : ℝ) ≤
          (2 * Real.pi / log2) * ((k.1 + 1 : ℕ) : ℝ) +
            (1 / log2) * (1 + (Real.log ((K : ℝ) * ε⁻¹)) ^ 2) +
            ((Real.log (16 * (A + 1))) / log2 + 1) := by
        calc (⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ : ℝ)
            ≤ (ω k + Real.log (4 / δ_s)) / log2 + 1 := hceil_le
          _ = (2 * Real.pi / log2) * ((k.1 + 1 : ℕ) : ℝ) + (1 / log2) * Real.log ((K : ℝ) * ε⁻¹) +
                ((Real.log (16 * (A + 1))) / log2 + 1) := by rw [hlog_eq]; dsimp [ω]; ring
          _ ≤ _ := by gcongr
      dsimp [A₀_c, B₀_c, C₀_c]; linarith
    have hK_le_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hA₀_nn : 0 ≤ A₀_c := by dsimp [A₀_c]; positivity
    have hB₀_nn : 0 ≤ B₀_c := by dsimp [B₀_c]; positivity
    have hC₀_nn : 0 ≤ C₀_c := by dsimp [C₀_c]; positivity
    calc (Φ.nonzeroParamCount : ℝ)
        ≤ ∑ k : Fin K, ((3 * ⌈(ω k + Real.log (4 / δ_s)) / log2⌉₊ + 4 : ℕ) + 19 : ℝ) := hnnz_cast
      _ ≤ ∑ k : Fin K,
            (A₀_c * ((k.1 + 1 : ℕ) : ℝ) + B₀_c * (Real.log ((K : ℝ) * ε⁻¹)) ^ 2 + C₀_c) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = A₀_c * (∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ)) +
            B₀_c * (K : ℝ) * (Real.log ((K : ℝ) * ε⁻¹)) ^ 2 + C₀_c * (K : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ A₀_c * (K : ℝ) ^ 2 + B₀_c * ((K : ℝ) * (Real.log ((K : ℝ) * ε⁻¹)) ^ 2) +
            C₀_c * (K : ℝ) ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left (sum_fin_succ_le_sq K) hA₀_nn,
            mul_le_mul_of_nonneg_left hK_le_sq hC₀_nn]
      _ ≤ (A₀_c + B₀_c + C₀_c) * ((K : ℝ) ^ 2 + (K : ℝ) * (Real.log ((K : ℝ) * ε⁻¹)) ^ 2) := by
          nlinarith [sq_nonneg (K : ℝ),
            mul_nonneg hK_pos.le (sq_nonneg (Real.log ((K : ℝ) * ε⁻¹)))]
  · let z : Fin (K + 1) → ℝ := Fin.snoc a x
    have hzDom : z ∈ Dom := ⟨fun k ↦ by simpa [z] using ha k, by simpa [z] using hx⟩
    have hmul_err : |Φ.realizeAt Real.tanh hinΦ houtΦ z 0 -
        ∑ k : Fin K, (A_net k).realizeAt Real.tanh rfl houtA₀ z 0 *
          (S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0| < ε / 4 := happroxΦ z hzDom
    have hterm_err : ∀ k : Fin K,
        |(A_net k).realizeAt Real.tanh rfl houtA₀ z 0 *
            (S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0 -
          a k * Real.sin (ω k * x)| ≤ ε / (2 * (K : ℝ)) := fun k ↦ by
      set aVal := (A_net k).realizeAt Real.tanh rfl houtA₀ z 0
      set sVal := (S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0
      have ha_err : |aVal - a k| < δ_a := by
        change |(A_net k).realizeAt Real.tanh rfl houtA₀ z 0 - a k| < δ_a
        rw [hA_eval k z]; have h := happroxA₀ (a k) (ha k); rw [Polynomial.eval_X] at h
        simpa [z] using h
      have hs_err : |sVal - Real.sin (ω k * x)| < δ_s := by
        change |(S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0 - Real.sin (ω k * x)| < δ_s
        rw [hS_eval k z]; simpa [z] using (hS₀ k).2.2 x hx
      have haVal_le : |aVal| ≤ A + 1 := hbdA k z hzDom
      have hsin_le : |Real.sin (ω k * x)| ≤ 1 := Real.abs_sin_le_one _
      rw [show aVal * sVal - a k * Real.sin (ω k * x) =
          aVal * (sVal - Real.sin (ω k * x)) + (aVal - a k) * Real.sin (ω k * x) by ring]
      have hlt : |aVal * (sVal - Real.sin (ω k * x)) + (aVal - a k) * Real.sin (ω k * x)| <
          (A + 1) * δ_s + δ_a * 1 := by
        calc |aVal * (sVal - Real.sin (ω k * x)) + (aVal - a k) * Real.sin (ω k * x)|
            ≤ |aVal * (sVal - Real.sin (ω k * x))| + |(aVal - a k) * Real.sin (ω k * x)| :=
              abs_add_le _ _
          _ = |aVal| * |sVal - Real.sin (ω k * x)| + |aVal - a k| * |Real.sin (ω k * x)| := by
              rw [abs_mul, abs_mul]
          _ ≤ (A + 1) * |sVal - Real.sin (ω k * x)| + |aVal - a k| * 1 := by gcongr
          _ < (A + 1) * δ_s + δ_a * 1 := by
              linarith [mul_lt_mul_of_pos_left hs_err (by linarith : 0 < A + 1)]
      have hsum_eq : (A + 1) * δ_s + δ_a * 1 = ε / (2 * (K : ℝ)) := by
        dsimp [δ_s, δ_a]; field_simp [hK_pos.ne', (by linarith : A + 1 ≠ 0)]; ring
      exact (hlt.trans_eq hsum_eq).le
    have hsum_err :
        |∑ k : Fin K, (A_net k).realizeAt Real.tanh rfl houtA₀ z 0 *
            (S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0 -
          heatReconstructOp K a x| ≤ ε / 2 := by
      rw [heatReconstructOp_apply, ← Finset.sum_sub_distrib]
      calc |∑ k : Fin K, ((A_net k).realizeAt Real.tanh rfl houtA₀ z 0 *
              (S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0 -
            a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x))|
          ≤ ∑ k : Fin K, |(A_net k).realizeAt Real.tanh rfl houtA₀ z 0 *
              (S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0 -
            a k * Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin K, (ε / (2 * (K : ℝ))) := Finset.sum_le_sum fun k _ ↦ hterm_err k
        _ = ε / 2 := by simp; field_simp [hK_pos.ne']
    linarith [abs_sub_le (Φ.realizeAt Real.tanh hinΦ houtΦ z 0)
      (∑ k : Fin K, (A_net k).realizeAt Real.tanh rfl houtA₀ z 0 *
        (S_net k).realizeAt Real.tanh rfl (houtS₀ k) z 0) (heatReconstructOp K a x)]

/-- Smoothness (`ContDiff ℝ ⊤`) of any `Real.tanh` reconstruction network of size `K + 1`. -/
theorem contDiff_thm3_network {K : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = K + 1)
    (hout : Φ.outDim = 1) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (Φ.realizeAt Real.tanh hin hout) :=
  Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout

end ReconstructionAndThm3

/-! ### Section 2: 1D Periodic Sobolev Space $W_2^r([0, 1])$, Heat Solution, and Tail Bound -/

section PeriodicSobolevHeat

/-- Odd-sine subspace predicate in `PeriodicSobolev 1 1 r`: all cosine Fourier coefficients
vanish, matching pure sine expansions `f(x) = ∑_{k=1}^∞ c_k sin(2π k x)`. -/
def IsOddSinePeriodic {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) : Prop :=
  ∀ k : Fin 1 → ℤ, UnitAddTorus.torusCosCoeff f.val k = 0

lemma isOddSinePeriodic_def {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) :
    IsOddSinePeriodic f ↔ ∀ k : Fin 1 → ℤ, UnitAddTorus.torusCosCoeff f.val k = 0 := Iff.rfl

@[simp]
lemma isOddSinePeriodic_iff {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) :
    IsOddSinePeriodic f ↔ ∀ k : Fin 1 → ℤ, UnitAddTorus.torusCosCoeff f.val k = 0 := Iff.rfl

/-- Squared `L²([0, 1])` seminorm `‖f^(r)‖_{L²}^2 = ∑' k, |2π k|^{2r} (cos_k² + sin_k²)` of the
`r`-th derivative of `f : PeriodicSobolev 1 1 r`. -/
def sobolevDerivEnergy {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) : ℝ :=
  ∑' k : Fin 1 → ℤ,
    (UnitAddTorus.periodicFreqSq 1 k) ^ r *
      (UnitAddTorus.torusCosCoeff f.val k ^ 2 + UnitAddTorus.torusSinCoeff f.val k ^ 2)

lemma sobolevDerivEnergy_def {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) :
    sobolevDerivEnergy f =
      ∑' k : Fin 1 → ℤ,
        (UnitAddTorus.periodicFreqSq 1 k) ^ r *
          (UnitAddTorus.torusCosCoeff f.val k ^ 2 + UnitAddTorus.torusSinCoeff f.val k ^ 2) := rfl

private lemma summable_sobolevDerivEnergy {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) :
    Summable fun k : Fin 1 → ℤ ↦
      (UnitAddTorus.periodicFreqSq 1 k) ^ r *
        (UnitAddTorus.torusCosCoeff f.val k ^ 2 + UnitAddTorus.torusSinCoeff f.val k ^ 2) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (periodicFreqSq_nonneg 1 k) r) (by positivity))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (periodicFreqSq_nonneg 1 k) (by linarith) r) (by positivity))
    ((memPeriodicSobolev_iff 1 r f.val).mp f.mem)

/-- Nonnegativity of `sobolevDerivEnergy`. -/
theorem sobolevDerivEnergy_nonneg {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) :
    0 ≤ sobolevDerivEnergy f :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (periodicFreqSq_nonneg 1 k) r) (by positivity)

/-- The `(k + 1)`-th real sine expansion coefficient `c_{k+1} = -2 * torusSinCoeff f.val (k + 1)`
in `f(x) = ∑_{n=1}^∞ c_n sin(2π n x)`. -/
def heatSineCoeff {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) (k : ℕ) : ℝ :=
  -2 * UnitAddTorus.torusSinCoeff f.val (fun _ ↦ ((k + 1 : ℕ) : ℤ))

lemma heatSineCoeff_def {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) (k : ℕ) :
    heatSineCoeff f k = -2 * UnitAddTorus.torusSinCoeff f.val (fun _ ↦ ((k + 1 : ℕ) : ℤ)) := rfl

@[simp, grind =]
lemma heatSineCoeff_apply {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) (k : ℕ) :
    heatSineCoeff f k = -2 * UnitAddTorus.torusSinCoeff f.val (fun _ ↦ ((k + 1 : ℕ) : ℤ)) := rfl

private lemma periodicFreqSq_one_fin1 (k : Fin 1 → ℤ) :
    UnitAddTorus.periodicFreqSq 1 k = (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by
  rw [periodicFreqSq_def, Fin.sum_univ_one, div_one]

/-- Every sine coefficient of `f : PeriodicSobolev 1 1 r` (`r ≥ 1`) with
`sobolevDerivEnergy f ≤ 1` lies in `[-1, 1]`. -/
theorem abs_heatSineCoeff_le_one {r : ℕ} (hr : 1 ≤ r) (f : UnitAddTorus.PeriodicSobolev 1 1 r)
    (hE : sobolevDerivEnergy f ≤ 1) (k : ℕ) :
    |heatSineCoeff f k| ≤ 1 := by
  let m : Fin 1 → ℤ := fun _ ↦ ((k + 1 : ℕ) : ℤ)
  have hm_ne : m ≠ -m := fun h ↦ by have h0 := congrFun h 0; dsimp [m] at h0; omega
  have hfreq_ge : (2 * Real.pi) ^ 2 ≤ periodicFreqSq 1 m := by
    rw [periodicFreqSq_one_fin1, show ((m 0 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by simp [m]]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
  have hfreq_pow : (2 * Real.pi) ^ 2 ≤ (periodicFreqSq 1 m) ^ r := by
    calc (2 * Real.pi) ^ 2 = ((2 * Real.pi) ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ ((2 * Real.pi) ^ 2) ^ r := pow_le_pow_right₀ (by nlinarith [Real.pi_gt_three]) hr
      _ ≤ (periodicFreqSq 1 m) ^ r := pow_le_pow_left₀ (by positivity) hfreq_ge r
  have hpair_le :
      (periodicFreqSq 1 m) ^ r * (torusCosCoeff f.val m ^ 2 + torusSinCoeff f.val m ^ 2) +
      (periodicFreqSq 1 (-m)) ^ r *
        (torusCosCoeff f.val (-m) ^ 2 + torusSinCoeff f.val (-m) ^ 2) ≤ sobolevDerivEnergy f := by
    rw [sobolevDerivEnergy_def]
    have hfin := (summable_sobolevDerivEnergy f).sum_le_tsum ({m, -m} : Finset (Fin 1 → ℤ))
      (fun j _ ↦ mul_nonneg (pow_nonneg (periodicFreqSq_nonneg 1 j) r) (by positivity))
    rwa [Finset.sum_pair hm_ne] at hfin
  rw [periodicFreqSq_neg, torusCosCoeff_neg, torusSinCoeff_neg] at hpair_le
  have hcos_nn : 0 ≤ (periodicFreqSq 1 m) ^ r * torusCosCoeff f.val m ^ 2 :=
    mul_nonneg (pow_nonneg (periodicFreqSq_nonneg 1 m) r) (sq_nonneg _)
  have h2sin : 2 * (periodicFreqSq 1 m) ^ r * torusSinCoeff f.val m ^ 2 ≤ 1 := by nlinarith
  have hsq : heatSineCoeff f k ^ 2 ≤ 1 := by
    rw [heatSineCoeff_apply]
    have hmul : 4 * torusSinCoeff f.val m ^ 2 ≤
        2 * (periodicFreqSq 1 m) ^ r * torusSinCoeff f.val m ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
    have hrew : (-2 * torusSinCoeff f.val (fun _ ↦ ((k + 1 : ℕ) : ℤ))) ^ 2 =
        4 * torusSinCoeff f.val m ^ 2 := by dsimp [m]; ring
    linarith
  nlinarith [sq_abs (heatSineCoeff f k), abs_nonneg (heatSineCoeff f k)]

/-- Exact `L²([0, 1])` solution `u(f, ·, t)` of the 1D periodic heat equation `u_t = α u_xx`
with initial condition `f : PeriodicSobolev 1 1 r`. -/
def heatSolutionL2 (α : ℝ) {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) (t : ℝ) :
    Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1) :=
  let μ : (Fin 1 → ℤ) → ℝ := fun k ↦
    Real.exp (-(UnitAddTorus.periodicFreqSq 1 k * max α 0 * max t 0))
  UnitAddTorus.ofRealFourierCoeffs zero_lt_one
    (fun k ↦ μ k * UnitAddTorus.torusCosCoeff f.val k)
    (fun k ↦ μ k * UnitAddTorus.torusSinCoeff f.val k)
    (by
      have h0 : Summable fun k : Fin 1 → ℤ ↦
          torusCosCoeff f.val k ^ 2 + torusSinCoeff f.val k ^ 2 := by
        simpa only [one_pow, one_mul] using
          (hasSum_norm_sq_periodicBoxMeasure zero_lt_one f.val).summable
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h0
      have hμ_le : μ k ≤ 1 := Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <|
        mul_nonneg (mul_nonneg (periodicFreqSq_nonneg 1 k) (le_max_right α 0)) (le_max_right t 0)
      have hμ_sq : μ k ^ 2 ≤ 1 := by
        nlinarith [Real.exp_pos (-(periodicFreqSq 1 k * max α 0 * max t 0))]
      rw [show (μ k * torusCosCoeff f.val k) ^ 2 + (μ k * torusSinCoeff f.val k) ^ 2 =
          μ k ^ 2 * (torusCosCoeff f.val k ^ 2 + torusSinCoeff f.val k ^ 2) by ring]
      exact mul_le_of_le_one_left (by positivity) hμ_sq)

lemma torusCosCoeff_heatSolutionL2 {α : ℝ} (hα : 0 ≤ α) {r : ℕ}
    (f : UnitAddTorus.PeriodicSobolev 1 1 r) {t : ℝ} (ht : 0 ≤ t) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusCosCoeff (heatSolutionL2 α f t) k =
      Real.exp (-(UnitAddTorus.periodicFreqSq 1 k * α * t)) *
        UnitAddTorus.torusCosCoeff f.val k := by
  dsimp [heatSolutionL2]
  rw [UnitAddTorus.torusCosCoeff_ofRealFourierCoeffs zero_lt_one _ _
      (fun j ↦ by simp [periodicFreqSq_neg, torusCosCoeff_neg])
      (fun j ↦ by simp [periodicFreqSq_neg, torusSinCoeff_neg]) _ k,
    max_eq_left hα, max_eq_left ht]

lemma torusSinCoeff_heatSolutionL2 {α : ℝ} (hα : 0 ≤ α) {r : ℕ}
    (f : UnitAddTorus.PeriodicSobolev 1 1 r) {t : ℝ} (ht : 0 ≤ t) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusSinCoeff (heatSolutionL2 α f t) k =
      Real.exp (-(UnitAddTorus.periodicFreqSq 1 k * α * t)) *
        UnitAddTorus.torusSinCoeff f.val k := by
  dsimp [heatSolutionL2]
  rw [UnitAddTorus.torusSinCoeff_ofRealFourierCoeffs zero_lt_one _ _
      (fun j ↦ by simp [periodicFreqSq_neg, torusCosCoeff_neg])
      (fun j ↦ by simp [periodicFreqSq_neg, torusSinCoeff_neg]) _ k,
    max_eq_left hα, max_eq_left ht]

/-- At `t = 0` (`α ≥ 0`), `heatSolutionL2 α f 0` equals the initial condition `f.val`. -/
theorem heatSolutionL2_zero_time {α : ℝ} (hα : 0 ≤ α) {r : ℕ}
    (f : UnitAddTorus.PeriodicSobolev 1 1 r) :
    heatSolutionL2 α f 0 = f.val := by
  refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_heatSolutionL2 hα f le_rfl k]; simp
  · rw [torusSinCoeff_heatSolutionL2 hα f le_rfl k]; simp

/-- Finite-frequency Fourier truncation `u_K(f, ·, t)` keeping modes `|k 0| ≤ K`. -/
def heatTruncL2 (α : ℝ) {r : ℕ} (f : UnitAddTorus.PeriodicSobolev 1 1 r) (K : ℕ) (t : ℝ) :
    Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1) :=
  let μ : (Fin 1 → ℤ) → ℝ := fun k ↦
    if (k 0).natAbs ≤ K then
      Real.exp (-(UnitAddTorus.periodicFreqSq 1 k * max α 0 * max t 0))
    else 0
  UnitAddTorus.ofRealFourierCoeffs zero_lt_one
    (fun k ↦ μ k * UnitAddTorus.torusCosCoeff f.val k)
    (fun k ↦ μ k * UnitAddTorus.torusSinCoeff f.val k)
    (by
      let S : Finset (Fin 1 → ℤ) :=
        (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun z (_ : Fin 1) ↦ z)
      refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
      have hgt : ¬ (k 0).natAbs ≤ K := fun hle ↦ hk <| Finset.mem_image.mpr
        ⟨k 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext i; fin_cases i; rfl⟩
      simp [μ, hgt])

lemma torusCosCoeff_heatTruncL2 {α : ℝ} (hα : 0 ≤ α) {r : ℕ}
    (f : UnitAddTorus.PeriodicSobolev 1 1 r) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusCosCoeff (heatTruncL2 α f K t) k =
      if (k 0).natAbs ≤ K then
        Real.exp (-(UnitAddTorus.periodicFreqSq 1 k * α * t)) *
          UnitAddTorus.torusCosCoeff f.val k
      else 0 := by
  dsimp [heatTruncL2]
  rw [UnitAddTorus.torusCosCoeff_ofRealFourierCoeffs zero_lt_one _ _
      (fun j ↦ by simp [periodicFreqSq_neg, torusCosCoeff_neg])
      (fun j ↦ by simp [periodicFreqSq_neg, torusSinCoeff_neg]) _ k,
    max_eq_left hα, max_eq_left ht]
  split_ifs <;> simp

lemma torusSinCoeff_heatTruncL2 {α : ℝ} (hα : 0 ≤ α) {r : ℕ}
    (f : UnitAddTorus.PeriodicSobolev 1 1 r) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusSinCoeff (heatTruncL2 α f K t) k =
      if (k 0).natAbs ≤ K then
        Real.exp (-(UnitAddTorus.periodicFreqSq 1 k * α * t)) *
          UnitAddTorus.torusSinCoeff f.val k
      else 0 := by
  dsimp [heatTruncL2]
  rw [UnitAddTorus.torusSinCoeff_ofRealFourierCoeffs zero_lt_one _ _
      (fun j ↦ by simp [periodicFreqSq_neg, torusCosCoeff_neg])
      (fun j ↦ by simp [periodicFreqSq_neg, torusSinCoeff_neg]) _ k,
    max_eq_left hα, max_eq_left ht]
  split_ifs <;> simp

/-- Spectral Fourier truncation bound: for any `r : ℕ`, `K ≥ 1`, `α ≥ 0`, `t ≥ 0`, and
`f : PeriodicSobolev 1 1 r` with `sobolevDerivEnergy f ≤ 1`,
`‖heatSolutionL2 α f t - heatTruncL2 α f K t‖ ≤ (K : ℝ) ^ (-(r : ℝ))`. -/
theorem norm_heatSolutionL2_sub_heatTruncL2_le {α : ℝ} (hα : 0 ≤ α) {r : ℕ}
    (f : UnitAddTorus.PeriodicSobolev 1 1 r) (hE : sobolevDerivEnergy f ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ‖heatSolutionL2 α f t - heatTruncL2 α f K t‖ ≤ ((K : ℝ) ^ (-(r : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsq_le : ‖heatSolutionL2 α f t - heatTruncL2 α f K t‖ ^ 2 ≤
      ((K : ℝ) ^ (-(2 * r : ℝ))) * sobolevDerivEnergy f := by
    refine hasSum_le (fun k ↦ ?_)
      (hasSum_norm_sq_periodicBoxMeasure zero_lt_one (heatSolutionL2 α f t - heatTruncL2 α f K t))
      ((summable_sobolevDerivEnergy f).hasSum.mul_left _)
    rw [one_pow, one_mul, torusCosCoeff_sub_periodic zero_lt_one,
      torusSinCoeff_sub_periodic zero_lt_one,
      torusCosCoeff_heatSolutionL2 hα f ht k, torusCosCoeff_heatTruncL2 hα f K ht k,
      torusSinCoeff_heatSolutionL2 hα f ht k, torusSinCoeff_heatTruncL2 hα f K ht k]
    by_cases hk : (k 0).natAbs ≤ K
    · simp only [hk, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact mul_nonneg (Real.rpow_nonneg hK_pos.le _)
        (mul_nonneg (pow_nonneg (periodicFreqSq_nonneg 1 k) r) (by positivity))
    · simp only [hk, ↓reduceIte, sub_zero]
      have hK_lt_abs : (K : ℝ) < |(k 0 : ℝ)| := by
        simpa [Int.cast_abs] using (show (K : ℝ) < ((k 0).natAbs : ℝ) by
          exact_mod_cast Nat.lt_of_not_le hk)
      have hK_le_freq : (K : ℝ) ^ 2 ≤ periodicFreqSq 1 k := by
        rw [periodicFreqSq_one_fin1, show (2 * Real.pi * (k 0 : ℝ)) ^ 2 =
            (2 * Real.pi * |(k 0 : ℝ)|) ^ 2 by rw [mul_pow, mul_pow, ← sq_abs (k 0 : ℝ)]; ring]
        exact pow_le_pow_left₀ hK_pos.le (by nlinarith [Real.pi_gt_three, abs_nonneg (k 0 : ℝ)]) 2
      have hrpow_inv : ((K : ℝ) ^ (-(2 * r : ℝ))) * ((K : ℝ) ^ 2) ^ r = 1 := by
        rw [← pow_mul, ← Real.rpow_natCast (K : ℝ), ← Real.rpow_add hK_pos,
          show -(2 * (r : ℝ)) + ((2 * r : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
      have hweight_ge1 : 1 ≤ ((K : ℝ) ^ (-(2 * r : ℝ))) * (periodicFreqSq 1 k) ^ r := by
        calc (1 : ℝ) = ((K : ℝ) ^ (-(2 * r : ℝ))) * ((K : ℝ) ^ 2) ^ r := hrpow_inv.symm
          _ ≤ ((K : ℝ) ^ (-(2 * r : ℝ))) * (periodicFreqSq 1 k) ^ r :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK_le_freq r)
                (Real.rpow_nonneg hK_pos.le _)
      have hexp_le1 : Real.exp (-(periodicFreqSq 1 k * α * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <|
          mul_nonneg (mul_nonneg (periodicFreqSq_nonneg 1 k) hα) ht
      have hexp_sq : Real.exp (-(periodicFreqSq 1 k * α * t)) ^ 2 ≤ 1 := by
        nlinarith [Real.exp_pos (-(periodicFreqSq 1 k * α * t))]
      rw [show (Real.exp (-(periodicFreqSq 1 k * α * t)) * torusCosCoeff f.val k) ^ 2 +
            (Real.exp (-(periodicFreqSq 1 k * α * t)) * torusSinCoeff f.val k) ^ 2 =
          Real.exp (-(periodicFreqSq 1 k * α * t)) ^ 2 *
            (torusCosCoeff f.val k ^ 2 + torusSinCoeff f.val k ^ 2) by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hexp_sq.trans hweight_ge1) (by positivity)
  have hrpow_sq : ((K : ℝ) ^ (-(r : ℝ))) ^ 2 = (K : ℝ) ^ (-(2 * r : ℝ)) := by
    rw [← Real.rpow_natCast ((K : ℝ) ^ (-(r : ℝ))) 2, ← Real.rpow_mul hK_pos.le]
    congr 1; push_cast; ring
  have hsq_le' :
      ‖heatSolutionL2 α f t - heatTruncL2 α f K t‖ ^ 2 ≤ ((K : ℝ) ^ (-(r : ℝ))) ^ 2 := by
    rw [hrpow_sq]
    exact hsq_le.trans <| (mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hK_pos.le _)).trans_eq
      (mul_one _)
  nlinarith [norm_nonneg (heatSolutionL2 α f t - heatTruncL2 α f K t),
    Real.rpow_nonneg hK_pos.le (-(r : ℝ))]

/-! ### Bridge from Continuous Functions on `[0, 1]` to `Lp ℝ 2 (periodicBoxMeasure 1 1)` -/

/-- `MemLp 2` membership for the periodic `(0, 1]`-lift of a continuous real function. -/
lemma memLp_liftIoc (g : ℝ → ℝ) (hg : Continuous g) :
    MemLp (fun z : UnitAddTorus (Fin 1) ↦ AddCircle.liftIoc 1 0 g (z 0)) 2
      (UnitAddTorus.periodicBoxMeasure 1 1) := by
  have hmeas : Measurable (fun z : UnitAddTorus (Fin 1) ↦ AddCircle.liftIoc 1 0 g (z 0)) :=
    (hg.measurable.comp (measurable_subtype_coe.comp
      (AddCircle.measurableEquivIoc 1 0).measurable)).comp (measurable_pi_apply 0)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall fun z ↦ ?_)
  have hmem := (AddCircle.equivIoc 1 0 (z 0)).2
  exact hM _ ⟨hmem.1.le, by linarith [hmem.2]⟩

/-- Lift a continuous real function `g : ℝ → ℝ` (restricted to `(0, 1]`) into
`Lp ℝ 2 (periodicBoxMeasure 1 1)` via `AddCircle.liftIoc 1 0 g`. -/
def liftIocToTorusLp (g : ℝ → ℝ) (hg : Continuous g) :
    Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1) :=
  (memLp_liftIoc g hg).toLp _

lemma coeFn_liftIocToTorusLp (g : ℝ → ℝ) (hg : Continuous g) :
    (liftIocToTorusLp g hg : UnitAddTorus (Fin 1) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure 1 1]
      fun z ↦ AddCircle.liftIoc 1 0 g (z 0) :=
  MemLp.coeFn_toLp (memLp_liftIoc g hg)

/-- `L²([0, 1])` norm bound from a uniform `L^∞([0, 1])` bound between continuous functions. -/
theorem norm_liftIocToTorusLp_sub_le {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g₁ x - g₂ x| ≤ M) :
    ‖liftIocToTorusLp g₁ hg₁ - liftIocToTorusLp g₂ hg₂‖ ≤ M := by
  let diff : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1) :=
    liftIocToTorusLp g₁ hg₁ - liftIocToTorusLp g₂ hg₂
  have hae : ∀ᵐ z ∂(UnitAddTorus.periodicBoxMeasure 1 1), ‖diff z‖ ≤ M := by
    filter_upwards [Lp.coeFn_sub (liftIocToTorusLp g₁ hg₁) (liftIocToTorusLp g₂ hg₂),
      coeFn_liftIocToTorusLp g₁ hg₁, coeFn_liftIocToTorusLp g₂ hg₂] with z hsub h1 h2
    change ‖((liftIocToTorusLp g₁ hg₁ - liftIocToTorusLp g₂ hg₂ :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1)) : UnitAddTorus (Fin 1) → ℝ) z‖ ≤ M
    rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
    have hmem := (AddCircle.equivIoc 1 0 (z 0)).2
    simpa [AddCircle.liftIoc] using hbd _ ⟨hmem.1.le, by linarith [hmem.2]⟩
  have hmeas_univ : measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 1) = 1 := by
    ext; simp [measureUnivNNReal, periodicBoxMeasure_univ]
  simpa [hmeas_univ] using Lp.norm_le_of_ae_bound (f := diff) hM hae

private lemma sinMode_eq_im_mFourier (n : ℕ) (z : UnitAddTorus (Fin 1)) :
    AddCircle.liftIoc 1 0 (fun x ↦ Real.sin (2 * Real.pi * (n : ℝ) * x)) (z 0) =
      (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (n : ℤ)) z).im := by
  obtain ⟨x, hx, hzx⟩ := AddCircle.eq_coe_Ioc (z 0)
  have hz_eq : z = fun _ : Fin 1 ↦ (x : UnitAddCircle) := by ext i; fin_cases i; exact hzx.symm
  rw [hz_eq, AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using hx),
    TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one,
    show (2 : ℂ) * Real.pi * Complex.I * ((n : ℤ) * (x : ℂ)) =
      ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  simp

private lemma integral_mFourier_fin1 (q : Fin 1 → ℤ) :
    ∫ z : UnitAddTorus (Fin 1), mFourier q z = if q = 0 then (1 : ℂ) else 0 := by
  have h := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := Fin 1) q 0
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at h
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, smul_eq_mul, one_mul] at h
  rw [h]; by_cases hq : q = 0 <;> simp [hq, eq_comm]

private lemma torusCoeff_sinMode_aux (n : ℕ) (hn : 1 ≤ n) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusCosCoeff
        (liftIocToTorusLp (fun x ↦ Real.sin (2 * Real.pi * (n : ℝ) * x)) (by fun_prop)) k = 0 ∧
    UnitAddTorus.torusSinCoeff
        (liftIocToTorusLp (fun x ↦ Real.sin (2 * Real.pi * (n : ℝ) * x)) (by fun_prop)) k =
      if k = (fun _ ↦ (n : ℤ)) then -(1 / 2 : ℝ)
      else if k = (fun _ ↦ -(n : ℤ)) then (1 / 2 : ℝ) else 0 := by
  have hae : (liftIocToTorusLp (fun x ↦ Real.sin (2 * Real.pi * (n : ℝ) * x)) (by fun_prop) :
        UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      fun z ↦ (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (n : ℤ)) z).im := by
    filter_upwards [(ae_periodicBoxMeasure_iff zero_lt_one).mp
      (coeFn_liftIocToTorusLp (fun x ↦ Real.sin (2 * Real.pi * (n : ℝ) * x)) (by fun_prop))] with
      z hz
    rw [hz, sinMode_eq_im_mFourier]
  let m : Fin 1 → ℤ := fun _ ↦ (n : ℤ)
  have hint_m : ∀ q : Fin 1 → ℤ,
      Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier q z) volume :=
    fun q ↦ (mFourier q).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : (m - k = 0) ↔ (k = m) := by rw [sub_eq_zero, eq_comm]
  have h2 : (-m - k = 0) ↔ (k = -m) :=
    ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ by rw [h, sub_self]⟩
  have hm_ne_neg : m ≠ -m := fun h ↦ by have h0 := congrFun h 0; dsimp [m] at h0; omega
  have hcx : ∫ z : UnitAddTorus (Fin 1), mFourier (-k) z * ((mFourier m z).im : ℂ) =
      (1 / (2 * Complex.I) : ℂ) *
        ((if k = m then (1 : ℂ) else 0) - (if k = -m then (1 : ℂ) else 0)) := by
    have hpt : ∀ z : UnitAddTorus (Fin 1),
        mFourier (-k) z * ((mFourier m z).im : ℂ) =
          (1 / (2 * Complex.I) : ℂ) * (mFourier (m - k) z - mFourier (-m - k) z) := fun z ↦ by
      have him : mFourier m z - starRingEnd ℂ (mFourier m z) =
          2 * Complex.I * (mFourier m z).im := by apply Complex.ext <;> simp; ring
      have ha1 : mFourier (m - k) z = mFourier m z * mFourier (-k) z := by
        rw [sub_eq_add_neg, mFourier_add]
      have ha2 : mFourier (-m - k) z = starRingEnd ℂ (mFourier m z) * mFourier (-k) z := by
        rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
      rw [ha1, ha2, ← sub_mul, him]
      field_simp [Complex.I_ne_zero]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      integral_sub (hint_m _) (hint_m _), integral_mFourier_fin1, integral_mFourier_fin1]
    simp only [h1, h2]
  have hint_cx : Integrable (fun z : UnitAddTorus (Fin 1) ↦
      mFourier (-k) z * ((mFourier m z).im : ℂ)) volume := by
    have hcont : Continuous (fun z : UnitAddTorus (Fin 1) ↦
        mFourier (-k) z * ((mFourier m z).im : ℂ)) :=
      (mFourier (-k)).continuous.mul
        (Complex.continuous_ofReal.comp (Complex.continuous_im.comp (mFourier m).continuous))
    exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · rw [torusCosCoeff_congr_ae hae, torusCosCoeff_def,
      show (fun z : UnitAddTorus (Fin 1) ↦ (mFourier (-k) z).re • (mFourier m z).im) =
        fun z ↦ (mFourier (-k) z * ((mFourier m z).im : ℂ)).re from funext fun z ↦ by simp]
    change ∫ z, Complex.reCLM _ = 0
    rw [Complex.reCLM.integral_comp_comm hint_cx, Complex.reCLM_apply, hcx]
    by_cases hkm : k = m
    · subst hkm; simp [hm_ne_neg]
    · by_cases hknm : k = -m
      · subst hknm; simp [hm_ne_neg.symm]
      · simp [hkm, hknm]
  · rw [torusSinCoeff_congr_ae hae, torusSinCoeff_def,
      show (fun z : UnitAddTorus (Fin 1) ↦ (mFourier (-k) z).im • (mFourier m z).im) =
        fun z ↦ (mFourier (-k) z * ((mFourier m z).im : ℂ)).im from funext fun z ↦ by simp]
    change ∫ z, Complex.imCLM _ = _
    rw [Complex.imCLM.integral_comp_comm hint_cx, Complex.imCLM_apply, hcx]
    change _ = if k = m then -(1 / 2 : ℝ) else if k = -m then (1 / 2 : ℝ) else 0
    by_cases hkm : k = m
    · subst hkm; simp [hm_ne_neg]
    · by_cases hknm : k = -m
      · subst hknm; simp [hm_ne_neg.symm]
      · simp [hkm, hknm]

private lemma coeFn_finset_sum_lp {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1)) :
    ((∑ j ∈ s, g j : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1)) :
        UnitAddTorus (Fin 1) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure 1 1]
      fun z ↦ ∑ j ∈ s, (g j : UnitAddTorus (Fin 1) → ℝ) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1)] with z hz
    simpa using hz
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (g j) (∑ i ∈ s, g i), ih] with z hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert hj]

private lemma torusCosCoeff_finset_sum_periodic {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1)) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusCosCoeff
        ((∑ j ∈ s, g j : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1)) :
          UnitAddTorus (Fin 1) → ℝ) k =
      ∑ j ∈ s, UnitAddTorus.torusCosCoeff (g j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using torusCosCoeff_zero_periodic (d := 1) (L := 1) zero_lt_one k
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      torusCosCoeff_add_periodic zero_lt_one (g j) (∑ i ∈ s, g i) k, ih]

private lemma torusSinCoeff_finset_sum_periodic {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1)) (k : Fin 1 → ℤ) :
    UnitAddTorus.torusSinCoeff
        ((∑ j ∈ s, g j : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1)) :
          UnitAddTorus (Fin 1) → ℝ) k =
      ∑ j ∈ s, UnitAddTorus.torusSinCoeff (g j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using torusSinCoeff_zero_periodic (d := 1) (L := 1) zero_lt_one k
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      torusSinCoeff_add_periodic zero_lt_one (g j) (∑ i ∈ s, g i) k, ih]

/-- For an odd-sine initial condition `f`, `heatTruncL2 α f K t` equals the `L²([0, 1])` lift of
`x ↦ heatReconstructOp K (heatTimeStepOp α K t (fun j ↦ heatSineCoeff f j)) x`. -/
theorem heatTruncL2_eq_liftIocToTorusLp {α : ℝ} (hα : 0 ≤ α) {r : ℕ}
    (f : UnitAddTorus.PeriodicSobolev 1 1 r) (hodd : IsOddSinePeriodic f)
    (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    heatTruncL2 α f K t =
      liftIocToTorusLp
        (fun x ↦ heatReconstructOp K (heatTimeStepOp α K t (fun j ↦ heatSineCoeff f j)) x)
        (by unfold heatReconstructOp; fun_prop) := by
  let a : Fin K → ℝ := heatTimeStepOp α K t (fun j ↦ heatSineCoeff f j)
  let base : Fin K → Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1) := fun j ↦
    liftIocToTorusLp (fun x ↦ Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * x)) (by fun_prop)
  have hsum_lp : liftIocToTorusLp (fun x ↦ heatReconstructOp K a x)
      (by unfold heatReconstructOp; fun_prop) = ∑ j : Fin K, a j • base j := by
    apply Lp.ext
    have hterm : ∀ j : Fin K,
        (↑(a j • base j) : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 1]
          fun z ↦ a j * AddCircle.liftIoc 1 0
            (fun x ↦ Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * x)) (z 0) := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (a j) (base j),
        coeFn_liftIocToTorusLp (fun x ↦ Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * x))
          (by fun_prop)] with z hs hb
      rw [hs, Pi.smul_apply, smul_eq_mul, hb]
    filter_upwards [coeFn_liftIocToTorusLp (fun x ↦ heatReconstructOp K a x)
        (by unfold heatReconstructOp; fun_prop),
      coeFn_finset_sum_lp Finset.univ (fun j ↦ a j • base j),
      ae_all_iff.mpr hterm] with z h1 h2 h3
    rw [h1, h2]
    simp only [AddCircle.liftIoc, heatReconstructOp_apply, Function.comp_apply,
      Set.domRestrict_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (h3 j).symm
  rw [hsum_lp]
  refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_heatTruncL2 hα f K ht k, hodd k, mul_zero, ite_self,
      torusCosCoeff_finset_sum_periodic]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [torusCosCoeff_smul_periodic zero_lt_one,
      (torusCoeff_sinMode_aux (j.1 + 1) (Nat.succ_pos _) k).1, mul_zero]
  · rw [torusSinCoeff_heatTruncL2 hα f K ht k, torusSinCoeff_finset_sum_periodic]
    have hcoeff : ∀ j : Fin K, torusSinCoeff (a j • base j) k = a j *
        (if k = (fun _ ↦ ((j.1 + 1 : ℕ) : ℤ)) then -(1 / 2 : ℝ)
        else if k = (fun _ ↦ -((j.1 + 1 : ℕ) : ℤ)) then (1 / 2 : ℝ) else 0) := fun j ↦ by
      rw [torusSinCoeff_smul_periodic zero_lt_one,
        (torusCoeff_sinMode_aux (j.1 + 1) (Nat.succ_pos _) k).2]
    simp_rw [hcoeff]
    by_cases hk0 : k 0 = 0
    · have hk_zero : k = 0 := by ext i; fin_cases i; exact hk0
      rw [hk_zero, torusSinCoeff_zero, mul_zero, ite_self]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have hne1 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ ((j.1 + 1 : ℕ) : ℤ) :=
        fun h ↦ by have h0 := congrFun h 0; simp only [Pi.zero_apply] at h0; omega
      have hne2 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ -((j.1 + 1 : ℕ) : ℤ) :=
        fun h ↦ by have h0 := congrFun h 0; simp only [Pi.zero_apply] at h0; omega
      simp only [hne1, hne2, ↓reduceIte, mul_zero]
    · by_cases hk_le : (k 0).natAbs ≤ K
      · simp only [hk_le, ↓reduceIte]
        have hpos_nat : 0 < (k 0).natAbs := Int.natAbs_pos.mpr hk0
        let idx : Fin K := ⟨(k 0).natAbs - 1, by omega⟩
        have hidx_succ : idx.1 + 1 = (k 0).natAbs := by dsimp [idx]; omega
        rw [Finset.sum_eq_single idx]
        · rcases lt_or_gt_of_ne hk0 with hlt | hgt
          · have hk_eq : k = fun _ ↦ -((idx.1 + 1 : ℕ) : ℤ) := by
              ext i; fin_cases i; change k 0 = _; rw [hidx_succ]; omega
            have hne_pos : (fun _ : Fin 1 ↦ -((idx.1 + 1 : ℕ) : ℤ)) ≠
                (fun _ : Fin 1 ↦ ((idx.1 + 1 : ℕ) : ℤ)) :=
              fun h ↦ by have h0 := congrFun h 0; dsimp at h0; omega
            rw [hk_eq]; simp only [hne_pos, ↓reduceIte]
            dsimp [a]
            have hsin_neg : torusSinCoeff f.val (fun _ : Fin 1 ↦ -((idx.1 : ℤ) + 1)) =
                -torusSinCoeff f.val (fun _ : Fin 1 ↦ (idx.1 : ℤ) + 1) :=
              torusSinCoeff_neg f.val (fun _ : Fin 1 ↦ (idx.1 : ℤ) + 1)
            rw [periodicFreqSq_one_fin1, hsin_neg]
            push_cast
            rw [show -((2 * Real.pi * -((idx.1 : ℝ) + 1)) ^ 2 * α * t) =
                -4 * Real.pi ^ 2 * ((idx.1 : ℝ) + 1) ^ 2 * α * t by ring]
            ring
          · have hk_eq : k = fun _ ↦ ((idx.1 + 1 : ℕ) : ℤ) := by
              ext i; fin_cases i; change k 0 = _; rw [hidx_succ]; omega
            rw [hk_eq]; simp only [↓reduceIte]
            dsimp [a]
            rw [periodicFreqSq_one_fin1]
            push_cast
            rw [show -((2 * Real.pi * ((idx.1 : ℝ) + 1)) ^ 2 * α * t) =
                -4 * Real.pi ^ 2 * ((idx.1 : ℝ) + 1) ^ 2 * α * t by ring]
            ring
        · intro j _ hj
          have hne1 : k ≠ fun _ ↦ ((j.1 + 1 : ℕ) : ℤ) := fun h ↦ hj <| Fin.ext <| by
            have h0 := congrFun h 0; dsimp [idx]; omega
          have hne2 : k ≠ fun _ ↦ -((j.1 + 1 : ℕ) : ℤ) := fun h ↦ hj <| Fin.ext <| by
            have h0 := congrFun h 0; dsimp [idx]; omega
          simp only [hne1, hne2, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_univ idx)).elim
      · simp only [hk_le, ↓reduceIte]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        have hne1 : k ≠ fun _ ↦ ((j.1 + 1 : ℕ) : ℤ) := fun h ↦ hk_le <| by
          have h0 := congrFun h 0; rw [h0]; simp; omega
        have hne2 : k ≠ fun _ ↦ -((j.1 + 1 : ℕ) : ℤ) := fun h ↦ hk_le <| by
          have h0 := congrFun h 0; rw [h0]; simp; omega
        simp only [hne1, hne2, ↓reduceIte, mul_zero]

/-- Continuity of `x ↦ Φ(t, c₁, ..., c_K, x)` for a `Real.tanh`-activated neural network. -/
lemma continuous_nnRealize_x {K : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = K + 2)
    (hout : Φ.outDim = 1) (t : ℝ) (c : Fin K → ℝ) :
    Continuous (fun x : ℝ ↦ Φ.realizeAt Real.tanh hin hout (Fin.snoc (Fin.cons t c) x) 0) := by
  have hcontΦ : Continuous (Φ.realizeAt Real.tanh hin hout) :=
    (Φ.contDiff_realizeAt (k := (⊤ : WithTop ℕ∞)) NeuralNetwork.contDiff_tanh hin hout).continuous
  have hcont_in : Continuous (fun x : ℝ ↦ (Fin.snoc (Fin.cons t c) x : Fin (K + 2) → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using continuous_id'
    · simpa only [Fin.snoc_castSucc] using continuous_const
  exact (continuous_apply 0).comp (hcontΦ.comp hcont_in)

/-- Realize a scalar neural network `Φ : NeuralNetwork.ANN` with input `(t, c₁, ..., c_K, x)` of
dimension `K + 2` as an element of `Lp ℝ 2 (periodicBoxMeasure 1 1)`. -/
def nnRealizeL2 {K : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = K + 2) (hout : Φ.outDim = 1)
    (t : ℝ) (c : Fin K → ℝ) : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1) :=
  liftIocToTorusLp
    (fun x ↦ Φ.realizeAt Real.tanh hin hout (Fin.snoc (Fin.cons t c) x) 0)
    (continuous_nnRealize_x Φ hin hout t c)

end PeriodicSobolevHeat

/-! ### Section 3: End-to-End Spectral PINN Approximation and `r = 0` Counterexample -/

section Theorem4

open NeuralNetwork

/-- End-to-end spectral PINN approximation for the 1D periodic heat equation with general
diffusivity `α > 0` and regularity order `r ≥ 1`: there exist `C > 0` and `c₀ > 0` such that for
every `0 < ε < 1`, setting `K = ⌈(3 / ε) ^ (1 / (r : ℝ))⌉₊`, we have `c₀ * ε ^ (-1 / r) ≤ K` and
a depth-`8` `Real.tanh`-MLP `Φ` with input `(t, c₁, ..., c_K, x)`, nonzero parameter count
`O(ε ^ (-3 / r) + ε ^ (-1 / r) * log²(ε ^ (-(1 + 1 / r))))`, and `L²([0, 1])` error `≤ ε`
uniformly over odd-sine `f : PeriodicSobolev 1 1 r` with `sobolevDerivEnergy f ≤ 1` and
`t ∈ [0, 1]`. -/
theorem thm4_spectral_pinn_heat_approx_of_pos {α : ℝ} (hα : 0 < α) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∃ c₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      let K : ℕ := ⌈(3 / ε) ^ (1 / (r : ℝ))⌉₊
      c₀ * ε ^ (-(1 : ℝ) / (r : ℝ)) ≤ (K : ℝ) ∧
      ∃ Φ : NeuralNetwork.ANN, ∃ hin : Φ.inDim = K + 2, ∃ hout : Φ.outDim = 1,
        Φ.length = 8 ∧
        (Φ.nonzeroParamCount : ℝ) ≤
          C * (ε ^ (-(3 : ℝ) / (r : ℝ)) +
            ε ^ (-(1 : ℝ) / (r : ℝ)) * (Real.log (ε ^ (-(1 + 1 / (r : ℝ))))) ^ 2) ∧
        ∀ (f : UnitAddTorus.PeriodicSobolev 1 1 r),
          IsOddSinePeriodic f → sobolevDerivEnergy f ≤ 1 →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖heatSolutionL2 α f t -
              nnRealizeL2 Φ hin hout t (fun k ↦ heatSineCoeff f k)‖ ≤ ε := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  obtain ⟨C₂, hC₂_pos, hThm2⟩ := thm2_timeStepping_approx hα
  obtain ⟨C₃, hC₃_pos, hThm3⟩ := thm3_reconstruction_approx (A := (2 : ℝ)) (by norm_num)
  let B_K : ℝ := 2 * (3 : ℝ) ^ (1 / (r : ℝ))
  have hBK_ge2 : 2 ≤ B_K := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / (r : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
    dsimp [B_K]; linarith
  let L_c : ℝ := Real.log (12 * B_K)
  let C_tot : ℝ := C₂ * (B_K ^ 3 + 2 * B_K * L_c ^ 2 + 2 * B_K) +
      C₃ * (B_K ^ 2 + 2 * B_K * L_c ^ 2 + 2 * B_K) + 14
  let c₀ : ℝ := (3 : ℝ) ^ (1 / (r : ℝ))
  refine ⟨C_tot, by dsimp [C_tot]; positivity, c₀, by positivity, fun {ε} hε0 hε1 ↦ ?_⟩
  let K : ℕ := ⌈(3 / ε) ^ (1 / (r : ℝ))⌉₊
  have h3e_gt1 : 1 < 3 / ε := (one_lt_div hε0).mpr (by linarith)
  have hpow_ge1 : 1 ≤ (3 / ε) ^ (1 / (r : ℝ)) := Real.one_le_rpow h3e_gt1.le (by positivity)
  have hK_ge_rpow : (3 / ε) ^ (1 / (r : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_ge1_real : (1 : ℝ) ≤ (K : ℝ) := hpow_ge1.trans hK_ge_rpow
  have hK_ge1 : 1 ≤ K := by exact_mod_cast hK_ge1_real
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have h3e_split : (3 / ε) ^ (1 / (r : ℝ)) = c₀ * ε ^ (-(1 : ℝ) / (r : ℝ)) := by
    dsimp [c₀]; rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε0.le),
      Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le, neg_div]
  have hK_lb : c₀ * ε ^ (-(1 : ℝ) / (r : ℝ)) ≤ (K : ℝ) := h3e_split ▸ hK_ge_rpow
  have hK_ub : (K : ℝ) ≤ B_K * ε ^ (-(1 : ℝ) / (r : ℝ)) := by
    have hle : (K : ℝ) ≤ 2 * (3 / ε) ^ (1 / (r : ℝ)) :=
      (natCast_ceil_le_add_one (by positivity)).trans (by linarith)
    rw [h3e_split] at hle; dsimp [B_K, c₀] at hle ⊢; linarith
  have hE1_ge1 : 1 ≤ ε ^ (-(1 : ℝ) / (r : ℝ)) := by
    rw [show -(1 : ℝ) / (r : ℝ) = -(1 / (r : ℝ)) by ring, Real.rpow_neg hε0.le,
      ← Real.inv_rpow hε0.le]
    exact Real.one_le_rpow ((one_lt_inv₀ hε0).mpr hε1).le (by positivity)
  have hE3_eq : (ε ^ (-(1 : ℝ) / (r : ℝ))) ^ 3 = ε ^ (-(3 : ℝ) / (r : ℝ)) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε0.le]; congr 1; push_cast; ring
  let ε_D : ℝ := ε / (12 * (K : ℝ))
  have hεD_pos : 0 < ε_D := by positivity
  obtain ⟨Φ_D, hinD, houtD, hlenD, hnnzD, happroxD⟩ :=
    hThm2 K hK_ge1 hεD_pos ((div_lt_one (by positivity)).mpr (by nlinarith))
  obtain ⟨Φ_R, hinR, houtR, hlenR, hnnzR, happroxR⟩ :=
    hThm3 K hK_ge1 (by positivity : 0 < ε / 3) (by linarith)
  let δ_x : ℝ := ε / (48 * Real.pi * (K : ℝ) ^ 2 + 1)
  obtain ⟨Φ_x, hinX, houtX, hlenX, hnnzX, happroxX⟩ :=
    exists_depth4_passThrough_Icc (by positivity : 0 < δ_x)
  obtain ⟨τ, hτ_pos, hτ_lin⟩ := exists_small_scale_tanh_linear (M := (2 : ℝ)) (by norm_num)
    (lt_min (lt_min hεD_pos (by norm_num : (0 : ℝ) < 1 / 2)) (by positivity : 0 < δ_x))
  let S_D : ANN := ANN.scalarMul τ Φ_D; let S_x : ANN := ANN.scalarMul τ Φ_x
  have hlenS : S_D.length = S_x.length := by
    rw [ANN.length_scalarMul, ANN.length_scalarMul, hlenD, hlenX]
  let Stage1 : ANN := S_D.parallel₂ S_x hlenS
  have hinS1 : Stage1.inDim = K + 2 := by
    change S_D.inDim + S_x.inDim = K + 2
    rw [ANN.inDim_scalarMul, ANN.inDim_scalarMul, hinD, hinX]
  have houtS1 : Stage1.outDim = K + 1 := by
    change S_D.outDim + S_x.outDim = K + 1
    rw [ANN.outDim_scalarMul, ANN.outDim_scalarMul, houtD, houtX]
  let D_inv : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
    τ⁻¹ • (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)
  have hcompR : Φ_R.inDim = (ANN.matrixANN D_inv).outDim := hinR
  let Stage2 : ANN := Φ_R.comp (ANN.matrixANN D_inv) hcompR
  have hjoin : Stage2.inDim = Stage1.outDim := houtS1.symm
  let Φ : ANN := Stage2.chainAct Stage1 hjoin
  have hinΦ : Φ.inDim = K + 2 := by rw [ANN.inDim_chainAct, hinS1]
  have houtΦ : Φ.outDim = 1 := by rw [ANN.outDim_chainAct]; exact houtR
  refine ⟨hK_lb, Φ, hinΦ, houtΦ, ?_, ?_, fun f hodd hE t ht ↦ ?_⟩
  · change (Stage2.chainAct Stage1 hjoin).length = 8
    rw [ANN.length_chainAct]
    have h1 : Stage1.length = 4 := by
      change (S_D.parallel₂ S_x hlenS).length = 4
      rw [ANN.length_parallel₂, ANN.length_scalarMul, hlenD]
    have h2 : Stage2.length = 4 := by
      change (Φ_R.comp (ANN.matrixANN D_inv) hcompR).length = 4
      rw [ANN.length_comp, hlenR, ANN.length_matrixANN]
    omega
  · have hnnz_sum : Φ.nonzeroParamCount ≤
        Φ_D.nonzeroParamCount + Φ_x.nonzeroParamCount + Φ_R.nonzeroParamCount := by
      change (Stage2.chainAct Stage1 hjoin).nonzeroParamCount ≤ _
      rw [ANN.nonzeroParamCount_chainAct]
      have h1 : Stage1.nonzeroParamCount ≤ Φ_D.nonzeroParamCount + Φ_x.nonzeroParamCount := by
        change (S_D.parallel₂ S_x hlenS).nonzeroParamCount ≤ _
        rw [ANN.nonzeroParamCount_parallel₂]
        exact Nat.add_le_add (ANN.nonzeroParamCount_scalarMul_le τ Φ_D)
          (ANN.nonzeroParamCount_scalarMul_le τ Φ_x)
      have h2 : Stage2.nonzeroParamCount ≤ Φ_R.nonzeroParamCount :=
        ANN.nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one Φ_R D_inv hcompR
          (diagMatrix_row_nz_le_one (K + 1) τ⁻¹)
      omega
    have hcast : (Φ.nonzeroParamCount : ℝ) ≤ (Φ_D.nonzeroParamCount : ℝ) +
        (Φ_x.nonzeroParamCount : ℝ) + (Φ_R.nonzeroParamCount : ℝ) := by exact_mod_cast hnnz_sum
    exact hcast.trans (thm4_param_count_bound hε0 hε1 hK_ge1_real hC₂_pos hC₃_pos hBK_ge2 hK_ub
      hE1_ge1 hE3_eq hnnzD (by exact_mod_cast hnnzX) hnnzR)
  · let c : Fin K → ℝ := fun k ↦ heatSineCoeff f k
    have hc_mem : ∀ k : Fin K, c k ∈ Set.Icc (-1 : ℝ) 1 :=
      fun k ↦ abs_le.mp (abs_heatSineCoeff_le_one hr f hE k.1)
    have hterm1 : ‖heatSolutionL2 α f t - heatTruncL2 α f K t‖ ≤ ε / 3 := by
      have h1 := norm_heatSolutionL2_sub_heatTruncL2_le hα.le f hE hK_ge1 ht.1
      have hinv : ((3 / ε) ^ (1 / (r : ℝ))) ^ (-(r : ℝ)) = ε / 3 := by
        rw [← Real.rpow_mul (by positivity),
          show (1 / (r : ℝ)) * -(r : ℝ) = -1 by field_simp [hr_pos.ne'],
          Real.rpow_neg_one, inv_div]
      exact h1.trans (hinv ▸ Real.rpow_le_rpow_of_nonpos (by positivity) hK_ge_rpow (by linarith))
    have hterm2 : ‖heatTruncL2 α f K t - nnRealizeL2 Φ hinΦ houtΦ t c‖ ≤ 2 * ε / 3 := by
      rw [heatTruncL2_eq_liftIocToTorusLp hα.le f hodd K ht.1]
      refine norm_liftIocToTorusLp_sub_le
        (by unfold heatReconstructOp; fun_prop)
        (continuous_nnRealize_x Φ hinΦ houtΦ t c) (by positivity) (fun x hx ↦ ?_)
      let a_ex : Fin K → ℝ := heatTimeStepOp α K t c
      let a_D : Fin K → ℝ := Φ_D.realizeAt Real.tanh hinD houtD (Fin.cons t c)
      let x_hat : ℝ := Φ_x.realizeAt Real.tanh hinX houtX (fun _ ↦ x) 0
      let a_mid : Fin K → ℝ := fun k ↦ τ⁻¹ * Real.tanh (τ * a_D k)
      let x_mid : ℝ := τ⁻¹ * Real.tanh (τ * x_hat)
      have hΦ_eval : Φ.realizeAt Real.tanh hinΦ houtΦ (Fin.snoc (Fin.cons t c) x) 0 =
          Φ_R.realizeAt Real.tanh hinR houtR (Fin.snoc a_mid x_mid) 0 := by
        have hinS2 : Stage2.inDim = K + 1 := rfl
        have hch := congrFun (realizeAt_chainAct Stage2 Stage1 hjoin Real.tanh hinS1 houtS1 hinS2
          houtR (Fin.snoc (Fin.cons t c) x)) 0
        have hs1 := realizeAt_stage1_parallel Φ_D Φ_x hinD houtD hinX houtX hlenS hinS1 houtS1
          (Fin.cons t c) x
        have hs2 : ∀ v : Fin (K + 1) → ℝ, Stage2.realizeAt Real.tanh hinS2 houtR v 0 =
            Φ_R.realizeAt Real.tanh hinR houtR (fun i ↦ τ⁻¹ * v i) 0 := fun v ↦ by
          have h1 := congrFun (ANN.realizeAt_comp Φ_R (ANN.matrixANN D_inv) hcompR Real.tanh
            rfl rfl hinR houtR v) 0
          have hmat : (ANN.matrixANN D_inv).realizeAt Real.tanh rfl rfl v =
              fun i ↦ τ⁻¹ * v i :=
            (ANN.realize_matrixANN D_inv Real.tanh v).trans
              (by ext i; simp [D_inv, Matrix.smul_mulVec])
          exact h1.trans (congrArg (fun w ↦ Φ_R.realizeAt Real.tanh hinR houtR w 0) hmat)
        have hsnoc : (fun i : Fin (K + 1) ↦ τ⁻¹ *
            multidimAct Real.tanh (Fin.snoc (fun k ↦ τ * a_D k) (τ * x_hat)) i) =
            Fin.snoc a_mid x_mid := by
          ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [a_mid, x_mid]
        exact hch.trans ((congrArg (fun v ↦ Stage2.realizeAt Real.tanh hinS2 houtR
          (multidimAct Real.tanh v) 0) hs1).trans ((hs2 _).trans
            (congrArg (fun w ↦ Φ_R.realizeAt Real.tanh hinR houtR w 0) hsnoc)))
      rw [hΦ_eval]
      have haD_err : ∀ k : Fin K, |a_D k - a_ex k| ≤ ε_D := fun k ↦ happroxD t c ht hc_mem k
      have haEx_le1 : ∀ k : Fin K, |a_ex k| ≤ 1 :=
        fun k ↦ abs_heatTimeStepOp_le hα.le K ht.1 (fun j ↦ abs_le.mpr (hc_mem j)) k
      have haD_le2 : ∀ k : Fin K, |a_D k| ≤ 2 := fun k ↦ by
        have htri := abs_add_le (a_D k - a_ex k) (a_ex k); rw [sub_add_cancel] at htri
        have hεD_le1 : ε_D ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        linarith [haD_err k, haEx_le1 k]
      have ha_mid_err : ∀ k : Fin K, |a_mid k - a_ex k| ≤ 2 * ε_D := fun k ↦ by
        have h1 : |a_mid k - a_D k| ≤ ε_D :=
          (hτ_lin (a_D k) (haD_le2 k)).trans ((min_le_left _ _).trans (min_le_left _ _))
        linarith [abs_sub_le (a_mid k) (a_D k) (a_ex k), haD_err k]
      have ha_mid_mem : ∀ k : Fin K, a_mid k ∈ Set.Icc (-2 : ℝ) 2 := fun k ↦ by
        apply abs_le.mp
        have htri := abs_add_le (a_mid k - a_ex k) (a_ex k); rw [sub_add_cancel] at htri
        have h1 : |a_mid k - a_D k| ≤ 1 / 2 :=
          (hτ_lin (a_D k) (haD_le2 k)).trans ((min_le_left _ _).trans (min_le_right _ _))
        have h2 : |a_D k - a_ex k| ≤ 1 / 2 := (haD_err k).trans
          ((div_le_iff₀ (by positivity : (0 : ℝ) < 12 * (K : ℝ))).mpr (by nlinarith))
        linarith [abs_sub_le (a_mid k) (a_D k) (a_ex k), haEx_le1 k]
      obtain ⟨hx_hat_mem, hx_hat_err⟩ := happroxX x hx
      have hx_mid_mem : x_mid ∈ Set.Icc (0 : ℝ) 1 :=
        tanh_mul_div_mem_Icc hτ_pos hx_hat_mem.1 hx_hat_mem.2
      have hx_mid_err : |x_mid - x| ≤ 2 * δ_x := by
        have hxb : |x_hat| ≤ 2 :=
          abs_le.mpr ⟨by linarith [hx_hat_mem.1], by linarith [hx_hat_mem.2]⟩
        have h1 : |x_mid - x_hat| ≤ δ_x := (hτ_lin x_hat hxb).trans (min_le_right _ _)
        linarith [abs_sub_le x_mid x_hat x]
      have herr_R : |heatReconstructOp K a_mid x_mid -
          Φ_R.realizeAt Real.tanh hinR houtR (Fin.snoc a_mid x_mid) 0| ≤ ε / 3 := by
        rw [abs_sub_comm]; exact happroxR a_mid x_mid ha_mid_mem hx_mid_mem
      have herr_a : |heatReconstructOp K a_ex x - heatReconstructOp K a_mid x| ≤ ε / 6 := by
        have h1 := abs_heatReconstructOp_sub_le K a_ex a_mid x
          (fun k ↦ by rw [abs_sub_comm]; exact ha_mid_err k)
        have h2 : (K : ℝ) * (2 * ε_D) = ε / 6 := by dsimp [ε_D]; field_simp [hK_pos.ne']; ring
        linarith
      have herr_x : |heatReconstructOp K a_mid x - heatReconstructOp K a_mid x_mid| ≤ ε / 6 := by
        have h1 := abs_heatReconstructOp_sub_x_le K a_mid x x_mid
          (fun k ↦ abs_le.mpr (ha_mid_mem k))
        rw [abs_sub_comm] at hx_mid_err
        have h3 : 2 * Real.pi * (K : ℝ) ^ 2 * 2 * |x - x_mid| ≤
            2 * Real.pi * (K : ℝ) ^ 2 * 2 * (2 * δ_x) := by gcongr
        have h2 : 2 * Real.pi * (K : ℝ) ^ 2 * 2 * (2 * δ_x) ≤ ε / 6 := by
          dsimp [δ_x]
          rw [show 2 * Real.pi * (K : ℝ) ^ 2 * 2 * (2 * (ε / (48 * Real.pi * (K : ℝ) ^ 2 + 1))) =
              (8 * Real.pi * (K : ℝ) ^ 2) * ε / (48 * Real.pi * (K : ℝ) ^ 2 + 1) by ring,
            div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
          nlinarith [Real.pi_pos]
        exact (h1.trans h3).trans h2
      linarith [abs_sub_le (heatReconstructOp K a_ex x) (heatReconstructOp K a_mid x)
        (heatReconstructOp K a_mid x_mid),
        abs_sub_le (heatReconstructOp K a_ex x) (heatReconstructOp K a_mid x_mid)
        (Φ_R.realizeAt Real.tanh hinR houtR (Fin.snoc a_mid x_mid) 0)]
    linarith [norm_sub_le_norm_sub_add_norm_sub (heatSolutionL2 α f t)
      (heatTruncL2 α f K t) (nnRealizeL2 Φ hinΦ houtΦ t c)]

/-- End-to-end spectral PINN approximation for the unit-diffusivity (`α = 1`) 1D periodic heat
equation with regularity order `r ≥ 1`. -/
theorem thm4_spectral_pinn_heat_approx {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∃ c₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      let K : ℕ := ⌈(3 / ε) ^ (1 / (r : ℝ))⌉₊
      c₀ * ε ^ (-(1 : ℝ) / (r : ℝ)) ≤ (K : ℝ) ∧
      ∃ Φ : NeuralNetwork.ANN, ∃ hin : Φ.inDim = K + 2, ∃ hout : Φ.outDim = 1,
        Φ.length = 8 ∧
        (Φ.nonzeroParamCount : ℝ) ≤
          C * (ε ^ (-(3 : ℝ) / (r : ℝ)) +
            ε ^ (-(1 : ℝ) / (r : ℝ)) * (Real.log (ε ^ (-(1 + 1 / (r : ℝ))))) ^ 2) ∧
        ∀ (f : UnitAddTorus.PeriodicSobolev 1 1 r),
          IsOddSinePeriodic f → sobolevDerivEnergy f ≤ 1 →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖heatSolutionL2 1 f t -
              nnRealizeL2 Φ hin hout t (fun k ↦ heatSineCoeff f k)‖ ≤ ε :=
  thm4_spectral_pinn_heat_approx_of_pos zero_lt_one hr

/-- Sharpness counterexample at `r = 0`: for every cutoff `K : ℕ`, `f(x) = sin(2π (K + 1) x)` lies
in `PeriodicSobolev 1 1 0` with `IsOddSinePeriodic f` and `sobolevDerivEnergy f ≤ 1`, yet
`heatTruncL2 1 f K 0 = 0` and `1 / 2 < ‖heatSolutionL2 1 f 0 - heatTruncL2 1 f K 0‖`. -/
theorem thm4_r_zero_counterexample (K : ℕ) :
    ∃ f : UnitAddTorus.PeriodicSobolev 1 1 0,
      IsOddSinePeriodic f ∧
      sobolevDerivEnergy f ≤ 1 ∧
      heatTruncL2 1 f K 0 = 0 ∧
      (1 / 2 : ℝ) < ‖heatSolutionL2 1 f 0 - heatTruncL2 1 f K 0‖ := by
  let g : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 1) :=
    liftIocToTorusLp (fun x ↦ Real.sin (2 * Real.pi * ((K + 1 : ℕ) : ℝ) * x)) (by fun_prop)
  let f : UnitAddTorus.PeriodicSobolev 1 1 0 := ⟨g, memPeriodicSobolev_zero_order zero_lt_one g⟩
  let m : Fin 1 → ℤ := fun _ ↦ ((K + 1 : ℕ) : ℤ)
  have hm_ne : m ≠ -m := fun h ↦ by have h0 := congrFun h 0; dsimp [m] at h0; omega
  have hcos_g : ∀ k : Fin 1 → ℤ, torusCosCoeff g k = 0 :=
    fun k ↦ (torusCoeff_sinMode_aux (K + 1) (Nat.succ_pos K) k).1
  have hsin_g : ∀ k : Fin 1 → ℤ, torusSinCoeff g k =
      if k = m then -(1 / 2 : ℝ) else if k = -m then (1 / 2 : ℝ) else 0 :=
    fun k ↦ (torusCoeff_sinMode_aux (K + 1) (Nat.succ_pos K) k).2
  have hnorm_sq : ‖g‖ ^ 2 = 1 / 2 := by
    have hfin : HasSum (fun k : Fin 1 → ℤ ↦
        (1 : ℝ) ^ 1 * (torusCosCoeff g k ^ 2 + torusSinCoeff g k ^ 2))
        (∑ k ∈ ({m, -m} : Finset (Fin 1 → ℤ)),
          (1 : ℝ) ^ 1 * (torusCosCoeff g k ^ 2 + torusSinCoeff g k ^ 2)) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hne1 : k ≠ m := fun h ↦ hk (by simp [h])
      have hne2 : k ≠ -m := fun h ↦ hk (by simp [h])
      rw [hcos_g k, hsin_g k]; simp only [hne1, hne2, ↓reduceIte]; norm_num
    have heq := (hasSum_norm_sq_periodicBoxMeasure zero_lt_one g).unique hfin
    rw [Finset.sum_pair hm_ne, hcos_g m, hcos_g (-m), hsin_g m, hsin_g (-m)] at heq
    simp only [hm_ne.symm, ↓reduceIte] at heq
    norm_num at heq; exact heq
  have hE : sobolevDerivEnergy f ≤ 1 := by
    rw [sobolevDerivEnergy_def]
    have hsum_eq : (∑' k : Fin 1 → ℤ, (periodicFreqSq 1 k) ^ 0 *
        (torusCosCoeff g k ^ 2 + torusSinCoeff g k ^ 2)) = ‖g‖ ^ 2 := by
      simpa only [pow_zero, one_pow, one_mul] using
        (hasSum_norm_sq_periodicBoxMeasure zero_lt_one g).tsum_eq
    change (∑' k : Fin 1 → ℤ, (periodicFreqSq 1 k) ^ 0 *
        (torusCosCoeff g k ^ 2 + torusSinCoeff g k ^ 2)) ≤ 1
    rw [hsum_eq, hnorm_sq]; norm_num
  have htrunc0 : heatTruncL2 1 f K 0 = 0 := by
    refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_heatTruncL2 zero_le_one f K le_rfl k, hcos_g k,
        torusCosCoeff_zero_periodic zero_lt_one]; simp
    · rw [torusSinCoeff_heatTruncL2 zero_le_one f K le_rfl k,
        torusSinCoeff_zero_periodic zero_lt_one]
      split_ifs with hk
      · have hne1 : k ≠ m := fun h ↦ by have h0 := congrFun h 0; dsimp [m] at h0; omega
        have hne2 : k ≠ -m := fun h ↦ by have h0 := congrFun h 0; dsimp [m] at h0; omega
        change Real.exp _ * torusSinCoeff g k = 0
        rw [hsin_g k]; simp only [hne1, hne2, ↓reduceIte, mul_zero]
      · rfl
  refine ⟨f, hcos_g, hE, htrunc0, ?_⟩
  rw [heatSolutionL2_zero_time zero_le_one, htrunc0, sub_zero]
  change (1 / 2 : ℝ) < ‖g‖; nlinarith [norm_nonneg g]

end Theorem4

/-! ### Section 4: Training Subspace `W_{20}`, Losses `L_0`, `L_D`, and Concrete Witnesses -/

section TrainingSetupAndWitnesses

open NeuralNetwork

/-- Initial-condition subspace `W_{20}`: trigonometric sine polynomials
`f(x) = ∑_{k=1}^{20} c_k sin(2π k x)` with `c ∈ [-1, 1]^{20}` and unit Euclidean norm. -/
def initSpaceW20 : Set (ℝ → ℝ) :=
  {f | ∃ c : Fin 20 → ℝ, (∀ k, c k ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∑ k : Fin 20, c k ^ 2) = 1 ∧ f = fun x ↦ heatReconstructOp 20 c x}

lemma initSpaceW20_def :
    initSpaceW20 = {f | ∃ c : Fin 20 → ℝ, (∀ k, c k ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∑ k : Fin 20, c k ^ 2) = 1 ∧ f = fun x ↦ heatReconstructOp 20 c x} := rfl

/-- Uniform 101-point sampling vector `f⃗ ∈ ℝ^{101}` on `[0, 1]` with `x_j = j / 100`. -/
def heatInitialSampleVec (f : ℝ → ℝ) : Fin 101 → ℝ :=
  fun j ↦ f ((j.1 : ℝ) / 100)

@[simp, grind =]
lemma heatInitialSampleVec_apply (f : ℝ → ℝ) (j : Fin 101) :
    heatInitialSampleVec f j = f ((j.1 : ℝ) / 100) := rfl

/-- Initial-condition training loss `L_0` expressed via `NeuralNetwork.dataLoss`. -/
def heatInitialDataLoss {N₀ : ℕ} (f_init : Fin N₀ → ℝ → ℝ)
    (u_tilde : (Fin 101 → ℝ) × ℝ × ℝ → ℝ) : ℝ :=
  NeuralNetwork.dataLoss
    (obs_x := fun p : Fin N₀ × Fin 101 ↦
      (heatInitialSampleVec (f_init p.1), (p.2.1 : ℝ) / 100, 0))
    (obs_u := fun p : Fin N₀ × Fin 101 ↦ f_init p.1 ((p.2.1 : ℝ) / 100))
    u_tilde

/-- Expanded formula for `heatInitialDataLoss`. -/
theorem heatInitialDataLoss_eq {N₀ : ℕ} (f_init : Fin N₀ → ℝ → ℝ)
    (u_tilde : (Fin 101 → ℝ) × ℝ × ℝ → ℝ) :
    heatInitialDataLoss f_init u_tilde =
      (∑ i : Fin N₀, ∑ j : Fin 101,
        (u_tilde (heatInitialSampleVec (f_init i), (j.1 : ℝ) / 100, 0) -
          f_init i ((j.1 : ℝ) / 100)) ^ 2) / (101 * (N₀ : ℝ)) := by
  rw [heatInitialDataLoss, NeuralNetwork.dataLoss_def, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring

/-- 1D heat-equation differential residual operator `∂u/∂t - α ∂²u/∂x²`. -/
def heatDifferentialResidual (α : ℝ) (u_tilde : (Fin 101 → ℝ) × ℝ × ℝ → ℝ)
    (p : (Fin 101 → ℝ) × ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ u_tilde (p.1, p.2.1, s)) p.2.2 -
    α * iteratedDeriv 2 (fun y ↦ u_tilde (p.1, y, p.2.2)) p.2.1

/-- Differential physics loss `L_D` expressed via `NeuralNetwork.physicsLoss`. -/
def heatDifferentialLoss {N : ℕ} (α : ℝ) (pts : Fin N → (Fin 101 → ℝ) × ℝ × ℝ)
    (u_tilde : (Fin 101 → ℝ) × ℝ × ℝ → ℝ) : ℝ :=
  NeuralNetwork.physicsLoss (heatDifferentialResidual α) (fun _ ↦ 0) pts u_tilde

/-- Expanded formula for `heatDifferentialLoss`. -/
theorem heatDifferentialLoss_eq {N : ℕ} (α : ℝ) (pts : Fin N → (Fin 101 → ℝ) × ℝ × ℝ)
    (u_tilde : (Fin 101 → ℝ) × ℝ × ℝ → ℝ) :
    heatDifferentialLoss α pts u_tilde =
      (∑ i : Fin N, |heatDifferentialResidual α u_tilde (pts i)| ^ 2) / (N : ℝ) := by
  rw [heatDifferentialLoss, NeuralNetwork.physicsLoss_def]
  simp [NeuralNetwork.physicsResidual_apply]

/-- Any exact mode `u(f⃗, x, t) = exp(-4π² k² α t) sin(2π k x)` satisfies
`heatDifferentialLoss = 0`. -/
theorem heatDifferentialLoss_exact_zero {N : ℕ} (α : ℝ) (k : ℕ)
    (pts : Fin N → (Fin 101 → ℝ) × ℝ × ℝ) :
    heatDifferentialLoss α pts
      (fun p ↦ Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * α * p.2.2) *
        Real.sin (2 * Real.pi * (k : ℝ) * p.2.1)) = 0 := by
  refine NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ pts fun i ↦ ?_
  dsimp [heatDifferentialResidual]
  set ω : ℝ := 2 * Real.pi * (k : ℝ); set c_t : ℝ := -4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * α
  have hdt : HasDerivAt (fun s ↦ Real.exp (c_t * s) * Real.sin (ω * (pts i).2.1))
      (c_t * Real.exp (c_t * (pts i).2.2) * Real.sin (ω * (pts i).2.1)) (pts i).2.2 := by
    have h1 : HasDerivAt (fun s ↦ c_t * s) c_t (pts i).2.2 := by
      simpa using (hasDerivAt_id (pts i).2.2).const_mul c_t
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_exp (c_t * (pts i).2.2)).comp (pts i).2.2 h1).mul_const
        (Real.sin (ω * (pts i).2.1))
  have hdx1 : ∀ y : ℝ, HasDerivAt (fun y ↦ Real.exp (c_t * (pts i).2.2) * Real.sin (ω * y))
      (Real.exp (c_t * (pts i).2.2) * (ω * Real.cos (ω * y))) y := fun y ↦ by
    have h1 : HasDerivAt (fun y ↦ ω * y) ω y := by simpa using (hasDerivAt_id y).const_mul ω
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_sin (ω * y)).comp y h1).const_mul (Real.exp (c_t * (pts i).2.2))
  have hdx2 : HasDerivAt (fun y ↦ Real.exp (c_t * (pts i).2.2) * (ω * Real.cos (ω * y)))
      (Real.exp (c_t * (pts i).2.2) * (-(ω ^ 2 * Real.sin (ω * (pts i).2.1)))) (pts i).2.1 := by
    have h1 : HasDerivAt (fun y ↦ ω * y) ω (pts i).2.1 := by
      simpa using (hasDerivAt_id (pts i).2.1).const_mul ω
    have h2 : HasDerivAt (fun y ↦ Real.cos (ω * y))
        (-Real.sin (ω * (pts i).2.1) * ω) (pts i).2.1 :=
      (Real.hasDerivAt_cos (ω * (pts i).2.1)).comp (pts i).2.1 h1
    have h3 := (h2.const_mul ω).const_mul (Real.exp (c_t * (pts i).2.2))
    convert h3 using 1; ring
  have hit2 : iteratedDeriv 2 (fun y ↦ Real.exp (c_t * (pts i).2.2) * Real.sin (ω * y))
      (pts i).2.1 = Real.exp (c_t * (pts i).2.2) * (-(ω ^ 2 * Real.sin (ω * (pts i).2.1))) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun y ↦ Real.exp (c_t * (pts i).2.2) * Real.sin (ω * y)) =
        fun y ↦ Real.exp (c_t * (pts i).2.2) * (ω * Real.cos (ω * y)) from
        funext fun y ↦ (hdx1 y).deriv]
    exact hdx2.deriv
  rw [hdt.deriv, hit2]; dsimp [c_t, ω]; ring

/-- The initial-condition loss `L_0` vanishes whenever `u_tilde (f⃗_i, x, 0) = f_i(x)`. -/
theorem heatInitialDataLoss_exact_zero {N₀ : ℕ} (f_init : Fin N₀ → ℝ → ℝ)
    (u_tilde : (Fin 101 → ℝ) × ℝ × ℝ → ℝ)
    (h : ∀ (i : Fin N₀) (j : Fin 101),
      u_tilde (heatInitialSampleVec (f_init i), (j.1 : ℝ) / 100, 0) =
        f_init i ((j.1 : ℝ) / 100)) :
    heatInitialDataLoss f_init u_tilde = 0 :=
  NeuralNetwork.dataLoss_eq_zero_of_exact _ _ fun p ↦ h p.1 p.2

/-- Non-vacuity witness showing `sin(2π x) ∈ initSpaceW20`. -/
theorem initSpaceW20_witness : (fun x ↦ Real.sin (2 * Real.pi * x)) ∈ initSpaceW20 := by
  refine ⟨fun k ↦ if k = 0 then 1 else 0, fun k ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single (0 : Fin 20)]
    · norm_num
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  · ext x; rw [heatReconstructOp_apply, Finset.sum_eq_single (0 : Fin 20)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Concrete witness for `thm3_reconstruction_approx` at `A = 2`, `K = 2`, `ε = 1 / 2`. -/
theorem thm3_reconstruction_approx_concrete :
    ∃ C > 0, ∃ Φ : NeuralNetwork.ANN, ∃ hin : Φ.inDim = 3, ∃ hout : Φ.outDim = 1,
      Φ.length = 4 ∧
      (Φ.nonzeroParamCount : ℝ) ≤ C * ((2 : ℝ) ^ 2 + (2 : ℝ) * (Real.log 4) ^ 2) ∧
      ∀ (a : Fin 2 → ℝ) (x : ℝ), (∀ k, a k ∈ Set.Icc (-2 : ℝ) 2) → x ∈ Set.Icc (0 : ℝ) 1 →
        |Φ.realizeAt Real.tanh hin hout (Fin.snoc a x) 0 - heatReconstructOp 2 a x| ≤ 1 / 2 := by
  obtain ⟨C, hC, h⟩ := thm3_reconstruction_approx (A := (2 : ℝ)) (by norm_num)
  obtain ⟨Φ, hin, hout, hlen, hnnz, happ⟩ := h 2 (by omega) (ε := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  push_cast at hnnz
  have hlog : (2 : ℝ) * (1 / 2 : ℝ)⁻¹ = 4 := by norm_num
  rw [hlog] at hnnz
  exact ⟨C, hC, Φ, hin, hout, hlen, hnnz, happ⟩

/-- Concrete non-vacuity witness for `thm4_spectral_pinn_heat_approx` at `r = 1`, `ε = 1 / 2`
(with `K = 6`). -/
theorem thm4_spectral_pinn_heat_approx_concrete :
    ∃ C : ℝ, 0 < C ∧ ∃ Φ : NeuralNetwork.ANN, ∃ hin : Φ.inDim = 8, ∃ hout : Φ.outDim = 1,
      Φ.length = 8 ∧
      ∀ (f : UnitAddTorus.PeriodicSobolev 1 1 1),
        IsOddSinePeriodic f → sobolevDerivEnergy f ≤ 1 →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖heatSolutionL2 1 f t -
            nnRealizeL2 Φ hin hout t (fun k ↦ heatSineCoeff f k)‖ ≤ 1 / 2 := by
  obtain ⟨C, hC, _, _, h⟩ := thm4_spectral_pinn_heat_approx (r := 1) le_rfl
  obtain ⟨_, Φ, hin, hout, hlen, _, happ⟩ := h (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  generalize hK_eq : ⌈(3 / (1 / 2 : ℝ)) ^ (1 / ((1 : ℕ) : ℝ))⌉₊ = K at hin happ
  have hK6 : K = 6 := by rw [← hK_eq]; norm_num
  subst hK6
  exact ⟨C, hC, Φ, hin, hout, hlen, happ⟩

end TrainingSetupAndWitnesses

end Papers.arxiv_2302_05322
