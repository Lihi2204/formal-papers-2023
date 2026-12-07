module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Zelig, Shai Dekel, "Numerical Methods
   For PDEs Over Manifolds Using Spectral Physics Informed Neural Networks", arXiv:2302.05322
   (v3), https://arxiv.org/abs/2302.05322. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.TanhApproximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.TanhFunctionApprox
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Spectral PINN Time-Stepping Block and Theorem 2 for the 1D Heat Equation

Formalization of Section 4.1 and its Appendix proof
(L1511–1604) from Yuval Zelig and Shai Dekel, *Numerical Methods For PDEs Over Manifolds Using
Spectral Physics Informed Neural Networks* (`arXiv:2302.05322v3`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Exact time-stepping operator**: `heatTimeStepOp`,
  `heatTimeStepOp_def`, `heatTimeStepOp_apply`, `abs_heatTimeStepOp_le`,
  `heatTimeStepOp_zero_time`.
- **Realized time-stepping block (L496–509)**: `heatTimeStepLinearCoeff`,
  `heatTimeStepRealizedBlock`, `heatTimeStepRealizedBlock_eq`.
- **Theorem 2 (`thm2_timeStepping_approx`)**: existence of a `Real.tanh` neural network
  `Φ : NeuralNetwork.ANN` with `Φ.inDim = K + 1`, `Φ.outDim = K`, nonzero parameter count
  `O(K³ + K log²(ε⁻¹))`, and uniform sup-norm approximation error `≤ ε` on `[0, 1] × [-1, 1]^K`,
  together with smoothness `contDiff_thm2_network`.
- **Appendix exponent misprint witness & non-vacuity**: `heatTimeStepOpMisprint`,
  `heatTimeStepOp_misprint_ne_concrete`, `heatTimeStepOp_witness`,
  `thm2_timeStepping_approx_concrete`.

## Source correspondence

- `\label{realize-D}` (L492, L517): `heatTimeStepOp`, `heatTimeStepLinearCoeff`,
  `heatTimeStepRealizedBlock`, `heatTimeStepRealizedBlock_eq`.
- `\label{thm:2}` (L522–531, Appendix L1511–1604): `thm2_timeStepping_approx`,
  `contDiff_thm2_network`.

## Formalization Notes

- In the Appendix proof of Theorem 2 (`paper-revision-for-upload.tex`, lines 1549 and 1593–1596),
  equations `\eqref{approx-Ek}` and the exponent estimate print `e^{-2\pi^2 k^2 t}` and
  `e^{-2\pi^2 k^2 \alpha t}` in place of the exact heat-equation decay rate
  `e^{-4\pi^2 k^2 \alpha t}` from `\eqref{realize-D}` (lines 492 and 517). Theorem
  `heatTimeStepOp_misprint_ne_concrete` exhibits a concrete mismatch at `α = 1`, `K = 1`, `t = 1`,
  `c = ![1]`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2302_05322

/-! ### Exact Time-Stepping Operator and Realized Time-Stepping Block -/

section ExactAndRealized

/-- Exact 1D heat-equation spectral time-stepping operator `\mathcal{D}`: maps
`(t, c₁, ..., c_K)` to `(e^{-4π² k² α t} c_k)_{k=1}^K` for `k = i.1 + 1`. -/
def heatTimeStepOp (α : ℝ) (K : ℕ) (t : ℝ) (c : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ Real.exp (-4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t) * c k

lemma heatTimeStepOp_def (α : ℝ) (K : ℕ) (t : ℝ) (c : Fin K → ℝ) :
    heatTimeStepOp α K t c =
      fun k ↦ Real.exp (-4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t) * c k := rfl

@[simp, grind =]
lemma heatTimeStepOp_apply (α : ℝ) (K : ℕ) (t : ℝ) (c : Fin K → ℝ) (k : Fin K) :
    heatTimeStepOp α K t c k =
      Real.exp (-4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t) * c k := rfl

/-- At `t = 0`, the exact time-stepping operator reduces to the identity on coefficients. -/
@[simp, grind =]
theorem heatTimeStepOp_zero_time (α : ℝ) (K : ℕ) (c : Fin K → ℝ) :
    heatTimeStepOp α K 0 c = c := by
  ext k
  simp [heatTimeStepOp_apply]

/-- For `α ≥ 0`, `t ≥ 0`, and `|c k| ≤ M`, every output coordinate of `heatTimeStepOp` satisfies
`|heatTimeStepOp α K t c k| ≤ M`. -/
theorem abs_heatTimeStepOp_le {α : ℝ} (hα : 0 ≤ α) (K : ℕ) {t M : ℝ} (ht : 0 ≤ t)
    {c : Fin K → ℝ} (hc : ∀ k, |c k| ≤ M) (k : Fin K) :
    |heatTimeStepOp α K t c k| ≤ M := by
  rw [heatTimeStepOp_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_arg : -4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t ≤ 0 := by
    have h1 : 0 ≤ 4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t := by positivity
    linarith
  have hexp_le : Real.exp (-4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexp_arg
  calc Real.exp (-4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t) * |c k|
      ≤ 1 * |c k| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
    _ = |c k| := one_mul _
    _ ≤ M := hc k

/-- First linear layer of the realized time-stepping block: maps `t` to the vector
`(-4π² (k+1)² α t)_{k=0}^{K-1}`. -/
def heatTimeStepLinearCoeff (α : ℝ) (K : ℕ) (t : ℝ) : Fin K → ℝ :=
  (Matrix.of fun (k : Fin K) (_ : Fin 1) ↦
    -4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α).mulVec (fun _ ↦ t)

lemma heatTimeStepLinearCoeff_def (α : ℝ) (K : ℕ) (t : ℝ) :
    heatTimeStepLinearCoeff α K t =
      (Matrix.of fun (k : Fin K) (_ : Fin 1) ↦
        -4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α).mulVec (fun _ ↦ t) := rfl

@[simp, grind =]
lemma heatTimeStepLinearCoeff_apply (α : ℝ) (K : ℕ) (t : ℝ) (k : Fin K) :
    heatTimeStepLinearCoeff α K t k = -4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t := by
  simp [heatTimeStepLinearCoeff_def, Matrix.mulVec, dotProduct]

/-- Exact realized time-stepping block: composes the linear scaling layer
`heatTimeStepLinearCoeff`, the coordinatewise exponential nonlinearity `multidimAct Real.exp`,
and elementwise Hadamard multiplication with `c`. -/
def heatTimeStepRealizedBlock (α : ℝ) (K : ℕ) (t : ℝ) (c : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ NeuralNetwork.multidimAct Real.exp (heatTimeStepLinearCoeff α K t) k * c k

lemma heatTimeStepRealizedBlock_def (α : ℝ) (K : ℕ) (t : ℝ) (c : Fin K → ℝ) :
    heatTimeStepRealizedBlock α K t c =
      fun k ↦ NeuralNetwork.multidimAct Real.exp (heatTimeStepLinearCoeff α K t) k * c k := rfl

/-- The realized time-stepping block coincides identically with `heatTimeStepOp`. -/
@[simp, grind =]
theorem heatTimeStepRealizedBlock_eq (α : ℝ) (K : ℕ) (t : ℝ) (c : Fin K → ℝ) :
    heatTimeStepRealizedBlock α K t c = heatTimeStepOp α K t c := by
  ext k
  simp [heatTimeStepRealizedBlock_def, heatTimeStepOp_apply]

end ExactAndRealized

/-! ### Theorem 2: Approximation of the Time-Stepping Block by a Tanh MLP -/

section Theorem2

open NeuralNetwork

private lemma coordProjMatrix_row_nz_le_one (K : ℕ) (idx : Fin (K + 1)) (r : Fin 1) :
    ∑ j : Fin (K + 1), nzInd ((Matrix.of fun (_ : Fin 1) (j : Fin (K + 1)) ↦
      if j = idx then (1 : ℝ) else 0) r j) ≤ 1 := by
  rw [Finset.sum_eq_single idx]
  · simp [nzInd_le_one]
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact (hmem (Finset.mem_univ idx)).elim

private lemma coordProjMatrix_mulVec {K : ℕ} (idx : Fin (K + 1)) (x : Fin (K + 1) → ℝ) :
    (Matrix.of fun (_ : Fin 1) (j : Fin (K + 1)) ↦
      if j = idx then (1 : ℝ) else 0).mulVec x = fun _ ↦ x idx := by
  ext i
  fin_cases i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact (hmem (Finset.mem_univ idx)).elim

private lemma repMatrix_row_nz_le_one (d K : ℕ) (r : Fin (K * d)) :
    ∑ j : Fin d, nzInd ((ANN.extensionMatrix d K) r j) ≤ 1 := by
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  have hrow : ∀ j : Fin d, ANN.extensionMatrix d K (finProdFinEquiv (k, i)) j =
      if i = j then 1 else 0 := fun j ↦ by
    change (if (finProdFinEquiv.symm (finProdFinEquiv (k, i))).2 = j then 1 else 0) = _
    rw [Equiv.symm_apply_apply]
  simp only [hrow]
  rw [Finset.sum_eq_single i]
  · simp [nzInd_le_one]
  · intro j _ hj
    simp [hj.symm]
  · intro hmem
    exact (hmem (Finset.mem_univ i)).elim

private lemma natCast_ceil_pos_le {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x + 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · exact (Nat.ceil_lt_add_one hx).le

private lemma log_le_one_add_log_sq {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 1 + (Real.log u) ^ 2 := by
  have h0 : 0 ≤ Real.log u := Real.log_nonneg hu
  nlinarith [sq_nonneg (Real.log u - 1)]

private lemma sum_fin_succ_sq_le (K : ℕ) :
    ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by
  calc ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ _k : Fin K, (K : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
    _ = (K : ℝ) ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Uniform `Real.tanh`-MLP approximation of the spectral time-stepping operator `heatTimeStepOp`:
for any thermal diffusivity `α > 0`, there exists a constant `C > 0` such that for every cutoff
`K ≥ 1` and accuracy `0 < ε < 1`, there exists a `Real.tanh`-activated MLP network
`Φ : NeuralNetwork.ANN` with `Φ.inDim = K + 1`, `Φ.outDim = K`, depth `4`, nonzero parameter
count `(Φ.nonzeroParamCount : ℝ) ≤ C * ((K : ℝ) ^ 3 + (K : ℝ) * (Real.log (ε⁻¹)) ^ 2)`, and
uniform `ℓ^∞` approximation error
`‖Φ(t, c₁, ..., c_K) - heatTimeStepOp α K t c‖_∞ ≤ ε` for all `t ∈ [0, 1]` and
`c ∈ [-1, 1]^K`. -/
theorem thm2_timeStepping_approx {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (K : ℕ), 1 ≤ K → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ Φ : NeuralNetwork.ANN, ∃ hin : Φ.inDim = K + 1, ∃ hout : Φ.outDim = K,
        Φ.length = 4 ∧
        (Φ.nonzeroParamCount : ℝ) ≤ C * ((K : ℝ) ^ 3 + (K : ℝ) * (Real.log (ε⁻¹)) ^ 2) ∧
        ∀ (t : ℝ) (c : Fin K → ℝ), t ∈ Set.Icc (0 : ℝ) 1 → (∀ k, c k ∈ Set.Icc (-1 : ℝ) 1) →
          ∀ k : Fin K,
            |Φ.realizeAt Real.tanh hin hout (Fin.cons t c) k -
              heatTimeStepOp α K t c k| ≤ ε := by
  classical
  let log2 : ℝ := Real.log 2
  have hlog2 : 0 < log2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := 3 * (Real.pi ^ 2 * α / (2 * log2)) + 3 * (1 / log2) +
      (3 * ((Real.log 16) / log2 + 1) + 22 + 3 * (1 / log2))
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, fun K hK ε hε0 hε1 ↦ ?_⟩
  have hε4_pos : 0 < ε / 4 := by linarith
  -- Coordinate selector matrices from `Fin (K + 1)` to `Fin 1` (1 nonzero weight per row)
  let Wt : Matrix (Fin 1) (Fin (K + 1)) ℝ :=
    Matrix.of fun _ j ↦ if j = (0 : Fin (K + 1)) then 1 else 0
  let Wc : Fin K → Matrix (Fin 1) (Fin (K + 1)) ℝ := fun k ↦
    Matrix.of fun _ j ↦ if j = k.succ then 1 else 0
  -- Polynomial identity approximator `C₀` on `[-1, 1]` within `ε / 4` (depth 2, ≤ 7 params)
  obtain ⟨C₀, hinC₀, houtC₀, hlenC₀, _, hparamC₀, happroxC₀⟩ :=
    exists_tanh_ann_approx_polynomial (a := (-1 : ℝ)) (b := 1) (by norm_num)
      Polynomial.X hε4_pos
  have hdegX : (Polynomial.X : ℝ[X]).natDegree = 1 := Polynomial.natDegree_X
  rw [hdegX] at hparamC₀
  have hnnzC₀ : C₀.nonzeroParamCount ≤ 7 :=
    (C₀.nonzeroParamCount_le_paramCount).trans (by omega)
  let C : Fin K → ANN := fun k ↦ C₀.comp (ANN.matrixANN (Wc k)) (by rw [hinC₀]; rfl)
  have hinC : ∀ k, (C k).inDim = K + 1 := fun _ ↦ rfl
  have houtC : ∀ k, (C k).outDim = 1 := fun _ ↦ houtC₀
  have hlenC : ∀ k, (C k).length = 2 := fun k ↦ by
    change (C₀.comp (ANN.matrixANN (Wc k)) _).length = 2
    rw [ANN.length_comp, hlenC₀, ANN.length_matrixANN]
  have hnnzC : ∀ k, (C k).nonzeroParamCount ≤ 7 := fun k ↦
    (ANN.nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one C₀ (Wc k) _
      (coordProjMatrix_row_nz_le_one K k.succ)).trans hnnzC₀
  -- Exponential approximators `E₀ k` for `t ↦ exp (-4π² (k+1)² α t)` within `ε / 4`
  let a : Fin K → ℝ := fun k ↦ 4 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by positivity
  have hexE : ∀ k : Fin K, ∃ Φe : ANN, ∃ hine : Φe.inDim = 1, ∃ houte : Φe.outDim = 1,
      Φe.length = 2 ∧
      Φe.paramCount ≤ 3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |Φe.realizeAt Real.tanh hine houte (fun _ ↦ t) 0 - Real.exp (-a k * t)| < ε / 4 :=
    fun k ↦ exists_tanh_ann_approx_exp_neg (ha_nn k) hε4_pos
  let E₀ : Fin K → ANN := fun k ↦ Classical.choose (hexE k)
  have hE₀_spec : ∀ k : Fin K, ∃ hine : (E₀ k).inDim = 1, ∃ houte : (E₀ k).outDim = 1,
      (E₀ k).length = 2 ∧
      (E₀ k).paramCount ≤ 3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(E₀ k).realizeAt Real.tanh hine houte (fun _ ↦ t) 0 - Real.exp (-a k * t)| < ε / 4 :=
    fun k ↦ Classical.choose_spec (hexE k)
  let hinE₀ : ∀ k, (E₀ k).inDim = 1 := fun k ↦ Classical.choose (hE₀_spec k)
  let houtE₀ : ∀ k, (E₀ k).outDim = 1 :=
    fun k ↦ Classical.choose (Classical.choose_spec (hE₀_spec k))
  have hlenE₀ : ∀ k, (E₀ k).length = 2 :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hE₀_spec k))).1
  have hparamE₀ : ∀ k,
      (E₀ k).paramCount ≤ 3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hE₀_spec k))).2.1
  have happroxE₀ : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(E₀ k).realizeAt Real.tanh (hinE₀ k) (houtE₀ k) (fun _ ↦ t) 0 - Real.exp (-a k * t)| <
        ε / 4 :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hE₀_spec k))).2.2
  let E : Fin K → ANN := fun k ↦ (E₀ k).comp (ANN.matrixANN Wt) (by rw [hinE₀ k]; rfl)
  have hinE : ∀ k, (E k).inDim = K + 1 := fun _ ↦ rfl
  have houtE : ∀ k, (E k).outDim = 1 := fun k ↦ houtE₀ k
  have hlenE : ∀ k, (E k).length = 2 := fun k ↦ by
    change ((E₀ k).comp (ANN.matrixANN Wt) _).length = 2
    rw [ANN.length_comp, hlenE₀ k, ANN.length_matrixANN]
  have hnnzE : ∀ k,
      (E k).nonzeroParamCount ≤ 3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 :=
    fun k ↦
      (ANN.nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one (E₀ k) Wt _
        (coordProjMatrix_row_nz_le_one K 0)).trans
        ((E₀ k).nonzeroParamCount_le_paramCount.trans (hparamE₀ k))
  -- Domain `S` of inputs `x = Fin.cons t c` with `t ∈ [0, 1]` and `c k ∈ [-1, 1]`
  let S : Set (Fin (K + 1) → ℝ) :=
    {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ k : Fin K, x k.succ ∈ Set.Icc (-1 : ℝ) 1}
  have hC_eval : ∀ k (x : Fin (K + 1) → ℝ),
      (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0 =
        C₀.realizeAt Real.tanh hinC₀ houtC₀ (fun _ ↦ x k.succ) 0 := by
    intro k x
    have hcomp := ANN.realizeAt_comp C₀ (ANN.matrixANN (Wc k)) (by rw [hinC₀]; rfl) Real.tanh
      (rfl : (ANN.matrixANN (Wc k)).inDim = K + 1)
      (rfl : (ANN.matrixANN (Wc k)).outDim = 1) hinC₀ houtC₀ x
    have hcomp0 : (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0 =
        C₀.realizeAt Real.tanh hinC₀ houtC₀
          ((ANN.matrixANN (Wc k)).realizeAt Real.tanh rfl rfl x) 0 :=
      congrFun hcomp 0
    have hmat : (ANN.matrixANN (Wc k)).realizeAt Real.tanh
        (rfl : (ANN.matrixANN (Wc k)).inDim = K + 1)
        (rfl : (ANN.matrixANN (Wc k)).outDim = 1) x = fun _ ↦ x k.succ :=
      (ANN.realize_matrixANN (Wc k) Real.tanh x).trans (coordProjMatrix_mulVec k.succ x)
    exact hcomp0.trans (congrArg (fun v ↦ C₀.realizeAt Real.tanh hinC₀ houtC₀ v 0) hmat)
  have hE_eval : ∀ k (x : Fin (K + 1) → ℝ),
      (E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 =
        (E₀ k).realizeAt Real.tanh (hinE₀ k) (houtE₀ k) (fun _ ↦ x 0) 0 := by
    intro k x
    have hcomp := ANN.realizeAt_comp (E₀ k) (ANN.matrixANN Wt) (by rw [hinE₀ k]; rfl) Real.tanh
      (rfl : (ANN.matrixANN Wt).inDim = K + 1)
      (rfl : (ANN.matrixANN Wt).outDim = 1) (hinE₀ k) (houtE₀ k) x
    have hcomp0 : (E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 =
        (E₀ k).realizeAt Real.tanh (hinE₀ k) (houtE₀ k)
          ((ANN.matrixANN Wt).realizeAt Real.tanh rfl rfl x) 0 :=
      congrFun hcomp 0
    have hmat : (ANN.matrixANN Wt).realizeAt Real.tanh
        (rfl : (ANN.matrixANN Wt).inDim = K + 1)
        (rfl : (ANN.matrixANN Wt).outDim = 1) x = fun _ ↦ x 0 :=
      (ANN.realize_matrixANN Wt Real.tanh x).trans (coordProjMatrix_mulVec 0 x)
    exact hcomp0.trans
      (congrArg (fun v ↦ (E₀ k).realizeAt Real.tanh (hinE₀ k) (houtE₀ k) v 0) hmat)
  have hbdC : ∀ k, ∀ x ∈ S, |(C k).realizeAt Real.tanh (hinC k) (houtC k) x 0| ≤ 2 := by
    intro k x hx
    rw [hC_eval k x]
    have hck := happroxC₀ (x k.succ) (hx.2 k)
    rw [Polynomial.eval_X] at hck
    have hcx : |x k.succ| ≤ 1 := abs_le.mpr (hx.2 k)
    have htri : |C₀.realizeAt Real.tanh hinC₀ houtC₀ (fun _ ↦ x k.succ) 0| ≤
        |C₀.realizeAt Real.tanh hinC₀ houtC₀ (fun _ ↦ x k.succ) 0 - x k.succ| +
          |x k.succ| := by
      simpa only [sub_add_cancel] using
        abs_add_le (C₀.realizeAt Real.tanh hinC₀ houtC₀ (fun _ ↦ x k.succ) 0 - x k.succ)
          (x k.succ)
    linarith
  have hbdE : ∀ k, ∀ x ∈ S, |(E k).realizeAt Real.tanh (hinE k) (houtE k) x 0| ≤ 2 := by
    intro k x hx
    rw [hE_eval k x]
    have hek := happroxE₀ k (x 0) hx.1
    have hexp_le : |Real.exp (-a k * x 0)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha_nn k)) hx.1.1
    have htri : |(E₀ k).realizeAt Real.tanh (hinE₀ k) (houtE₀ k) (fun _ ↦ x 0) 0| ≤
        |(E₀ k).realizeAt Real.tanh (hinE₀ k) (houtE₀ k) (fun _ ↦ x 0) 0 -
            Real.exp (-a k * x 0)| + |Real.exp (-a k * x 0)| := by
      simpa only [sub_add_cancel] using
        abs_add_le ((E₀ k).realizeAt Real.tanh (hinE₀ k) (houtE₀ k) (fun _ ↦ x 0) 0 -
          Real.exp (-a k * x 0)) (Real.exp (-a k * x 0))
    linarith
  -- Parallel multiplication of `E k` and `C k` for each `k : Fin K`
  have hexΨ : ∀ k : Fin K, ∃ Ψk : ANN, ∃ hinΨ : Ψk.inDim = K + 1, ∃ houtΨ : Ψk.outDim = 1,
      Ψk.length = 4 ∧
      Ψk.nonzeroParamCount ≤ (E k).nonzeroParamCount + (C k).nonzeroParamCount + 11 ∧
      ∀ x ∈ S,
        |Ψk.realizeAt Real.tanh hinΨ houtΨ x 0 -
          (E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 *
            (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0| < ε / 4 :=
    fun k ↦ exists_tanh_ann_approx_parallel_mul (E k) (C k) (hinE k) (houtE k) (hlenE k)
      (hinC k) (houtC k) (hlenC k) S 2 2 (hbdE k) (hbdC k) hε4_pos
  let Ψ : Fin K → ANN := fun k ↦ Classical.choose (hexΨ k)
  have hΨ_spec : ∀ k : Fin K, ∃ hinΨ : (Ψ k).inDim = K + 1, ∃ houtΨ : (Ψ k).outDim = 1,
      (Ψ k).length = 4 ∧
      (Ψ k).nonzeroParamCount ≤ (E k).nonzeroParamCount + (C k).nonzeroParamCount + 11 ∧
      ∀ x ∈ S,
        |(Ψ k).realizeAt Real.tanh hinΨ houtΨ x 0 -
          (E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 *
            (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0| < ε / 4 :=
    fun k ↦ Classical.choose_spec (hexΨ k)
  let hinΨ : ∀ k, (Ψ k).inDim = K + 1 := fun k ↦ Classical.choose (hΨ_spec k)
  let houtΨ : ∀ k, (Ψ k).outDim = 1 :=
    fun k ↦ Classical.choose (Classical.choose_spec (hΨ_spec k))
  have hlenΨ : ∀ k, (Ψ k).length = 4 :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hΨ_spec k))).1
  have hnnzΨ : ∀ k,
      (Ψ k).nonzeroParamCount ≤ (E k).nonzeroParamCount + (C k).nonzeroParamCount + 11 :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hΨ_spec k))).2.1
  have happroxΨ : ∀ k, ∀ x ∈ S,
      |(Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 -
        (E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 *
          (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0| < ε / 4 :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hΨ_spec k))).2.2
  -- Assemble all `K` coordinates in parallel with sparse input fan-out `extensionANN (K + 1) K`
  let Φ_par : ANN := ANN.parallelizeConstInOut 4 (K + 1) 1 Ψ hlenΨ hinΨ houtΨ
  have hin_comp : Φ_par.inDim = (ANN.extensionANN (K + 1) K).outDim := by
    rw [ANN.inDim_parallelizeConstInOut, ANN.outDim_extensionANN]
  let Φ : ANN := Φ_par.comp (ANN.extensionANN (K + 1) K) hin_comp
  have hinΦ : Φ.inDim = K + 1 := rfl
  have houtΦ : Φ.outDim = K := by
    change Φ_par.outDim = K
    rw [ANN.outDim_parallelizeConstInOut, mul_one]
  refine ⟨Φ, hinΦ, houtΦ, ?_, ?_, fun t c ht hc k ↦ ?_⟩
  · change (Φ_par.comp (ANN.extensionANN (K + 1) K) hin_comp).length = 4
    rw [ANN.length_comp, ANN.length_parallelizeConstInOut (by decide : 1 ≤ 4),
      ANN.length_extensionANN]
  · have hnnz_le : Φ.nonzeroParamCount ≤ ∑ k : Fin K, (Ψ k).nonzeroParamCount := by
      change (Φ_par.comp (ANN.matrixANN (ANN.extensionMatrix (K + 1) K))
          hin_comp).nonzeroParamCount ≤ _
      exact (ANN.nonzeroParamCount_comp_matrixANN_le_of_row_card_le_one Φ_par
        (ANN.extensionMatrix (K + 1) K) hin_comp (repMatrix_row_nz_le_one (K + 1) K)).trans_eq
        (ANN.nonzeroParamCount_parallelizeConstInOut 4 (K + 1) 1 Ψ hlenΨ hinΨ houtΨ)
    have hnnz_cast : (Φ.nonzeroParamCount : ℝ) ≤
        ∑ k : Fin K, ((3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 : ℕ) + 18 : ℝ) := by
      have h1 : (Φ.nonzeroParamCount : ℝ) ≤ ∑ k : Fin K, ((Ψ k).nonzeroParamCount : ℝ) := by
        exact_mod_cast hnnz_le
      refine h1.trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hPsi_nat : (Ψ k).nonzeroParamCount ≤
          (3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4) + 18 := by
        have := hnnzΨ k
        have := hnnzE k
        have := hnnzC k
        omega
      exact_mod_cast hPsi_nat
    have hlog_inv_pos : 0 < Real.log (ε⁻¹) := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
    have hlog_eq : Real.log (4 / (ε / 4)) = Real.log 16 + Real.log (ε⁻¹) := by
      have heq : (4 : ℝ) / (ε / 4) = 16 * ε⁻¹ := by ring
      rw [heq, Real.log_mul (by norm_num) (inv_ne_zero hε0.ne')]
    let A₀ : ℝ := 3 * (Real.pi ^ 2 * α / (2 * log2))
    let B₀ : ℝ := 3 * (1 / log2)
    let C₀ : ℝ := 3 * ((Real.log 16) / log2 + 1) + 22 + 3 * (1 / log2)
    have hterm_le : ∀ k : Fin K,
        ((3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 : ℕ) + 18 : ℝ) ≤
          A₀ * ((k.1 + 1 : ℕ) : ℝ) ^ 2 + B₀ * (Real.log (ε⁻¹)) ^ 2 + C₀ := by
      intro k
      have harg_nn : 0 ≤ (a k / 8 + Real.log (4 / (ε / 4))) / log2 := by
        rw [hlog_eq]
        have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
        exact div_nonneg (add_nonneg (div_nonneg (ha_nn k) (by norm_num))
          (add_nonneg h16 hlog_inv_pos.le)) hlog2.le
      have hceil_le : (⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ : ℝ) ≤
          (a k / 8 + Real.log (4 / (ε / 4))) / log2 + 1 := natCast_ceil_pos_le harg_nn
      have hlog_sq : Real.log (ε⁻¹) ≤ 1 + (Real.log (ε⁻¹)) ^ 2 :=
        log_le_one_add_log_sq ((one_lt_inv₀ hε0).mpr hε1).le
      have ha_div : a k / 8 / log2 = (Real.pi ^ 2 * α / (2 * log2)) *
          ((k.1 + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp [a]
        ring
      have hsplit : (a k / 8 + Real.log (4 / (ε / 4))) / log2 + 1 =
          (Real.pi ^ 2 * α / (2 * log2)) * ((k.1 + 1 : ℕ) : ℝ) ^ 2 +
            (1 / log2) * Real.log (ε⁻¹) + ((Real.log 16) / log2 + 1) := by
        rw [hlog_eq, ← ha_div]
        ring
      have hmul3 : (3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 : ℕ) + 18 ≤
          3 * ((Real.pi ^ 2 * α / (2 * log2)) * ((k.1 + 1 : ℕ) : ℝ) ^ 2 +
            (1 / log2) * (1 + (Real.log (ε⁻¹)) ^ 2) + ((Real.log 16) / log2 + 1)) + 22 := by
        have hcast : ((3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 : ℕ) + 18 : ℝ) =
            3 * (⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ : ℝ) + 22 := by
          push_cast
          ring
        rw [hcast]
        have h1 : (⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ : ℝ) ≤
            (Real.pi ^ 2 * α / (2 * log2)) * ((k.1 + 1 : ℕ) : ℝ) ^ 2 +
              (1 / log2) * (1 + (Real.log (ε⁻¹)) ^ 2) + ((Real.log 16) / log2 + 1) := by
          calc (⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ : ℝ)
              ≤ (a k / 8 + Real.log (4 / (ε / 4))) / log2 + 1 := hceil_le
            _ = (Real.pi ^ 2 * α / (2 * log2)) * ((k.1 + 1 : ℕ) : ℝ) ^ 2 +
                  (1 / log2) * Real.log (ε⁻¹) + ((Real.log 16) / log2 + 1) := hsplit
            _ ≤ (Real.pi ^ 2 * α / (2 * log2)) * ((k.1 + 1 : ℕ) : ℝ) ^ 2 +
                  (1 / log2) * (1 + (Real.log (ε⁻¹)) ^ 2) + ((Real.log 16) / log2 + 1) := by
                gcongr
        linarith
      calc ((3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 : ℕ) + 18 : ℝ)
          ≤ 3 * ((Real.pi ^ 2 * α / (2 * log2)) * ((k.1 + 1 : ℕ) : ℝ) ^ 2 +
              (1 / log2) * (1 + (Real.log (ε⁻¹)) ^ 2) + ((Real.log 16) / log2 + 1)) + 22 := hmul3
        _ = A₀ * ((k.1 + 1 : ℕ) : ℝ) ^ 2 + B₀ * (Real.log (ε⁻¹)) ^ 2 + C₀ := by
            dsimp [A₀, B₀, C₀]
            ring
    have hK_le : (K : ℝ) ≤ (K : ℝ) ^ 3 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hKsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hc1_eq : c₁ = A₀ + B₀ + C₀ := rfl
    calc (Φ.nonzeroParamCount : ℝ)
        ≤ ∑ k : Fin K, ((3 * ⌈(a k / 8 + Real.log (4 / (ε / 4))) / log2⌉₊ + 4 : ℕ) + 18 : ℝ) :=
          hnnz_cast
      _ ≤ ∑ k : Fin K, (A₀ * ((k.1 + 1 : ℕ) : ℝ) ^ 2 + B₀ * (Real.log (ε⁻¹)) ^ 2 + C₀) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = A₀ * (∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ 2) +
            B₀ * (K : ℝ) * (Real.log (ε⁻¹)) ^ 2 + C₀ * (K : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ A₀ * (K : ℝ) ^ 3 + B₀ * ((K : ℝ) * (Real.log (ε⁻¹)) ^ 2) + C₀ * (K : ℝ) ^ 3 := by
          have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
          have hC₀ : 0 ≤ C₀ := by
            dsimp [C₀]
            have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
            positivity
          have hsum := mul_le_mul_of_nonneg_left (sum_fin_succ_sq_le K) hA₀
          have hC := mul_le_mul_of_nonneg_left hK_le hC₀
          linarith
      _ ≤ (A₀ + B₀ + C₀) * ((K : ℝ) ^ 3 + (K : ℝ) * (Real.log (ε⁻¹)) ^ 2) := by
          have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
          have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
          have hC₀ : 0 ≤ C₀ := by
            dsimp [C₀]
            have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
            positivity
          have hK3 : 0 ≤ (K : ℝ) ^ 3 := by positivity
          have hKl : 0 ≤ (K : ℝ) * (Real.log (ε⁻¹)) ^ 2 := by positivity
          nlinarith
      _ = c₁ * ((K : ℝ) ^ 3 + (K : ℝ) * (Real.log (ε⁻¹)) ^ 2) := by rw [← hc1_eq]
  · -- Coordinatewise approximation bound for `x = Fin.cons t c ∈ S`
    let x : Fin (K + 1) → ℝ := Fin.cons t c
    have hxS : x ∈ S := by
      refine ⟨ht, fun j ↦ ?_⟩
      simpa [x] using hc j
    have hreal_Φ : Φ.realizeAt Real.tanh hinΦ houtΦ x k =
        (Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 := by
      have harg : (k.cast houtΦ.symm : Fin Φ.outDim) = finProdFinEquiv (k, (0 : Fin 1)) := by
        apply Fin.ext
        change (k.cast houtΦ.symm).val = (finProdFinEquiv (k, (0 : Fin 1))).val
        rw [Fin.val_cast, finProdFinEquiv_apply_val]
        simp
      have h0 : Φ.realizeAt Real.tanh hinΦ houtΦ x k =
          Φ.realize Real.tanh x (finProdFinEquiv (k, (0 : Fin 1))) := by
        rw [ANN.realizeAt_apply]
        have hx0 : castVec hinΦ x = x := rfl
        rw [hx0]
        exact congrArg (Φ.realize Real.tanh x) harg
      have h1 : Φ.realize Real.tanh x (finProdFinEquiv (k, (0 : Fin 1))) =
          Φ_par.realize Real.tanh (concatVec (fun _ : Fin K ↦ x))
            (finProdFinEquiv (k, (0 : Fin 1))) := by
        have hc := congrFun (ANN.realize_comp_extensionANN (K + 1) K Φ_par hin_comp Real.tanh x)
          (finProdFinEquiv (k, (0 : Fin 1)))
        have hcast_eq : castVec hin_comp (concatVec (fun _ : Fin K ↦ x)) =
            concatVec (fun _ : Fin K ↦ x) := rfl
        rw [← hcast_eq]
        exact hc
      have hpar := congrFun (ANN.realize_parallelizeConstInOut 4 (K + 1) 1 Ψ hlenΨ hinΨ houtΨ
        Real.tanh (fun _ : Fin K ↦ x)) (finProdFinEquiv (k, (0 : Fin 1)))
      rw [h0, h1, hpar, concatVec_apply]
    have hmul_err := happroxΨ k x hxS
    have hEk_err : |(E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 - Real.exp (-a k * t)| <
        ε / 4 := by
      rw [hE_eval k x]
      simpa [x] using happroxE₀ k t ht
    have hCk_err : |(C k).realizeAt Real.tanh (hinC k) (houtC k) x 0 - c k| < ε / 4 := by
      rw [hC_eval k x]
      have hc_mem : c k ∈ Set.Icc (-1 : ℝ) 1 := hc k
      have h := happroxC₀ (c k) hc_mem
      rw [Polynomial.eval_X] at h
      simpa [x] using h
    have hexp_bound : |Real.exp (-a k * t)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha_nn k)) ht.1
    have hCk_bound : |(C k).realizeAt Real.tanh (hinC k) (houtC k) x 0| ≤ 2 := hbdC k x hxS
    have hprod_err :
        |(E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 *
            (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0 -
          Real.exp (-a k * t) * c k| < 3 * ε / 4 := by
      set eVal := (E k).realizeAt Real.tanh (hinE k) (houtE k) x 0
      set cVal := (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0
      have hsplit : eVal * cVal - Real.exp (-a k * t) * c k =
          (eVal - Real.exp (-a k * t)) * cVal + Real.exp (-a k * t) * (cVal - c k) := by ring
      rw [hsplit]
      calc |(eVal - Real.exp (-a k * t)) * cVal + Real.exp (-a k * t) * (cVal - c k)|
          ≤ |(eVal - Real.exp (-a k * t)) * cVal| + |Real.exp (-a k * t) * (cVal - c k)| :=
            abs_add_le _ _
        _ = |eVal - Real.exp (-a k * t)| * |cVal| + |Real.exp (-a k * t)| * |cVal - c k| := by
            rw [abs_mul, abs_mul]
        _ ≤ |eVal - Real.exp (-a k * t)| * 2 + 1 * |cVal - c k| := by gcongr
        _ < (ε / 4) * 2 + 1 * (ε / 4) := by linarith
        _ = 3 * ε / 4 := by ring
    have hOp_eq : heatTimeStepOp α K t c k = Real.exp (-a k * t) * c k := by
      rw [heatTimeStepOp_apply]
      dsimp [a]
      ring_nf
    rw [hreal_Φ, hOp_eq]
    have hlt : |(Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 - Real.exp (-a k * t) * c k| <
        ε := by
      calc |(Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 - Real.exp (-a k * t) * c k|
          ≤ |(Ψ k).realizeAt Real.tanh (hinΨ k) (houtΨ k) x 0 -
              (E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 *
                (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0| +
            |(E k).realizeAt Real.tanh (hinE k) (houtE k) x 0 *
              (C k).realizeAt Real.tanh (hinC k) (houtC k) x 0 -
                Real.exp (-a k * t) * c k| := abs_sub_le _ _ _
        _ < ε / 4 + 3 * ε / 4 := add_lt_add hmul_err hprod_err
        _ = ε := by ring
    exact hlt.le

/-- Smoothness (`ContDiff ℝ ⊤`) of any `Real.tanh` time-stepping network of input size `K + 1`
and output size `K`. -/
theorem contDiff_thm2_network {K : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = K + 1)
    (hout : Φ.outDim = K) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (Φ.realizeAt Real.tanh hin hout) :=
  Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout

end Theorem2

/-! ### Exponent Misprint Counterexample and Concrete Witnesses -/

section ErrataAndWitnesses

/-- Time-stepping operator with factor `2π²` in place of the heat-equation decay constant `4π²`. -/
def heatTimeStepOpMisprint (α : ℝ) (K : ℕ) (t : ℝ) (c : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ Real.exp (-2 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t) * c k

lemma heatTimeStepOpMisprint_def (α : ℝ) (K : ℕ) (t : ℝ) (c : Fin K → ℝ) :
    heatTimeStepOpMisprint α K t c =
      fun k ↦ Real.exp (-2 * Real.pi ^ 2 * ((k.1 + 1 : ℕ) : ℝ) ^ 2 * α * t) * c k := rfl

/-- Sharp counterexample proving that the `e^{-2π² k² α t}` decay operator disagrees with the
exact heat-equation decay operator `e^{-4π² k² α t}` at `α = 1`, `K = 1`, `t = 1`, `c = ![1]`. -/
theorem heatTimeStepOp_misprint_ne_concrete :
    heatTimeStepOpMisprint 1 1 1 ![1] 0 ≠ heatTimeStepOp 1 1 1 ![1] 0 := by
  simp only [heatTimeStepOpMisprint_def, heatTimeStepOp_apply, Fin.isValue, Fin.val_zero,
    zero_add, Nat.cast_one, one_pow, mul_one, Matrix.cons_val_zero]
  intro h
  have hinj : -2 * Real.pi ^ 2 = -4 * Real.pi ^ 2 := Real.exp_injective h
  have hpi : Real.pi ^ 2 = 0 := by linarith
  exact Real.pi_ne_zero (sq_eq_zero_iff.mp hpi)

/-- Non-vacuity witness for `heatTimeStepOp`, `heatTimeStepRealizedBlock`, and
`abs_heatTimeStepOp_le`. -/
theorem heatTimeStepOp_witness :
    heatTimeStepRealizedBlock 1 2 0 ![1 / 2, -1 / 2] = ![1 / 2, -1 / 2] ∧
      ∀ k : Fin 2, |heatTimeStepOp 1 2 (1 / 2) ![1 / 2, -1 / 2] k| ≤ 1 / 2 := by
  refine ⟨by simp, fun k ↦ abs_heatTimeStepOp_le zero_le_one 2 (by norm_num) (fun j ↦ ?_) k⟩
  fin_cases j <;> norm_num

/-- Concrete non-vacuity witness for `thm2_timeStepping_approx` at `α = 1`, `K = 2`, `ε = 1 / 2`:
there exists `C > 0` and an approximating depth-4 `Real.tanh` network with explicit
`nonzeroParamCount` bound and uniform error `≤ 1 / 2` on `[0, 1] × [-1, 1]^2`. -/
theorem thm2_timeStepping_approx_concrete :
    ∃ C > 0, ∃ Φ : NeuralNetwork.ANN, ∃ hin : Φ.inDim = 3, ∃ hout : Φ.outDim = 2,
      Φ.length = 4 ∧
      (Φ.nonzeroParamCount : ℝ) ≤ C * ((2 : ℝ) ^ 3 + (2 : ℝ) * (Real.log 2) ^ 2) ∧
      ∀ (t : ℝ) (c : Fin 2 → ℝ), t ∈ Set.Icc (0 : ℝ) 1 → (∀ k, c k ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ k : Fin 2,
          |Φ.realizeAt Real.tanh hin hout (Fin.cons t c) k -
            heatTimeStepOp 1 2 t c k| ≤ 1 / 2 := by
  obtain ⟨C, hC, hthm⟩ := thm2_timeStepping_approx (α := 1) zero_lt_one
  obtain ⟨Φ, hin, hout, hlen, hnnz, herr⟩ := hthm 2 (by decide) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hinv : ((1 / 2 : ℝ)⁻¹) = 2 := by norm_num
  rw [hinv] at hnnz
  exact ⟨C, hC, Φ, hin, hout, hlen, hnnz, herr⟩

end ErrataAndWitnesses

/-! ### Internal Depth-4 Pass-Through and Chained-Network Helpers -/

section ChainHelpers

open NeuralNetwork

private lemma tanh_eq_two_sigmoid_sub_one (s : ℝ) :
    Real.tanh s = 2 * Real.sigmoid (2 * s) - 1 := by
  have h := Real.sigmoid_eq_one_add_tanh_div_two (2 * s)
  rw [mul_div_cancel_left₀ s two_ne_zero] at h; linarith

private lemma hasDerivAt_tanh_sub_id' (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.tanh s - s) (-(Real.tanh t ^ 2)) t := by
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
  have hsub : HasDerivAt (fun s : ℝ ↦ 2 * Real.sigmoid (2 * s) - 1 - s)
      (2 * (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) - 1) t := by
    simpa using ((((Real.hasDerivAt_sigmoid (2 * t)).comp t h2t).const_mul 2).sub_const 1).fun_sub
      (hasDerivAt_id' t)
  rw [show (fun s : ℝ ↦ Real.tanh s - s) = fun s ↦ 2 * Real.sigmoid (2 * s) - 1 - s from
    funext fun s ↦ by rw [tanh_eq_two_sigmoid_sub_one]]
  convert hsub using 1; rw [tanh_eq_two_sigmoid_sub_one]; ring

/-- Nonnegativity of `Real.tanh` on `[0, ∞)`. -/
lemma tanh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.tanh u := by
  rw [tanh_eq_two_sigmoid_sub_one]
  have h := Real.sigmoid_le (by linarith : (0 : ℝ) ≤ 2 * u)
  rw [Real.sigmoid_zero] at h; linarith

/-- Upper bound `Real.tanh u ≤ u` on `[0, ∞)`. -/
lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have hcont : Continuous Real.tanh := by rw [funext tanh_eq_two_sigmoid_sub_one]; fun_prop
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Real.tanh s - s)
      (fun t ↦ -(Real.tanh t ^ 2)) hpos (hcont.sub continuous_id).continuousOn
      (fun t _ ↦ hasDerivAt_tanh_sub_id' t)
    have hnonpos : (Real.tanh u - u) / u ≤ 0 := by
      simpa [Real.tanh_zero] using hslope.symm.trans_le (neg_nonpos.mpr (sq_nonneg _))
    have hmul := div_mul_cancel₀ (Real.tanh u - u) hpos.ne'
    linarith [mul_nonpos_of_nonpos_of_nonneg hnonpos hpos.le]

/-- Cubic error bound `|tanh(u) - u| ≤ |u|³` for all `u : ℝ`. -/
lemma abs_tanh_sub_self_le (u : ℝ) : |Real.tanh u - u| ≤ |u| ^ 3 := by
  have hcont : Continuous Real.tanh := by rw [funext tanh_eq_two_sigmoid_sub_one]; fun_prop
  have habs_le : ∀ s : ℝ, |Real.tanh s| ≤ |s| := fun s ↦ by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg (tanh_nonneg_of_nonneg hs), abs_of_nonneg hs]
      exact tanh_le_self_of_nonneg hs
    · have hnp : Real.tanh s ≤ 0 := by
        have := tanh_nonneg_of_nonneg (neg_nonneg.mpr hs); rw [Real.tanh_neg] at this; linarith
      rw [abs_of_nonpos hnp, abs_of_nonpos hs, ← Real.tanh_neg]
      exact tanh_le_self_of_nonneg (neg_nonneg.mpr hs)
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Real.tanh s - s)
      (fun t ↦ -(Real.tanh t ^ 2)) hu (hcont.sub continuous_id).continuousOn
      (fun t _ ↦ hasDerivAt_tanh_sub_id' t)
    have heq : Real.tanh u - u = -(u * Real.tanh ξ ^ 2) := by
      simp only [Real.tanh_zero, sub_zero] at hslope; field_simp [hu.ne'] at hslope; linarith
    rw [heq, abs_neg, abs_mul, abs_pow, abs_of_pos hu]
    have hle : |ξ| ≤ u := by rw [abs_of_pos hξ.1]; exact hξ.2.le
    calc u * |Real.tanh ξ| ^ 2 ≤ u * |ξ| ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (habs_le ξ) 2) hu.le
      _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle 2) hu.le
      _ = u ^ 3 := by ring
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Real.tanh s - s)
      (fun t ↦ -(Real.tanh t ^ 2)) hu (hcont.sub continuous_id).continuousOn
      (fun t _ ↦ hasDerivAt_tanh_sub_id' t)
    have heq : Real.tanh u - u = (-u) * Real.tanh ξ ^ 2 := by
      simp only [Real.tanh_zero, sub_zero, zero_sub] at hslope
      field_simp [hu.ne] at hslope; linarith
    have hnu : 0 ≤ -u := by linarith
    rw [heq, abs_mul, abs_pow, abs_of_pos (neg_pos.mpr hu), abs_of_neg hu]
    have hle : |ξ| ≤ -u := by rw [abs_of_neg hξ.2]; linarith [hξ.1]
    calc (-u) * |Real.tanh ξ| ^ 2 ≤ (-u) * |ξ| ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (habs_le ξ) 2) hnu
      _ ≤ (-u) * (-u) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle 2) hnu
      _ = (-u) ^ 3 := by ring

/-- Small-scale linearisation of `Real.tanh`: for `M > 0`, `δ > 0`, there exists `τ > 0` with
`|τ⁻¹ * tanh(τ * y) - y| ≤ δ` for all `|y| ≤ M`. -/
lemma exists_small_scale_tanh_linear {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ y : ℝ, |y| ≤ M → |τ⁻¹ * Real.tanh (τ * y) - y| ≤ δ := by
  let τ : ℝ := min 1 (Real.sqrt (δ / M ^ 3))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  refine ⟨τ, hτ_pos, fun y hy ↦ ?_⟩
  have hτ_sq : τ ^ 2 ≤ δ / M ^ 3 := by
    have h2 := pow_le_pow_left₀ hτ_pos.le (min_le_right 1 (Real.sqrt (δ / M ^ 3))) 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  rw [show τ⁻¹ * Real.tanh (τ * y) - y = τ⁻¹ * (Real.tanh (τ * y) - τ * y) by
      field_simp [hτ_pos.ne'], abs_mul, abs_of_pos (inv_pos.mpr hτ_pos)]
  calc τ⁻¹ * |Real.tanh (τ * y) - τ * y|
      ≤ τ⁻¹ * |τ * y| ^ 3 := mul_le_mul_of_nonneg_left (abs_tanh_sub_self_le _) (by positivity)
    _ = τ ^ 2 * |y| ^ 3 := by
        rw [abs_mul, abs_of_pos hτ_pos, mul_pow]; field_simp [hτ_pos.ne']
    _ ≤ (δ / M ^ 3) * M ^ 3 :=
        mul_le_mul hτ_sq (pow_le_pow_left₀ (abs_nonneg _) hy 3) (by positivity) (by positivity)
    _ = δ := by field_simp [(pow_pos hM 3).ne']

/-- The scaled `tanh` linearisation preserves `[0, 1]`. -/
lemma tanh_mul_div_mem_Icc {τ x : ℝ} (hτ : 0 < τ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    τ⁻¹ * Real.tanh (τ * x) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (inv_pos.mpr hτ).le (tanh_nonneg_of_nonneg (mul_nonneg hτ.le hx0)), ?_⟩
  calc τ⁻¹ * Real.tanh (τ * x)
      ≤ τ⁻¹ * (τ * x) :=
        mul_le_mul_of_nonneg_left (tanh_le_self_of_nonneg (mul_nonneg hτ.le hx0)) (by positivity)
    _ = x := by field_simp [hτ.ne']
    _ ≤ 1 := hx1

/-- Each row of a scalar multiple of the identity matrix has at most one nonzero entry. -/
lemma diagMatrix_row_nz_le_one (n : ℕ) (s : ℝ) (r : Fin n) :
    ∑ j : Fin n, nzInd ((s • (1 : Matrix (Fin n) (Fin n) ℝ)) r j) ≤ 1 := by
  rw [Finset.sum_eq_single r]
  · exact nzInd_le_one _
  · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
  · intro h; exact (h (Finset.mem_univ r)).elim

/-- Dimension-transported realization of `ANN.chainAct`. -/
lemma realizeAt_chainAct {d₀ d₁ d₂ : ℕ} (Φ₂ Φ₁ : ANN) (h : Φ₂.inDim = Φ₁.outDim)
    (a : ℝ → ℝ) (hin₁ : Φ₁.inDim = d₀) (hout₁ : Φ₁.outDim = d₁)
    (hin₂ : Φ₂.inDim = d₁) (hout₂ : Φ₂.outDim = d₂) (x : Fin d₀ → ℝ) :
    (Φ₂.chainAct Φ₁ h).realizeAt a (by rw [ANN.inDim_chainAct, hin₁])
        (by rw [ANN.outDim_chainAct, hout₂]) x =
      Φ₂.realizeAt a hin₂ hout₂ (multidimAct a (Φ₁.realizeAt a hin₁ hout₁ x)) := by
  ext i
  rw [ANN.realizeAt_apply, ANN.realizeAt_apply]
  have h1 := congrFun (ANN.realize_chainAct Φ₂ Φ₁ h a (castVec hin₁ x)) (i.cast hout₂.symm)
  refine h1.trans (congrFun (congrArg (Φ₂.realize a) ?_) (i.cast hout₂.symm))
  ext j
  simp only [castVec_apply, multidimAct_apply, ANN.realizeAt_apply]
  rfl

/-- Depth-4 `Real.tanh` pass-through network on `[0, 1]` whose output remains in `[0, 1]` and
approximates the identity within `δ`, with `nonzeroParamCount ≤ 14`. -/
lemma exists_depth4_passThrough_Icc {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ANN, ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1,
      Φ.length = 4 ∧ Φ.nonzeroParamCount ≤ 14 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        |Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 - x| ≤ δ := by
  let δ₀ : ℝ := min (1 / 4) (δ / 6)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le_q : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hδ₀_le_d : δ₀ ≤ δ / 6 := min_le_right _ _
  let Q : ℝ[X] := Polynomial.C (1 - 2 * δ₀) * Polynomial.X + Polynomial.C δ₀
  have hdegQ : Q.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le (1 - 2 * δ₀) Polynomial.X).trans (by simp)
  obtain ⟨P₁, hin₁, hout₁, hlen₁, _, hparam₁, happrox₁⟩ :=
    exists_tanh_ann_approx_polynomial (a := (0 : ℝ)) (b := 1) zero_lt_one Q hδ₀_pos
  have hnnz₁ : P₁.nonzeroParamCount ≤ 7 := P₁.nonzeroParamCount_le_paramCount.trans (by omega)
  obtain ⟨τ, hτ_pos, hτ_lin⟩ := exists_small_scale_tanh_linear zero_lt_one hδ₀_pos
  let R : ℝ[X] := Polynomial.C ((1 - 2 * δ₀) * τ⁻¹) * Polynomial.X + Polynomial.C δ₀
  have hdegR : R.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le ((1 - 2 * δ₀) * τ⁻¹) Polynomial.X).trans (by simp)
  obtain ⟨P₂, hin₂, hout₂, hlen₂, _, hparam₂, happrox₂⟩ :=
    exists_tanh_ann_approx_polynomial (a := (0 : ℝ)) (b := 1) zero_lt_one R hδ₀_pos
  have hnnz₂ : P₂.nonzeroParamCount ≤ 7 := P₂.nonzeroParamCount_le_paramCount.trans (by omega)
  let S₁ : ANN := ANN.scalarMul τ P₁
  have hjoin : P₂.inDim = S₁.outDim := by rw [hin₂, ANN.outDim_scalarMul, hout₁]
  let Φ : ANN := P₂.chainAct S₁ hjoin
  have hinS₁ : S₁.inDim = 1 := by rw [ANN.inDim_scalarMul, hin₁]
  have houtS₁ : S₁.outDim = 1 := by rw [ANN.outDim_scalarMul, hout₁]
  refine ⟨Φ, by rw [ANN.inDim_chainAct, hinS₁], by rw [ANN.outDim_chainAct, hout₂],
    ?_, ?_, fun x hx ↦ ?_⟩
  · change (P₂.chainAct S₁ hjoin).length = 4
    rw [ANN.length_chainAct, ANN.length_scalarMul, hlen₁, hlen₂]
  · change (P₂.chainAct S₁ hjoin).nonzeroParamCount ≤ 14
    rw [ANN.nonzeroParamCount_chainAct]
    have hs1 : S₁.nonzeroParamCount ≤ 7 := (ANN.nonzeroParamCount_scalarMul_le τ P₁).trans hnnz₁
    omega
  · set y₁ : ℝ := P₁.realizeAt Real.tanh hin₁ hout₁ (fun _ ↦ x) 0
    have hy₁_err : |y₁ - ((1 - 2 * δ₀) * x + δ₀)| < δ₀ := by simpa [y₁, Q] using happrox₁ x hx
    have hy₁_mem : y₁ ∈ Set.Icc (0 : ℝ) 1 := by
      have habs := abs_lt.mp hy₁_err; constructor <;> nlinarith [hx.1, hx.2]
    have hy₁_diff : |y₁ - x| ≤ 2 * δ₀ := by
      have h1 : |((1 - 2 * δ₀) * x + δ₀) - x| ≤ δ₀ := by
        rw [show ((1 - 2 * δ₀) * x + δ₀) - x = δ₀ * (1 - 2 * x) by ring, abs_mul,
          abs_of_pos hδ₀_pos]
        nlinarith [abs_le.mpr (⟨by linarith [hx.2], by linarith [hx.1]⟩ : -1 ≤ 1 - 2 * x ∧ _)]
      linarith [abs_sub_le y₁ ((1 - 2 * δ₀) * x + δ₀) x]
    have hz_mem : Real.tanh (τ * y₁) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨tanh_nonneg_of_nonneg (mul_nonneg hτ_pos.le hy₁_mem.1),
        (abs_le.mp (Real.abs_tanh_lt_one _).le).2⟩
    have hz_scaled_mem : τ⁻¹ * Real.tanh (τ * y₁) ∈ Set.Icc (0 : ℝ) 1 :=
      tanh_mul_div_mem_Icc hτ_pos hy₁_mem.1 hy₁_mem.2
    have hΦ_eq : Φ.realizeAt Real.tanh (by rw [ANN.inDim_chainAct, hinS₁])
          (by rw [ANN.outDim_chainAct, hout₂]) (fun _ ↦ x) 0 =
        P₂.realizeAt Real.tanh hin₂ hout₂ (fun _ ↦ Real.tanh (τ * y₁)) 0 := by
      have hch := congrFun (realizeAt_chainAct P₂ S₁ hjoin Real.tanh hinS₁ houtS₁ hin₂ hout₂
        (fun _ ↦ x)) 0
      have hS1 : S₁.realizeAt Real.tanh hinS₁ houtS₁ (fun _ ↦ x) = fun _ ↦ τ * y₁ := by
        ext i; fin_cases i
        have hsm := congrFun (ANN.realizeAt_scalarMul (Φ := P₁) (r := τ) (a := Real.tanh)
          hin₁ hout₁ (fun _ ↦ x)) 0
        simp [S₁, y₁] at hsm ⊢
      exact hch.trans (congrArg (fun v ↦ P₂.realizeAt Real.tanh hin₂ hout₂ v 0)
        (by rw [hS1]; rfl))
    rw [hΦ_eq]
    set y₂ : ℝ := P₂.realizeAt Real.tanh hin₂ hout₂ (fun _ ↦ Real.tanh (τ * y₁)) 0
    have hy₂_err : |y₂ - ((1 - 2 * δ₀) * (τ⁻¹ * Real.tanh (τ * y₁)) + δ₀)| < δ₀ := by
      have h := happrox₂ (Real.tanh (τ * y₁)) hz_mem
      have heval : R.eval (Real.tanh (τ * y₁)) =
          (1 - 2 * δ₀) * (τ⁻¹ * Real.tanh (τ * y₁)) + δ₀ := by dsimp [R]; simp; ring
      rwa [heval] at h
    have hy₂_mem : y₂ ∈ Set.Icc (0 : ℝ) 1 := by
      have habs := abs_lt.mp hy₂_err; constructor <;> nlinarith [hz_scaled_mem.1, hz_scaled_mem.2]
    have hlin_err : |τ⁻¹ * Real.tanh (τ * y₁) - y₁| ≤ δ₀ :=
      hτ_lin y₁ (abs_le.mpr ⟨by linarith [hy₁_mem.1], hy₁_mem.2⟩)
    have hR_err : |((1 - 2 * δ₀) * (τ⁻¹ * Real.tanh (τ * y₁)) + δ₀) -
        (τ⁻¹ * Real.tanh (τ * y₁))| ≤ δ₀ := by
      set w := τ⁻¹ * Real.tanh (τ * y₁)
      rw [show ((1 - 2 * δ₀) * w + δ₀) - w = δ₀ * (1 - 2 * w) by ring, abs_mul,
        abs_of_pos hδ₀_pos]
      nlinarith [abs_le.mpr
        (⟨by linarith [hz_scaled_mem.2], by linarith [hz_scaled_mem.1]⟩ : -1 ≤ 1 - 2 * w ∧ _)]
    exact ⟨hy₂_mem, by
      linarith [abs_sub_le y₂ ((1 - 2 * δ₀) * (τ⁻¹ * Real.tanh (τ * y₁)) + δ₀)
        (τ⁻¹ * Real.tanh (τ * y₁)),
        abs_sub_le (τ⁻¹ * Real.tanh (τ * y₁)) y₁ x,
        abs_sub_le y₂ (τ⁻¹ * Real.tanh (τ * y₁)) x]⟩

/-- Realization of the Stage 1 parallelized block `parallel₂ (scalarMul τ Φ_D) (scalarMul τ Φ_x)`
evaluated at `Fin.snoc u x`. -/
lemma realizeAt_stage1_parallel {K : ℕ} {τ : ℝ} (Φ_D Φ_x : ANN)
    (hinD : Φ_D.inDim = K + 1) (houtD : Φ_D.outDim = K)
    (hinX : Φ_x.inDim = 1) (houtX : Φ_x.outDim = 1)
    (hlen : (ANN.scalarMul τ Φ_D).length = (ANN.scalarMul τ Φ_x).length)
    (hinS : ((ANN.scalarMul τ Φ_D).parallel₂ (ANN.scalarMul τ Φ_x) hlen).inDim = K + 2)
    (houtS : ((ANN.scalarMul τ Φ_D).parallel₂ (ANN.scalarMul τ Φ_x) hlen).outDim = K + 1)
    (u : Fin (K + 1) → ℝ) (x : ℝ) :
    ((ANN.scalarMul τ Φ_D).parallel₂ (ANN.scalarMul τ Φ_x) hlen).realizeAt Real.tanh
        hinS houtS (Fin.snoc u x) =
      Fin.snoc (fun k ↦ τ * Φ_D.realizeAt Real.tanh hinD houtD u k)
        (τ * Φ_x.realizeAt Real.tanh hinX houtX (fun _ ↦ x) 0) := by
  let S_D := ANN.scalarMul τ Φ_D; let S_x := ANN.scalarMul τ Φ_x
  have hinD' : S_D.inDim = K + 1 := by rw [ANN.inDim_scalarMul, hinD]
  have houtD' : S_D.outDim = K := by rw [ANN.outDim_scalarMul, houtD]
  have hinX' : S_x.inDim = 1 := by rw [ANN.inDim_scalarMul, hinX]
  have houtX' : S_x.outDim = 1 := by rw [ANN.outDim_scalarMul, houtX]
  have hin_app : Fin.append (castVec hinD' u) (castVec hinX' (fun _ ↦ x)) =
      castVec hinS (Fin.snoc u x) := by
    ext idx
    change Fin.append (castVec hinD' u) (castVec hinX' (fun _ ↦ x)) idx =
      (Fin.snoc u x : Fin (K + 2) → ℝ) (idx.cast hinS)
    by_cases hlt : idx.val < K + 1
    · have hlt' : idx.val < S_D.inDim := by omega
      have hidx : idx = Fin.castAdd S_x.inDim ⟨idx.val, hlt'⟩ := by apply Fin.ext; rfl
      rw [hidx, Fin.append_left, castVec_apply,
        show (Fin.castAdd S_x.inDim ⟨idx.val, hlt'⟩).cast hinS =
          (⟨idx.val, hlt⟩ : Fin (K + 1)).castSucc from by apply Fin.ext; rfl,
        Fin.snoc_castSucc]; rfl
    · have heq : idx.val = K + 1 := by have := idx.isLt; omega
      have hsub : idx.val - S_D.inDim < S_x.inDim := by omega
      have hidx : idx = Fin.natAdd S_D.inDim ⟨idx.val - S_D.inDim, hsub⟩ := by
        apply Fin.ext; simp only [Fin.val_natAdd]; omega
      have hlast : (Fin.natAdd S_D.inDim ⟨idx.val - S_D.inDim, hsub⟩).cast hinS =
          Fin.last (K + 1) := by
        apply Fin.ext
        change S_D.inDim + (idx.val - S_D.inDim) = (Fin.last (K + 1)).val
        rw [Fin.val_last]; omega
      rw [hidx, Fin.append_right, castVec_apply, hlast, Fin.snoc_last]
  ext j; rw [ANN.realizeAt_apply, ← hin_app]
  change (S_D.parallel₂ S_x hlen).realize Real.tanh
      (Fin.append (castVec hinD' u) (castVec hinX' (fun _ ↦ x))) (j.cast houtS.symm) = _
  rw [ANN.realize_parallel₂]
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp only [Fin.snoc_last]
    have hidx : (Fin.last K).cast houtS.symm =
        Fin.natAdd S_D.outDim ((0 : Fin 1).cast houtX'.symm) := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_last, Fin.val_natAdd, Fin.val_zero, add_zero, houtD']
    rw [hidx, Fin.append_right]
    have hx_eq := congrFun (ANN.realizeAt_scalarMul (Φ := Φ_x) (r := τ) (a := Real.tanh)
      hinX houtX (fun _ ↦ x)) 0
    simp only [S_x, ANN.realizeAt_apply, Pi.smul_apply, smul_eq_mul] at hx_eq ⊢
    exact hx_eq
  · simp only [Fin.snoc_castSucc]
    have hidx : k.castSucc.cast houtS.symm = Fin.castAdd S_x.outDim (k.cast houtD'.symm) := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_castAdd]
    rw [hidx, Fin.append_left]
    have hD_eq := congrFun (ANN.realizeAt_scalarMul (Φ := Φ_D) (r := τ) (a := Real.tanh)
      hinD houtD u) k
    simp only [S_D, ANN.realizeAt_apply, Pi.smul_apply, smul_eq_mul] at hD_eq ⊢
    exact hD_eq

/-- Pure algebraic parameter-count bound combining time-stepping, pass-through, and reconstruction
blocks into the end-to-end asymptotic estimate. -/
lemma thm4_alg_bound {C₂ C₃ B_K L_c L_ε E₁ E₃ nD nX nR k_r logD logR : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hBK : 0 ≤ B_K) (hk_nn : 0 ≤ k_r)
    (hE1_ge1 : 1 ≤ E₁) (hE3_eq : E₁ ^ 3 = E₃) (hk_ub : k_r ≤ B_K * E₁)
    (hlogD : logD ^ 2 ≤ 2 * L_c ^ 2 + 2 * L_ε ^ 2)
    (hlogR : logR ^ 2 ≤ 2 * L_c ^ 2 + 2 * L_ε ^ 2)
    (hnD : nD ≤ C₂ * (k_r ^ 3 + k_r * logD ^ 2)) (hnX : nX ≤ 14)
    (hnR : nR ≤ C₃ * (k_r ^ 2 + k_r * logR ^ 2)) :
    nD + nX + nR ≤
      (C₂ * (B_K ^ 3 + 2 * B_K * L_c ^ 2 + 2 * B_K) +
        C₃ * (B_K ^ 2 + 2 * B_K * L_c ^ 2 + 2 * B_K) + 14) * (E₃ + E₁ * L_ε ^ 2) := by
  have hE1_sq : 1 ≤ E₁ ^ 2 := one_le_pow₀ hE1_ge1
  have hE1_le_E3 : E₁ ≤ E₃ := by rw [← hE3_eq]; nlinarith
  have hE1sq_le_E3 : E₁ ^ 2 ≤ E₃ := by rw [← hE3_eq]; nlinarith
  have hK3 : k_r ^ 3 ≤ B_K ^ 3 * E₃ := by
    rw [← hE3_eq, ← mul_pow]; exact pow_le_pow_left₀ hk_nn hk_ub 3
  have hK2 : k_r ^ 2 ≤ B_K ^ 2 * E₃ := by
    have h := pow_le_pow_left₀ hk_nn hk_ub 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hE1sq_le_E3 (sq_nonneg B_K))
  have hKlog : ∀ l : ℝ, l ^ 2 ≤ 2 * L_c ^ 2 + 2 * L_ε ^ 2 →
      k_r * l ^ 2 ≤ 2 * B_K * L_c ^ 2 * E₃ + 2 * B_K * (E₁ * L_ε ^ 2) := fun l hl ↦ by
    calc k_r * l ^ 2 ≤ (B_K * E₁) * (2 * L_c ^ 2 + 2 * L_ε ^ 2) :=
          mul_le_mul hk_ub hl (sq_nonneg _) (mul_nonneg hBK (by linarith))
      _ = 2 * B_K * L_c ^ 2 * E₁ + 2 * B_K * (E₁ * L_ε ^ 2) := by ring
      _ ≤ 2 * B_K * L_c ^ 2 * E₃ + 2 * B_K * (E₁ * L_ε ^ 2) := by gcongr
  have hD := hnD.trans (mul_le_mul_of_nonneg_left (add_le_add hK3 (hKlog logD hlogD)) hC₂)
  have hR := hnR.trans (mul_le_mul_of_nonneg_left (add_le_add hK2 (hKlog logR hlogR)) hC₃)
  have hX : nX ≤ 14 * E₃ := hnX.trans (by linarith)
  have hE3_nn : 0 ≤ E₃ := by linarith
  have hEL_nn : 0 ≤ E₁ * L_ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg L_ε)
  have hC2_1 : 0 ≤ C₂ * (2 * B_K) := by positivity
  have hC3_1 : 0 ≤ C₃ * (2 * B_K) := by positivity
  have hC2_2 : 0 ≤ C₂ * (B_K ^ 3 + 2 * B_K * L_c ^ 2) := by positivity
  have hC3_2 : 0 ≤ C₃ * (B_K ^ 2 + 2 * B_K * L_c ^ 2) := by positivity
  nlinarith

/-- End-to-end parameter-count bound combining time-stepping, pass-through, and reconstruction
networks. -/
lemma thm4_param_count_bound {r K : ℕ} {ε C₂ C₃ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK_ge1 : (1 : ℝ) ≤ (K : ℝ)) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    {B_K : ℝ} (hBK : 2 ≤ B_K) (hK_ub : (K : ℝ) ≤ B_K * ε ^ (-(1 : ℝ) / (r : ℝ)))
    (hE1_ge1 : 1 ≤ ε ^ (-(1 : ℝ) / (r : ℝ)))
    (hE3_eq : (ε ^ (-(1 : ℝ) / (r : ℝ))) ^ 3 = ε ^ (-(3 : ℝ) / (r : ℝ)))
    {nD nX nR : ℝ}
    (hnD : nD ≤ C₂ * ((K : ℝ) ^ 3 + (K : ℝ) * (Real.log ((ε / (12 * (K : ℝ)))⁻¹)) ^ 2))
    (hnX : nX ≤ 14)
    (hnR : nR ≤ C₃ * ((K : ℝ) ^ 2 + (K : ℝ) * (Real.log ((K : ℝ) * (ε / 3)⁻¹)) ^ 2)) :
    nD + nX + nR ≤
      (C₂ * (B_K ^ 3 + 2 * B_K * (Real.log (12 * B_K)) ^ 2 + 2 * B_K) +
        C₃ * (B_K ^ 2 + 2 * B_K * (Real.log (12 * B_K)) ^ 2 + 2 * B_K) + 14) *
      (ε ^ (-(3 : ℝ) / (r : ℝ)) +
        ε ^ (-(1 : ℝ) / (r : ℝ)) * (Real.log (ε ^ (-(1 + 1 / (r : ℝ))))) ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hBK_pos : 0 < B_K := by linarith
  have hrp_prod : ε ^ (-(1 + 1 / (r : ℝ))) = ε ^ (-(1 : ℝ) / (r : ℝ)) * ε⁻¹ := by
    rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε0]; congr 1; ring
  have hεD_pos : 0 < ε / (12 * (K : ℝ)) := by positivity
  have hεD_lt1 : ε / (12 * (K : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hlogD_le : Real.log ((ε / (12 * (K : ℝ)))⁻¹) ≤
      Real.log (12 * B_K) + Real.log (ε ^ (-(1 + 1 / (r : ℝ)))) := by
    have hinv : (ε / (12 * (K : ℝ)))⁻¹ = 12 * (K : ℝ) * ε⁻¹ := by field_simp [hε0.ne', hK_pos.ne']
    have harg : 12 * (K : ℝ) * ε⁻¹ ≤ (12 * B_K) * ε ^ (-(1 + 1 / (r : ℝ))) := by
      rw [hrp_prod]
      have hmul : 12 * (K : ℝ) ≤ 12 * B_K * ε ^ (-(1 : ℝ) / (r : ℝ)) := by linarith
      exact (mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hε0.le)).trans_eq (by ring)
    rw [hinv]
    exact (Real.log_le_log (by positivity) harg).trans_eq
      (Real.log_mul (by positivity) (Real.rpow_pos_of_pos hε0 _).ne')
  have hlogD_sq : (Real.log ((ε / (12 * (K : ℝ)))⁻¹)) ^ 2 ≤
      2 * (Real.log (12 * B_K)) ^ 2 + 2 * (Real.log (ε ^ (-(1 + 1 / (r : ℝ))))) ^ 2 := by
    have hnn := Real.log_nonneg ((one_lt_inv₀ hεD_pos).mpr hεD_lt1).le
    have hsq := pow_le_pow_left₀ hnn hlogD_le 2
    nlinarith [sq_nonneg (Real.log (12 * B_K) - Real.log (ε ^ (-(1 + 1 / (r : ℝ)))))]
  have hlogR_le : Real.log ((K : ℝ) * (ε / 3)⁻¹) ≤
      Real.log (12 * B_K) + Real.log (ε ^ (-(1 + 1 / (r : ℝ)))) := by
    have hrew : (K : ℝ) * (ε / 3)⁻¹ = 3 * (K : ℝ) * ε⁻¹ := by field_simp [hε0.ne']
    have harg : 3 * (K : ℝ) * ε⁻¹ ≤ (12 * B_K) * ε ^ (-(1 + 1 / (r : ℝ))) := by
      rw [hrp_prod]
      have hmul : 3 * (K : ℝ) ≤ 12 * B_K * ε ^ (-(1 : ℝ) / (r : ℝ)) := by
        have : 0 ≤ B_K * ε ^ (-(1 : ℝ) / (r : ℝ)) := by positivity
        linarith
      exact (mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hε0.le)).trans_eq (by ring)
    rw [hrew]
    exact (Real.log_le_log (by positivity) harg).trans_eq
      (Real.log_mul (by positivity) (Real.rpow_pos_of_pos hε0 _).ne')
  have hlogR_sq : (Real.log ((K : ℝ) * (ε / 3)⁻¹)) ^ 2 ≤
      2 * (Real.log (12 * B_K)) ^ 2 + 2 * (Real.log (ε ^ (-(1 + 1 / (r : ℝ))))) ^ 2 := by
    have hge1 : 1 ≤ (K : ℝ) * (ε / 3)⁻¹ := by
      have h1 : 1 < (ε / 3)⁻¹ := (one_lt_inv₀ (by positivity)).mpr (by linarith)
      exact one_mul (1 : ℝ) ▸ mul_le_mul hK_ge1 h1.le zero_le_one hK_pos.le
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hge1) hlogR_le 2
    nlinarith [sq_nonneg (Real.log (12 * B_K) - Real.log (ε ^ (-(1 + 1 / (r : ℝ)))))]
  exact thm4_alg_bound hC₂.le hC₃.le hBK_pos.le hK_pos.le hE1_ge1 hE3_eq hK_ub
    hlogD_sq hlogR_sq hnD hnX hnR

end ChainHelpers

end Papers.arxiv_2302_05322

end
