module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Preliminaries, Variational Formulations, and Poisson Study Cases

Formalization of Section 2 (`src/2.preliminaries.tex`) and the
problem formulations, relative $L^2$ error metric, domains, and forcing terms of Sections 6.1–6.2
and 6.5 (`src/6.experiments.tex`) of Magueresse and Badia (2023),
*Adaptive quadratures for nonlinear approximation of low-dimensional PDEs using smooth neural
networks* (`arXiv:2303.11617`).

## Main declarations

- **Section 2.1**: `nnRealize`, `nnRealize_def`, `nnRealize_apply`, `nnRealize_dims_endpoints`,
  `nnRealize_single`, `nnRealize_cons`, `nnForward`, `nnForward_zero`, `nnForward_succ_lt`,
  `nnForward_succ_last`, `nnForward_succ_eq`, `nnForward_length`, `nnRealize_eq_nnForward`,
  `continuous_nnRealize`, `contDiff_nnRealize`, `contDiff_nnRealize_tanh`.
- **Section 2.2**: `l2Inner`, `l2NormSq`, `l2Inner_comm`, `l2NormSq_nonneg`,
  `l2NormSq_eq_eLpNorm_sq`, `l2NormSq_sub_eq`, `strongResidual`, `strongToWeakBilinear`,
  `strongToWeakLinear`, `weakEnergy`, `strongToWeakBilinear_symm`,
  `strongToWeakBilinear_self_nonneg`, `strongResidual_eq_weakEnergy_add_const`,
  `isMinOn_strongResidual_iff_weakEnergy`, `weakEnergy_add_eq`, `weakEnergy_le_of_variational_eq`.
- **Sections 6.1, 6.2, 6.5**: `euclidLaplacian`, `euclidLaplacian_eq_laplacian`,
  `strongPoissonResidual`, `strongPoissonBilinear`, `strongPoissonLinear`,
  `strongPoissonResidual_eq_weakEnergy_add_const`, `isMinOn_strongPoissonResidual_iff_weakEnergy`,
  `nitschePoissonBilinear`, `nitschePoissonLinear`, `nitschePoissonBilinear_symm`,
  `dirichletWeakBilinear`, `dirichletWeakLinear`, `relL2Error`, `relL2Error_eq_zero_iff`,
  `relL2Error_const_mul`, `relL2Error_count_eq_relativeL2Error`, `unitInterval1D`,
  `unitIntervalEuclid1D`, `unitSquare2D`, `unitSquareEuclid2D`, `sincForcing1D`, `sincForcing2D`,
  `tanhForcing1D`, `tanhForcing2D`, `rhombiForcing2D`, `exists_depthTwo_ann_witness_1d`,
  `exists_twoHidden_paramCounts`, `exists_poisson_1d_witness`, `exists_poisson_2d_witness`.

## Source correspondence

- Section 2.1 (`2.preliminaries.tex`): `nnRealize`, `nnRealize_dims_endpoints`,
  `nnRealize_single`, `nnRealize_cons`, `nnForward`, `nnForward_length`, `nnRealize_eq_nnForward`,
  `continuous_nnRealize`, `contDiff_nnRealize`, `contDiff_nnRealize_tanh`.
- Section 2.2 (`2.preliminaries.tex`): `l2Inner`,
  `l2NormSq`, `strongResidual`, `strongToWeakBilinear`, `strongToWeakLinear`, `weakEnergy`,
  `strongResidual_eq_weakEnergy_add_const`, `isMinOn_strongResidual_iff_weakEnergy`,
  `weakEnergy_add_eq`.
- Section 6 (`6.experiments.tex`): `relL2Error`,
  `relL2Error_count_eq_relativeL2Error`, `exists_twoHidden_paramCounts`, `unitInterval1D`,
  `unitSquare2D`, `euclidLaplacian`, `strongPoissonResidual`, `strongPoissonBilinear`,
  `strongPoissonLinear`, `strongPoissonResidual_eq_weakEnergy_add_const`,
  `nitschePoissonBilinear`, `nitschePoissonBilinear_symm`, `nitschePoissonLinear`,
  `sincForcing1D`, `sincForcing2D`, `tanhForcing1D`, `tanhForcing2D`, `rhombiForcing2D`,
  `dirichletWeakBilinear`, `dirichletWeakLinear`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2303_11617
open MeasureTheory
open scoped InnerProductSpace Topology

/-! ### Section 2.1: Feedforward Neural Networks -/
section FeedforwardNN
open NeuralNetwork (ANN ANNChain AffineLayer multidimAct castVec)
/-- Scalar-output Euclidean realization `EuclideanSpace ℝ (Fin d) → ℝ` of a feedforward neural
network `Φ` (`N(ϑ, ρ) = Θ_L ∘ ρ ∘ Θ_{L-1} ∘ ⋯ ∘ ρ ∘ Θ_1`). -/
def nnRealize {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (ρ : ℝ → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := Φ.realizeEuclidScalar ρ hin hout
theorem nnRealize_def {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (ρ : ℝ → ℝ) : nnRealize Φ hin hout ρ = Φ.realizeEuclidScalar ρ hin hout := rfl
@[simp, grind =] theorem nnRealize_apply {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nnRealize Φ hin hout ρ x = Φ.realizeEuclidScalar ρ hin hout x := rfl
/-- Endpoint and length invariants of `Φ.dims = [n₀, ..., n_L]` (`n₀ = d`, `n_L = 1`). -/
theorem nnRealize_dims_endpoints {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    Φ.dims.head Φ.dims_ne_nil = d ∧ Φ.dims.getLast Φ.dims_ne_nil = 1 ∧
      Φ.dims.length = Φ.length + 1 := by
  rcases Φ with ⟨m, n, c⟩; exact ⟨hin ▸ c.head_dims, hout ▸ c.getLast_dims, c.length_dims⟩
/-- Single-layer (`L = 1`) realization: no activation is applied to the output affine map. -/
theorem nnRealize_single {d : ℕ} (L : AffineLayer d 1) (ρ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nnRealize (ANN.single L) rfl rfl ρ x = (L.weight.mulVec x.ofLp + L.bias) 0 := by
  have h1 : nnRealize (ANN.single L) rfl rfl ρ x = L.eval x.ofLp 0 := rfl
  rw [h1, AffineLayer.eval_def]
/-- Multi-layer (`L ≥ 2`) recursive realization: prepending `head : ℝ^d → ℝ^k` applies
`multidimAct ρ ∘ head.eval` before the tail network. -/
theorem nnRealize_cons {d k : ℕ} (head : AffineLayer d k) (tail : ANNChain k 1)
    (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nnRealize ⟨d, 1, ANNChain.cons head tail⟩ rfl rfl ρ x =
      nnRealize ⟨k, 1, tail⟩ rfl rfl ρ (WithLp.toLp 2 (multidimAct ρ (head.eval x.ofLp))) := by
  dsimp only [nnRealize]
  rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_cons]; rfl
/-- Forward layer-by-layer state after `k` affine layers of `Φ`, applying `multidimAct ρ` after
hidden layers (`k < Φ.length`) and omitting `ρ` at the output layer (`k = Φ.length`). -/
def nnForward (Φ : ANN) (ρ : ℝ → ℝ) : (k : ℕ) → (Fin Φ.inDim → ℝ) → (Fin (Φ.dimAt k) → ℝ)
  | 0, x => castVec Φ.dimAt_zero x
  | k + 1, x =>
    let affine := (Φ.layerAt k).eval (nnForward Φ ρ k x)
    if k + 1 < Φ.length then multidimAct ρ affine else affine
theorem nnForward_zero (Φ : ANN) (ρ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    nnForward Φ ρ 0 x = castVec Φ.dimAt_zero x := rfl
theorem nnForward_succ_lt (Φ : ANN) (ρ : ℝ → ℝ) {k : ℕ} (hk : k + 1 < Φ.length)
    (x : Fin Φ.inDim → ℝ) : nnForward Φ ρ (k + 1) x =
      multidimAct ρ ((Φ.layerAt k).eval (nnForward Φ ρ k x)) := by simp [nnForward, hk]
theorem nnForward_succ_last (Φ : ANN) (ρ : ℝ → ℝ) {k : ℕ} (hk : ¬ k + 1 < Φ.length)
    (x : Fin Φ.inDim → ℝ) :
    nnForward Φ ρ (k + 1) x = (Φ.layerAt k).eval (nnForward Φ ρ k x) := by simp [nnForward, hk]
/-- Coordinatewise affine transition `Θ_{k+1}(z) = W_{k+1} z + b_{k+1}` in `nnForward`. -/
theorem nnForward_succ_eq (Φ : ANN) (ρ : ℝ → ℝ) (k : ℕ) (x : Fin Φ.inDim → ℝ)
    (i : Fin (Φ.dimAt (k + 1))) : nnForward Φ ρ (k + 1) x i = if k + 1 < Φ.length then
      ρ (((Φ.layerAt k).weight.mulVec (nnForward Φ ρ k x)) i + (Φ.layerAt k).bias i)
      else ((Φ.layerAt k).weight.mulVec (nnForward Φ ρ k x)) i + (Φ.layerAt k).bias i := by
  by_cases hk : k + 1 < Φ.length <;> simp [nnForward_succ_lt, nnForward_succ_last, hk,
    AffineLayer.eval_apply]
private lemma nnForward_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (ρ : ℝ → ℝ) (x : Fin m → ℝ) : ∀ j : ℕ,
    nnForward ⟨m, n, ANNChain.cons head tail⟩ ρ (j + 1) x =
      nnForward ⟨k, n, tail⟩ ρ j (multidimAct ρ (head.eval x))
  | 0 => by
    have hlt : 1 < (ANN.mk m n (ANNChain.cons head tail)).length := by
      have := tail.one_le_length; simp only [ANN.length_mk, ANNChain.length_cons]; omega
    rw [nnForward_succ_lt _ _ hlt]; rfl
  | j + 1 => by
    have ih := nnForward_cons_succ head tail ρ x j
    have hiff : j + 2 < tail.length + 1 ↔ j + 1 < tail.length := by omega
    by_cases h : j + 1 < tail.length
    · rw [nnForward_succ_lt (Φ := ⟨m, n, ANNChain.cons head tail⟩) ρ (hiff.mpr h),
        nnForward_succ_lt (Φ := ⟨k, n, tail⟩) ρ h]
      exact congrArg (fun z ↦ multidimAct ρ ((tail.layerAt j).eval z)) ih
    · rw [nnForward_succ_last (Φ := ⟨m, n, ANNChain.cons head tail⟩) ρ (mt hiff.mp h),
        nnForward_succ_last (Φ := ⟨k, n, tail⟩) ρ h]
      exact congrArg (tail.layerAt j).eval ih
private lemma nnForward_chain_length {m n : ℕ} (c : ANNChain m n) (ρ : ℝ → ℝ) (x : Fin m → ℝ) :
    nnForward ⟨m, n, c⟩ ρ c.length x = castVec (ANN.mk m n c).dimAt_length (c.realize ρ x) := by
  induction c with
  | @single m n L =>
    have hlt : ¬ (0 + 1 < (ANN.mk m n (ANNChain.single L)).length) := by simp
    change nnForward ⟨m, n, ANNChain.single L⟩ ρ 1 x = castVec rfl (L.eval x)
    rw [nnForward_succ_last _ _ hlt, nnForward_zero]; rfl
  | @cons m k n head tail ih =>
    simpa [ANN.length_mk, ANNChain.length_cons, ANNChain.realize_cons] using
      (nnForward_cons_succ head tail ρ x tail.length).trans (ih (multidimAct ρ (head.eval x)))
/-- Full-depth layer-by-layer forward evaluation equals `Φ.realize ρ`. -/
theorem nnForward_length (Φ : ANN) (ρ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    nnForward Φ ρ Φ.length x = castVec Φ.dimAt_length (Φ.realize ρ x) := by
  rcases Φ with ⟨m, n, c⟩; exact nnForward_chain_length c ρ x
/-- Layer-by-layer affine representation of `nnRealize`. -/
theorem nnRealize_eq_nnForward {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nnRealize Φ hin hout ρ x = nnForward Φ ρ Φ.length (castVec hin x.ofLp)
        ((0 : Fin 1).cast (hout.symm.trans Φ.dimAt_length.symm)) := by
  rw [nnRealize_def, ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply, nnForward_length,
    NeuralNetwork.castVec_apply]; congr 1
/-- Continuity of `nnRealize` inherited from a continuous scalar activation `ρ`. -/
theorem continuous_nnRealize {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) : Continuous (nnRealize Φ hin hout ρ) :=
  Φ.continuous_realizeEuclidScalar hρ hin hout
/-- `C^k` smoothness of `nnRealize` inherited from a `C^k` scalar activation `ρ`. -/
theorem contDiff_nnRealize {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {k : WithTop ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ k ρ) : ContDiff ℝ k (nnRealize Φ hin hout ρ) :=
  Φ.contDiff_realizeEuclidScalar hρ hin hout
/-- `C^∞` smoothness of `nnRealize` with the `Real.tanh` activation function. -/
theorem contDiff_nnRealize_tanh {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {k : WithTop ℕ∞} : ContDiff ℝ k (nnRealize Φ hin hout Real.tanh) :=
  Φ.contDiff_realizeEuclidScalar_tanh hin hout
end FeedforwardNN

/-! ### Section 2.2: Abstract $L^2$ Inner Products, Strong Residual, and Weak Energy -/

section AbstractLoss
section L2Inner
variable {X : Type*} [MeasurableSpace X]
/-- Classical $L^2(\mu)$ inner product `⟨u, v⟩_μ = ∫ x, u x * v x ∂μ`. -/
noncomputable def l2Inner (μ : Measure X) (u v : X → ℝ) : ℝ := ∫ x, u x * v x ∂μ
theorem l2Inner_def (μ : Measure X) (u v : X → ℝ) : l2Inner μ u v = ∫ x, u x * v x ∂μ := rfl
/-- Squared $L^2(\mu)$ norm `‖u‖_μ^2 = ∫ x, u x ^ 2 ∂μ`. -/
noncomputable def l2NormSq (μ : Measure X) (u : X → ℝ) : ℝ := ∫ x, u x ^ 2 ∂μ
theorem l2NormSq_def (μ : Measure X) (u : X → ℝ) : l2NormSq μ u = ∫ x, u x ^ 2 ∂μ := rfl
/-- Symmetry of the $L^2(\mu)$ inner product `l2Inner`. -/
theorem l2Inner_comm (μ : Measure X) (u v : X → ℝ) : l2Inner μ u v = l2Inner μ v u := by
  simp only [l2Inner_def, mul_comm]
theorem l2NormSq_eq_l2Inner (μ : Measure X) (u : X → ℝ) : l2NormSq μ u = l2Inner μ u u := by
  simp only [l2NormSq_def, l2Inner_def, sq]
/-- Nonnegativity of the squared $L^2(\mu)$ norm `l2NormSq`. -/
theorem l2NormSq_nonneg (μ : Measure X) (u : X → ℝ) : 0 ≤ l2NormSq μ u :=
  integral_nonneg fun _ ↦ sq_nonneg _
@[simp, grind =] theorem l2Inner_zero_left (μ : Measure X) (v : X → ℝ) :
    l2Inner μ 0 v = 0 := by simp [l2Inner_def]
@[simp, grind =] theorem l2Inner_zero_right (μ : Measure X) (u : X → ℝ) :
    l2Inner μ u 0 = 0 := by simp [l2Inner_def]
@[simp, grind =] theorem l2NormSq_zero (μ : Measure X) : l2NormSq μ 0 = 0 := by simp [l2NormSq_def]
@[simp, grind =] theorem l2Inner_neg_left (μ : Measure X) (u v : X → ℝ) :
    l2Inner μ (-u) v = -l2Inner μ u v := by simp [l2Inner_def, integral_neg]
@[simp, grind =] theorem l2Inner_neg_right (μ : Measure X) (u v : X → ℝ) :
    l2Inner μ u (-v) = -l2Inner μ u v := by simp [l2Inner_def, integral_neg]
@[simp, grind =] theorem l2NormSq_neg (μ : Measure X) (u : X → ℝ) :
    l2NormSq μ (-u) = l2NormSq μ u := by simp [l2NormSq_def]
@[simp, grind =] theorem l2Inner_smul_left (μ : Measure X) (c : ℝ) (u v : X → ℝ) :
    l2Inner μ (c • u) v = c * l2Inner μ u v := by
  simp only [l2Inner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
@[simp, grind =] theorem l2Inner_smul_right (μ : Measure X) (c : ℝ) (u v : X → ℝ) :
    l2Inner μ u (c • v) = c * l2Inner μ u v := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]
@[simp, grind =] theorem l2NormSq_smul (μ : Measure X) (c : ℝ) (u : X → ℝ) :
    l2NormSq μ (c • u) = c ^ 2 * l2NormSq μ u := by
  simp only [l2NormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
theorem l2Inner_add_left {μ : Measure X} {u₁ u₂ v : X → ℝ}
    (h₁ : Integrable (fun x ↦ u₁ x * v x) μ) (h₂ : Integrable (fun x ↦ u₂ x * v x) μ) :
    l2Inner μ (fun x ↦ u₁ x + u₂ x) v = l2Inner μ u₁ v + l2Inner μ u₂ v := by
  simp only [l2Inner_def, add_mul]; exact integral_add h₁ h₂
theorem l2Inner_add_right {μ : Measure X} {u v₁ v₂ : X → ℝ}
    (h₁ : Integrable (fun x ↦ u x * v₁ x) μ) (h₂ : Integrable (fun x ↦ u x * v₂ x) μ) :
    l2Inner μ u (fun x ↦ v₁ x + v₂ x) = l2Inner μ u v₁ + l2Inner μ u v₂ := by
  rw [l2Inner_comm, l2Inner_add_left (by simpa [mul_comm] using h₁)
    (by simpa [mul_comm] using h₂), l2Inner_comm μ v₁ u, l2Inner_comm μ v₂ u]
theorem l2Inner_sub_left {μ : Measure X} {u₁ u₂ v : X → ℝ}
    (h₁ : Integrable (fun x ↦ u₁ x * v x) μ) (h₂ : Integrable (fun x ↦ u₂ x * v x) μ) :
    l2Inner μ (fun x ↦ u₁ x - u₂ x) v = l2Inner μ u₁ v - l2Inner μ u₂ v := by
  simp only [l2Inner_def, sub_mul]; exact integral_sub h₁ h₂
theorem l2Inner_sub_right {μ : Measure X} {u v₁ v₂ : X → ℝ}
    (h₁ : Integrable (fun x ↦ u x * v₁ x) μ) (h₂ : Integrable (fun x ↦ u x * v₂ x) μ) :
    l2Inner μ u (fun x ↦ v₁ x - v₂ x) = l2Inner μ u v₁ - l2Inner μ u v₂ := by
  rw [l2Inner_comm, l2Inner_sub_left (by simpa [mul_comm] using h₁)
    (by simpa [mul_comm] using h₂), l2Inner_comm μ v₁ u, l2Inner_comm μ v₂ u]
theorem l2Inner_add_left_of_memLp {μ : Measure X} {u₁ u₂ v : X → ℝ}
    (hu₁ : MemLp u₁ 2 μ) (hu₂ : MemLp u₂ 2 μ) (hv : MemLp v 2 μ) :
    l2Inner μ (fun x ↦ u₁ x + u₂ x) v = l2Inner μ u₁ v + l2Inner μ u₂ v :=
  l2Inner_add_left (hu₁.integrable_mul hv) (hu₂.integrable_mul hv)
theorem l2Inner_add_right_of_memLp {μ : Measure X} {u v₁ v₂ : X → ℝ}
    (hu : MemLp u 2 μ) (hv₁ : MemLp v₁ 2 μ) (hv₂ : MemLp v₂ 2 μ) :
    l2Inner μ u (fun x ↦ v₁ x + v₂ x) = l2Inner μ u v₁ + l2Inner μ u v₂ :=
  l2Inner_add_right (hu.integrable_mul hv₁) (hu.integrable_mul hv₂)

/-- Squared $L^2(\mu)$ norm equals `(eLpNorm u 2 μ).toReal ^ 2` for `MemLp u 2 μ`. -/
theorem l2NormSq_eq_eLpNorm_sq {μ : Measure X} {u : X → ℝ} (hu : MemLp u 2 μ) :
    l2NormSq μ u = (eLpNorm u 2 μ).toReal ^ 2 := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero (by simp)
    hu.aestronglyMeasurable]
  have hpow : (∫ x, ‖u x‖ ^ (2 : ENNReal).toReal ∂μ) = l2NormSq μ u := by
    rw [l2NormSq_def]; exact integral_congr_ae (ae_of_all μ fun x ↦ by simp [sq_abs])
  rw [hpow, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (l2NormSq_nonneg μ u)]

theorem l2NormSq_eq_zero_iff {μ : Measure X} {u : X → ℝ} (hu : MemLp u 2 μ) :
    l2NormSq μ u = 0 ↔ u =ᵐ[μ] 0 := by
  rw [l2NormSq_eq_eLpNorm_sq hu, sq_eq_zero_iff, toReal_eLpNorm, lpNorm_eq_zero hu two_ne_zero]
/-- Expansion of `l2NormSq μ (u - v)` for $L^2(\mu)$ functions. -/
theorem l2NormSq_sub_eq {μ : Measure X} {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    l2NormSq μ (fun x ↦ u x - v x) = l2NormSq μ u - 2 * l2Inner μ u v + l2NormSq μ v := by
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ := by simpa [Pi.mul_def, sq] using hu.integrable_mul hu
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ := by simpa [Pi.mul_def, sq] using hv.integrable_mul hv
  have huv : Integrable (fun x ↦ u x * v x) μ := hu.integrable_mul hv
  rw [l2NormSq_def, l2NormSq_def, l2Inner_def, l2NormSq_def]
  calc ∫ x, (u x - v x) ^ 2 ∂μ
      = ∫ x, (u x ^ 2 - 2 * (u x * v x)) + v x ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all μ fun x ↦ by ring)
    _ = (∫ x, u x ^ 2 - 2 * (u x * v x) ∂μ) + ∫ x, v x ^ 2 ∂μ :=
        integral_add (hu2.sub (huv.const_mul 2)) hv2
    _ = (∫ x, u x ^ 2 ∂μ) - 2 * (∫ x, u x * v x ∂μ) + ∫ x, v x ^ 2 ∂μ := by
        rw [integral_sub hu2 (huv.const_mul 2), integral_const_mul]
end L2Inner

section ResidualAndEnergy
/-- Weak energy functional `J(u) = (1 / 2) * a(u, u) - ℓ(u)`. -/
noncomputable def weakEnergy {V : Type*} (a : V → V → ℝ) (ℓ : V → ℝ) (u : V) : ℝ :=
  (1 / 2 : ℝ) * a u u - ℓ u
theorem weakEnergy_def {V : Type*} (a : V → V → ℝ) (ℓ : V → ℝ) (u : V) :
    weakEnergy a ℓ u = (1 / 2 : ℝ) * a u u - ℓ u := rfl
/-- Quadratic expansion `J(u + v) - J(u) = (a(u, v) - ℓ(v)) + (1 / 2) * a(v, v)`. -/
theorem weakEnergy_add_eq {V : Type*} [Add V] (a : V → V → ℝ) (ℓ : V → ℝ)
    (ha_add_left : ∀ x y z, a (x + y) z = a x z + a y z)
    (ha_add_right : ∀ x y z, a x (y + z) = a x y + a x z)
    (ha_symm : ∀ x y, a x y = a y x) (hℓ_add : ∀ x y, ℓ (x + y) = ℓ x + ℓ y) (u v : V) :
    weakEnergy a ℓ (u + v) - weakEnergy a ℓ u = (a u v - ℓ v) + (1 / 2 : ℝ) * a v v := by
  rw [weakEnergy_def, weakEnergy_def, ha_add_left, ha_add_right, ha_add_right, ha_symm v u,
    hℓ_add]; ring
/-- Variational optimality: if `a(u, v) = ℓ(v)` for all `v` and `0 ≤ a(v, v)`, then `u`
minimizes `weakEnergy a ℓ` along every perturbation `u + v`. -/
theorem weakEnergy_le_of_variational_eq {V : Type*} [Add V] (a : V → V → ℝ) (ℓ : V → ℝ)
    (ha_add_left : ∀ x y z, a (x + y) z = a x z + a y z)
    (ha_add_right : ∀ x y z, a x (y + z) = a x y + a x z)
    (ha_symm : ∀ x y, a x y = a y x) (hℓ_add : ∀ x y, ℓ (x + y) = ℓ x + ℓ y)
    (ha_nonneg : ∀ v, 0 ≤ a v v) {u : V} (heq : ∀ v, a u v = ℓ v) (v : V) :
    weakEnergy a ℓ u ≤ weakEnergy a ℓ (u + v) := by
  have hdiff := weakEnergy_add_eq a ℓ ha_add_left ha_add_right ha_symm hℓ_add u v
  rw [heq v, sub_self, zero_add] at hdiff; linarith [ha_nonneg v]

private lemma isMinOn_iff_of_add_const {α : Type*} {F G : α → ℝ} {S : Set α} {u : α} {C : ℝ}
    (hF : F u = G u + C) (hS : ∀ v ∈ S, F v = G v + C) : IsMinOn F S u ↔ IsMinOn G S u := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hle : F u ≤ F v := h hv; rw [hF, hS v hv] at hle; exact le_of_add_le_add_right hle
  · have hle : G u ≤ G v := h hv; change F u ≤ F v; rw [hF, hS v hv]; linarith

variable {X_Ω X_Γ : Type*} [MeasurableSpace X_Ω] [MeasurableSpace X_Γ]
  (μ_Ω : Measure X_Ω) (μ_Γ : Measure X_Γ) (D : (X_Ω → ℝ) → X_Ω → ℝ)
/-- Abstract strong PINN residual
`(1 / 2) * ‖D u - f‖_{L²(μ_Ω)}² + (β / 2) * ‖B u - g‖_{L²(μ_Γ)}²`. -/
noncomputable def strongResidual (f : X_Ω → ℝ) (B : (X_Ω → ℝ) → X_Γ → ℝ) (g : X_Γ → ℝ)
    (β : ℝ) (u : X_Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * l2NormSq μ_Ω (fun x ↦ D u x - f x) + (β / 2) * l2NormSq μ_Γ (fun y ↦ B u y - g y)
theorem strongResidual_def (f : X_Ω → ℝ) (B : (X_Ω → ℝ) → X_Γ → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (u : X_Ω → ℝ) : strongResidual μ_Ω μ_Γ D f B g β u =
      (1 / 2 : ℝ) * l2NormSq μ_Ω (fun x ↦ D u x - f x) +
        (β / 2) * l2NormSq μ_Γ (fun y ↦ B u y - g y) := rfl
/-- Nonnegativity of `strongResidual` for nonnegative penalty weight `0 ≤ β`. -/
theorem strongResidual_nonneg (f : X_Ω → ℝ) (B : (X_Ω → ℝ) → X_Γ → ℝ) (g : X_Γ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (u : X_Ω → ℝ) : 0 ≤ strongResidual μ_Ω μ_Γ D f B g β u :=
  add_nonneg (mul_nonneg (by positivity) (l2NormSq_nonneg _ _))
    (mul_nonneg (by positivity) (l2NormSq_nonneg _ _))
/-- Penalized weak bilinear form `a_β(u, v) = ⟨D u, D v⟩_Ω + β ⟨B u, B v⟩_Γ`. -/
noncomputable def strongToWeakBilinear (B : (X_Ω → ℝ) → X_Γ → ℝ) (β : ℝ) (u v : X_Ω → ℝ) : ℝ :=
  l2Inner μ_Ω (D u) (D v) + β * l2Inner μ_Γ (B u) (B v)
theorem strongToWeakBilinear_def (B : (X_Ω → ℝ) → X_Γ → ℝ) (β : ℝ) (u v : X_Ω → ℝ) :
    strongToWeakBilinear μ_Ω μ_Γ D B β u v =
      l2Inner μ_Ω (D u) (D v) + β * l2Inner μ_Γ (B u) (B v) := rfl
/-- Penalized weak linear form `ℓ_β(v) = ⟨D v, f⟩_Ω + β ⟨B v, g⟩_Γ`. -/
noncomputable def strongToWeakLinear (f : X_Ω → ℝ) (B : (X_Ω → ℝ) → X_Γ → ℝ) (g : X_Γ → ℝ)
    (β : ℝ) (v : X_Ω → ℝ) : ℝ := l2Inner μ_Ω (D v) f + β * l2Inner μ_Γ (B v) g
theorem strongToWeakLinear_def (f : X_Ω → ℝ) (B : (X_Ω → ℝ) → X_Γ → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (v : X_Ω → ℝ) :
    strongToWeakLinear μ_Ω μ_Γ D f B g β v = l2Inner μ_Ω (D v) f + β * l2Inner μ_Γ (B v) g := rfl
/-- Symmetry of `strongToWeakBilinear`. -/
theorem strongToWeakBilinear_symm (B : (X_Ω → ℝ) → X_Γ → ℝ) (β : ℝ) (u v : X_Ω → ℝ) :
    strongToWeakBilinear μ_Ω μ_Γ D B β u v = strongToWeakBilinear μ_Ω μ_Γ D B β v u := by
  rw [strongToWeakBilinear_def, l2Inner_comm μ_Ω, l2Inner_comm μ_Γ, strongToWeakBilinear_def]
/-- Positive semidefiniteness of `strongToWeakBilinear` for `0 ≤ β`. -/
theorem strongToWeakBilinear_self_nonneg (B : (X_Ω → ℝ) → X_Γ → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (u : X_Ω → ℝ) : 0 ≤ strongToWeakBilinear μ_Ω μ_Γ D B β u u := by
  rw [strongToWeakBilinear_def, ← l2NormSq_eq_l2Inner, ← l2NormSq_eq_l2Inner]
  exact add_nonneg (l2NormSq_nonneg _ _) (mul_nonneg hβ (l2NormSq_nonneg _ _))
/-- **Strong-to-weak energy identity** (Section 2.2): under `L²` membership of `D u, f` on `μ_Ω`
and `B u, g` on `μ_Γ`, `strongResidual` equals `weakEnergy (strongToWeakBilinear ...)
(strongToWeakLinear ...) u` plus `(1 / 2) * (‖f‖_Ω² + β ‖g‖_Γ²)`. -/
theorem strongResidual_eq_weakEnergy_add_const (f : X_Ω → ℝ) (B : (X_Ω → ℝ) → X_Γ → ℝ)
    (g : X_Γ → ℝ) (β : ℝ) {u : X_Ω → ℝ} (huΩ : MemLp (D u) 2 μ_Ω) (hf : MemLp f 2 μ_Ω)
    (huΓ : MemLp (B u) 2 μ_Γ) (hg : MemLp g 2 μ_Γ) :
    strongResidual μ_Ω μ_Γ D f B g β u =
      weakEnergy (strongToWeakBilinear μ_Ω μ_Γ D B β)
        (strongToWeakLinear μ_Ω μ_Γ D f B g β) u +
        (1 / 2 : ℝ) * (l2NormSq μ_Ω f + β * l2NormSq μ_Γ g) := by
  rw [strongResidual_def, l2NormSq_sub_eq huΩ hf, l2NormSq_sub_eq huΓ hg, weakEnergy_def,
    strongToWeakBilinear_def, strongToWeakLinear_def, ← l2NormSq_eq_l2Inner, ← l2NormSq_eq_l2Inner]
  ring
/-- Minimization equivalence over `U ⊆ (X_Ω → ℝ)` between `strongResidual` and `weakEnergy`. -/
theorem isMinOn_strongResidual_iff_weakEnergy (f : X_Ω → ℝ) (B : (X_Ω → ℝ) → X_Γ → ℝ)
    (g : X_Γ → ℝ) (β : ℝ) (U : Set (X_Ω → ℝ)) {u : X_Ω → ℝ}
    (huΩ : MemLp (D u) 2 μ_Ω) (huΓ : MemLp (B u) 2 μ_Γ)
    (hUΩ : ∀ v ∈ U, MemLp (D v) 2 μ_Ω) (hUΓ : ∀ v ∈ U, MemLp (B v) 2 μ_Γ)
    (hf : MemLp f 2 μ_Ω) (hg : MemLp g 2 μ_Γ) :
    IsMinOn (strongResidual μ_Ω μ_Γ D f B g β) U u ↔
      IsMinOn (weakEnergy (strongToWeakBilinear μ_Ω μ_Γ D B β)
        (strongToWeakLinear μ_Ω μ_Γ D f B g β)) U u :=
  isMinOn_iff_of_add_const
    (strongResidual_eq_weakEnergy_add_const μ_Ω μ_Γ D f B g β huΩ hf huΓ hg)
    fun v hv ↦ strongResidual_eq_weakEnergy_add_const μ_Ω μ_Γ D f B g β
      (hUΩ v hv) hf (hUΓ v hv) hg
end ResidualAndEnergy
end AbstractLoss

/-! ### Section 6: Differential Operators, Study Cases, Relative L² Error, and Forcing Terms -/

section StudyCases
section DifferentialOperators
/-- Euclidean Laplacian `Δ u(x) = ∑ i, ∂ᵢ² u(x)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclidLaplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
theorem euclidLaplacian_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : euclidLaplacian u x = ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) :=
  rfl
/-- Compatibility of `euclidLaplacian` with Mathlib's `Laplacian.laplacian` on `C²` loci. -/
theorem euclidLaplacian_eq_laplacian {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    euclidLaplacian u x = Laplacian.laplacian u x := by
  rw [euclidLaplacian_def,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hu]
  simp [EuclideanSpace.basisFun_apply]
@[simp] theorem euclidLaplacian_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidLaplacian (fun _ ↦ c) x = 0 := by simp [euclidLaplacian_def]
/-- Directional derivative identity `⟪gradient u x, w⟫_ℝ = fderiv ℝ u x w`. -/
theorem gradient_inner_eq_fderiv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) : ⟪gradient u x, w⟫_ℝ = fderiv ℝ u x w := inner_gradient_left
/-- Coordinate expansion of `⟪gradient u x, gradient v x⟫_ℝ` via `EuclideanSpace.single`. -/
theorem gradient_inner_gradient_eq_sum_fderiv {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient u x, gradient v x⟫_ℝ =
      ∑ i : Fin d,
        fderiv ℝ u x (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single i 1) := by
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner (gradient u x) (gradient v x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, gradient_inner_eq_fderiv, real_inner_comm,
    gradient_inner_eq_fderiv]
private lemma contDiffAt_fderiv_eval {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (e : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y e) x :=
  ((hu.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).clm_apply
    (differentiableAt_const e)
/-- Additivity of `euclidLaplacian` on `C²` functions at `x`. -/
theorem euclidLaplacian_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    euclidLaplacian (fun y ↦ u y + v y) x = euclidLaplacian u x + euclidLaplacian v x := by
  rw [euclidLaplacian_def, euclidLaplacian_def, euclidLaplacian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z ↦ u z + v z) y (EuclideanSpace.single i 1) =
      fderiv ℝ u y (EuclideanSpace.single i 1) + fderiv ℝ v y (EuclideanSpace.single i 1) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hyu hyv
    have hd : fderiv ℝ (fun z ↦ u z + v z) y = fderiv ℝ u y + fderiv ℝ v y :=
      ((hyu.differentiableAt (by simp)).hasFDerivAt.add
        (hyv.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hd, add_apply]
  have hd2 := ((contDiffAt_fderiv_eval hu (EuclideanSpace.single i 1)).hasFDerivAt.add
    (contDiffAt_fderiv_eval hv (EuclideanSpace.single i 1)).hasFDerivAt).fderiv
  rw [Filter.EventuallyEq.fderiv_eq h1]
  change (fderiv ℝ ((fun y ↦ fderiv ℝ u y _) + (fun y ↦ fderiv ℝ v y _)) x) _ = _
  rw [hd2, add_apply]
/-- Scalar homogeneity of `euclidLaplacian` on `C²` functions at `x`. -/
theorem euclidLaplacian_smul {d : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    euclidLaplacian (fun y ↦ c * u y) x = c * euclidLaplacian u x := by
  rw [euclidLaplacian_def, euclidLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z ↦ c * u z) y (EuclideanSpace.single i 1) =
      c * fderiv ℝ u y (EuclideanSpace.single i 1) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    have hd : fderiv ℝ (fun z ↦ c * u z) y = c • fderiv ℝ u y :=
      ((hy.differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv
    rw [hd, smul_apply, smul_eq_mul]
  have hd2 : fderiv ℝ (fun y ↦ c * fderiv ℝ u y (EuclideanSpace.single i 1)) x =
      c • fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x :=
    ((contDiffAt_fderiv_eval hu _).hasFDerivAt.const_mul c).fderiv
  rw [Filter.EventuallyEq.fderiv_eq h1, hd2, smul_apply, smul_eq_mul]
end DifferentialOperators

section PoissonFormulations
variable {d : ℕ} {X_Γ : Type*} [MeasurableSpace X_Γ] (μ_Ω : Measure (EuclideanSpace ℝ (Fin d)))

section StrongPoisson
variable (μ_Γ : Measure X_Γ) (γ : X_Γ → EuclideanSpace ℝ (Fin d))
/-- Strong Poisson residual loss (Section 6.1):
`J(u) = (1 / 2) * ‖Δ u + f‖_{L²(μ_Ω)}² + (β / 2) * ‖u ∘ γ - g‖_{L²(μ_Γ)}²`. -/
noncomputable def strongPoissonResidual (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * l2NormSq μ_Ω (fun x ↦ euclidLaplacian u x + f x) +
    (β / 2) * l2NormSq μ_Γ (fun y ↦ u (γ y) - g y)
theorem strongPoissonResidual_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : strongPoissonResidual μ_Ω μ_Γ γ f g β u =
      (1 / 2 : ℝ) * l2NormSq μ_Ω (fun x ↦ euclidLaplacian u x + f x) +
        (β / 2) * l2NormSq μ_Γ (fun y ↦ u (γ y) - g y) := rfl
/-- Strong Poisson bilinear form `a(u, v) = ⟨Δ u, Δ v⟩_Ω + β ⟨u ∘ γ, v ∘ γ⟩_Γ` (Section 6.1). -/
noncomputable def strongPoissonBilinear (β : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  l2Inner μ_Ω (euclidLaplacian u) (euclidLaplacian v) +
    β * l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ v (γ y))
theorem strongPoissonBilinear_def (β : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    strongPoissonBilinear μ_Ω μ_Γ γ β u v = l2Inner μ_Ω (euclidLaplacian u) (euclidLaplacian v) +
      β * l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ v (γ y)) := rfl
/-- Strong Poisson linear form `ℓ(v) = -⟨f, Δ v⟩_Ω + β ⟨g, v ∘ γ⟩_Γ` (Section 6.1). -/
noncomputable def strongPoissonLinear (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  -l2Inner μ_Ω f (euclidLaplacian v) + β * l2Inner μ_Γ g (fun y ↦ v (γ y))
theorem strongPoissonLinear_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : strongPoissonLinear μ_Ω μ_Γ γ f g β v =
      -l2Inner μ_Ω f (euclidLaplacian v) + β * l2Inner μ_Γ g (fun y ↦ v (γ y)) := rfl
private lemma strongPoissonResidual_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ)
    (β : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : strongPoissonResidual μ_Ω μ_Γ γ f g β u =
      strongResidual μ_Ω μ_Γ (fun w x ↦ -euclidLaplacian w x) f (fun w y ↦ w (γ y)) g β u := by
  rw [strongPoissonResidual_def, strongResidual_def, l2NormSq_def, l2NormSq_def]
  congr 2; congr 1; ext x; ring
private lemma strongPoissonBilinear_eq (β : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    strongPoissonBilinear μ_Ω μ_Γ γ β u v =
      strongToWeakBilinear μ_Ω μ_Γ (fun w x ↦ -euclidLaplacian w x) (fun w y ↦ w (γ y))
        β u v := by
  rw [strongPoissonBilinear_def, strongToWeakBilinear_def]; simp only [l2Inner_def, neg_mul_neg]
private lemma strongPoissonLinear_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ)
    (β : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) : strongPoissonLinear μ_Ω μ_Γ γ f g β v =
      strongToWeakLinear μ_Ω μ_Γ (fun w x ↦ -euclidLaplacian w x) f (fun w y ↦ w (γ y))
        g β v := by
  rw [strongPoissonLinear_def, strongToWeakLinear_def, l2Inner_comm μ_Ω f (euclidLaplacian v),
    l2Inner_comm μ_Γ g (fun y ↦ v (γ y))]; simp only [l2Inner_def, neg_mul, integral_neg]
/-- Symmetry of `strongPoissonBilinear`. -/
theorem strongPoissonBilinear_symm (β : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    strongPoissonBilinear μ_Ω μ_Γ γ β u v = strongPoissonBilinear μ_Ω μ_Γ γ β v u := by
  rw [strongPoissonBilinear_def, l2Inner_comm μ_Ω, l2Inner_comm μ_Γ, strongPoissonBilinear_def]
/-- Positive semidefiniteness of `strongPoissonBilinear` for `0 ≤ β`. -/
theorem strongPoissonBilinear_self_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ strongPoissonBilinear μ_Ω μ_Γ γ β u u := by
  rw [strongPoissonBilinear_eq]; exact strongToWeakBilinear_self_nonneg μ_Ω μ_Γ _ _ hβ u
/-- **Strong Poisson energy identity** (Section 6.1): under `L²` membership of `Δ u, f` on `μ_Ω`
and `u ∘ γ, g` on `μ_Γ`, `strongPoissonResidual` equals `weakEnergy (strongPoissonBilinear ...)
(strongPoissonLinear ...) u` plus `(1 / 2) * (‖f‖_Ω² + β ‖g‖_Γ²)`. -/
theorem strongPoissonResidual_eq_weakEnergy_add_const (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : X_Γ → ℝ) (β : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (huΩ : MemLp (euclidLaplacian u) 2 μ_Ω) (hf : MemLp f 2 μ_Ω)
    (huΓ : MemLp (fun y ↦ u (γ y)) 2 μ_Γ) (hg : MemLp g 2 μ_Γ) :
    strongPoissonResidual μ_Ω μ_Γ γ f g β u =
      weakEnergy (strongPoissonBilinear μ_Ω μ_Γ γ β)
        (strongPoissonLinear μ_Ω μ_Γ γ f g β) u +
        (1 / 2 : ℝ) * (l2NormSq μ_Ω f + β * l2NormSq μ_Γ g) := by
  rw [strongPoissonResidual_eq,
    show strongPoissonBilinear μ_Ω μ_Γ γ β = strongToWeakBilinear μ_Ω μ_Γ _ _ β from
      funext₂ fun u' v' ↦ strongPoissonBilinear_eq μ_Ω μ_Γ γ β u' v',
    show strongPoissonLinear μ_Ω μ_Γ γ f g β = strongToWeakLinear μ_Ω μ_Γ _ f _ g β from
      funext fun v' ↦ strongPoissonLinear_eq μ_Ω μ_Γ γ f g β v']
  exact strongResidual_eq_weakEnergy_add_const μ_Ω μ_Γ _ f _ g β huΩ.neg hf huΓ hg
/-- Minimization equivalence on `U` between `strongPoissonResidual` and `weakEnergy`. -/
theorem isMinOn_strongPoissonResidual_iff_weakEnergy (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : X_Γ → ℝ) (β : ℝ) (U : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (huΩ : MemLp (euclidLaplacian u) 2 μ_Ω) (huΓ : MemLp (fun y ↦ u (γ y)) 2 μ_Γ)
    (hUΩ : ∀ v ∈ U, MemLp (euclidLaplacian v) 2 μ_Ω)
    (hUΓ : ∀ v ∈ U, MemLp (fun y ↦ v (γ y)) 2 μ_Γ) (hf : MemLp f 2 μ_Ω) (hg : MemLp g 2 μ_Γ) :
    IsMinOn (strongPoissonResidual μ_Ω μ_Γ γ f g β) U u ↔
      IsMinOn (weakEnergy (strongPoissonBilinear μ_Ω μ_Γ γ β)
        (strongPoissonLinear μ_Ω μ_Γ γ f g β)) U u :=
  isMinOn_iff_of_add_const
    (strongPoissonResidual_eq_weakEnergy_add_const μ_Ω μ_Γ γ f g β huΩ hf huΓ hg)
    fun v hv ↦ strongPoissonResidual_eq_weakEnergy_add_const μ_Ω μ_Γ γ f g β
      (hUΩ v hv) hf (hUΓ v hv) hg
end StrongPoisson

section DirichletWeak
/-- Standard $H^1_0(\Omega)$ Dirichlet weak Poisson bilinear form (Section 6.5, `eq:rhombi`). -/
noncomputable def dirichletWeakBilinear (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂μ_Ω
theorem dirichletWeakBilinear_def (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirichletWeakBilinear μ_Ω u v = ∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂μ_Ω := rfl
/-- Symmetry of `dirichletWeakBilinear`. -/
theorem dirichletWeakBilinear_symm (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirichletWeakBilinear μ_Ω u v = dirichletWeakBilinear μ_Ω v u := by
  rw [dirichletWeakBilinear_def, dirichletWeakBilinear_def]
  exact integral_congr_ae (ae_of_all μ_Ω fun x ↦ real_inner_comm _ _)
/-- Positive semidefiniteness of `dirichletWeakBilinear`. -/
theorem dirichletWeakBilinear_self_nonneg (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ dirichletWeakBilinear μ_Ω u u := integral_nonneg fun _ ↦ real_inner_self_nonneg
/-- Standard $H^1_0(\Omega)$ Dirichlet weak Poisson linear form (Section 6.5, `eq:rhombi`). -/
noncomputable def dirichletWeakLinear (f v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := l2Inner μ_Ω f v
theorem dirichletWeakLinear_def (f v : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirichletWeakLinear μ_Ω f v = l2Inner μ_Ω f v := rfl
end DirichletWeak

section NitschePoisson
variable (μ_Γ : Measure X_Γ) (γ n : X_Γ → EuclideanSpace ℝ (Fin d))
/-- Nitsche weak Poisson bilinear form (Section 6.1):
`a(u, v) = ⟨∇u, ∇v⟩_Ω - ⟨∇u · n, v⟩_Γ - ⟨u, ∇v · n⟩_Γ + β ⟨u, v⟩_Γ`. -/
noncomputable def nitschePoissonBilinear (β : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂μ_Ω) -
    l2Inner μ_Γ (fun y ↦ ⟪gradient u (γ y), n y⟫_ℝ) (fun y ↦ v (γ y)) -
    l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ ⟪gradient v (γ y), n y⟫_ℝ) +
    β * l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ v (γ y))
theorem nitschePoissonBilinear_def (β : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nitschePoissonBilinear μ_Ω μ_Γ γ n β u v =
      (∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂μ_Ω) -
        l2Inner μ_Γ (fun y ↦ ⟪gradient u (γ y), n y⟫_ℝ) (fun y ↦ v (γ y)) -
        l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ ⟪gradient v (γ y), n y⟫_ℝ) +
        β * l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ v (γ y)) := rfl
/-- Coordinate Fréchet-derivative expansion of `nitschePoissonBilinear`. -/
theorem nitschePoissonBilinear_eq_fderiv (β : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nitschePoissonBilinear μ_Ω μ_Γ γ n β u v =
      (∫ x, ∑ i : Fin d,
          fderiv ℝ u x (EuclideanSpace.single i 1) * fderiv ℝ v x (EuclideanSpace.single i 1)
          ∂μ_Ω) -
        l2Inner μ_Γ (fun y ↦ fderiv ℝ u (γ y) (n y)) (fun y ↦ v (γ y)) -
        l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ fderiv ℝ v (γ y) (n y)) +
        β * l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ v (γ y)) := by
  rw [nitschePoissonBilinear_def]
  simp_rw [gradient_inner_gradient_eq_sum_fderiv, gradient_inner_eq_fderiv]
/-- Symmetry of `nitschePoissonBilinear`. -/
theorem nitschePoissonBilinear_symm (β : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nitschePoissonBilinear μ_Ω μ_Γ γ n β u v = nitschePoissonBilinear μ_Ω μ_Γ γ n β v u := by
  rw [nitschePoissonBilinear_def, nitschePoissonBilinear_def,
    show (∫ x, ⟪gradient u x, gradient v x⟫_ℝ ∂μ_Ω) = ∫ x, ⟪gradient v x, gradient u x⟫_ℝ ∂μ_Ω
      from integral_congr_ae (ae_of_all μ_Ω fun x ↦ real_inner_comm _ _),
    l2Inner_comm μ_Γ (fun y ↦ ⟪gradient u (γ y), n y⟫_ℝ) (fun y ↦ v (γ y)),
    l2Inner_comm μ_Γ (fun y ↦ u (γ y)) (fun y ↦ ⟪gradient v (γ y), n y⟫_ℝ),
    l2Inner_comm μ_Γ (fun y ↦ u (γ y)) (fun y ↦ v (γ y))]; ring
/-- Nitsche weak Poisson linear form (Section 6.1):
`ℓ(v) = ⟨f, v⟩_Ω - ⟨g, ∇v · n⟩_Γ + β ⟨g, v⟩_Γ`. -/
noncomputable def nitschePoissonLinear (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  l2Inner μ_Ω f v - l2Inner μ_Γ g (fun y ↦ ⟪gradient v (γ y), n y⟫_ℝ) +
    β * l2Inner μ_Γ g (fun y ↦ v (γ y))
theorem nitschePoissonLinear_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nitschePoissonLinear μ_Ω μ_Γ γ n f g β v =
      l2Inner μ_Ω f v - l2Inner μ_Γ g (fun y ↦ ⟪gradient v (γ y), n y⟫_ℝ) +
        β * l2Inner μ_Γ g (fun y ↦ v (γ y)) := rfl
/-- Fréchet-derivative form of `nitschePoissonLinear`. -/
theorem nitschePoissonLinear_eq_fderiv (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : X_Γ → ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nitschePoissonLinear μ_Ω μ_Γ γ n f g β v =
      l2Inner μ_Ω f v - l2Inner μ_Γ g (fun y ↦ fderiv ℝ v (γ y) (n y)) +
        β * l2Inner μ_Γ g (fun y ↦ v (γ y)) := by
  simp only [nitschePoissonLinear_def, gradient_inner_eq_fderiv]
/-- Reduction of `nitschePoissonBilinear` to `dirichletWeakBilinear` when traces vanish a.e. -/
theorem nitschePoissonBilinear_eq_dirichletWeakBilinear_of_ae_zero (β : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : (fun y ↦ u (γ y)) =ᵐ[μ_Γ] 0) (hv : (fun y ↦ v (γ y)) =ᵐ[μ_Γ] 0) :
    nitschePoissonBilinear μ_Ω μ_Γ γ n β u v = dirichletWeakBilinear μ_Ω u v := by
  rw [nitschePoissonBilinear_def,
    show l2Inner μ_Γ (fun y ↦ ⟪gradient u (γ y), n y⟫_ℝ) (fun y ↦ v (γ y)) = 0 from
      integral_eq_zero_of_ae (hv.mono fun y hy ↦ by simp [hy]),
    show l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ ⟪gradient v (γ y), n y⟫_ℝ) = 0 from
      integral_eq_zero_of_ae (hu.mono fun y hy ↦ by simp [hy]),
    show l2Inner μ_Γ (fun y ↦ u (γ y)) (fun y ↦ v (γ y)) = 0 from
      integral_eq_zero_of_ae (hu.mono fun y hy ↦ by simp [hy]), dirichletWeakBilinear_def]; ring
/-- Reduction of `nitschePoissonLinear` to `dirichletWeakLinear` when `g =ᵐ[μ_Γ] 0`. -/
theorem nitschePoissonLinear_eq_dirichletWeakLinear_of_ae_zero
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {g : X_Γ → ℝ} (β : ℝ) (hg : g =ᵐ[μ_Γ] 0)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nitschePoissonLinear μ_Ω μ_Γ γ n f g β v = dirichletWeakLinear μ_Ω f v := by
  rw [nitschePoissonLinear_def,
    show l2Inner μ_Γ g (fun y ↦ ⟪gradient v (γ y), n y⟫_ℝ) = 0 from
      integral_eq_zero_of_ae (hg.mono fun y hy ↦ by simp [hy]),
    show l2Inner μ_Γ g (fun y ↦ v (γ y)) = 0 from
      integral_eq_zero_of_ae (hg.mono fun y hy ↦ by simp [hy]), dirichletWeakLinear_def]; ring
end NitschePoisson
end PoissonFormulations

section RelativeL2Error
variable {X : Type*} [MeasurableSpace X]
/-- Continuous relative $L^2(\mu)$ error (Section 6):
`E(u, uHat) = ‖uHat - u‖_{L²(μ)} / ‖uHat‖_{L²(μ)}`, guarded by `0 < eLpNorm uHat 2 μ` and
`≠ ⊤`. -/
noncomputable def relL2Error (μ : Measure X) (u uHat : X → ℝ) : ℝ :=
  (eLpNorm (fun x ↦ uHat x - u x) 2 μ).toReal / (eLpNorm uHat 2 μ).toReal
theorem relL2Error_def (μ : Measure X) (u uHat : X → ℝ) :
    relL2Error μ u uHat =
      (eLpNorm (fun x ↦ uHat x - u x) 2 μ).toReal / (eLpNorm uHat 2 μ).toReal := rfl
/-- Nonnegativity of `relL2Error`. -/
theorem relL2Error_nonneg (μ : Measure X) (u uHat : X → ℝ) : 0 ≤ relL2Error μ u uHat :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
@[simp, grind =] theorem relL2Error_self (μ : Measure X) (u : X → ℝ) :
    relL2Error μ u u = 0 := by simp [relL2Error_def]
@[simp, grind =] theorem relL2Error_zero_right (μ : Measure X) (u : X → ℝ) :
    relL2Error μ u (0 : X → ℝ) = 0 := by simp [relL2Error_def]
/-- Representation of `relL2Error` in terms of `l2NormSq` for $L^2(\mu)$ functions. -/
theorem relL2Error_eq_sqrt_l2NormSq_div {μ : Measure X} {u uHat : X → ℝ}
    (hu : MemLp u 2 μ) (huHat : MemLp uHat 2 μ) :
    relL2Error μ u uHat =
      Real.sqrt (l2NormSq μ (fun x ↦ uHat x - u x)) / Real.sqrt (l2NormSq μ uHat) := by
  rw [relL2Error_def, ← Real.sqrt_sq (ENNReal.toReal_nonneg (a := eLpNorm _ 2 μ)),
    ← Real.sqrt_sq (ENNReal.toReal_nonneg (a := eLpNorm uHat 2 μ)),
    ← l2NormSq_eq_eLpNorm_sq (u := fun x ↦ uHat x - u x) (huHat.sub hu),
    ← l2NormSq_eq_eLpNorm_sq huHat]
/-- Zero characterization of `relL2Error` under explicit finiteness/positivity guards. -/
theorem relL2Error_eq_zero_iff_of_ne_top {μ : Measure X} {u uHat : X → ℝ}
    (hpos : 0 < eLpNorm uHat 2 μ) (htop : eLpNorm uHat 2 μ ≠ ⊤)
    (hdiff : eLpNorm (fun x ↦ uHat x - u x) 2 μ ≠ ⊤) :
    relL2Error μ u uHat = 0 ↔ uHat =ᵐ[μ] u := by
  have hreal : 0 < (eLpNorm uHat 2 μ).toReal := ENNReal.toReal_pos hpos.ne' htop
  rw [relL2Error_def, div_eq_zero_iff, or_iff_left hreal.ne', ENNReal.toReal_eq_zero_iff,
    or_iff_left hdiff, eLpNorm_eq_zero_iff two_ne_zero]
  exact ⟨fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mp hx, fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mpr hx⟩
/-- Zero characterization of `relL2Error` on $L^2(\mu)$ functions with `0 < eLpNorm uHat 2 μ`. -/
theorem relL2Error_eq_zero_iff {μ : Measure X} {u uHat : X → ℝ}
    (hu : MemLp u 2 μ) (huHat : MemLp uHat 2 μ) (hne : 0 < eLpNorm uHat 2 μ) :
    relL2Error μ u uHat = 0 ↔ uHat =ᵐ[μ] u :=
  relL2Error_eq_zero_iff_of_ne_top hne huHat.eLpNorm_ne_top (huHat.sub hu).eLpNorm_ne_top
/-- Strict positivity characterization of `relL2Error` on $L^2(\mu)$ functions. -/
theorem relL2Error_pos_iff {μ : Measure X} {u uHat : X → ℝ}
    (hu : MemLp u 2 μ) (huHat : MemLp uHat 2 μ) (hne : 0 < eLpNorm uHat 2 μ) :
    0 < relL2Error μ u uHat ↔ ¬ (uHat =ᵐ[μ] u) := by
  rw [← relL2Error_eq_zero_iff hu huHat hne, lt_iff_le_and_ne]
  exact ⟨fun ⟨_, h⟩ ↦ Ne.symm h, fun h ↦ ⟨relL2Error_nonneg μ u uHat, Ne.symm h⟩⟩
/-- Homogeneity (scale invariance) of `relL2Error` under nonzero scalar multiplication. -/
theorem relL2Error_const_mul (μ : Measure X) {c : ℝ} (hc : c ≠ 0) (u uHat : X → ℝ) :
    relL2Error μ (fun x ↦ c * u x) (fun x ↦ c * uHat x) = relL2Error μ u uHat := by
  have hsub : (fun x ↦ c * uHat x - c * u x) = c • (fun x ↦ uHat x - u x) := by ext; simp [mul_sub]
  have hcn : (‖c‖₊ : ℝ) ≠ 0 := by simpa [nnNorm_eq_zero] using hc
  rw [relL2Error_def, hsub, show (fun x ↦ c * uHat x) = c • uHat from rfl, toReal_eLpNorm,
    toReal_eLpNorm, lpNorm_const_smul, lpNorm_const_smul, mul_div_mul_left _ _ hcn,
    ← toReal_eLpNorm, ← toReal_eLpNorm, relL2Error_def]
/-- Bridge between continuous `relL2Error` with `Measure.count` and discrete
`NumericalAnalysis.relativeL2Error` (reference profile first). -/
theorem relL2Error_count_eq_relativeL2Error
    [Fintype X] [MeasurableSingletonClass X] (u uHat : X → ℝ) :
    relL2Error Measure.count u uHat = NumericalAnalysis.relativeL2Error uHat u := by
  have hnorm : ∀ w : X → ℝ,
      (eLpNorm w 2 Measure.count).toReal = NumericalAnalysis.l2GridNorm w := fun w ↦ by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_of_countable w).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, ← one_div, ← Real.sqrt_eq_rpow]
    rw [show (fun x ↦ |w x| ^ (2 : ℝ)) = fun x ↦ w x ^ 2 from funext fun x ↦ by simp [sq_abs],
      integral_count, NumericalAnalysis.l2GridNorm_def]
  rw [relL2Error_def, hnorm (fun x ↦ uHat x - u x), hnorm uHat,
    NumericalAnalysis.relativeL2Error_def]; rfl
end RelativeL2Error

section DomainsAndForcing
/-- One-dimensional domain `Ω₁ = [-1, +1]` (Section 6.1). -/
def unitInterval1D : Set ℝ := Set.Icc (-1 : ℝ) 1
/-- Euclidean 1D interval domain `{p ∈ EuclideanSpace ℝ (Fin 1) | p 0 ∈ [-1, +1]}`. -/
def unitIntervalEuclid1D : Set (EuclideanSpace ℝ (Fin 1)) := {p | p 0 ∈ unitInterval1D}
/-- Two-dimensional unit square domain `Ω₂ = [-1, +1]²` in `Fin 2 → ℝ` (Section 6.1). -/
def unitSquare2D : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1
/-- Euclidean 2D square domain `{p ∈ EuclideanSpace ℝ (Fin 2) | p.ofLp ∈ [-1, +1]²}`. -/
def unitSquareEuclid2D : Set (EuclideanSpace ℝ (Fin 2)) := {p | p.ofLp ∈ unitSquare2D}
theorem mem_unitInterval1D_iff {x : ℝ} : x ∈ unitInterval1D ↔ -1 ≤ x ∧ x ≤ 1 := Iff.rfl
theorem mem_unitSquareEuclid2D_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitSquareEuclid2D ↔ (-1 ≤ p 0 ∧ p 0 ≤ 1) ∧ (-1 ≤ p 1 ∧ p 1 ≤ 1) := by
  simp only [unitSquareEuclid2D, unitSquare2D, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    forall_const, Set.mem_Icc, Fin.forall_fin_two]
/-- Cardinal sine forcing term in 1D (Table 1, Section 6.2): `x ↦ sinc(3 π x)`. -/
noncomputable def sincForcing1D (x : ℝ) : ℝ := Real.sinc (3 * Real.pi * x)
/-- Cardinal sine forcing term in 2D (Table 1, Section 6.2): `sinc(2 π p₀) * sinc(2 π p₁)`. -/
noncomputable def sincForcing2D (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sinc (2 * Real.pi * p 0) * Real.sinc (2 * Real.pi * p 1)
/-- Hyperbolic tangent forcing term in 1D (Table 1, Section 6.2): `tanh(10(x² - (1/2)²))`. -/
noncomputable def tanhForcing1D (x : ℝ) : ℝ := Real.tanh (10 * (x ^ 2 - (1 / 2 : ℝ) ^ 2))
/-- Hyperbolic tangent forcing term in 2D (Table 1, Section 6.2):
`tanh(10(p₀² + p₁² - (1/2)²))`. -/
noncomputable def tanhForcing2D (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.tanh (10 * (p 0 ^ 2 + p 1 ^ 2 - (1 / 2 : ℝ) ^ 2))
/-- Forcing term `p ↦ p₀ + p₁` for the two-rhombi Poisson problem (Section 6.5, `eq:rhombi`). -/
def rhombiForcing2D (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0 + p 1
theorem continuous_sincForcing1D : Continuous sincForcing1D :=
  Real.continuous_sinc.comp (continuous_const.mul continuous_id)
theorem abs_sincForcing1D_le_one (x : ℝ) : |sincForcing1D x| ≤ 1 := Real.abs_sinc_le_one _
theorem continuous_sincForcing2D : Continuous sincForcing2D :=
  (Real.continuous_sinc.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul
    (Real.continuous_sinc.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
theorem abs_sincForcing2D_le_one (p : EuclideanSpace ℝ (Fin 2)) : |sincForcing2D p| ≤ 1 := by
  rw [sincForcing2D, abs_mul]
  exact (mul_le_mul (Real.abs_sinc_le_one _) (Real.abs_sinc_le_one _) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
theorem continuous_tanhForcing1D : Continuous tanhForcing1D :=
  (NeuralNetwork.contDiff_tanh (k := ⊤)).continuous.comp
    (continuous_const.mul ((continuous_pow 2).sub continuous_const))
theorem abs_tanhForcing1D_lt_one (x : ℝ) : |tanhForcing1D x| < 1 := Real.abs_tanh_lt_one _
theorem abs_tanhForcing1D_le_one (x : ℝ) : |tanhForcing1D x| ≤ 1 := (abs_tanhForcing1D_lt_one x).le
theorem continuous_tanhForcing2D : Continuous tanhForcing2D :=
  (NeuralNetwork.contDiff_tanh (k := ⊤)).continuous.comp (continuous_const.mul
    ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).sub
      continuous_const))
theorem abs_tanhForcing2D_lt_one (p : EuclideanSpace ℝ (Fin 2)) : |tanhForcing2D p| < 1 :=
  Real.abs_tanh_lt_one _
theorem abs_tanhForcing2D_le_one (p : EuclideanSpace ℝ (Fin 2)) : |tanhForcing2D p| ≤ 1 :=
  (abs_tanhForcing2D_lt_one p).le
theorem continuous_rhombiForcing2D : Continuous rhombiForcing2D :=
  (PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)
private lemma memLp_two_of_finite {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {h : Y → ℝ}
    (hc : Continuous h) (hb : ∀ y, |h y| ≤ 1) : MemLp h 2 μ :=
  MemLp.of_bound hc.aestronglyMeasurable 1
    (ae_of_all μ fun y ↦ by simpa [Real.norm_eq_abs] using hb y)
private lemma volume_unitSquareEuclid2D : volume unitSquareEuclid2D = 4 := by
  have hs : MeasurableSet unitSquare2D := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [show unitSquareEuclid2D = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' unitSquare2D from rfl,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      hs.nullMeasurableSet, unitSquare2D, MeasureTheory.volume_pi_pi]; norm_num
private lemma isFiniteMeasure_unitSquareEuclid2D :
    IsFiniteMeasure (volume.restrict unitSquareEuclid2D) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareEuclid2D]; norm_num⟩
theorem memLp_sincForcing1D : MemLp sincForcing1D 2 (volume.restrict unitInterval1D) :=
  have : IsFiniteMeasure (volume.restrict unitInterval1D) := ⟨by simp [unitInterval1D]⟩
  memLp_two_of_finite continuous_sincForcing1D abs_sincForcing1D_le_one
theorem memLp_tanhForcing1D : MemLp tanhForcing1D 2 (volume.restrict unitInterval1D) :=
  have : IsFiniteMeasure (volume.restrict unitInterval1D) := ⟨by simp [unitInterval1D]⟩
  memLp_two_of_finite continuous_tanhForcing1D abs_tanhForcing1D_le_one
theorem memLp_sincForcing2D : MemLp sincForcing2D 2 (volume.restrict unitSquareEuclid2D) :=
  have := isFiniteMeasure_unitSquareEuclid2D
  memLp_two_of_finite continuous_sincForcing2D abs_sincForcing2D_le_one
theorem memLp_tanhForcing2D : MemLp tanhForcing2D 2 (volume.restrict unitSquareEuclid2D) :=
  have := isFiniteMeasure_unitSquareEuclid2D
  memLp_two_of_finite continuous_tanhForcing2D abs_tanhForcing2D_le_one
end DomainsAndForcing

/-! ### Non-Vacuity Witnesses on `d = 1` and `d = 2` -/

section Witnesses
open NeuralNetwork (ANN ANNChain AffineLayer)
private def witnessLayer1D_1 : AffineLayer 1 2 :=
  ⟨Matrix.of fun _ _ ↦ 1, fun i ↦ if i = 0 then 1 else -1⟩
private def witnessLayer1D_2 : AffineLayer 2 1 :=
  ⟨Matrix.of fun _ j ↦ if j = 0 then 2 else -1, fun _ ↦ 1⟩
private def witnessANN1D : ANN :=
  ⟨1, 1, ANNChain.cons witnessLayer1D_1 (ANNChain.single witnessLayer1D_2)⟩
private def zeroTwoHiddenANN (d : ℕ) : ANN :=
  ⟨d, 1, ANNChain.cons (⟨0, 0⟩ : AffineLayer d 10)
    (ANNChain.cons (⟨0, 0⟩ : AffineLayer 10 10) (ANNChain.single (⟨0, 0⟩ : AffineLayer 10 1)))⟩
private lemma witnessANN1D_eval (hin : witnessANN1D.inDim = 1) (hout : witnessANN1D.outDim = 1)
    (p : EuclideanSpace ℝ (Fin 1)) : nnRealize witnessANN1D hin hout id p = p 0 + 4 := by
  have h1 : hin = rfl := Subsingleton.elim hin rfl
  have h2 : hout = rfl := Subsingleton.elim hout rfl
  subst h1; subst h2
  simp [witnessANN1D, witnessLayer1D_1, witnessLayer1D_2, AffineLayer.eval_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
/-- Non-vacuity witness in `d = 1`: explicit depth-2 `NeuralNetwork.ANN` (`[1, 2, 1]`, `7`
parameters, positive dimensions, `C^∞` `Real.tanh` realization, `p ↦ p 0 + 4` under `id`). -/
theorem exists_depthTwo_ann_witness_1d :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.dims = [1, 2, 1] ∧ Φ.paramCount = 7 ∧ Φ.HasPosDims ∧
      ContDiff ℝ ⊤ (nnRealize Φ hin hout Real.tanh) ∧
      ∀ p : EuclideanSpace ℝ (Fin 1), nnRealize Φ hin hout id p = p 0 + 4 :=
  ⟨witnessANN1D, rfl, rfl, rfl, rfl, rfl, by simp [witnessANN1D],
    contDiff_nnRealize_tanh witnessANN1D rfl rfl, witnessANN1D_eval rfl rfl⟩
/-- Parameter counts of the two-hidden-layer `[d, 10, 10, 1]` networks from Section 6:
`141` parameters for `d = 1` and `151` parameters for `d = 2`. -/
theorem exists_twoHidden_paramCounts :
    (∃ Φ₁ : ANN, Φ₁.dims = [1, 10, 10, 1] ∧ Φ₁.paramCount = 141) ∧
    (∃ Φ₂ : ANN, Φ₂.dims = [2, 10, 10, 1] ∧ Φ₂.paramCount = 151) :=
  ⟨⟨zeroTwoHiddenANN 1, by simp [zeroTwoHiddenANN], by simp [zeroTwoHiddenANN]⟩,
   ⟨zeroTwoHiddenANN 2, by simp [zeroTwoHiddenANN], by simp [zeroTwoHiddenANN]⟩⟩
private noncomputable def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
private lemma vec1_zero (t : ℝ) : vec1 t 0 = t := rfl
private lemma fderiv_quad1D (y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 1) ↦ 1 - p 0 ^ 2) y =
      -((2 : ℝ) * y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
  have hsub := ((hasFDerivAt_const (1 : ℝ) y).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := y)).pow 2)).fderiv
  rw [show fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 1) ↦ 1 - p 0 ^ 2) y =
    fderiv ℝ ((fun _ ↦ (1 : ℝ)) - fun p : EuclideanSpace ℝ (Fin 1) ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) p ^ 2) y from rfl, hsub]; ext v
  simp only [Fin.isValue, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
    Nat.cast_ofNat, zero_sub, neg_apply, smul_apply, smul_eq_mul, neg_smul]
private lemma euclidLaplacian_quad1D (x : EuclideanSpace ℝ (Fin 1)) :
    euclidLaplacian (fun p : EuclideanSpace ℝ (Fin 1) ↦ 1 - p 0 ^ 2) x = -2 := by
  rw [euclidLaplacian_def, Fin.sum_univ_one]
  simp_rw [show ∀ y : EuclideanSpace ℝ (Fin 1), fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 1) ↦
    1 - p 0 ^ 2) y (EuclideanSpace.single (0 : Fin 1) 1) = -2 * y 0 from
    fun y ↦ by rw [fderiv_quad1D y]; simp]
  have hd2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ -2 * y 0) x =
      (-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)).const_mul (-2 : ℝ) |>.fderiv
  rw [hd2]; simp
private lemma euclidLaplacian_affine1D (x : EuclideanSpace ℝ (Fin 1)) :
    euclidLaplacian (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0 + 4) x = 0 := by
  rw [euclidLaplacian_def, Fin.sum_univ_one]
  simp_rw [show ∀ y : EuclideanSpace ℝ (Fin 1), fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 1) ↦
    p 0 + 4) y (EuclideanSpace.single (0 : Fin 1) 1) = 1 from fun y ↦ by
    have hd : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0 + 4) y =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := y)).add_const 4 |>.fderiv
    rw [hd]; simp]
  simp
private noncomputable def equiv1D : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
private lemma equiv1D_mp : MeasurePreserving equiv1D volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
private lemma integral_unitIntervalEuclid1D (h : ℝ → ℝ) :
    (∫ p in unitIntervalEuclid1D, h (p 0) ∂volume) = ∫ t in (-1 : ℝ)..1, h t := by
  rw [show unitIntervalEuclid1D = equiv1D ⁻¹' unitInterval1D from rfl,
    show (fun p : EuclideanSpace ℝ (Fin 1) ↦ h (p 0)) = fun p ↦ h (equiv1D p) from rfl,
    equiv1D_mp.setIntegral_preimage_emb equiv1D.measurableEmbedding h unitInterval1D,
    unitInterval1D, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_Icc_eq_integral_Ioc
private lemma isFiniteMeasure_unitIntervalEuclid1D :
    IsFiniteMeasure (volume.restrict unitIntervalEuclid1D) := by
  refine ⟨?_⟩
  have hs : MeasurableSet unitInterval1D := measurableSet_Icc
  rw [Measure.restrict_apply_univ, show unitIntervalEuclid1D = equiv1D ⁻¹' unitInterval1D from rfl,
    equiv1D_mp.measure_preimage hs.nullMeasurableSet, unitInterval1D, Real.volume_Icc]; norm_num
private lemma memLp_unitIntervalEuclid1D_of_bound {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Continuous f) (C : ℝ) (hbd : ∀ y ∈ unitIntervalEuclid1D, |f y| ≤ C) :
    MemLp f 2 (volume.restrict unitIntervalEuclid1D) := by
  have := isFiniteMeasure_unitIntervalEuclid1D
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (show MeasurableSet unitIntervalEuclid1D from
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable)]
  exact ae_of_all volume fun y hy ↦ by simpa [Real.norm_eq_abs] using hbd y hy
/-- Non-vacuity witness on `Ω₁ = [-1, 1]` for strong and Nitsche weak Poisson (`-Δ u = 2`,
`u(±1) = 0`). -/
theorem exists_poisson_1d_witness :
    ∃ (μ_Ω : Measure (EuclideanSpace ℝ (Fin 1))) (μ_Γ : Measure Bool)
      (γ n : Bool → EuclideanSpace ℝ (Fin 1)) (u_exact : EuclideanSpace ℝ (Fin 1) → ℝ)
      (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1), Φ.length = 2 ∧
      strongPoissonResidual μ_Ω μ_Γ γ (fun _ ↦ 2) (fun _ ↦ 0) 1 u_exact = 0 ∧
      nitschePoissonBilinear μ_Ω μ_Γ γ n 1 u_exact u_exact = 8 / 3 ∧
      nitschePoissonLinear μ_Ω μ_Γ γ n (fun _ ↦ 2) (fun _ ↦ 0) 1 u_exact = 8 / 3 ∧
      0 < strongPoissonResidual μ_Ω μ_Γ γ (fun _ ↦ 2) (fun _ ↦ 0) 1
        (nnRealize Φ hin hout id) ∧
      0 < relL2Error μ_Ω (nnRealize Φ hin hout id) u_exact := by
  let μ_Ω : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict unitIntervalEuclid1D
  let μ_Γ : Measure Bool := Measure.count
  let γ : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ vec1 (if b then 1 else -1)
  let u_exact : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ 1 - p 0 ^ 2
  let hinW : witnessANN1D.inDim = 1 := rfl; let houtW : witnessANN1D.outDim = 1 := rfl
  have hann : nnRealize witnessANN1D hinW houtW id =
      fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0 + 4 := funext (witnessANN1D_eval hinW houtW)
  refine ⟨μ_Ω, μ_Γ, γ, γ, u_exact, witnessANN1D, hinW, houtW, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have hΩ : l2NormSq μ_Ω (fun x ↦ euclidLaplacian u_exact x + 2) = 0 := by
      rw [l2NormSq_def]; simp [u_exact, euclidLaplacian_quad1D]
    have hΓ : l2NormSq μ_Γ (fun y ↦ u_exact (γ y) - 0) = 0 := by
      rw [l2NormSq_def, integral_count]; simp [u_exact, γ, vec1_zero]
    rw [strongPoissonResidual_def, hΩ, hΓ]; norm_num
  · have hgrad : ∀ y : EuclideanSpace ℝ (Fin 1), gradient u_exact y = vec1 (-2 * y 0) := fun y ↦ by
      ext i; rw [Fin.eq_zero i, vec1_zero,
        show gradient u_exact y 0 = ⟪gradient u_exact y, EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ by
          rw [EuclideanSpace.inner_single_right]; simp,
        gradient_inner_eq_fderiv, fderiv_quad1D y]; simp
    have hΩ_grad : (∫ x, ⟪gradient u_exact x, gradient u_exact x⟫_ℝ ∂μ_Ω) = 8 / 3 := by
      rw [show (fun x ↦ ⟪gradient u_exact x, gradient u_exact x⟫_ℝ) = fun x ↦ 4 * x 0 ^ 2 by
          ext x; rw [hgrad x, PiLp.inner_apply, Fin.sum_univ_one, vec1_zero]
          simp only [RCLike.inner_apply, conj_trivial]; ring,
        integral_unitIntervalEuclid1D (fun t ↦ 4 * t ^ 2),
        intervalIntegral.integral_const_mul, integral_pow]; norm_num
    have hΓ1 : l2Inner μ_Γ (fun y ↦ ⟪gradient u_exact (γ y), γ y⟫_ℝ) (fun y ↦ u_exact (γ y)) =
        0 := by rw [l2Inner_def, integral_count]; simp [u_exact, γ, vec1_zero]
    have hΓ2 : l2Inner μ_Γ (fun y ↦ u_exact (γ y)) (fun y ↦ ⟪gradient u_exact (γ y), γ y⟫_ℝ) =
        0 := by rw [l2Inner_comm]; exact hΓ1
    have hΓ3 : l2Inner μ_Γ (fun y ↦ u_exact (γ y)) (fun y ↦ u_exact (γ y)) = 0 := by
      rw [l2Inner_def, integral_count]; simp [u_exact, γ, vec1_zero]
    rw [nitschePoissonBilinear_def, hΩ_grad, hΓ1, hΓ2, hΓ3]; ring
  · have hlin : l2Inner μ_Ω (fun _ ↦ 2) u_exact = 8 / 3 := by
      rw [l2Inner_def, integral_unitIntervalEuclid1D (fun t ↦ 2 * (1 - t ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          intervalIntegrable_const (Continuous.intervalIntegrable (continuous_pow 2) _ _)]
      simp [integral_pow]; norm_num
    rw [nitschePoissonLinear_def, hlin]; simp [l2Inner_def]
  · have hΩ : l2NormSq μ_Ω (fun x ↦ euclidLaplacian (nnRealize witnessANN1D hinW houtW id) x + 2) =
        8 := by
      rw [hann, l2NormSq_def, show (fun x : EuclideanSpace ℝ (Fin 1) ↦
          (euclidLaplacian (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0 + 4) x + 2) ^ 2) =
          fun _ ↦ (4 : ℝ) by ext x; rw [euclidLaplacian_affine1D x]; norm_num,
        integral_unitIntervalEuclid1D (fun _ ↦ (4 : ℝ))]; norm_num
    have hΓ : l2NormSq μ_Γ (fun y ↦ nnRealize witnessANN1D hinW houtW id (γ y) - 0) = 34 := by
      rw [hann, l2NormSq_def, integral_count]; simp [γ, vec1_zero]; norm_num
    rw [strongPoissonResidual_def, hΩ, hΓ]; norm_num
  · have hu_mem : MemLp (nnRealize witnessANN1D hinW houtW id) 2 μ_Ω := hann ▸
      memLp_unitIntervalEuclid1D_of_bound ((PiLp.continuous_apply 2 _ 0).add continuous_const) 5
        fun y hy ↦ by have : -1 ≤ y 0 ∧ y 0 ≤ 1 := hy; rw [abs_le]; constructor <;> linarith
    have hex_mem : MemLp u_exact 2 μ_Ω :=
      memLp_unitIntervalEuclid1D_of_bound
        (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).pow 2)) 1 fun y hy ↦ by
          have : -1 ≤ y 0 ∧ y 0 ≤ 1 := hy; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y 0)]
    have hpos_ex : 0 < l2NormSq μ_Ω u_exact := by
      rw [l2NormSq_def, show (fun x ↦ u_exact x ^ 2) = fun x ↦ (1 - x 0 ^ 2) ^ 2 from rfl,
        integral_unitIntervalEuclid1D (fun t ↦ (1 - t ^ 2) ^ 2)]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
        (fun t ht ↦ sq_pos_of_pos (by nlinarith [ht.1, ht.2])) (by norm_num)
    have hpos_diff : 0 < l2NormSq μ_Ω
        (fun x ↦ u_exact x - nnRealize witnessANN1D hinW houtW id x) := by
      rw [l2NormSq_def, hann, show (fun x ↦ (u_exact x - (x 0 + 4)) ^ 2) =
          fun x ↦ (1 - x 0 ^ 2 - (x 0 + 4)) ^ 2 from rfl,
        integral_unitIntervalEuclid1D (fun t ↦ (1 - t ^ 2 - (t + 4)) ^ 2)]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
        (fun t ht ↦ sq_pos_of_ne_zero (by nlinarith [ht.1, ht.2])) (by norm_num)
    rw [relL2Error_eq_sqrt_l2NormSq_div hu_mem hex_mem]
    exact div_pos (Real.sqrt_pos.mpr hpos_diff) (Real.sqrt_pos.mpr hpos_ex)
/-- Non-vacuity witness on `Ω₂ = [-1, 1]²`: `dirichletWeakBilinear` on `p ↦ p 0` equals
`4 > 0`, and `relL2Error (volume.restrict unitSquareEuclid2D) 0 1 = 1`. -/
theorem exists_poisson_2d_witness :
    dirichletWeakBilinear (volume.restrict unitSquareEuclid2D) (fun p ↦ p 0) (fun p ↦ p 0) = 4 ∧
      relL2Error (volume.restrict unitSquareEuclid2D) (fun _ ↦ 0) (fun _ ↦ 1) = 1 := by
  have hvol : (volume.restrict unitSquareEuclid2D).real Set.univ = 4 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, volume_unitSquareEuclid2D]; norm_num
  have hfin := isFiniteMeasure_unitSquareEuclid2D
  refine ⟨?_, ?_⟩
  · rw [dirichletWeakBilinear_def]
    simp_rw [show ∀ p : EuclideanSpace ℝ (Fin 2), ⟪gradient (fun q : EuclideanSpace ℝ (Fin 2) ↦
      q 0) p, gradient (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p⟫_ℝ = 1 from fun p ↦ by
      have hd : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p =
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
      rw [gradient_inner_gradient_eq_sum_fderiv, Fin.sum_univ_two, hd]; simp]
    simpa [Measure.real_def] using hvol
  · rw [relL2Error_def,
      show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) - 0) = fun _ ↦ 1 by ext; ring,
      show (eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
        (volume.restrict unitSquareEuclid2D)).toReal = 2 from by
        rw [toReal_eLpNorm, lpNorm_const (by norm_num) (fun h0 ↦ by
          have h := congrArg (fun μ ↦ μ.real Set.univ) h0; simp [hvol] at h),
          hvol, ENNReal.toReal_ofNat]; norm_num]
    norm_num
end Witnesses
end StudyCases
end Papers.arxiv_2303_11617
