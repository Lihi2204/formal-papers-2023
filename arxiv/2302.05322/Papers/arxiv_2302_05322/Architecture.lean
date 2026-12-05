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

public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import PaperLib.Geometry.Riemannian.ClosedEigenbasis
public import PaperLib.Geometry.Riemannian.DirichletEigenbasis
public import PaperLib.Geometry.Riemannian.OrientationCoverEigenbasis
public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2302_05322.HeatReconstruction
public import Papers.arxiv_2302_05322.ManifoldArchitectures

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Sphere.Connected

/-!
# PINN Preliminaries, Manifold Spectral Heat Representation, and 3-Block Spectral PINN Architecture

Formalization of Sections 2.1, 2.2, and
3 (`\label{sec:spectralPINN}`, Figure 1) of Yuval Zelig and Shai Dekel, *Numerical Methods For PDEs
Over Manifolds Using Spectral Physics Informed Neural Networks* (`arXiv:2302.05322v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 2.1 (PINNs & MLP layers)**: `evolutionPDEResidual`, `IsEvolutionPDESolution`,
  `mlpLayerStep`, `annChain_cons_realize_eq_mlpLayerStep`, `pinnBoundaryMSE`, `pinnInitialMSE`,
  `pinnDifferentialMSE`, `pinnAggregatedLoss`, `pinnAggregatedLoss_nonneg`,
  `pinnAggregatedLoss_eq_zero_iff`, `isMinOn_pinnAggregatedLoss_of_exact`.
- **Section 2.2 (Theorem 1 — Manifold spectral decomposition & heat equation)**:
  `spectralHeatOp`, `spectralHeatOp_hasSum`, `spectralHeatOp_zero`, `spectralHeatOp_add`,
  `norm_spectralHeatOp_le`, `norm_spectralHeatOp_le_exp`, `hasDerivAt_inner_spectralHeatOp`,
  `spectralHeatTrunc`, `tendsto_spectralHeatTrunc`, `finiteSpectralHeatFun`,
  `hasDerivAt_finiteSpectralHeatFun_eq_laplaceBeltrami`, `thm1_general_spectral_closed`,
  `thm1_general_spectral_dirichlet`.
- **Section 3 (3-block Spectral PINN framework, Figure 1)**: `SpectralPINNArchitecture`,
  `SpectralPINNArchitecture.sampleInit`, `SpectralPINNArchitecture.latentAt`,
  `SpectralPINNArchitecture.eval`, `SpectralPINNArchitecture.eval_eq_reconstruct_latentAt`,
  `exactSpectralHeatArchitecture`, `exactSpectralHeatArchitecture_eval_eq`,
  `heatSpectralPINNArchitecture`, `sphereSpectralPINNArchitecture`,
  `torusSpectralPINNArchitecture`.
- **Concrete non-vacuity witnesses**: `witness_thm1_unitSphereTwo`,
  `witness_thm1_dirichlet_cap`, `witness_pinnAggregatedLoss_exact`,
  `witness_spectralPINNArchitecture_heat_and_sphere`.

## Source correspondence

- Section 2.1 (`\label{subsec:PINN}`, L142–206): `evolutionPDEResidual`,
  `IsEvolutionPDESolution`, `mlpLayerStep`, `annChain_cons_realize_eq_mlpLayerStep`,
  `pinnBoundaryMSE`, `pinnInitialMSE`, `pinnDifferentialMSE`, `pinnAggregatedLoss`.
- Section 2.2 (`\label{thm:general-spectral}`, L207–256): `spectralHeatOp`,
  `thm1_general_spectral_closed`, `thm1_general_spectral_dirichlet`.
- Section 3 (`\label{sec:spectralPINN}`, Figure 1, L258–362): `SpectralPINNArchitecture`,
  `exactSpectralHeatArchitecture`, `heatSpectralPINNArchitecture`,
  `sphereSpectralPINNArchitecture`, `torusSpectralPINNArchitecture`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Finset Function MeasureTheory Metric Module NeuralNetwork Real Set
  TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Real Topology

namespace Papers.arxiv_2302_05322

/-! ### Section 1: Physics Informed Neural Networks (Section 2.1) -/

section PINNPreliminaries

/-- General evolution PDE residual $(u_t + \mathcal{N}[u])(x, t)$ on space-time `M × ℝ`, expressed
through `NeuralNetwork.physicsResidual`. -/
def evolutionPDEResidual {M : Type*} (N : (M → ℝ → ℝ) → M → ℝ → ℝ) (u : M → ℝ → ℝ)
    (x : M) (t : ℝ) : ℝ :=
  physicsResidual
    (fun (v : M × ℝ → ℝ) (p : M × ℝ) ↦
      deriv (fun s ↦ v (p.1, s)) p.2 + N (fun y s ↦ v (y, s)) p.1 p.2)
    (fun _ ↦ (0 : ℝ)) (fun p ↦ u p.1 p.2) (x, t)

@[simp]
theorem evolutionPDEResidual_apply {M : Type*} (N : (M → ℝ → ℝ) → M → ℝ → ℝ)
    (u : M → ℝ → ℝ) (x : M) (t : ℝ) :
    evolutionPDEResidual N u x t = deriv (fun s ↦ u x s) t + N u x t := by
  simp [evolutionPDEResidual, physicsResidual_apply]

/-- Classical solution predicate for the evolution PDE $u_t + \mathcal{N}[u] = 0$ on
$\Omega \times [0, T]$ with initial condition $u(x, 0) = f(x)$ (Section 2.1 & Section 3). -/
def IsEvolutionPDESolution {M : Type*} (N : (M → ℝ → ℝ) → M → ℝ → ℝ)
    (Ω : Set M) (T : ℝ) (f : M → ℝ) (u : M → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, u x 0 = f x) ∧ ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, evolutionPDEResidual N u x t = 0

/-- Single MLP forward layer $v_j = \sigma \circ (M_j v_{j-1} + b_j)$ (`\eqref{MLP-layer}`). -/
def mlpLayerStep (σ : ℝ → ℝ) {m n : ℕ} (L : AffineLayer m n) (v : Fin m → ℝ) : Fin n → ℝ :=
  multidimAct σ (L.eval v)

@[simp]
theorem mlpLayerStep_apply (σ : ℝ → ℝ) {m n : ℕ} (L : AffineLayer m n) (v : Fin m → ℝ)
    (i : Fin n) :
    mlpLayerStep σ L v i = σ ((L.weight.mulVec v + L.bias) i) := by
  rw [mlpLayerStep, multidimAct_apply, AffineLayer.eval_def]

/-- Consistency of `mlpLayerStep` with the recursive realization of `NeuralNetwork.ANNChain`. -/
theorem annChain_cons_realize_eq_mlpLayerStep (σ : ℝ → ℝ) {m k n : ℕ}
    (L : AffineLayer m k) (rest : ANNChain k n) (v : Fin m → ℝ) :
    (ANNChain.cons L rest).realize σ v = rest.realize σ (mlpLayerStep σ L v) := rfl

/-- Boundary value mean-squared loss $MSE_B$ (Section 2.1, L173). -/
def pinnBoundaryMSE {M ι_b : Type*} [Fintype ι_b]
    (pts_b : ι_b → M × ℝ) (u_b : ι_b → ℝ) (u : M → ℝ → ℝ) : ℝ :=
  dataLoss pts_b u_b (fun p : M × ℝ ↦ u p.1 p.2)

/-- Initial condition mean-squared loss $MSE_0$ (Section 2.1, L177). -/
def pinnInitialMSE {M ι_0 : Type*} [Fintype ι_0]
    (pts_0 : ι_0 → M) (u_0 : ι_0 → ℝ) (u : M → ℝ → ℝ) : ℝ :=
  dataLoss (fun i ↦ (pts_0 i, (0 : ℝ))) u_0 (fun p : M × ℝ ↦ u p.1 p.2)

/-- Differential residual mean-squared loss $MSE_D$ (Section 2.1, L181). -/
def pinnDifferentialMSE {M ι_d : Type*} [Fintype ι_d]
    (N : (M → ℝ → ℝ) → M → ℝ → ℝ) (pts_d : ι_d → M × ℝ) (u : M → ℝ → ℝ) : ℝ :=
  physicsLoss
    (fun (v : M × ℝ → ℝ) (p : M × ℝ) ↦
      deriv (fun s ↦ v (p.1, s)) p.2 + N (fun y s ↦ v (y, s)) p.1 p.2)
    (fun _ ↦ (0 : ℝ)) pts_d (fun p ↦ u p.1 p.2)

/-- Aggregated PINN loss $MSE_B + MSE_0 + MSE_D$ (Section 2.1, L169). -/
def pinnAggregatedLoss {M ι_b ι_0 ι_d : Type*} [Fintype ι_b] [Fintype ι_0] [Fintype ι_d]
    (N : (M → ℝ → ℝ) → M → ℝ → ℝ)
    (pts_b : ι_b → M × ℝ) (u_b : ι_b → ℝ)
    (pts_0 : ι_0 → M) (u_0 : ι_0 → ℝ)
    (pts_d : ι_d → M × ℝ) (u : M → ℝ → ℝ) : ℝ :=
  pinnBoundaryMSE pts_b u_b u + pinnInitialMSE pts_0 u_0 u + pinnDifferentialMSE N pts_d u

@[simp]
theorem pinnBoundaryMSE_eq {M ι_b : Type*} [Fintype ι_b]
    (pts_b : ι_b → M × ℝ) (u_b : ι_b → ℝ) (u : M → ℝ → ℝ) :
    pinnBoundaryMSE pts_b u_b u =
      (∑ i : ι_b, |u (pts_b i).1 (pts_b i).2 - u_b i| ^ 2) / (Fintype.card ι_b : ℝ) := by
  simp [pinnBoundaryMSE, dataLoss_def]

@[simp]
theorem pinnInitialMSE_eq {M ι_0 : Type*} [Fintype ι_0]
    (pts_0 : ι_0 → M) (u_0 : ι_0 → ℝ) (u : M → ℝ → ℝ) :
    pinnInitialMSE pts_0 u_0 u =
      (∑ i : ι_0, |u (pts_0 i) 0 - u_0 i| ^ 2) / (Fintype.card ι_0 : ℝ) := by
  simp [pinnInitialMSE, dataLoss_def]

@[simp]
theorem pinnDifferentialMSE_eq {M ι_d : Type*} [Fintype ι_d]
    (N : (M → ℝ → ℝ) → M → ℝ → ℝ) (pts_d : ι_d → M × ℝ) (u : M → ℝ → ℝ) :
    pinnDifferentialMSE N pts_d u =
      (∑ i : ι_d, |evolutionPDEResidual N u (pts_d i).1 (pts_d i).2| ^ 2) /
        (Fintype.card ι_d : ℝ) := by
  simp [pinnDifferentialMSE, physicsLoss_def, evolutionPDEResidual]

theorem pinnAggregatedLoss_nonneg {M ι_b ι_0 ι_d : Type*} [Fintype ι_b] [Fintype ι_0]
    [Fintype ι_d] (N : (M → ℝ → ℝ) → M → ℝ → ℝ)
    (pts_b : ι_b → M × ℝ) (u_b : ι_b → ℝ)
    (pts_0 : ι_0 → M) (u_0 : ι_0 → ℝ)
    (pts_d : ι_d → M × ℝ) (u : M → ℝ → ℝ) :
    0 ≤ pinnAggregatedLoss N pts_b u_b pts_0 u_0 pts_d u :=
  add_nonneg (add_nonneg (dataLoss_nonneg _ _ _) (dataLoss_nonneg _ _ _))
    (physicsLoss_nonneg _ _ _ _)

theorem pinnAggregatedLoss_eq_zero_iff {M ι_b ι_0 ι_d : Type*}
    [Fintype ι_b] [Fintype ι_0] [Fintype ι_d] [Nonempty ι_b] [Nonempty ι_0] [Nonempty ι_d]
    (N : (M → ℝ → ℝ) → M → ℝ → ℝ)
    (pts_b : ι_b → M × ℝ) (u_b : ι_b → ℝ)
    (pts_0 : ι_0 → M) (u_0 : ι_0 → ℝ)
    (pts_d : ι_d → M × ℝ) (u : M → ℝ → ℝ) :
    pinnAggregatedLoss N pts_b u_b pts_0 u_0 pts_d u = 0 ↔
      (∀ i, u (pts_b i).1 (pts_b i).2 = u_b i) ∧
      (∀ i, u (pts_0 i) 0 = u_0 i) ∧
      (∀ i, evolutionPDEResidual N u (pts_d i).1 (pts_d i).2 = 0) := by
  have hb0 : 0 ≤ pinnBoundaryMSE pts_b u_b u := dataLoss_nonneg _ _ _
  have h00 : 0 ≤ pinnInitialMSE pts_0 u_0 u := dataLoss_nonneg _ _ _
  have hd0 : 0 ≤ pinnDifferentialMSE N pts_d u := physicsLoss_nonneg _ _ _ _
  constructor
  · intro h
    dsimp only [pinnAggregatedLoss] at h
    have h1 : pinnBoundaryMSE pts_b u_b u + pinnInitialMSE pts_0 u_0 u = 0 := by
      linarith [h, hd0, add_nonneg hb0 h00]
    have hb : pinnBoundaryMSE pts_b u_b u = 0 := by linarith
    have h0 : pinnInitialMSE pts_0 u_0 u = 0 := by linarith
    have hd : pinnDifferentialMSE N pts_d u = 0 := by linarith
    refine ⟨(dataLoss_eq_zero_iff pts_b u_b _).mp hb,
      (dataLoss_eq_zero_iff (fun i ↦ (pts_0 i, (0 : ℝ))) u_0 _).mp h0, ?_⟩
    intro i
    have hres := (physicsLoss_eq_zero_iff _ _ pts_d _).mp hd i
    simpa [evolutionPDEResidual, physicsResidual_apply] using hres
  · rintro ⟨hb, h0, hd⟩
    have hb' : pinnBoundaryMSE pts_b u_b u = 0 := dataLoss_eq_zero_of_exact pts_b u_b hb
    have h0' : pinnInitialMSE pts_0 u_0 u = 0 :=
      dataLoss_eq_zero_of_exact (fun i ↦ (pts_0 i, (0 : ℝ))) u_0 h0
    have hd' : pinnDifferentialMSE N pts_d u = 0 :=
      physicsLoss_eq_zero_of_exact _ _ pts_d fun i ↦ by
        simpa [evolutionPDEResidual, physicsResidual_apply] using hd i
    rw [pinnAggregatedLoss, hb', h0', hd']; ring

theorem isMinOn_pinnAggregatedLoss_of_exact {M ι_b ι_0 ι_d : Type*}
    [Fintype ι_b] [Fintype ι_0] [Fintype ι_d]
    (N : (M → ℝ → ℝ) → M → ℝ → ℝ)
    (pts_b : ι_b → M × ℝ) (u_b : ι_b → ℝ)
    (pts_0 : ι_0 → M) (u_0 : ι_0 → ℝ)
    (pts_d : ι_d → M × ℝ) {u : M → ℝ → ℝ}
    (hb : ∀ i, u (pts_b i).1 (pts_b i).2 = u_b i)
    (h0 : ∀ i, u (pts_0 i) 0 = u_0 i)
    (hd : ∀ i, evolutionPDEResidual N u (pts_d i).1 (pts_d i).2 = 0) :
    IsMinOn (pinnAggregatedLoss N pts_b u_b pts_0 u_0 pts_d) Set.univ u := by
  intro v _
  have hb' : pinnBoundaryMSE pts_b u_b u = 0 := dataLoss_eq_zero_of_exact pts_b u_b hb
  have h0' : pinnInitialMSE pts_0 u_0 u = 0 :=
    dataLoss_eq_zero_of_exact (fun i ↦ (pts_0 i, (0 : ℝ))) u_0 h0
  have hd' : pinnDifferentialMSE N pts_d u = 0 :=
    physicsLoss_eq_zero_of_exact _ _ pts_d fun i ↦ by
      simpa [evolutionPDEResidual, physicsResidual_apply] using hd i
  have hu : pinnAggregatedLoss N pts_b u_b pts_0 u_0 pts_d u = 0 := by
    rw [pinnAggregatedLoss, hb', h0', hd']; ring
  rw [hu]
  exact pinnAggregatedLoss_nonneg N pts_b u_b pts_0 u_0 pts_d v

end PINNPreliminaries

/-! ### Section 2: Spectral Heat Semigroup and Theorem 1 (Section 2.2) -/

section SpectralHeatTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniform bound $|e^{-\lambda_k t}| \le 1$ for nonnegative eigenvalues $\lambda_k \ge 0$ and
nonnegative time $t \ge 0$. -/
lemma bounded_exp_neg_mul {eig : ℕ → ℝ} (heig : ∀ k, 0 ≤ eig k) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C, ∀ k, |Real.exp (-eig k * t)| ≤ C :=
  ⟨1, fun k ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [heig k])⟩

/-- Spectral heat semigroup operator $e^{t \Delta} f = \sum_{k=0}^\infty e^{-\lambda_k t}
\langle f, b_k \rangle b_k$ associated with an orthonormal eigenbasis `(b_k)` and nonnegative
eigenvalues `(λ_k)`. -/
def spectralHeatOp (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    (t : ℝ) (ht : 0 ≤ t) : H →L[ℝ] H :=
  b.spectralMultiplier (fun k ↦ Real.exp (-eig k * t)) (bounded_exp_neg_mul heig ht)

@[simp]
theorem spectralHeatOp_repr (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    (t : ℝ) (ht : 0 ≤ t) (f : H) (k : ℕ) :
    b.repr (spectralHeatOp b eig heig t ht f) k = Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ := by
  rw [spectralHeatOp, HilbertBasis.repr_spectralMultiplier, HilbertBasis.repr_apply_apply]

theorem inner_spectralHeatOp_basis (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    (t : ℝ) (ht : 0 ≤ t) (f : H) (k : ℕ) :
    ⟪b k, spectralHeatOp b eig heig t ht f⟫_ℝ = Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ := by
  rw [← b.repr_apply_apply, spectralHeatOp_repr]

/-- Exact $L^2$ series representation $u(\cdot, t) = \sum_{k=0}^\infty e^{-\lambda_k t}
\langle f, b_k \rangle b_k$ of the spectral heat solution. -/
theorem spectralHeatOp_hasSum (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    (t : ℝ) (ht : 0 ≤ t) (f : H) :
    HasSum (fun k : ℕ ↦ (Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ) • b k)
      (spectralHeatOp b eig heig t ht f) := by
  simpa only [spectralHeatOp_repr] using b.hasSum_repr (spectralHeatOp b eig heig t ht f)

/-- Initial condition $u(\cdot, 0) = f$ in $L^2$. -/
@[simp]
theorem spectralHeatOp_zero (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    (f : H) :
    spectralHeatOp b eig heig 0 le_rfl f = f := by
  have h : spectralHeatOp b eig heig 0 le_rfl = ContinuousLinearMap.id ℝ H := by
    calc spectralHeatOp b eig heig 0 le_rfl
        = b.spectralMultiplier (fun _ ↦ (1 : ℝ)) ⟨1, fun _ ↦ by norm_num⟩ :=
          b.spectralMultiplier_congr _ _ fun k ↦ by simp
      _ = ContinuousLinearMap.id ℝ H := b.spectralMultiplier_one
  simp [h]

/-- Semigroup property $e^{(s+t)\Delta} f = e^{t\Delta}(e^{s\Delta} f)$ for $s, t \ge 0$. -/
theorem spectralHeatOp_add (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : H) :
    spectralHeatOp b eig heig (s + t) (add_nonneg hs ht) f =
      spectralHeatOp b eig heig t ht (spectralHeatOp b eig heig s hs f) := by
  have hcomp :
      spectralHeatOp b eig heig (s + t) (add_nonneg hs ht) =
        (spectralHeatOp b eig heig t ht).comp (spectralHeatOp b eig heig s hs) := by
    rw [spectralHeatOp, spectralHeatOp, spectralHeatOp, b.spectralMultiplier_comp]
    refine b.spectralMultiplier_congr _ _ fun k ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hcomp, ContinuousLinearMap.comp_apply]

/-- Contraction estimate $\|u(\cdot, t)\|_{L^2} \le \|f\|_{L^2}$ for $t \ge 0$. -/
theorem norm_spectralHeatOp_le (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    (t : ℝ) (ht : 0 ≤ t) (f : H) :
    ‖spectralHeatOp b eig heig t ht f‖ ≤ ‖f‖ := by
  have h := b.norm_spectralMultiplier_apply_le (fun k ↦ Real.exp (-eig k * t))
    (bounded_exp_neg_mul heig ht) zero_le_one
    (fun k ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [heig k]))
    f
  exact h.trans_eq (one_mul _)

/-- Spectral-gap exponential decay $\|u(\cdot, t)\|_{L^2} \le e^{-c t} \|f\|_{L^2}$ whenever
$c \le \lambda_k$ for all $k$ and $t \ge 0$. -/
theorem norm_spectralHeatOp_le_exp (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    {c : ℝ} (hc : ∀ k, c ≤ eig k) (t : ℝ) (ht : 0 ≤ t) (f : H) :
    ‖spectralHeatOp b eig heig t ht f‖ ≤ Real.exp (-c * t) * ‖f‖ :=
  b.norm_spectralMultiplier_apply_le (fun k ↦ Real.exp (-eig k * t))
    (bounded_exp_neg_mul heig ht) (Real.exp_pos _).le
    (fun k ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [hc k]))
    f

/-- Modal heat equation $\frac{d}{dt} \langle b_k, u(\cdot, t) \rangle = -\lambda_k
\langle b_k, u(\cdot, t) \rangle$ for every mode $k$ and $t > 0$. -/
theorem hasDerivAt_inner_spectralHeatOp (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ)
    (heig : ∀ k, 0 ≤ eig k) (f : H) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ : ℝ ↦ if hτ : 0 ≤ τ then ⟪b k, spectralHeatOp b eig heig τ hτ f⟫_ℝ else 0)
      (-eig k * ⟪b k, spectralHeatOp b eig heig t ht.le f⟫_ℝ) t := by
  have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-eig k * τ) * ⟪b k, f⟫_ℝ)
      (-eig k * (Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -eig k * τ) (-eig k) t := by
      simpa using (hasDerivAt_id t).const_mul (-eig k)
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hlin.exp).mul_const ⟪b k, f⟫_ℝ
  rw [inner_spectralHeatOp_basis]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  have hτ0 : 0 ≤ τ := le_of_lt hτ
  simp only [hτ0, ↓reduceDIte, inner_spectralHeatOp_basis]

/-- $K$-mode spectral truncation $u_K(\cdot, t) = \sum_{k=0}^{K-1} e^{-\lambda_k t}
\langle f, b_k \rangle b_k$ in $H$. -/
def spectralHeatTrunc (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (K : ℕ) (f : H) (t : ℝ) : H :=
  ∑ k ∈ Finset.range K, (Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ) • b k

/-- Convergence of the $K$-mode spectral truncation to the exact heat solution as $K \to \infty$. -/
theorem tendsto_spectralHeatTrunc (b : HilbertBasis ℕ ℝ H) (eig : ℕ → ℝ) (heig : ∀ k, 0 ≤ eig k)
    (f : H) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun K ↦ spectralHeatTrunc b eig K f t) atTop
      (𝓝 (spectralHeatOp b eig heig t ht f)) :=
  (spectralHeatOp_hasSum b eig heig t ht f).tendsto_sum_nat

/-- Smooth pointwise finite spectral heat sum $u_K(x, t) = \sum_{k=0}^{K-1} e^{-\lambda_k t}
c_k \varphi_k(x)$ on a manifold $M$. -/
def finiteSpectralHeatFun {M : Type*} (φ : ℕ → M → ℝ) (eig c : ℕ → ℝ) (K : ℕ)
    (x : M) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, Real.exp (-eig k * t) * c k * φ k x

/-- Every finite spectral sum of smooth Laplace–Beltrami eigenfunctions satisfies the classical
pointwise heat equation $\partial_t u_K(x, t) = \Delta_g u_K(\cdot, t)(x)$ everywhere on $M$. -/
theorem hasDerivAt_finiteSpectralHeatFun_eq_laplaceBeltrami
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (φ : ℕ → M → ℝ) (eig c : ℕ → ℝ) (K : ℕ)
    (hsm : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k))
    (heig : ∀ k x, laplaceBeltrami I (φ k) x = -(eig k) * φ k x)
    (x : M) (t : ℝ) :
    HasDerivAt (fun τ ↦ finiteSpectralHeatFun φ eig c K x τ)
      (laplaceBeltrami I (fun y ↦ finiteSpectralHeatFun φ eig c K y t) x) t := by
  have hderiv :
      HasDerivAt (fun τ ↦ finiteSpectralHeatFun φ eig c K x τ)
        (∑ k ∈ Finset.range K, (-eig k) * (Real.exp (-eig k * t) * c k * φ k x)) t := by
    unfold finiteSpectralHeatFun
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ -eig k * τ) (-eig k) t := by
      simpa using (hasDerivAt_id t).const_mul (-eig k)
    have h1 := ((hlin.exp).mul_const (c k)).mul_const (φ k x)
    convert h1 using 1; ring
  have hlap_sum : ∀ n : ℕ,
      laplaceBeltrami I (fun y ↦ ∑ k ∈ Finset.range n, Real.exp (-eig k * t) * c k * φ k y) x =
        ∑ k ∈ Finset.range n, (-eig k) * (Real.exp (-eig k * t) * c k * φ k x) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact laplaceBeltrami_const I (0 : ℝ) x
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      have h1 : ContMDiff I 𝓘(ℝ) 2
          (fun y ↦ ∑ k ∈ Finset.range n, Real.exp (-eig k * t) * c k * φ k y) := by
        have hsm_all : ContMDiff I 𝓘(ℝ) ∞
            (fun y ↦ ∑ k ∈ Finset.range n, Real.exp (-eig k * t) * c k * φ k y) :=
          ContMDiff.sum fun k _ ↦ contMDiff_const.mul (hsm k)
        exact hsm_all.of_le (by simp)
      have h2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ Real.exp (-eig n * t) * c n * φ n y) :=
        (contMDiff_const.mul (hsm n)).of_le (by simp)
      have hadd := laplaceBeltrami_add I h1 h2 x
      have hle2 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
      have hsmul := laplaceBeltrami_smul I (Real.exp (-eig n * t) * c n) ((hsm n).of_le hle2) x
      change laplaceBeltrami I
        ((fun y ↦ ∑ k ∈ Finset.range n, Real.exp (-eig k * t) * c k * φ k y) +
          (fun y ↦ Real.exp (-eig n * t) * c n * φ n y)) x = _
      rw [hadd, ih]
      have hterm : laplaceBeltrami I (fun y ↦ Real.exp (-eig n * t) * c n * φ n y) x =
          Real.exp (-eig n * t) * c n * laplaceBeltrami I (φ n) x := by
        simpa [Pi.smul_def, smul_eq_mul] using hsmul
      rw [hterm, heig n x]; ring
  rw [← hlap_sum K] at hderiv
  exact hderiv

/-- **Theorem 1 (`\label{thm:general-spectral}`, closed Riemannian manifold case)**:
On any nonempty compact boundaryless Hausdorff smooth Riemannian manifold `(M, g)` of positive
dimension (without assuming orientability), the Laplace–Beltrami operator $-\Delta_g$ has discrete
monotone nonnegative spectrum $0 \le \lambda_0 \le \lambda_1 \le \cdots \to \infty$ and an
orthonormal eigenbasis $(b_k)_{k \in \mathbb{N}}$ of $L^2(M, \mathrm{vol}_g)$ with smooth
representatives $\varphi_k \in C^\infty(M)$ satisfying $\Delta_g \varphi_k = -\lambda_k \varphi_k$.
Moreover, for every $f \in L^2(M, \mathrm{vol}_g)$, the spectral heat semigroup
$u(f, t) = \sum_{k=0}^\infty e^{-\lambda_k t} \langle f, b_k \rangle b_k$ converges in $L^2$,
satisfies $u(f, 0) = f$, contracts $\|u(f, t)\|_{L^2} \le \|f\|_{L^2}$, satisfies the semigroup law
and modal heat ODE $\frac{d}{dt}\langle b_k, u(f, t)\rangle = -\lambda_k\langle b_k, u\rangle$,
and its $K$-mode smooth truncations solve $\partial_t u_K = \Delta_g u_K$. -/
theorem thm1_general_spectral_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold I ∞ M] [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 0 < Module.finrank ℝ E) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
      (φ : ℕ → M → ℝ)
      (heig_nn : ∀ k, 0 ≤ laplaceEigenvalue I M k),
      Monotone (laplaceEigenvalue I M) ∧
      Tendsto (laplaceEigenvalue I M) atTop atTop ∧
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, b k =ᵐ[riemannianVolume I M] φ k) ∧
      (∀ k x, laplaceBeltrami I (φ k) x = -(laplaceEigenvalue I M k) * φ k x) ∧
      (∀ (f : Lp ℝ 2 (riemannianVolume I M)) (t : ℝ) (ht : 0 ≤ t),
        HasSum
          (fun k : ℕ ↦ (Real.exp (-laplaceEigenvalue I M k * t) * ⟪b k, f⟫_ℝ) • b k)
          (spectralHeatOp b (laplaceEigenvalue I M) heig_nn t ht f) ∧
        ‖spectralHeatOp b (laplaceEigenvalue I M) heig_nn t ht f‖ ≤ ‖f‖) ∧
      (∀ f : Lp ℝ 2 (riemannianVolume I M),
        spectralHeatOp b (laplaceEigenvalue I M) heig_nn 0 le_rfl f = f) ∧
      (∀ (f : Lp ℝ 2 (riemannianVolume I M)) (k : ℕ) {t : ℝ} (ht : 0 < t),
        HasDerivAt
          (fun τ : ℝ ↦ if hτ : 0 ≤ τ then
            ⟪b k, spectralHeatOp b (laplaceEigenvalue I M) heig_nn τ hτ f⟫_ℝ else 0)
          (-laplaceEigenvalue I M k *
            ⟪b k, spectralHeatOp b (laplaceEigenvalue I M) heig_nn t ht.le f⟫_ℝ) t) ∧
      (∀ (f : Lp ℝ 2 (riemannianVolume I M)) (K : ℕ) (x : M) (t : ℝ),
        HasDerivAt
          (fun τ ↦ finiteSpectralHeatFun φ (laplaceEigenvalue I M) (fun k ↦ ⟪b k, f⟫_ℝ) K x τ)
          (laplaceBeltrami I
            (fun y ↦ finiteSpectralHeatFun φ (laplaceEigenvalue I M) (fun k ↦ ⟪b k, f⟫_ℝ) K y t) x)
          t) := by
  have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨b, φ, hmono, hnn0, htend, hsm, hae, heig⟩ :=
    exists_hilbertBasis_laplaceBeltrami (I := I) (M := M) hdim
  have hnn : ∀ k, 0 ≤ laplaceEigenvalue I M k := fun k ↦ hnn0.trans (hmono (Nat.zero_le k))
  refine ⟨b, φ, hnn, hmono, htend, hsm, hae, heig,
    fun f t ht ↦ ⟨spectralHeatOp_hasSum b _ hnn t ht f, norm_spectralHeatOp_le b _ hnn t ht f⟩,
    fun f ↦ spectralHeatOp_zero b _ hnn f,
    fun f k _ ht ↦ hasDerivAt_inner_spectralHeatOp b _ hnn f k ht,
    fun f K x t ↦ hasDerivAt_finiteSpectralHeatFun_eq_laplaceBeltrami φ _ _ K hsm heig x t⟩

/-- **Theorem 1 (`\label{thm:general-spectral}`, proper open Dirichlet domain case)**:
On any nonempty proper open subset `Ω : Opens M` with `0 < riemannianVolume I M (Ω : Set M)ᶜ`
inside a connected closed smooth Riemannian manifold `(M, g)` of positive dimension, the Dirichlet
Laplacian $-\Delta_{\mathrm{Dir}}$ on `Ω` has discrete strictly positive spectrum
$0 < \lambda_0^{\mathrm{Dir}}(\Omega) \le \lambda_1^{\mathrm{Dir}}(\Omega) \le \cdots \to \infty$
and an orthonormal weak eigenbasis $(b_k)_{k \in \mathbb{N}}$ of
$L^2(\Omega, \mathrm{vol}_g|_\Omega)$. For every $f \in L^2(\Omega)$, the spectral heat series
$u(f, t) = \sum_{k=0}^\infty e^{-\lambda_k^{\mathrm{Dir}}(\Omega) t} \langle f, b_k \rangle b_k$
converges in $L^2(\Omega)$, satisfies $u(f, 0) = f$, decays exponentially at rate
$\lambda_0^{\mathrm{Dir}}(\Omega)$, and solves the modal heat equation for every $t > 0$. -/
theorem thm1_general_spectral_dirichlet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M] [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 0 < Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty)
    (hΩ : 0 < riemannianVolume I M (Ω : Set M)ᶜ) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
      (u : ℕ → SobolevH10 I Ω)
      (heig_nn : ∀ k, 0 ≤ dirichletEigenvalue I Ω k),
      Monotone (dirichletEigenvalue I Ω) ∧
      0 < dirichletEigenvalue I Ω 0 ∧
      Tendsto (dirichletEigenvalue I Ω) atTop atTop ∧
      (∀ k, SobolevH10.toLpRestrict I Ω (u k) = b k) ∧
      (∀ k (v : SobolevH10 I Ω),
        SobolevH10.dirichletForm (u k) v =
          dirichletEigenvalue I Ω k * ⟪b k, SobolevH10.toLpRestrict I Ω v⟫_ℝ) ∧
      (∀ (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) (t : ℝ) (ht : 0 ≤ t),
        HasSum
          (fun k : ℕ ↦ (Real.exp (-dirichletEigenvalue I Ω k * t) * ⟪b k, f⟫_ℝ) • b k)
          (spectralHeatOp b (dirichletEigenvalue I Ω) heig_nn t ht f) ∧
        ‖spectralHeatOp b (dirichletEigenvalue I Ω) heig_nn t ht f‖ ≤
          Real.exp (-dirichletEigenvalue I Ω 0 * t) * ‖f‖) ∧
      (∀ f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)),
        spectralHeatOp b (dirichletEigenvalue I Ω) heig_nn 0 le_rfl f = f) ∧
      (∀ (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) (k : ℕ) {t : ℝ} (ht : 0 < t),
        HasDerivAt
          (fun τ : ℝ ↦ if hτ : 0 ≤ τ then
            ⟪b k, spectralHeatOp b (dirichletEigenvalue I Ω) heig_nn τ hτ f⟫_ℝ else 0)
          (-dirichletEigenvalue I Ω k *
            ⟪b k, spectralHeatOp b (dirichletEigenvalue I Ω) heig_nn t ht.le f⟫_ℝ) t) := by
  obtain ⟨b, u, hmono, hpos0, htend, hJu, heig⟩ :=
    exists_hilbertBasis_dirichlet (I := I) (M := M) hdim Ω hne hΩ
  have hnn : ∀ k, 0 ≤ dirichletEigenvalue I Ω k := fun k ↦
    hpos0.le.trans (hmono (Nat.zero_le k))
  refine ⟨b, u, hnn, hmono, hpos0, htend, hJu, heig,
    fun f t ht ↦ ⟨spectralHeatOp_hasSum b _ hnn t ht f,
      norm_spectralHeatOp_le_exp b _ hnn (fun k ↦ hmono (Nat.zero_le k)) t ht f⟩,
    fun f ↦ spectralHeatOp_zero b _ hnn f,
    fun f k _ ht ↦ hasDerivAt_inner_spectralHeatOp b _ hnn f k ht⟩

end SpectralHeatTheory

/-! ### Section 3: The 3-Block Architecture of Spectral PINNs (Section 3, Figure 1) -/

section SpectralPINNFramework

/-- General 3-block Spectral PINN architecture over a manifold `M` with `L` initial-condition
sampling locations and latent spectral dimension `K` (Section 3, Figure 1):
1. Transformation Block $\tilde{\mathcal{C}} : \mathbb{R}^L \to \mathbb{R}^K$,
2. Time Stepping Block $\tilde{\mathcal{D}} : \mathbb{R} \times \mathbb{R}^K \to \mathbb{R}^K$,
3. Reconstruction Block $\tilde{\mathcal{R}} : \mathbb{R}^K \times M \to \mathbb{R}$. -/
@[ext]
structure SpectralPINNArchitecture (M : Type*) (L K : ℕ) where
  /-- Fixed discrete initial-condition sampling locations $\{x_i\}_{i=1}^L \subset \Omega$. -/
  samplePts : Fin L → M
  /-- Transformation Block $\tilde{\mathcal{C}} : \mathbb{R}^L \to \mathbb{R}^K$. -/
  transformBlock : (Fin L → ℝ) → (Fin K → ℝ)
  /-- Time Stepping Block $\tilde{\mathcal{D}}(t, c) \in \mathbb{R}^K$. -/
  timeStepBlock : ℝ → (Fin K → ℝ) → (Fin K → ℝ)
  /-- Reconstruction Block $\tilde{\mathcal{R}}(a, x) \in \mathbb{R}$. -/
  reconstructBlock : (Fin K → ℝ) → M → ℝ

/-- Sample an initial-condition function $f : M \to \mathbb{R}$ at the fixed locations
`arch.samplePts` to produce $\vec{f} \in \mathbb{R}^L$. -/
def SpectralPINNArchitecture.sampleInit {M : Type*} {L K : ℕ}
    (arch : SpectralPINNArchitecture M L K) (f : M → ℝ) : Fin L → ℝ :=
  fun i ↦ f (arch.samplePts i)

/-- Time-evolved latent spectral vector $\tilde{\mathcal{D}}(t, \tilde{\mathcal{C}}(\vec{f}))$
(Figure 1, middle arrow). -/
def SpectralPINNArchitecture.latentAt {M : Type*} {L K : ℕ}
    (arch : SpectralPINNArchitecture M L K) (fVec : Fin L → ℝ) (t : ℝ) : Fin K → ℝ :=
  arch.timeStepBlock t (arch.transformBlock fVec)

/-- Full 3-block composition $\tilde{u}(\vec{f}, x, t) =
\tilde{\mathcal{R}}(\tilde{\mathcal{D}}(t, \tilde{\mathcal{C}}(\vec{f})), x)$
(Section 3, L346; Figure 1). -/
def SpectralPINNArchitecture.eval {M : Type*} {L K : ℕ}
    (arch : SpectralPINNArchitecture M L K) (fVec : Fin L → ℝ) (x : M) (t : ℝ) : ℝ :=
  arch.reconstructBlock (arch.timeStepBlock t (arch.transformBlock fVec)) x

@[simp]
theorem SpectralPINNArchitecture.eval_def {M : Type*} {L K : ℕ}
    (arch : SpectralPINNArchitecture M L K) (fVec : Fin L → ℝ) (x : M) (t : ℝ) :
    arch.eval fVec x t =
      arch.reconstructBlock (arch.timeStepBlock t (arch.transformBlock fVec)) x := rfl

/-- Multi-point spatial evaluation factorization (Section 3, L349–354): at a fixed time $t$,
evaluating $\tilde{u}(\vec{f}, x_i, t)$ across any family of points $\{x_i\}$ reuses the single
latent vector `arch.latentAt fVec t`. -/
theorem SpectralPINNArchitecture.eval_eq_reconstruct_latentAt {M : Type*} {L K : ℕ}
    (arch : SpectralPINNArchitecture M L K) (fVec : Fin L → ℝ) (t : ℝ) (x : M) :
    arch.eval fVec x t = arch.reconstructBlock (arch.latentAt fVec t) x := rfl

/-- Exact spectral-paradigm 3-block instantiation (Section 3, L321–327): when a linear projection
`proj : (Fin L → ℝ) →ₗ[ℝ] (Fin K → ℝ)` recovers the spectral coefficients from samples at
`samplePts`, pairing it with exact exponential modal decay and eigenfunction reconstruction
recovers the truncated spectral heat solution identically. -/
def exactSpectralHeatArchitecture {M : Type*} {L K : ℕ}
    (samplePts : Fin L → M) (proj : (Fin L → ℝ) →ₗ[ℝ] (Fin K → ℝ))
    (eig : Fin K → ℝ) (φ : Fin K → M → ℝ) : SpectralPINNArchitecture M L K where
  samplePts := samplePts
  transformBlock := proj
  timeStepBlock := fun t c k ↦ Real.exp (-eig k * t) * c k
  reconstructBlock := fun a x ↦ ∑ k : Fin K, a k * φ k x

/-- Perfect Shannon-type spectral reconstruction (Section 3, L324–327): if `proj` recovers the
expansion coefficients `c` of $f = \sum_{k} c_k \varphi_k$ from its samples `sampleInit f`, then
`exactSpectralHeatArchitecture` evaluates the exact spectral heat evolution at every $(x, t)$. -/
theorem exactSpectralHeatArchitecture_eval_eq {M : Type*} {L K : ℕ}
    (samplePts : Fin L → M) (proj : (Fin L → ℝ) →ₗ[ℝ] (Fin K → ℝ))
    (eig : Fin K → ℝ) (φ : Fin K → M → ℝ) (f : M → ℝ) (c : Fin K → ℝ)
    (hrec : proj (fun i ↦ f (samplePts i)) = c) (x : M) (t : ℝ) :
    (exactSpectralHeatArchitecture samplePts proj eig φ).eval
        ((exactSpectralHeatArchitecture samplePts proj eig φ).sampleInit f) x t =
      ∑ k : Fin K, Real.exp (-eig k * t) * c k * φ k x := by
  unfold SpectralPINNArchitecture.eval SpectralPINNArchitecture.sampleInit
    exactSpectralHeatArchitecture
  dsimp only
  rw [hrec]

/-- Instantiation of `SpectralPINNArchitecture` for the exact 1D heat-equation blocks
`heatTimeStepOp` and `heatReconstructOp` (Section 4.1). -/
def heatSpectralPINNArchitecture (α : ℝ) (L K : ℕ) (samplePts : Fin L → ℝ)
    (transformBlock : (Fin L → ℝ) → (Fin K → ℝ)) : SpectralPINNArchitecture ℝ L K where
  samplePts := samplePts
  transformBlock := transformBlock
  timeStepBlock := heatTimeStepOp α K
  reconstructBlock := heatReconstructOp K

theorem heatSpectralPINNArchitecture_eval (α : ℝ) (L K : ℕ) (samplePts : Fin L → ℝ)
    (transformBlock : (Fin L → ℝ) → (Fin K → ℝ)) (fVec : Fin L → ℝ) (x t : ℝ) :
    (heatSpectralPINNArchitecture α L K samplePts transformBlock).eval fVec x t =
      ∑ i : Fin K,
        (Real.exp (-4 * π ^ 2 * ((i : ℕ) + 1 : ℝ) ^ 2 * α * t) * transformBlock fVec i) *
          Real.sin (2 * π * ((i : ℕ) + 1 : ℝ) * x) := by
  simp [heatSpectralPINNArchitecture, SpectralPINNArchitecture.eval, heatTimeStepOp_apply,
    heatReconstructOp_apply]

/-- Instantiation of `SpectralPINNArchitecture` for the Section 5.1 spherical Allen–Cahn
Spectral PINN (`SphereSpectralPINN`, Variant B) on `(θ, φ) : ℝ × ℝ`. -/
def sphereSpectralPINNArchitecture (S : SphereSpectralPINN) (samplePts : Fin 400 → ℝ × ℝ) :
    SpectralPINNArchitecture (ℝ × ℝ) 400 100 where
  samplePts := samplePts
  transformBlock := S.transform.eval
  timeStepBlock := fun t c ↦ S.timeStepB.eval c t
  reconstructBlock := fun c p ↦ S.reconstruct.eval c p.1 p.2

theorem sphereSpectralPINNArchitecture_eval (S : SphereSpectralPINN)
    (samplePts : Fin 400 → ℝ × ℝ) (fVec : Fin 400 → ℝ) (θ φ t : ℝ) :
    (sphereSpectralPINNArchitecture S samplePts).eval fVec (θ, φ) t =
      S.evalVariantB fVec θ φ t := rfl

/-- Instantiation of `SpectralPINNArchitecture` for the Section 6 embedded-torus Allen–Cahn
Spectral PINN (`TorusSpectralPINN`, Numerical Spectral Variant B) on `(θ, φ) : ℝ × ℝ`. -/
def torusSpectralPINNArchitecture (T : TorusSpectralPINN) :
    SpectralPINNArchitecture (ℝ × ℝ) 225 225 where
  samplePts := fun idx ↦
    let p := finProdFinEquiv.symm idx
    (torusGridAngle p.1, torusGridAngle p.2)
  transformBlock := T.numBlocks.evalTransform
  timeStepBlock := fun t c ↦ T.numTimeB.eval c t
  reconstructBlock := fun c p ↦ T.numBlocks.evalReconstruct c p.1 p.2

theorem torusSpectralPINNArchitecture_eval (T : TorusSpectralPINN)
    (fVec : Fin 225 → ℝ) (θ φ t : ℝ) :
    (torusSpectralPINNArchitecture T).eval fVec (θ, φ) t =
      T.evalNumVariantB fVec θ φ t := rfl

end SpectralPINNFramework

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Non-vacuity witness for `thm1_general_spectral_closed` on `UnitSphereTwo`. -/
theorem witness_thm1_unitSphereTwo :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume (𝓡 2) UnitSphereTwo)))
      (φ : ℕ → UnitSphereTwo → ℝ)
      (heig_nn : ∀ k, 0 ≤ laplaceEigenvalue (𝓡 2) UnitSphereTwo k),
      Monotone (laplaceEigenvalue (𝓡 2) UnitSphereTwo) ∧
      Tendsto (laplaceEigenvalue (𝓡 2) UnitSphereTwo) atTop atTop ∧
      (∀ k x, laplaceBeltrami (𝓡 2) (φ k) x =
        -(laplaceEigenvalue (𝓡 2) UnitSphereTwo k) * φ k x) ∧
      (∀ (f : Lp ℝ 2 (riemannianVolume (𝓡 2) UnitSphereTwo)),
        spectralHeatOp b (laplaceEigenvalue (𝓡 2) UnitSphereTwo) heig_nn 0 le_rfl f = f) := by
  let _ : Nonempty UnitSphereTwo := ⟨spherePointUnit 0 0⟩
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨b, φ, hnn, hmono, htend, _, _, heig, _, hzero, _, _⟩ :=
    thm1_general_spectral_closed (I := 𝓡 2) (M := UnitSphereTwo) hdim
  exact ⟨b, φ, hnn, hmono, htend, heig, hzero⟩

/-- Non-vacuity witness for `thm1_general_spectral_dirichlet` on the upper hemisphere cap of
`UnitSphereTwo`. -/
theorem witness_thm1_dirichlet_cap (u₀ : UnitSphereTwo) :
    let Ω : Opens UnitSphereTwo :=
      ⟨Metric.openSphericalCap (u₀ : EllipsoidAmbient) 0,
        Metric.isOpen_openSphericalCap (u₀ : EllipsoidAmbient) 0⟩
    ∃ (b : HilbertBasis ℕ ℝ
        (Lp ℝ 2 ((riemannianVolume (𝓡 2) UnitSphereTwo).restrict (Ω : Set UnitSphereTwo))))
      (heig_nn : ∀ k, 0 ≤ dirichletEigenvalue (𝓡 2) Ω k),
      0 < dirichletEigenvalue (𝓡 2) Ω 0 ∧
      (∀ (f : Lp ℝ 2 ((riemannianVolume (𝓡 2) UnitSphereTwo).restrict (Ω : Set UnitSphereTwo)))
        (t : ℝ) (ht : 0 ≤ t),
        ‖spectralHeatOp b (dirichletEigenvalue (𝓡 2) Ω) heig_nn t ht f‖ ≤
          Real.exp (-dirichletEigenvalue (𝓡 2) Ω 0 * t) * ‖f‖) := by
  intro Ω
  let _ : ConnectedSpace UnitSphereTwo := TauCeti.connectedSpace_sphere (n := 2)
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hu₀_inner : ⟪(u₀ : EllipsoidAmbient), (u₀ : EllipsoidAmbient)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow]
  have hne : (Ω : Set UnitSphereTwo).Nonempty :=
    ⟨u₀, Metric.mem_openSphericalCap.mpr (by linarith [hu₀_inner])⟩
  let neg_u₀ : UnitSphereTwo := ⟨-(u₀ : EllipsoidAmbient), by simp⟩
  have hneg_not_cl : neg_u₀ ∉ closure (Ω : Set UnitSphereTwo) := by
    have hcl_sub : closure (Ω : Set UnitSphereTwo) ⊆
        Metric.closedSphericalCap (u₀ : EllipsoidAmbient) 0 :=
      closure_minimal (Metric.openSphericalCap_subset_closedSphericalCap (u₀ : EllipsoidAmbient) 0)
        (Metric.isClosed_closedSphericalCap (u₀ : EllipsoidAmbient) 0)
    intro hmem
    have hcap := Metric.mem_closedSphericalCap.mp (hcl_sub hmem)
    have hinner : ⟪(neg_u₀ : EllipsoidAmbient), (u₀ : EllipsoidAmbient)⟫_ℝ = -1 := by
      simp only [neg_u₀, inner_neg_left, hu₀_inner]
    linarith
  have hcl_ne : closure (Ω : Set UnitSphereTwo) ≠ Set.univ := fun hEq ↦
    hneg_not_cl (hEq ▸ Set.mem_univ neg_u₀)
  have hpos_compl : 0 < riemannianVolume (𝓡 2) UnitSphereTwo (Ω : Set UnitSphereTwo)ᶜ :=
    (isClosed_closure.isOpen_compl.measure_pos (riemannianVolume (𝓡 2) UnitSphereTwo)
      (Set.nonempty_compl.mpr hcl_ne)).trans_le
      (measure_mono (compl_subset_compl.mpr subset_closure))
  obtain ⟨b, _, hnn, _, hpos0, _, _, _, hheat, _, _⟩ :=
    thm1_general_spectral_dirichlet (I := 𝓡 2) (M := UnitSphereTwo) hdim Ω hne hpos_compl
  exact ⟨b, hnn, hpos0, fun f t ht ↦ (hheat f t ht).2⟩

/-- Concrete non-vacuity witness for `pinnAggregatedLoss` on the 1D heat equation with exact mode
$u(x, t) = e^{-4\pi^2 t} \sin(2\pi x)$. -/
theorem witness_pinnAggregatedLoss_exact :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-4 * π ^ 2 * t) * Real.sin (2 * π * x)
    let N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ :=
      fun v x t ↦ -(deriv (fun ξ ↦ deriv (fun y ↦ v y t) ξ) x)
    pinnAggregatedLoss N
      (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) (fun _ ↦ 0)
      (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (fun _ ↦ 1)
      (fun _ : Fin 1 ↦ ((1 / 4 : ℝ), (0 : ℝ))) u = 0 := by
  intro u N
  rw [pinnAggregatedLoss_eq_zero_iff]
  refine ⟨fun _ ↦ by simp [u], fun _ ↦ ?_, fun _ ↦ ?_⟩
  · dsimp only [u]
    rw [mul_zero, Real.exp_zero, one_mul, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring,
      Real.sin_pi_div_two]
  · rw [evolutionPDEResidual_apply]
    have hdt : HasDerivAt (fun s ↦ u (1 / 4) s)
        ((-4 * π ^ 2) * Real.exp (-4 * π ^ 2 * 0) * Real.sin (2 * π * (1 / 4))) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (-4 * π ^ 2) * s) (-4 * π ^ 2) 0 := by
        simpa only [mul_one, id_eq] using (hasDerivAt_id (0 : ℝ)).const_mul (-4 * π ^ 2)
      have hprod := (hlin.exp).mul_const (Real.sin (2 * π * (1 / 4)))
      convert hprod using 1; ring
    have hdx1 : ∀ ξ : ℝ, deriv (fun y ↦ u y 0) ξ =
        2 * π * Real.cos (2 * π * ξ) := fun ξ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * π * y) (2 * π) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (2 * π)
      have hs : HasDerivAt (fun y ↦ Real.sin (2 * π * y)) (Real.cos (2 * π * ξ) * (2 * π)) ξ :=
        hlin.sin
      have hd : deriv (fun y ↦ u y 0) ξ = deriv (fun y ↦ Real.sin (2 * π * y)) ξ := by
        congr 1; ext y; simp [u]
      rw [hd, hs.deriv]; ring
    have hdx2 : deriv (fun ξ ↦ deriv (fun y ↦ u y 0) ξ) (1 / 4) =
        -(4 * π ^ 2) * Real.sin (2 * π * (1 / 4)) := by
      simp_rw [hdx1]
      have hlin : HasDerivAt (fun ξ : ℝ ↦ 2 * π * ξ) (2 * π) (1 / 4) := by
        simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * π)
      have hc : HasDerivAt (fun ξ ↦ 2 * π * Real.cos (2 * π * ξ))
          (2 * π * (-Real.sin (2 * π * (1 / 4)) * (2 * π))) (1 / 4) :=
        (hlin.cos).const_mul (2 * π)
      rw [hc.deriv]; ring
    rw [hdt.deriv]
    simp only [N, hdx2, mul_zero, Real.exp_zero, mul_one]
    ring

/-- Joint non-vacuity witness instantiating `SpectralPINNArchitecture` on the 1D heat equation,
`SphereSpectralPINN`, and `TorusSpectralPINN`. -/
theorem witness_spectralPINNArchitecture_heat_and_sphere :
    let archHeat := heatSpectralPINNArchitecture 1 1 1 (fun _ ↦ 1 / 4) id
    archHeat.eval (archHeat.sampleInit (fun x ↦ Real.sin (2 * π * x))) (1 / 4) 0 = 1 ∧
    (∃ S : SphereSpectralPINN,
      (sphereSpectralPINNArchitecture S (fun _ ↦ (π / 2, 0))).eval
        (fun _ ↦ 0) (π / 2, 0) 0 = S.evalVariantB (fun _ ↦ 0) (π / 2) 0 0) ∧
    (∃ T : TorusSpectralPINN,
      (torusSpectralPINNArchitecture T).eval (fun _ ↦ 0) (0, 0) 0 =
        T.evalNumVariantB (fun _ ↦ 0) 0 0 0) := by
  intro archHeat
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [archHeat]
    rw [heatSpectralPINNArchitecture_eval]
    simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_add, mul_one,
      mul_zero, Real.exp_zero, one_mul, id_eq, SpectralPINNArchitecture.sampleInit,
      heatSpectralPINNArchitecture]
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two, mul_one]
  · obtain ⟨S, _⟩ := exists_sphereSpectralPINN_inhabited
    exact ⟨S, rfl⟩
  · obtain ⟨T, _⟩ := exists_torusSpectralPINN_inhabited
    exact ⟨T, rfl⟩

end Witnesses

end Papers.arxiv_2302_05322
