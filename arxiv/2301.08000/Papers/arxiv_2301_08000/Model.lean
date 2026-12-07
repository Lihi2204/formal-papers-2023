module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Miranda, Mattia Frasca, Ernesto
   Estrada, "Topologically-induced suppression of explosive synchronization", arXiv:2301.08000
   (v2), https://arxiv.org/abs/2301.08000, DOI: https://doi.org/10.1063/5.0142418. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Coupled Kuramoto Oscillators with Degree-Biased Laplacians

This module formalizes the dynamical model and network synchronization order parameters of
Miranda, Frasca, and Estrada (`arXiv:2301.08000v2`, Section II): degree-biased graph Laplacians
`L_α = diag(K^{-α} A K^α) - K^{-α} A K^α`, the coupled Kuramoto phase-oscillator system with
frequency-degree correlation `ω_i = k_i`, the global and pairwise Kuramoto order parameters, the
asymptotic ensemble-average angular speed `Ω`, and the cluster distance matrix `Φ`.

## Main declarations

* `Papers.arxiv_2301_08000.degreeBiasedLapMatrix`: the degree-biased Laplacian matrix `L_α` of a
  finite simple graph.
* `Papers.arxiv_2301_08000.hubsAttractingLapMatrix`: the hubs-attracting Laplacian `L_1`.
* `Papers.arxiv_2301_08000.hubsRepellingLapMatrix`: the hubs-repelling Laplacian `L_{-1}`.
* `Papers.arxiv_2301_08000.degreeBiasedLapMatrix_zero`: identification `L_0 = G.lapMatrix ℝ`.
* `Papers.arxiv_2301_08000.degreeBiasedLapMatrix_mulVec_one_eq_zero`: zero row-sum property
  `L_α *ᵥ 1 = 0`.
* `Papers.arxiv_2301_08000.kuramotoRHS` and `Papers.arxiv_2301_08000.IsKuramotoSolution`: the
  Kuramoto differential equation on a graph coupled via `L_α`.
* `Papers.arxiv_2301_08000.kuramotoOrderParam`: the global Kuramoto order parameter
  `r(θ) ∈ [0, 1]`.
* `Papers.arxiv_2301_08000.limitAvgAngularSpeed`: the limit ensemble-averaged angular speed `Ω`.
* `Papers.arxiv_2301_08000.clusterDistanceMatrix`: the symmetric cluster distance matrix `Φ`.

## Source correspondence

* Section II (`DraftCayley.tex`), Eq. `(2.1)` (`eq:Kuramoto`), and Eqs. `(2.2)`–`(2.6)`.
* Section III (`DraftCayley.tex`): zero row-sum and zero eigenvalue of `L_α`.
* See `README.md#formalization-notes` for notes on the vertex degree dummy index, Eq. `(2.3)`
  modulus placement (`pairwiseKuramotoOrder` vs. `pairwiseCoherence`), and the `C.card ≤ 1`
  guard in `clusterMean`.
-/

public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2301_08000

section DegreeBiasedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree-biased Laplacian matrix
`L_α = diag(K^{-α} A K^α) - K^{-α} A K^α` of a finite simple graph `G` with bias exponent `α : ℝ`.
Off-diagonal entries are `-(k_j / k_i)^α` when `G.Adj i j` and `0` otherwise; diagonal entries
equal the row sum `∑ l, A_{il} (k_l / k_i)^α`. -/
noncomputable def degreeBiasedLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ ∑ l : V, G.adjMatrix ℝ i l *
      ((G.degree l : ℝ) / (G.degree i : ℝ)) ^ α) -
    Matrix.of fun i j ↦ G.adjMatrix ℝ i j * ((G.degree j : ℝ) / (G.degree i : ℝ)) ^ α

/-- Unfolding lemma for `degreeBiasedLapMatrix`. -/
theorem degreeBiasedLapMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    degreeBiasedLapMatrix G α =
      Matrix.diagonal (fun i ↦ ∑ l : V, G.adjMatrix ℝ i l *
          ((G.degree l : ℝ) / (G.degree i : ℝ)) ^ α) -
        Matrix.of fun i j ↦ G.adjMatrix ℝ i j * ((G.degree j : ℝ) / (G.degree i : ℝ)) ^ α := by
  rw [degreeBiasedLapMatrix]

/-- The hubs-attracting Laplacian `L_a = L_1`. -/
noncomputable def hubsAttractingLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  degreeBiasedLapMatrix G 1

/-- The hubs-repelling Laplacian `L_r = L_{-1}`. -/
noncomputable def hubsRepellingLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  degreeBiasedLapMatrix G (-1)

@[simp]
theorem degreeBiasedLapMatrix_apply_diag (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : V) :
    degreeBiasedLapMatrix G α i i =
      ∑ l : V, G.adjMatrix ℝ i l * ((G.degree l : ℝ) / (G.degree i : ℝ)) ^ α := by
  simp [degreeBiasedLapMatrix]

@[simp]
theorem degreeBiasedLapMatrix_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    {i j : V} (hij : i ≠ j) :
    degreeBiasedLapMatrix G α i j =
      -(G.adjMatrix ℝ i j * ((G.degree j : ℝ) / (G.degree i : ℝ)) ^ α) := by
  simp [degreeBiasedLapMatrix, Matrix.diagonal_apply_ne _ hij]

/-- Setting `α = 0` recovers the classical combinatorial graph Laplacian `L_0 = L_c = K - A`. -/
@[simp]
theorem degreeBiasedLapMatrix_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeBiasedLapMatrix G 0 = G.lapMatrix ℝ := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.degree_eq_sum_if_adj]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij]

/-- Action of `degreeBiasedLapMatrix G α` on a vertex vector `x : V → ℝ`. -/
theorem degreeBiasedLapMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (x : V → ℝ) (i : V) :
    (degreeBiasedLapMatrix G α *ᵥ x) i =
      ∑ j ∈ G.neighborFinset i, ((G.degree j : ℝ) / (G.degree i : ℝ)) ^ α * (x i - x j) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, degreeBiasedLapMatrix G α i j * x j =
      -∑ j ∈ Finset.univ.erase i,
        G.adjMatrix ℝ i j * ((G.degree j : ℝ) / (G.degree i : ℝ)) ^ α * x j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [degreeBiasedLapMatrix_apply_ne G α (Finset.ne_of_mem_erase hj).symm]
    ring
  rw [hoff, degreeBiasedLapMatrix_apply_diag,
    ← Finset.sum_erase_add (s := Finset.univ)
      (f := fun l ↦ G.adjMatrix ℝ i l * ((G.degree l : ℝ) / (G.degree i : ℝ)) ^ α)
      (a := i) (Finset.mem_univ i)]
  simp only [SimpleGraph.adjMatrix_apply, G.loopless.irrefl, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_mul, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (s₁ := G.neighborFinset i) (s₂ := Finset.univ.erase i)
      (fun j hj ↦ Finset.mem_erase.mpr
        ⟨((G.mem_neighborFinset i j).mp hj).ne.symm, Finset.mem_univ j⟩)
      (fun j _ hj ↦ ?_)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
    simp only [hadj, ↓reduceIte, one_mul]
    ring
  · have hnot : ¬G.Adj i j := fun h ↦ hj ((G.mem_neighborFinset i j).mpr h)
    simp [hnot]

/-- Every row of `degreeBiasedLapMatrix G α` sums to zero (`L_α *ᵥ 1 = 0`). -/
theorem degreeBiasedLapMatrix_mulVec_one_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    degreeBiasedLapMatrix G α *ᵥ 1 = 0 := by
  ext i
  simp [degreeBiasedLapMatrix_mulVec_apply]

/-- `0` belongs to the real spectrum of `degreeBiasedLapMatrix G α` for any nonempty graph. -/
theorem zero_mem_spectrum_degreeBiasedLapMatrix [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    (0 : ℝ) ∈ spectrum ℝ (degreeBiasedLapMatrix G α) := by
  apply spectrum.zero_mem ℝ
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have ⟨v⟩ := ‹Nonempty V›
  have h1 : (1 : V → ℝ) = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨1, one_ne_zero,
      degreeBiasedLapMatrix_mulVec_one_eq_zero G α⟩) |> fun h0 ↦ absurd h0 hdet
  exact one_ne_zero (congr_fun h1 v)

end DegreeBiasedLaplacian

section KuramotoDynamics

variable {V : Type*} [Fintype V]

/-- Right-hand side of the Kuramoto phase-oscillator ODE (Eq. `2.1` of `arXiv:2301.08000v2`):
`ω_i + σ ∑_j (L_α)_{ij} sin(θ_i - θ_j)`. -/
noncomputable def kuramotoRHS [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (α σ : ℝ)
    (ω θ : V → ℝ) (i : V) : ℝ :=
  ω i + σ * ∑ j : V, degreeBiasedLapMatrix G α i j * Real.sin (θ i - θ j)

/-- Unfolding lemma for `kuramotoRHS`. -/
theorem kuramotoRHS_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (α σ : ℝ)
    (ω θ : V → ℝ) (i : V) :
    kuramotoRHS G α σ ω θ i =
      ω i + σ * ∑ j : V, degreeBiasedLapMatrix G α i j * Real.sin (θ i - θ j) := by
  rw [kuramotoRHS]

/-- Neighbor-sum form of `kuramotoRHS`, reversing the sine argument via `(L_α)_{ij} = -A_{ij}
(k_j / k_i)^α` for `i ≠ j`. -/
theorem kuramotoRHS_eq_sum_neighbors [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α σ : ℝ) (ω θ : V → ℝ) (i : V) :
    kuramotoRHS G α σ ω θ i =
      ω i + σ * ∑ j ∈ G.neighborFinset i,
        ((G.degree j : ℝ) / (G.degree i : ℝ)) ^ α * Real.sin (θ j - θ i) := by
  rw [kuramotoRHS, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [sub_self, Real.sin_zero, mul_zero, add_zero]
  congr 2
  rw [← Finset.sum_subset (s₁ := G.neighborFinset i) (s₂ := Finset.univ.erase i)
      (fun j hj ↦ Finset.mem_erase.mpr
        ⟨((G.mem_neighborFinset i j).mp hj).ne.symm, Finset.mem_univ j⟩)
      (fun j hmem hj ↦ ?_)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
    rw [degreeBiasedLapMatrix_apply_ne G α hadj.ne]
    simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, one_mul]
    have hsin : Real.sin (θ i - θ j) = -Real.sin (θ j - θ i) := by
      rw [← Real.sin_neg, neg_sub]
    rw [hsin]
    ring
  · have hnot : ¬G.Adj i j := fun h ↦ hj ((G.mem_neighborFinset i j).mpr h)
    rw [degreeBiasedLapMatrix_apply_ne G α (Finset.ne_of_mem_erase hmem).symm]
    simp [hnot]

/-- A time-dependent phase configuration `θ : ℝ → V → ℝ` solves the Kuramoto model on `G` with
bias `α`, coupling `σ`, and natural frequencies `ω`. -/
def IsKuramotoSolution [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (α σ : ℝ)
    (ω : V → ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ θ s i) (kuramotoRHS G α σ ω (θ t) i) t

@[simp]
theorem isKuramotoSolution_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α σ : ℝ) (ω : V → ℝ) (θ : ℝ → V → ℝ) :
    IsKuramotoSolution G α σ ω θ ↔
      ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ θ s i) (kuramotoRHS G α σ ω (θ t) i) t := by
  rw [IsKuramotoSolution]

/-- Degree-correlated natural frequencies `ω_i = k_i`. -/
def degreeFrequency (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℝ :=
  (G.degree i : ℝ)

@[simp]
theorem degreeFrequency_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    degreeFrequency G i = (G.degree i : ℝ) := by
  rw [degreeFrequency]

end KuramotoDynamics

section OrderParameters

variable {V : Type*}

/-- The complex Kuramoto centroid `(1 / |V|) ∑_j exp(i θ_j)`. -/
noncomputable def kuramotoComplexOrder [Fintype V] (θ : V → ℝ) : ℂ :=
  ((Fintype.card V : ℝ) : ℂ)⁻¹ * ∑ j : V, Complex.exp (Complex.I * (θ j : ℂ))

/-- Unfolding lemma for `kuramotoComplexOrder`. -/
theorem kuramotoComplexOrder_def [Fintype V] (θ : V → ℝ) :
    kuramotoComplexOrder θ =
      ((Fintype.card V : ℝ) : ℂ)⁻¹ * ∑ j : V, Complex.exp (Complex.I * (θ j : ℂ)) := by
  rw [kuramotoComplexOrder]

/-- The scalar Kuramoto order parameter `r(θ) = |(1 / |V|) ∑_j exp(i θ_j)| ∈ [0, 1]`. -/
noncomputable def kuramotoOrderParam [Fintype V] (θ : V → ℝ) : ℝ :=
  ‖kuramotoComplexOrder θ‖

/-- Unfolding lemma for `kuramotoOrderParam`. -/
theorem kuramotoOrderParam_def [Fintype V] (θ : V → ℝ) :
    kuramotoOrderParam θ =
      ‖((Fintype.card V : ℝ) : ℂ)⁻¹ * ∑ j : V, Complex.exp (Complex.I * (θ j : ℂ))‖ := by
  rw [kuramotoOrderParam, kuramotoComplexOrder]

theorem kuramotoOrderParam_nonneg [Fintype V] (θ : V → ℝ) : 0 ≤ kuramotoOrderParam θ := by
  rw [kuramotoOrderParam]
  exact norm_nonneg _

/-- The Kuramoto order parameter always satisfies `r(θ) ≤ 1`. -/
theorem kuramotoOrderParam_le_one [Fintype V] (θ : V → ℝ) : kuramotoOrderParam θ ≤ 1 := by
  by_cases hV : IsEmpty V
  · simp [kuramotoOrderParam, kuramotoComplexOrder]
  · rw [not_isEmpty_iff] at hV
    have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    rw [kuramotoOrderParam_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hcard.le]
    have hsum : ‖∑ j : V, Complex.exp (Complex.I * (θ j : ℂ))‖ ≤ Fintype.card V := by
      calc ‖∑ j : V, Complex.exp (Complex.I * (θ j : ℂ))‖
          ≤ ∑ j : V, ‖Complex.exp (Complex.I * (θ j : ℂ))‖ := norm_sum_le _ _
        _ = ∑ _j : V, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        _ = Fintype.card V := by simp
    rw [inv_mul_le_iff₀ hcard]
    simpa using hsum

/-- A phase-locked state in a frame rotating with constant angular velocity `Ω`. -/
def IsRotatingFrameState (Ω : ℝ) (ϕ : V → ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : V, θ t i = Ω * t + ϕ i

@[simp]
theorem isRotatingFrameState_iff (Ω : ℝ) (ϕ : V → ℝ) (θ : ℝ → V → ℝ) :
    IsRotatingFrameState Ω ϕ θ ↔ ∀ t : ℝ, ∀ i : V, θ t i = Ω * t + ϕ i := by
  rw [IsRotatingFrameState]

/-- Predicate asserting that the ensemble-averaged asymptotic angular speed equals `Ω` at step
size `δt` (Eq. `2.6` of `arXiv:2301.08000v2`). -/
def limitAvgAngularSpeed [Fintype V] (θ : ℝ → V → ℝ) (δt Ω : ℝ) : Prop :=
  Filter.Tendsto
    (fun t ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (θ (t + δt) i - θ t i) / δt)
    Filter.atTop (nhds Ω)

/-- Any uniformly rotating state `θ_i(t) = Ω t + ϕ_i` on a nonempty graph has limit ensemble
angular speed `Ω` for every nonzero step size `δt`. -/
theorem limitAvgAngularSpeed_of_isRotatingFrameState [Fintype V] [Nonempty V] {Ω δt : ℝ}
    (hδ : δt ≠ 0) {ϕ : V → ℝ} {θ : ℝ → V → ℝ} (hrot : IsRotatingFrameState Ω ϕ θ) :
    limitAvgAngularSpeed θ δt Ω := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst :
      (fun t ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (θ (t + δt) i - θ t i) / δt) =
        fun _ ↦ Ω := by
    ext t
    have hterm : ∀ i : V, (θ (t + δt) i - θ t i) / δt = Ω := by
      intro i
      rw [hrot (t + δt) i, hrot t i]
      have hdiff : Ω * (t + δt) + ϕ i - (Ω * t + ϕ i) = Ω * δt := by ring
      rw [hdiff, mul_div_cancel_right₀ _ hδ]
    simp [hterm]
  rw [limitAvgAngularSpeed, hconst]
  exact tendsto_const_nhds

/-- Time-averaged pairwise Kuramoto order parameter `r_{ij}` over `[0, T]` as printed in Eq. `(2.3)`
of `arXiv:2301.08000v2` (with modulus inside the integral). -/
noncomputable def pairwiseKuramotoOrder (T : ℝ) (θ : ℝ → V → ℝ) (i j : V) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, ‖Complex.exp (Complex.I * ((θ t i - θ t j : ℝ) : ℂ))‖

/-- Because `|exp(i(θ_i(t) - θ_j(t)))| = 1` for real phases, the literal formula in Eq. `(2.3)` of
`arXiv:2301.08000v2` identically equals `1` for every `T > 0`. -/
theorem pairwiseKuramotoOrder_eq_one {T : ℝ} (hT : 0 < T) (θ : ℝ → V → ℝ) (i j : V) :
    pairwiseKuramotoOrder T θ i j = 1 := by
  have hint :
      (∫ t in (0 : ℝ)..T, ‖Complex.exp (Complex.I * ((θ t i - θ t j : ℝ) : ℂ))‖) = T := by
    have hfn :
        (fun t : ℝ ↦ ‖Complex.exp (Complex.I * ((θ t i - θ t j : ℝ) : ℂ))‖) = fun _ ↦ 1 := by
      ext t
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hfn, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rw [pairwiseKuramotoOrder, hint, inv_mul_cancel₀ hT.ne']

/-- Phase-coherent pairwise order parameter `|(1/T) ∫_0^T exp(i (θ_i(t) - θ_j(t))) dt|` over
`[0, T]` (placing the modulus outside the time average). -/
noncomputable def pairwiseCoherence (T : ℝ) (θ : ℝ → V → ℝ) (i j : V) : ℝ :=
  ‖((T : ℂ))⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((θ t i - θ t j : ℝ) : ℂ))‖

/-- Unfolding lemma for `pairwiseCoherence`. -/
theorem pairwiseCoherence_def (T : ℝ) (θ : ℝ → V → ℝ) (i j : V) :
    pairwiseCoherence T θ i j =
      ‖((T : ℂ))⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((θ t i - θ t j : ℝ) : ℂ))‖ := by
  rw [pairwiseCoherence]

theorem pairwiseCoherence_nonneg (T : ℝ) (θ : ℝ → V → ℝ) (i j : V) :
    0 ≤ pairwiseCoherence T θ i j := by
  rw [pairwiseCoherence]
  exact norm_nonneg _

/-- Degree-based node cluster `C_d = {v ∈ V | k_v = d}` (`DraftCayley.tex`, Section II). -/
def degreeCluster [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = d

@[simp]
theorem mem_degreeCluster [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (v : V) :
    v ∈ degreeCluster G d ↔ G.degree v = d := by
  simp [degreeCluster]

/-- Leaf-to-leaf coherence indicator `R_L` for a star graph with center `c` (Eq. `2.4` of
`arXiv:2301.08000v2`). -/
noncomputable def leafCoherence [Fintype V] [DecidableEq V] [LinearOrder V] (c : V)
    (rPair : V → V → ℝ) : ℝ :=
  let n := Fintype.card V
  (2 : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) *
    ∑ i ∈ Finset.univ.erase c, ∑ j ∈ (Finset.univ.erase c).filter (fun j ↦ i < j), rPair i j

/-- Leaf-to-hub coherence indicator `R_H` for a star graph with center `c` (Eq. `2.5` of
`arXiv:2301.08000v2`). -/
noncomputable def leafHubCoherence [Fintype V] [DecidableEq V] (c : V) (rPair : V → V → ℝ) : ℝ :=
  let n := Fintype.card V
  ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.univ.erase c, rPair c i

/-- Mean phase coherence `m_i` of a vertex cluster `C` at time `T` (`DraftCayley.tex`, Section II),
guarded by `1` on clusters of size `≤ 1` where `|C|(|C| - 1) = 0`. -/
noncomputable def clusterMean (C : Finset V) (θT : V → ℝ) : ℂ :=
  if C.card ≤ 1 then 1
  else (((C.card : ℝ) * ((C.card : ℝ) - 1)) : ℂ)⁻¹ *
    ∑ j ∈ C, ∑ l ∈ C, Complex.exp (Complex.I * ((θT j - θT l : ℝ) : ℂ))

/-- Unfolding lemma for `clusterMean`. -/
theorem clusterMean_def (C : Finset V) (θT : V → ℝ) :
    clusterMean C θT =
      if C.card ≤ 1 then 1
      else (((C.card : ℝ) * ((C.card : ℝ) - 1)) : ℂ)⁻¹ *
        ∑ j ∈ C, ∑ l ∈ C, Complex.exp (Complex.I * ((θT j - θT l : ℝ) : ℂ)) := by
  rw [clusterMean]

/-- A singleton cluster has phase coherence `1`. -/
@[simp]
theorem clusterMean_singleton (v : V) (θT : V → ℝ) :
    clusterMean ({v} : Finset V) θT = 1 := by
  simp [clusterMean]

/-- On clusters with `2 ≤ C.card`, `clusterMean` equals the unguarded Sec. II formula. -/
theorem clusterMean_of_two_le {C : Finset V} (hC : 2 ≤ C.card) (θT : V → ℝ) :
    clusterMean C θT =
      (((C.card : ℝ) * ((C.card : ℝ) - 1)) : ℂ)⁻¹ *
        ∑ j ∈ C, ∑ l ∈ C, Complex.exp (Complex.I * ((θT j - θT l : ℝ) : ℂ)) := by
  simp [clusterMean, show ¬C.card ≤ 1 by omega]

/-- Symmetric `m × m` cluster distance matrix `Φ_{ij} = |m_i - m_j|` (`DraftCayley.tex`,
Section II). -/
noncomputable def clusterDistanceMatrix {m : ℕ} (C : Fin m → Finset V) (θT : V → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ‖clusterMean (C i) θT - clusterMean (C j) θT‖

@[simp]
theorem clusterDistanceMatrix_apply {m : ℕ} (C : Fin m → Finset V) (θT : V → ℝ)
    (i j : Fin m) :
    clusterDistanceMatrix C θT i j = ‖clusterMean (C i) θT - clusterMean (C j) θT‖ := by
  rw [clusterDistanceMatrix, Matrix.of_apply]

theorem clusterDistanceMatrix_nonneg {m : ℕ} (C : Fin m → Finset V) (θT : V → ℝ)
    (i j : Fin m) :
    0 ≤ clusterDistanceMatrix C θT i j := by
  rw [clusterDistanceMatrix_apply]
  exact norm_nonneg _

theorem clusterDistanceMatrix_diag {m : ℕ} (C : Fin m → Finset V) (θT : V → ℝ) (i : Fin m) :
    clusterDistanceMatrix C θT i i = 0 := by
  simp

theorem clusterDistanceMatrix_isSymm {m : ℕ} (C : Fin m → Finset V) (θT : V → ℝ) :
    (clusterDistanceMatrix C θT).IsSymm := by
  ext i j
  simp [norm_sub_rev]

theorem clusterDistanceMatrix_isHermitian {m : ℕ} (C : Fin m → Finset V) (θT : V → ℝ) :
    (clusterDistanceMatrix C θT).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact clusterDistanceMatrix_isSymm C θT

/-- Maximum eigenvalue `λ` of the symmetric `m × m` cluster distance matrix `Φ` (`DraftCayley.tex`,
Section II) for `m > 0`, extracted as the leading antitone eigenvalue `IsHermitian.eigenvalues₀
0`. -/
noncomputable def clusterDistanceMaxEigenvalue {m : ℕ} [NeZero m] (C : Fin m → Finset V)
    (θT : V → ℝ) : ℝ :=
  (clusterDistanceMatrix_isHermitian C θT).eigenvalues₀ 0

/-- Every ordered eigenvalue of the cluster distance matrix `Φ` is bounded above by
`clusterDistanceMaxEigenvalue`. -/
theorem clusterDistanceMaxEigenvalue_ge {m : ℕ} [NeZero m] (C : Fin m → Finset V)
    (θT : V → ℝ) (k : Fin (Fintype.card (Fin m))) :
    (clusterDistanceMatrix_isHermitian C θT).eigenvalues₀ k ≤
      clusterDistanceMaxEigenvalue C θT :=
  (clusterDistanceMatrix_isHermitian C θT).eigenvalues₀_antitone (Nat.zero_le _)

end OrderParameters

end Papers.arxiv_2301_08000
