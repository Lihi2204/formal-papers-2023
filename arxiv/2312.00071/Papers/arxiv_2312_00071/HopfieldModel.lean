module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.RandomMatrix.GordonComparisonExt
public import PaperLib.Probability.SpinGlassConformalKPZ.HopfieldGaussianBounds
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Hopfield Models, Square-Root Variants, and Finite-Dimensional Bounds

Under standard Lean axioms, this module formalizes Section 1 of Stojnic (*Studying Hopfield
models via fully lifted random duality theory*, `arXiv:2312.00071v1`):
- the unit-norm binary hypercube `hopfieldHypercube n = {-1/√n, 1/√n}^n`;
- the quadratic Hopfield interaction matrix `Gᵀ * G` and Hamiltonian `‖G x‖₂²`, together with the
  off-diagonal decomposition and a genuine-carrier counterexample + repair for the transposed
  index formula in `eq:hamAij`;
- standard and square-root Hopfield partition functions `Z^±`, `Z_{sq}^±`, finite-`n` free
  energies `f^±_n(β)`, `f_{sq,n}^±(β)`, the sphere variational identity `sup_{y ∈ S^{m-1}} ⟨y, Gx⟩
  = ‖Gx‖₂`, and exact zero-temperature limits `β → ∞`;
- unconditional non-asymptotic Gordon and `1`-RSB upper/lower bounds on the finite-`n`
  square-root Hopfield ground-state energies over `hopfieldHypercube n`.

## Main declarations

- `Papers.«arxiv-2312.00071».hopfieldHypercube`, `Papers.«arxiv-2312.00071».hopfieldInteraction`,
  `Papers.«arxiv-2312.00071».hopfieldHam`,
  `Papers.«arxiv-2312.00071».erratum_eq_hamAij_counterexample`.
- `Papers.«arxiv-2312.00071».hopfieldPartFun`, `Papers.«arxiv-2312.00071».hopfieldFreeEnergyN`,
  `Papers.«arxiv-2312.00071».hopfieldGroundEnergyN`,
  `Papers.«arxiv-2312.00071».tendsto_hopfieldFreeEnergyN_atTop`.
- `Papers.«arxiv-2312.00071».hopfieldSqHam`, `Papers.«arxiv-2312.00071».sSup_hopfieldSqHam_sphere`,
  `Papers.«arxiv-2312.00071».hopfieldSqPartFun`, `Papers.«arxiv-2312.00071».hopfieldSqFreeEnergyN`,
  `Papers.«arxiv-2312.00071».hopfieldSqGroundEnergyN`,
  `Papers.«arxiv-2312.00071».tendsto_hopfieldSqFreeEnergyN_atTop`.
- `Papers.«arxiv-2312.00071».hopfieldSqGroundEnergyN_pos_le_gordon`,
  `Papers.«arxiv-2312.00071».hopfieldSqGroundEnergyN_neg_ge_gordon`,
  `Papers.«arxiv-2312.00071».hopfieldSqGroundEnergyN_pos_le_rsb1`,
  `Papers.«arxiv-2312.00071».hopfieldSqGroundEnergyN_neg_ge_rsb1`,
  `Papers.«arxiv-2312.00071».exists_sphere_eps_net`,
  `Papers.«arxiv-2312.00071».hopfieldSqDiscreteGroundEnergyN_sub_sphere_abs_le`,
  `Papers.«arxiv-2312.00071».exists_sphereNet_hopfieldSqFreeEnergyN_approx`,
  `Papers.«arxiv-2312.00071».hopfieldGroundEnergyN_sub_sqGroundEnergyN_sq_bounds`,
  `Papers.«arxiv-2312.00071».tendsto_sub_hopfieldGroundEnergyN_sq_zero`.

## Source correspondence

- `hopflrdt.tex` (`arXiv:2312.00071v1`, `\label{sec:back}`):
  `\label{eq:ham}`, `\label{eq:hamAij}`, `\label{eq:a0ham1}`, `\label{eq:a0partfun}`,
  `\label{eq:a0logpartfunsqrt}`, `\label{eq:a0limlogpartfunsqrt}`, `\label{eq:ham1}`,
  `\label{eq:partfun}`, `\label{eq:logpartfunsqrt}`, `\label{eq:limlogpartfunsqrt}`.

## Formalization notes

- Display `\label{eq:hamAij}` (`hopflrdt.tex:903`) writes `A_{ij}(G) = ∑_{l=1}^m G_{il} G_{lj}`
  for an `m × n` matrix `G`; combining `eq:ham` with `eq:a0ham1` (`xᵀ Gᵀ G x`) requires the
  transposed contraction `A_{ij}(G) = ∑_{l=1}^m G_{li} G_{lj} = (Gᵀ G)_{ij}`
  (`erratum_eq_hamAij_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Binary hypercube, quenched interactions, and Hamiltonian (`eq:ham`–`eq:a0ham1`) -/

/-- Binary spin corner vector in `{-1/√n, 1/√n}^n`. -/
@[expose] def hopfieldHypercubeVec (n : ℕ) (σ : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ ProbabilityTheory.isingSpin (σ j) / √(n : ℝ)

@[simp] lemma hopfieldHypercubeVec_apply (n : ℕ) (σ : Fin n → Bool) (j : Fin n) :
    hopfieldHypercubeVec n σ j = ProbabilityTheory.isingSpin (σ j) / √(n : ℝ) := rfl

/-- The unit-norm binary hypercube `X = {-1/√n, 1/√n}^n` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def hopfieldHypercube (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image (hopfieldHypercubeVec n)

lemma hopfieldHypercube_nonempty (n : ℕ) : (hopfieldHypercube n).Nonempty :=
  Finset.univ_nonempty.image (hopfieldHypercubeVec n)

/-- Every vector in `hopfieldHypercube n` (`n ≥ 1`) has unit Euclidean norm `‖x‖ = 1`. -/
theorem hopfieldHypercube_norm_eq_one {n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ hopfieldHypercube n) : ‖x‖ = 1 := by
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ∑ j : Fin n, (hopfieldHypercubeVec n σ j) ^ 2 = 1 := by
    have hterm (j : Fin n) : (hopfieldHypercubeVec n σ j) ^ 2 = (n : ℝ)⁻¹ := by
      simp only [hopfieldHypercubeVec, div_pow, ProbabilityTheory.isingSpin_sq,
        Real.sq_sqrt hn_pos.le, one_div]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hsq, Real.sqrt_one]

/-- Exact cardinality `|hopfieldHypercube n| = 2^n` for `n ≥ 1`. -/
theorem hopfieldHypercube_card {n : ℕ} (hn : 0 < n) : (hopfieldHypercube n).card = 2 ^ n := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hinj : Function.Injective (hopfieldHypercubeVec n) := by
    intro σ₁ σ₂ h
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) h
    have hspin : ProbabilityTheory.isingSpin (σ₁ j) = ProbabilityTheory.isingSpin (σ₂ j) := by
      have hj' : ProbabilityTheory.isingSpin (σ₁ j) / √(n : ℝ) =
          ProbabilityTheory.isingSpin (σ₂ j) / √(n : ℝ) := hj
      exact mul_right_cancel₀ hsqrt_pos.ne'
        ((div_eq_div_iff hsqrt_pos.ne' hsqrt_pos.ne').mp hj')
    cases h1 : σ₁ j <;> cases h2 : σ₂ j <;> simp_all [ProbabilityTheory.isingSpin_def] <;>
      norm_num at hspin
  rw [hopfieldHypercube, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Repaired quenched interaction matrix `A(G) = Gᵀ * G` with entries
`A_{ij} = ∑_{l=1}^m G_{li} G_{lj}`. -/
@[expose] def hopfieldInteraction {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Gᵀ * G

/-- Literal untransposed matrix product `G * G` when `m = n`. -/
@[expose] def hopfieldRawPaperInteraction {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  G * G

/-- Standard Hopfield Hamiltonian `H(G) = xᵀ Gᵀ G x`. -/
@[expose] def hopfieldHam {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, (Gᵀ * G).toEuclideanLin x⟫

/-- Equivalence of `hopfieldHam G x` and the squared Euclidean norm `‖G.toEuclideanLin x‖ ^ 2`. -/
theorem hopfieldHam_eq_norm_sq {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hopfieldHam G x = ‖G.toEuclideanLin x‖ ^ 2 := by
  have h1 : hopfieldHam G x =
      ∑ l : Fin m, (∑ i : Fin n, G l i * x i) * (∑ j : Fin n, G l j * x j) := by
    rw [hopfieldHam, PiLp.inner_apply]
    have hrow (i : Fin n) : ((Gᵀ * G).toEuclideanLin x i) * x i =
        ∑ l : Fin m, ∑ j : Fin n, (G l i * x i) * (G l j * x j) := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [RCLike.inner_apply, conj_trivial, hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [h1, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [sq]

/-- Bilinear sum identity `∑ i, ∑ j, (Gᵀ * G)_{ij} x_i x_j = hopfieldHam G x`. -/
theorem hopfieldInteraction_eq_ham {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, hopfieldInteraction G i j * x i * x j) = hopfieldHam G x := by
  rw [hopfieldHam, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hopfieldInteraction, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Splitting of `hopfieldHam G x` into off-diagonal and diagonal interaction sums. -/
theorem hopfieldHam_split_diag {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hopfieldHam G x =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, hopfieldInteraction G i j * x i * x j) +
        ∑ i : Fin n, hopfieldInteraction G i i * x i ^ 2 := by
  rw [← hopfieldInteraction_eq_ham, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ hopfieldInteraction G i j * x i * x j)
    (Finset.mem_univ i), add_comm]
  congr 1
  ring

/-- Counterexample showing that the untransposed product `G * G` differs from `Gᵀ * G` in both
its off-diagonal interaction sum (`1 / 2 ≠ 1`) and its full quadratic form (`1 ≠ 2`) on a unit
corner `x ∈ hopfieldHypercube 2`. -/
theorem erratum_eq_hamAij_counterexample :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ hopfieldHypercube 2 ∧ ‖x‖ = 1 ∧
        (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
          hopfieldRawPaperInteraction G i j * x i * x j) = 1 / 2 ∧
        (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
          hopfieldInteraction G i j * x i * x j) = 1 ∧
        (∑ i : Fin 2, ∑ j : Fin 2, hopfieldRawPaperInteraction G i j * x i * x j) = 1 ∧
        hopfieldHam G x = 2 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
  let x : EuclideanSpace ℝ (Fin 2) := hopfieldHypercubeVec 2 (fun _ ↦ true)
  have hx_mem : x ∈ hopfieldHypercube 2 := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hx_norm : ‖x‖ = 1 := hopfieldHypercube_norm_eq_one two_pos hx_mem
  have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt zero_le_two
  have hx_mul (i j : Fin 2) : x i * x j = 1 / 2 := by
    change (1 / √(2 : ℝ)) * (1 / √(2 : ℝ)) = 1 / 2
    rw [one_div_mul_one_div, hsq2]
  have hGG : hopfieldRawPaperInteraction G = G := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hopfieldRawPaperInteraction, Matrix.mul_apply, Fin.sum_univ_two, G]
  have hGTG : hopfieldInteraction G = Matrix.of ![![(1 : ℝ), 1], ![1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hopfieldInteraction, Matrix.mul_apply, Fin.sum_univ_two, G]
  have hoff_raw : (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
      hopfieldRawPaperInteraction G i j * x i * x j) = 1 / 2 := by
    rw [hGG, Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [hx_mul 0 1, hx_mul 1 0]
  have hoff_int : (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
      hopfieldInteraction G i j * x i * x j) = 1 := by
    rw [hGTG, Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hx_mul 0 1, hx_mul 1 0]
  have hfull_raw :
      (∑ i : Fin 2, ∑ j : Fin 2, hopfieldRawPaperInteraction G i j * x i * x j) = 1 := by
    rw [hGG, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [hx_mul 0 0, hx_mul 0 1]
  have hham : hopfieldHam G x = 2 := by
    rw [← hopfieldInteraction_eq_ham, hGTG, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hx_mul 0 0, hx_mul 0 1, hx_mul 1 0, hx_mul 1 1]
  exact ⟨G, x, hx_mem, hx_norm, hoff_raw, hoff_int, hfull_raw, hham⟩

/-! ### 2. Partition functions, free energies, and ground-state `β → ∞` limits -/

/-- Standard Hopfield partition function `Z^±(β, G) = ∑_{x ∈ X} exp(± β ‖G x‖²)`. -/
@[expose] def hopfieldPartFun {m n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (s β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ x ∈ X, Real.exp (β * (s * hopfieldHam G x))

/-- Finite-`n` standard Hopfield free energy `f_n^±(β)`. -/
@[expose] def hopfieldFreeEnergyN {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (s β : ℝ) (m : ℕ) : ℝ :=
  (∫ G : Matrix (Fin m) (Fin n) ℝ, Real.log (hopfieldPartFun X s β G)
    ∂(TauCeti.Probability.stdGaussianMatrix m n)) / (β * (n : ℝ))

/-- Finite-`n` standard Hopfield ground-state energy `f_n^±(∞)`. -/
@[expose] def hopfieldGroundEnergyN {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (hX_ne : X.Nonempty) (s : ℝ) (m : ℕ) : ℝ :=
  (∫ G : Matrix (Fin m) (Fin n) ℝ, X.sup' hX_ne (fun x ↦ s * hopfieldHam G x)
    ∂(TauCeti.Probability.stdGaussianMatrix m n)) / (n : ℝ)

/-- Square-root Hopfield Hamiltonian `H_{sq}(G) = ⟨y, G x⟩`. -/
@[expose] def hopfieldSqHam {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪y, G.toEuclideanLin x⟫

/-- Exact sphere variational identity `sup_{y ∈ S^{m-1}} ⟨y, G x⟩ = ‖G x‖₂` for `m ≥ 1`. -/
theorem sSup_hopfieldSqHam_sphere {m n : ℕ} (hm : 0 < m)
    (G : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun y ↦ hopfieldSqHam G x y) '' Metric.sphere 0 1) = ‖G.toEuclideanLin x‖ := by
  let v := G.toEuclideanLin x
  have hbdd : BddAbove ((fun y ↦ hopfieldSqHam G x y) '' Metric.sphere 0 1) := by
    refine ⟨‖v‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hy
    exact (real_inner_le_norm y v).trans_eq (by rw [hy, one_mul])
  refine le_antisymm ?_ ?_
  · have hne : ((fun y ↦ hopfieldSqHam G x y) '' Metric.sphere 0 1).Nonempty :=
      ⟨_, EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), by simp, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hy
    exact (real_inner_le_norm y v).trans_eq (by rw [hy, one_mul])
  · by_cases hv : v = 0
    · have h0 : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) ∈ Metric.sphere 0 1 := by simp
      refine le_trans ?_ (le_csSup hbdd ⟨_, h0, rfl⟩)
      simp [hopfieldSqHam, v, hv]
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hy : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
          inv_mul_cancel₀ hnorm.ne']
      refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨_, hy, rfl⟩)
      simp only [hopfieldSqHam, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, v]
      field_simp [hnorm.ne']

/-- Square-root Hopfield partition function `Z_{sq}^±(β, G)` over finite `(X, Y)`. -/
@[expose] def hopfieldSqPartFun {m n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (Y : Finset (EuclideanSpace ℝ (Fin m))) (s β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ x ∈ X, (∑ y ∈ Y, Real.exp (β * hopfieldSqHam G x y)) ^ s

/-- Finite-`n` square-root Hopfield free energy `f_{sq,n}^±(β)`. -/
@[expose] def hopfieldSqFreeEnergyN {m n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (Y : Finset (EuclideanSpace ℝ (Fin m))) (s β : ℝ) : ℝ :=
  (∫ G : Matrix (Fin m) (Fin n) ℝ, Real.log (hopfieldSqPartFun X Y s β G)
    ∂(TauCeti.Probability.stdGaussianMatrix m n)) / (β * √(n : ℝ))

/-- Finite-`n` square-root Hopfield ground-state energy `f_{sq,n}^±(∞)`. -/
@[expose] def hopfieldSqGroundEnergyN {m n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (hX_ne : X.Nonempty) (s : ℝ) : ℝ :=
  (∫ G : Matrix (Fin m) (Fin n) ℝ, X.sup' hX_ne (fun x ↦ s * ‖G.toEuclideanLin x‖)
    ∂(TauCeti.Probability.stdGaussianMatrix m n)) / √(n : ℝ)

/-- Finite-`n` square-root Hopfield ground-state energy over discrete `(X, Y)`. -/
@[expose] def hopfieldSqDiscreteGroundEnergyN {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (Y : Finset (EuclideanSpace ℝ (Fin m))) (hY_ne : Y.Nonempty) (s : ℝ) : ℝ :=
  (∫ G : Matrix (Fin m) (Fin n) ℝ,
      X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))
    ∂(TauCeti.Probability.stdGaussianMatrix m n)) / √(n : ℝ)

private lemma continuous_toEuclideanCLM_rect' {m n : ℕ} :
    Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G.toEuclideanLin.toContinuousLinearMap) :=
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x i; simp [Matrix.toLpLin_apply]
      map_smul' := fun _ _ ↦ by ext x i; simp [Matrix.toLpLin_apply] }
  L.continuous_of_finiteDimensional

private lemma integrable_norm_sq_unit {m n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ‖G.toEuclideanLin x‖ ^ 2) :=
      (continuous_norm.comp (continuous_toEuclideanCLM_rect'.clm_apply continuous_const)).pow 2
    have hmap := ProbabilityTheory.map_norm_sq_toEuclideanLin_stdGaussianMatrix (m := m) hx
    have h1 : Integrable (id : ℝ → ℝ)
        ((TauCeti.Probability.stdGaussianMatrix m n).map fun G ↦ ‖G.toEuclideanLin x‖ ^ 2) := by
      rw [hmap]
      have hiff := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff
        (Nat.cast_pos.mpr hm) (1 : ℝ)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact hiff.congr ((TauCeti.Probability.ae_nonneg_chiSquaredMeasure (m : ℝ)).mono
        fun r _ ↦ Real.rpow_one r)
    exact (integrable_map_measure (continuous_id : Continuous (id : ℝ → ℝ)).aestronglyMeasurable
      hcont.measurable.aemeasurable).mp h1

private lemma integrable_sup'_hopfieldHam {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (s : ℝ) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ X.sup' hX_ne fun x ↦ s * hopfieldHam G x)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  classical
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      X.sup' hX_ne fun x ↦ s * hopfieldHam G x) :=
    Continuous.finset_sup'_apply hX_ne fun x _ ↦ continuous_const.mul <| by
      simp_rw [hopfieldHam_eq_norm_sq]
      exact (continuous_norm.comp
        (continuous_toEuclideanCLM_rect'.clm_apply continuous_const)).pow 2
  have habs (v : EuclideanSpace ℝ (Fin m)) : |‖v‖ ^ 2| = ‖v‖ ^ 2 := abs_of_nonneg (sq_nonneg _)
  have hterm (x : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ |s * hopfieldHam G x|)
        (TauCeti.Probability.stdGaussianMatrix m n) := by
    simp_rw [hopfieldHam_eq_norm_sq, abs_mul, habs]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxnorm : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
      have heq : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ |s| * ‖G.toEuclideanLin x‖ ^ 2) =
          fun G ↦ |s| * (‖x‖ ^ 2 * ‖G.toEuclideanLin (‖x‖⁻¹ • x)‖ ^ 2) := by
        ext G
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        field_simp [norm_ne_zero_iff.mpr hx0]
      rw [heq]; exact ((integrable_norm_sq_unit hxnorm).const_mul _).const_mul _
  refine (integrable_finsetSum X fun x _ ↦ hterm x).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ s * hopfieldHam G x)
  rw [hx₀_eq]
  exact Finset.single_le_sum (f := fun x ↦ |s * hopfieldHam G x|) (fun _ _ ↦ abs_nonneg _) hx₀

private lemma integrable_log_hopfieldPartFun {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) {s β : ℝ} (hβ : 0 < β) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Real.log (hopfieldPartFun X s β G))
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      Real.log (hopfieldPartFun X s β G)) := by
    have hpos : ∀ G : Matrix (Fin m) (Fin n) ℝ, hopfieldPartFun X s β G ≠ 0 := fun G ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hX_ne).ne'
    refine (continuous_finsetSum X fun x _ ↦ Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.mul ?_))).log hpos
    simp_rw [hopfieldHam_eq_norm_sq]
    exact (continuous_norm.comp (continuous_toEuclideanCLM_rect'.clm_apply continuous_const)).pow 2
  have hsup_int := integrable_sup'_hopfieldHam (m := m) X hX_ne s
  refine ((hsup_int.const_mul β).abs.add (integrable_const |Real.log X.card|)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  have hlo : X.sup' hX_ne (fun x ↦ β * (s * hopfieldHam G x)) ≤
      X.logSumExp (fun x ↦ β * (s * hopfieldHam G x)) := Finset.sup'_le_logSumExp hX_ne _
  have hhi : X.logSumExp (fun x ↦ β * (s * hopfieldHam G x)) ≤
      X.sup' hX_ne (fun x ↦ β * (s * hopfieldHam G x)) + Real.log X.card :=
    Finset.logSumExp_le_sup'_add_log_card hX_ne _
  have hsup_mul : X.sup' hX_ne (fun x ↦ β * (s * hopfieldHam G x)) =
      β * X.sup' hX_ne (fun x ↦ s * hopfieldHam G x) := by
    refine le_antisymm (Finset.sup'_le hX_ne _ fun x hx ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x' ↦ s * hopfieldHam G x') hx) hβ.le) ?_
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ s * hopfieldHam G x)
    rw [hx₀_eq]; exact Finset.le_sup' (fun x ↦ β * (s * hopfieldHam G x)) hx₀
  have hlse : Real.log (hopfieldPartFun X s β G) =
      X.logSumExp (fun x ↦ β * (s * hopfieldHam G x)) := rfl
  rw [← hlse, hsup_mul] at hlo hhi
  have hlog_nn : 0 ≤ Real.log X.card := Real.log_nonneg (by exact_mod_cast hX_ne.card_pos)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  constructor <;> linarith [neg_le_abs (β * X.sup' hX_ne (fun x ↦ s * hopfieldHam G x)),
    le_abs_self (β * X.sup' hX_ne (fun x ↦ s * hopfieldHam G x)), abs_of_nonneg hlog_nn]

/-- Exact fixed-`n` zero-temperature Hopfield limit `f_n^±(β) → f_n^±(∞)` as `β → ∞`. -/
theorem tendsto_hopfieldFreeEnergyN_atTop {m n : ℕ} (hn : 0 < n)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (s : ℝ) :
    Tendsto (fun β ↦ hopfieldFreeEnergyN X s β m) atTop
      (𝓝 (hopfieldGroundEnergyN X hX_ne s m)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsup_int := integrable_sup'_hopfieldHam (m := m) X hX_ne s
  have hlo : ∀ᶠ β in atTop,
      hopfieldGroundEnergyN X hX_ne s m ≤ hopfieldFreeEnergyN X s β m := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
        X.sup' hX_ne (fun x ↦ s * hopfieldHam G x) ≤
          β⁻¹ * Real.log (hopfieldPartFun X s β G) := by
      have h1 : X.sup' hX_ne (fun x ↦ β * (s * hopfieldHam G x)) ≤
          X.logSumExp (fun x ↦ β * (s * hopfieldHam G x)) := Finset.sup'_le_logSumExp hX_ne _
      have hsup_mul : X.sup' hX_ne (fun x ↦ β * (s * hopfieldHam G x)) =
          β * X.sup' hX_ne (fun x ↦ s * hopfieldHam G x) := by
        refine le_antisymm (Finset.sup'_le hX_ne _ fun x hx ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x' ↦ s * hopfieldHam G x') hx) hβ.le) ?_
        obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ s * hopfieldHam G x)
        rw [hx₀_eq]; exact Finset.le_sup' (fun x ↦ β * (s * hopfieldHam G x)) hx₀
      rw [hsup_mul] at h1
      have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hm
    have hint := integral_mono hsup_int
      ((integrable_log_hopfieldPartFun X hX_ne hβ).const_mul β⁻¹) hpt
    rw [integral_const_mul] at hint
    have hdiv := div_le_div_of_nonneg_right hint hn_pos.le
    refine hdiv.trans_eq ?_
    rw [hopfieldFreeEnergyN]; field_simp [hβ.ne', hn_pos.ne']
  have hhi : ∀ᶠ β in atTop,
      hopfieldFreeEnergyN X s β m ≤
        hopfieldGroundEnergyN X hX_ne s m + Real.log X.card / (β * (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
        β⁻¹ * Real.log (hopfieldPartFun X s β G) ≤
          X.sup' hX_ne (fun x ↦ s * hopfieldHam G x) + β⁻¹ * Real.log X.card := by
      have h1 := Finset.logSumExp_le_sup'_add_log_card hX_ne
        (fun x ↦ β * (s * hopfieldHam G x))
      have hsup_mul : X.sup' hX_ne (fun x ↦ β * (s * hopfieldHam G x)) =
          β * X.sup' hX_ne (fun x ↦ s * hopfieldHam G x) := by
        refine le_antisymm (Finset.sup'_le hX_ne _ fun x hx ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x' ↦ s * hopfieldHam G x') hx) hβ.le) ?_
        obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ s * hopfieldHam G x)
        rw [hx₀_eq]; exact Finset.le_sup' (fun x ↦ β * (s * hopfieldHam G x)) hx₀
      rw [hsup_mul] at h1
      have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ.le)
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hm
    have hint := integral_mono ((integrable_log_hopfieldPartFun X hX_ne hβ).const_mul β⁻¹)
      (hsup_int.add (integrable_const _)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add hsup_int (integrable_const _), integral_const,
      probReal_univ, one_smul] at hint
    have hdiv := div_le_div_of_nonneg_right hint hn_pos.le
    rw [add_div] at hdiv
    refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
    · rw [hopfieldFreeEnergyN]; field_simp [hβ.ne', hn_pos.ne']
    · dsimp only [hopfieldGroundEnergyN]; congr 1; field_simp [hβ.ne', hn_pos.ne']
  have hup_lim : Tendsto (fun β : ℝ ↦
      hopfieldGroundEnergyN X hX_ne s m + Real.log X.card / (β * (n : ℝ)))
      atTop (𝓝 (hopfieldGroundEnergyN X hX_ne s m)) := by
    have hden : Tendsto (fun β : ℝ ↦ β * (n : ℝ)) atTop atTop :=
      Tendsto.atTop_mul_const hn_pos tendsto_id
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim hlo hhi

private lemma integrable_abs_hopfieldSqHam {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ |s * hopfieldSqHam G x y|)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m n
  let w : Fin m × Fin n → ℝ := fun q ↦ y q.1 * x q.2
  have hlin (G : Matrix (Fin m) (Fin n) ℝ) :
      hopfieldSqHam G x y = ∑ q : Fin m × Fin n, w q * G q.1 q.2 := by
    rw [hopfieldSqHam, PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
      conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]
    ring
  have hg_abs : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl).norm
  have hint_entries : Integrable
      (fun G : Matrix (Fin m) (Fin n) ℝ ↦ |s| * ∑ q : Fin m × Fin n, |w q * G q.1 q.2|)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
    refine (integrable_finsetSum Finset.univ fun q _ ↦ ?_).const_mul |s|
    have hmp_q : MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G q.1 q.2)
        (TauCeti.Probability.stdGaussianMatrix m n) (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin m × Fin n ↦ gaussianReal 0 1) q).comp hmp
    have h1 : Integrable (fun t : ℝ ↦ |w q * t|) (gaussianReal 0 1) := by
      simp_rw [abs_mul]
      exact hg_abs.const_mul |w q|
    exact (hmp_q.integrable_comp h1.aestronglyMeasurable).mpr h1
  have haesm_term : AEStronglyMeasurable
      (fun G : Matrix (Fin m) (Fin n) ℝ ↦ |s * hopfieldSqHam G x y|)
      (TauCeti.Probability.stdGaussianMatrix m n) :=
    (continuous_abs.comp (continuous_const.mul (continuous_const.inner
      (continuous_toEuclideanCLM_rect'.clm_apply continuous_const)))).aestronglyMeasurable
  refine hint_entries.mono' haesm_term (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, hlin, abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg s)

private lemma integrable_sup'_sqHam {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (Y : Finset (EuclideanSpace ℝ (Fin m))) (hY_ne : Y.Nonempty) (s : ℝ) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
        X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)))
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))) :=
    Continuous.finset_sup'_apply hX_ne fun x _ ↦ continuous_const.mul
      (Continuous.finset_sup'_apply hY_ne fun y _ ↦
        continuous_const.inner (continuous_toEuclideanCLM_rect'.clm_apply continuous_const))
  refine (integrable_finsetSum X fun x _ ↦
      integrable_finsetSum Y fun y _ ↦ integrable_abs_hopfieldSqHam x y s).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne
    (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.exists_mem_eq_sup' hY_ne (fun y ↦ hopfieldSqHam G x₀ y)
  rw [hx₀_eq, hy₀_eq]
  exact le_trans
    (Finset.single_le_sum (f := fun y ↦ |s * hopfieldSqHam G x₀ y|) (fun _ _ ↦ abs_nonneg _) hy₀)
    (Finset.single_le_sum (f := fun x ↦ ∑ y ∈ Y, |s * hopfieldSqHam G x y|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hx₀)

private lemma sup'_mul_nonneg {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    S.sup' hS (fun x ↦ c * f x) = c * S.sup' hS f := by
  refine le_antisymm (Finset.sup'_le hS _ fun x hx ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc) ?_
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hS f
  rw [hx₀_eq]
  exact Finset.le_sup' (fun x ↦ c * f x) hx₀

private lemma log_hopfieldSqPartFun_bounds {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (Y : Finset (EuclideanSpace ℝ (Fin m))) (hY_ne : Y.Nonempty)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {β : ℝ} (hβ : 0 < β) (G : Matrix (Fin m) (Fin n) ℝ) :
    β * X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) -
        Real.log Y.card ≤ Real.log (hopfieldSqPartFun X Y s β G) ∧
      Real.log (hopfieldSqPartFun X Y s β G) ≤
        β * X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) +
          (Real.log X.card + Real.log Y.card) := by
  have hrow (x : EuclideanSpace ℝ (Fin n)) :
      (∑ y ∈ Y, Real.exp (β * hopfieldSqHam G x y)) ^ s =
        Real.exp (s * Y.logSumExp (fun y ↦ β * hopfieldSqHam G x y)) := by
    rw [Real.rpow_def_of_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hY_ne), mul_comm,
      Finset.logSumExp_def]
  have heq_lse : Real.log (hopfieldSqPartFun X Y s β G) =
      X.logSumExp (fun x ↦ s * Y.logSumExp (fun y ↦ β * hopfieldSqHam G x y)) := by
    simp_rw [hopfieldSqPartFun, hrow, Finset.logSumExp_def]
  have hY_lo (x) : β * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y) ≤
      Y.logSumExp (fun y ↦ β * hopfieldSqHam G x y) := by
    simpa only [sup'_mul_nonneg Y hY_ne (fun y ↦ hopfieldSqHam G x y) hβ.le] using
      Finset.sup'_le_logSumExp hY_ne (fun y ↦ β * hopfieldSqHam G x y)
  have hY_hi (x) : Y.logSumExp (fun y ↦ β * hopfieldSqHam G x y) ≤
      β * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y) + Real.log Y.card := by
    simpa only [sup'_mul_nonneg Y hY_ne (fun y ↦ hopfieldSqHam G x y) hβ.le] using
      Finset.logSumExp_le_sup'_add_log_card hY_ne (fun y ↦ β * hopfieldSqHam G x y)
  have hX_sup : X.sup' hX_ne (fun x ↦ β * (s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))) =
      β * X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) :=
    sup'_mul_nonneg X hX_ne _ hβ.le
  have hlogY_nn : 0 ≤ Real.log Y.card :=
    Real.log_nonneg (by exact_mod_cast hY_ne.card_pos)
  refine ⟨?_, ?_⟩
  · rw [heq_lse]
    have hmono : X.logSumExp (fun x ↦ s * (β * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) -
        Real.log Y.card) ≤
        X.logSumExp (fun x ↦ s * Y.logSumExp (fun y ↦ β * hopfieldSqHam G x y)) := by
      refine Finset.logSumExp_mono hX_ne fun x _ ↦ ?_
      rcases hs with rfl | rfl <;> linarith [hY_lo x, hY_hi x]
    have hadd : X.logSumExp (fun x ↦ s * (β * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) -
        Real.log Y.card) =
        X.logSumExp (fun x ↦ β * (s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))) -
          Real.log Y.card := by
      have hid (x) : s * (β * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) - Real.log Y.card =
          β * (s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) + (-Real.log Y.card) := by ring
      simp_rw [hid, Finset.logSumExp_add_const hX_ne]; ring
    rw [hadd] at hmono
    linarith [Finset.sup'_le_logSumExp hX_ne
      (fun x ↦ β * (s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))), hX_sup]
  · rw [heq_lse]
    have hmono : X.logSumExp (fun x ↦ s * Y.logSumExp (fun y ↦ β * hopfieldSqHam G x y)) ≤
        X.logSumExp (fun x ↦ s * (β * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) +
          Real.log Y.card) := by
      refine Finset.logSumExp_mono hX_ne fun x _ ↦ ?_
      rcases hs with rfl | rfl <;> linarith [hY_lo x, hY_hi x]
    have hadd : X.logSumExp (fun x ↦ s * (β * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) +
        Real.log Y.card) =
        X.logSumExp (fun x ↦ β * (s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))) +
          Real.log Y.card := by
      have hid (x) : s * (β * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) + Real.log Y.card =
          β * (s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) + Real.log Y.card := by ring
      simp_rw [hid]; exact Finset.logSumExp_add_const hX_ne _ _
    rw [hadd] at hmono
    linarith [Finset.logSumExp_le_sup'_add_log_card hX_ne
      (fun x ↦ β * (s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))), hX_sup]

private lemma integrable_log_hopfieldSqPartFun {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (Y : Finset (EuclideanSpace ℝ (Fin m))) (hY_ne : Y.Nonempty)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Real.log (hopfieldSqPartFun X Y s β G))
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      Real.log (hopfieldSqPartFun X Y s β G)) := by
    have hpos : ∀ G : Matrix (Fin m) (Fin n) ℝ, hopfieldSqPartFun X Y s β G ≠ 0 := fun G ↦
      (Finset.sum_pos (fun x _ ↦ Real.rpow_pos_of_pos
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hY_ne) s) hX_ne).ne'
    refine (continuous_finsetSum X fun x _ ↦ (continuous_finsetSum Y fun y _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner
        (continuous_toEuclideanCLM_rect'.clm_apply continuous_const)))).rpow continuous_const
      fun G ↦ Or.inl (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hY_ne).ne').log hpos
  have hsup_int := integrable_sup'_sqHam X hX_ne Y hY_ne s
  refine ((hsup_int.const_mul β).abs.add
      (integrable_const (Real.log X.card + Real.log Y.card))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  obtain ⟨hlo, hhi⟩ := log_hopfieldSqPartFun_bounds X hX_ne Y hY_ne hs hβ G
  have hlogX_nn : 0 ≤ Real.log X.card := Real.log_nonneg (by exact_mod_cast hX_ne.card_pos)
  have hlogY_nn : 0 ≤ Real.log Y.card := Real.log_nonneg (by exact_mod_cast hY_ne.card_pos)
  set S := β * X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y))
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -(|S| + (Real.log X.card + Real.log Y.card)) ≤ -|S| - Real.log Y.card := by
      linarith
    exact h1.trans (by linarith [neg_le_abs S])
  · exact hhi.trans (add_le_add_left (le_abs_self S) _)

/-- Exact fixed-`n` zero-temperature square-root Hopfield limit `f_{sq,n}^±(β) → f_{sq,n}^±(∞)`
as `β → ∞`. -/
theorem tendsto_hopfieldSqFreeEnergyN_atTop {m n : ℕ} (hn : 0 < n)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (Y : Finset (EuclideanSpace ℝ (Fin m))) (hY_ne : Y.Nonempty)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun β ↦ hopfieldSqFreeEnergyN X Y s β) atTop
      (𝓝 (hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsup_int := integrable_sup'_sqHam X hX_ne Y hY_ne s
  have hlo : ∀ᶠ β in atTop,
      hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s - Real.log Y.card / (β * √(n : ℝ)) ≤
        hopfieldSqFreeEnergyN X Y s β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
        X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) -
          β⁻¹ * Real.log Y.card ≤
          β⁻¹ * Real.log (hopfieldSqPartFun X Y s β G) := by
      have hm := mul_le_mul_of_nonneg_left
        (log_hopfieldSqPartFun_bounds X hX_ne Y hY_ne hs hβ G).1 (inv_nonneg.mpr hβ.le)
      rwa [mul_sub, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hm
    have hint := integral_mono (hsup_int.sub (integrable_const _))
      ((integrable_log_hopfieldSqPartFun X hX_ne Y hY_ne hs hβ).const_mul β⁻¹) hpt
    simp only [Pi.sub_apply] at hint
    rw [integral_sub hsup_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul] at hint
    have hdiv := div_le_div_of_nonneg_right hint hsqrt_pos.le
    rw [sub_div] at hdiv
    refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
    · dsimp only [hopfieldSqDiscreteGroundEnergyN]; congr 1; field_simp [hβ.ne', hsqrt_pos.ne']
    · rw [hopfieldSqFreeEnergyN]; field_simp [hβ.ne', hsqrt_pos.ne']
  have hhi : ∀ᶠ β in atTop,
      hopfieldSqFreeEnergyN X Y s β ≤
        hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s +
          (Real.log X.card + Real.log Y.card) / (β * √(n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
        β⁻¹ * Real.log (hopfieldSqPartFun X Y s β G) ≤
          X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) +
            β⁻¹ * (Real.log X.card + Real.log Y.card) := by
      have hm := mul_le_mul_of_nonneg_left
        (log_hopfieldSqPartFun_bounds X hX_ne Y hY_ne hs hβ G).2 (inv_nonneg.mpr hβ.le)
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hm
    have hint := integral_mono ((integrable_log_hopfieldSqPartFun X hX_ne Y hY_ne hs hβ).const_mul
      β⁻¹) (hsup_int.add (integrable_const _)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add hsup_int (integrable_const _), integral_const,
      probReal_univ, one_smul] at hint
    have hdiv := div_le_div_of_nonneg_right hint hsqrt_pos.le
    rw [add_div] at hdiv
    refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
    · rw [hopfieldSqFreeEnergyN]; field_simp [hβ.ne', hsqrt_pos.ne']
    · dsimp only [hopfieldSqDiscreteGroundEnergyN]; congr 1; field_simp [hβ.ne', hsqrt_pos.ne']
  have hden : Tendsto (fun β : ℝ ↦ β * √(n : ℝ)) atTop atTop :=
    Tendsto.atTop_mul_const hsqrt_pos tendsto_id
  have hlo_lim : Tendsto (fun β : ℝ ↦
      hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s - Real.log Y.card / (β * √(n : ℝ)))
      atTop (𝓝 (hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  have hhi_lim : Tendsto (fun β : ℝ ↦
      hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s +
        (Real.log X.card + Real.log Y.card) / (β * √(n : ℝ)))
      atTop (𝓝 (hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim hlo hhi

/-! ### 3. Unconditional finite-`n` Hopfield Gaussian comparison & `1`-RSB bounds -/

/-- Exact sign rewriting for `hopfieldSqGroundEnergyN`: at `s = 1` it is `𝔼[max_X ‖Gx‖]/√n`
and at `s = -1` it is `-𝔼[min_X ‖Gx‖]/√n`. -/
lemma hopfieldSqGroundEnergyN_pos_eq {m n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (hX_ne : X.Nonempty) :
    hopfieldSqGroundEnergyN (m := m) X hX_ne 1 =
      (∫ G : Matrix (Fin m) (Fin n) ℝ, X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) / √(n : ℝ) := by
  simp [hopfieldSqGroundEnergyN]

lemma hopfieldSqGroundEnergyN_neg_eq {m n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (hX_ne : X.Nonempty) :
    -hopfieldSqGroundEnergyN (m := m) X hX_ne (-1) =
      (∫ G : Matrix (Fin m) (Fin n) ℝ, X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) / √(n : ℝ) := by
  have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
      X.sup' hX_ne (fun x ↦ (-1 : ℝ) * ‖G.toEuclideanLin x‖) =
        -(X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)) := by
    refine le_antisymm (Finset.sup'_le hX_ne _ fun x hx ↦ ?_) ?_
    · rw [neg_one_mul, neg_le_neg_iff]
      exact Finset.inf'_le (fun x' ↦ ‖G.toEuclideanLin x'‖) hx
    · rw [neg_le]
      refine Finset.le_inf' hX_ne _ fun x hx ↦ ?_
      rw [neg_le]
      simpa only [neg_one_mul] using
        Finset.le_sup' (fun x' ↦ (-1 : ℝ) * ‖G.toEuclideanLin x'‖) hx
  simp_rw [hopfieldSqGroundEnergyN, hpt, integral_neg, neg_div, neg_neg]

/-- **Unconditional finite-`n` Gordon upper bound** on `hopfieldHypercube n`:
`f_{sq,n}^+(∞) ≤ √(m/n) + √(2 log 2)`. -/
theorem hopfieldSqGroundEnergyN_pos_le_gordon {m n : ℕ} (hn : 0 < n) :
    hopfieldSqGroundEnergyN (m := m) (hopfieldHypercube n) (hopfieldHypercube_nonempty n) 1 ≤
      √((m : ℝ) / (n : ℝ)) + √(2 * Real.log 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hX : ∀ x ∈ hopfieldHypercube n, ‖x‖ ≤ 1 :=
    fun _ hx ↦ (hopfieldHypercube_norm_eq_one hn hx).le
  have hg := ProbabilityTheory.integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le_sqrt_add
    (m := m) (hopfieldHypercube n) (hopfieldHypercube_nonempty n) hX
  rw [hopfieldSqGroundEnergyN_pos_eq]
  refine (div_le_div_of_nonneg_right hg hsqrt_pos.le).trans_eq ?_
  rw [hopfieldHypercube_card hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h1 : √(2 * ((n : ℝ) * Real.log 2)) / √(n : ℝ) = √(2 * Real.log 2) := by
    rw [show 2 * ((n : ℝ) * Real.log 2) = (n : ℝ) * (2 * Real.log 2) by ring,
      Real.sqrt_mul hn_pos.le, mul_div_cancel_left₀ _ hsqrt_pos.ne']
  rw [add_div, ← Real.sqrt_div (Nat.cast_nonneg m), h1]

/-- **Unconditional finite-`n` Gordon lower bound** on `hopfieldHypercube n` (`m ≥ 1`):
`√(m/(2n)) - √(2 log 2) ≤ -f_{sq,n}^-(∞)`. -/
theorem hopfieldSqGroundEnergyN_neg_ge_gordon {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) :
    √((m : ℝ) / (2 * (n : ℝ))) - √(2 * Real.log 2) ≤
      -hopfieldSqGroundEnergyN
        (m := m) (hopfieldHypercube n) (hopfieldHypercube_nonempty n) (-1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hg := sqrt_div_two_sub_sqrt_log_le_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix
    hm (hopfieldHypercube n) (hopfieldHypercube_nonempty n)
    (fun _ hx ↦ hopfieldHypercube_norm_eq_one hn hx)
  rw [hopfieldSqGroundEnergyN_neg_eq]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hg hsqrt_pos.le)
  rw [hopfieldHypercube_card hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, sub_div,
    ← Real.sqrt_div (by positivity : 0 ≤ (m : ℝ) / 2),
    show ((m : ℝ) / 2) / (n : ℝ) = (m : ℝ) / (2 * (n : ℝ)) by ring,
    show 2 * ((n : ℝ) * Real.log 2) = (n : ℝ) * (2 * Real.log 2) by ring,
    Real.sqrt_mul hn_pos.le, mul_div_cancel_left₀ _ hsqrt_pos.ne']

/-- **Unconditional finite-`n` `1`-RSB positive Hopfield upper bound** on `hopfieldHypercube n`:
for `m ≥ 1`, `n ≥ 1`, and `u ∈ (0, 1)`,
`f_{sq,n}^+(∞) ≤ √(m/n) * (n * log 2 / (m * u) - log(1 - u)/(2u) + 1/2)`. -/
theorem hopfieldSqGroundEnergyN_pos_le_rsb1 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    hopfieldSqGroundEnergyN (m := m) (hopfieldHypercube n) (hopfieldHypercube_nonempty n) 1 ≤
      √((m : ℝ) / (n : ℝ)) *
        (((n : ℝ) * Real.log 2 / (m : ℝ)) / u - Real.log (1 - u) / (2 * u) + 1 / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := ProbabilityTheory.div_sqrt_integral_sup'_norm_toEuclideanLin_stdGaussianMatrix_le
    hm (hopfieldHypercube n) (hopfieldHypercube_nonempty n)
    (fun _ hx ↦ (hopfieldHypercube_norm_eq_one hn hx).le) hu0 hu1
  rw [hopfieldHypercube_card hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ((m : ℝ) / n))
  rw [hopfieldSqGroundEnergyN_pos_eq]
  refine le_trans (le_of_eq ?_) hmul
  rw [Real.sqrt_div hm_pos.le]
  field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']

/-- **Unconditional finite-`n` `1`-RSB negative Hopfield lower bound** on `hopfieldHypercube n`:
for `m ≥ 1`, `n ≥ 1`, and `u > 0`,
`√(m/n) * (min(log(1 + 4u)/(2u), min(1/3 + log(1 + 4u/3)/(2u), 1)) - (log 3 + n log 2)/(u m))
  ≤ -f_{sq,n}^-(∞)`. -/
theorem hopfieldSqGroundEnergyN_neg_ge_rsb1 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {u : ℝ} (hu : 0 < u) :
    √((m : ℝ) / (n : ℝ)) * (min (Real.log (1 + 4 * u) / (2 * u))
        (min (1 / 3 + Real.log (1 + 4 * u / 3) / (2 * u)) 1) -
        (Real.log 3 + (n : ℝ) * Real.log 2) / (u * (m : ℝ))) ≤
      -hopfieldSqGroundEnergyN
        (m := m) (hopfieldHypercube n) (hopfieldHypercube_nonempty n) (-1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := ProbabilityTheory.le_div_sqrt_integral_inf'_norm_toEuclideanLin_stdGaussianMatrix
    hm (hopfieldHypercube n) (hopfieldHypercube_nonempty n)
    (fun _ hx ↦ hopfieldHypercube_norm_eq_one hn hx) hu
  rw [hopfieldHypercube_card hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ((m : ℝ) / n))
  rw [hopfieldSqGroundEnergyN_neg_eq]
  refine hmul.trans_eq ?_
  rw [Real.sqrt_div hm_pos.le]
  field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']

/-! ### 4. Sphere `η`-net bridge and standard-to-square-root Gaussian concentration -/

private lemma integrable_sup'_sqNorm {m n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (s : ℝ) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
        X.sup' hX_ne (fun x ↦ s * ‖G.toEuclideanLin x‖))
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  classical
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      X.sup' hX_ne (fun x ↦ s * ‖G.toEuclideanLin x‖)) :=
    Continuous.finset_sup'_apply hX_ne fun x _ ↦ continuous_const.mul
      (continuous_norm.comp (continuous_toEuclideanCLM_rect'.clm_apply continuous_const))
  have hterm (x : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ |s * ‖G.toEuclideanLin x‖|)
        (TauCeti.Probability.stdGaussianMatrix m n) := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxnorm : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
      have hint_sq : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
          |s| * (1 + ‖G.toEuclideanLin x‖ ^ 2))
          (TauCeti.Probability.stdGaussianMatrix m n) := by
        have heq (G : Matrix (Fin m) (Fin n) ℝ) : ‖G.toEuclideanLin x‖ ^ 2 =
            ‖x‖ ^ 2 * ‖G.toEuclideanLin (‖x‖⁻¹ • x)‖ ^ 2 := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          field_simp [norm_ne_zero_iff.mpr hx0]
        simp_rw [heq]
        exact ((integrable_const (1 : ℝ)).add
          ((integrable_norm_sq_unit hxnorm).const_mul _)).const_mul _
      refine hint_sq.mono' (continuous_abs.comp (continuous_const.mul
        (continuous_norm.comp (continuous_toEuclideanCLM_rect'.clm_apply
          continuous_const)))).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_norm]
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (G.toEuclideanLin x)])
        (abs_nonneg s)
  refine (integrable_finsetSum X fun x _ ↦ hterm x).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ s * ‖G.toEuclideanLin x‖)
  rw [hx₀_eq]
  exact Finset.single_le_sum (f := fun x ↦ |s * ‖G.toEuclideanLin x‖|) (fun _ _ ↦ abs_nonneg _) hx₀

private lemma sup'_sub_sup'_abs_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℝ) {b : ℝ} (hfg : ∀ x ∈ S, |f x - g x| ≤ b) :
    |S.sup' hS f - S.sup' hS g| ≤ b := by
  rw [abs_le]; constructor
  · have h : S.sup' hS g ≤ S.sup' hS f + b := Finset.sup'_le hS _ fun x hx ↦ by
      linarith [(abs_le.mp (hfg x hx)).1, Finset.le_sup' f hx]
    linarith
  · have h : S.sup' hS f ≤ S.sup' hS g + b := Finset.sup'_le hS _ fun x hx ↦ by
      linarith [(abs_le.mp (hfg x hx)).2, Finset.le_sup' g hx]
    linarith

/-- For `m ≥ 1` and `η > 0`, the unit sphere `Metric.sphere 0 1 ⊆ EuclideanSpace ℝ (Fin m)`
admits a finite nonempty `η`-net `Y`. -/
theorem exists_sphere_eps_net {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∃ Y : Finset (EuclideanSpace ℝ (Fin m)), Y.Nonempty ∧ (∀ y ∈ Y, ‖y‖ = 1) ∧
      ∀ y₀ : EuclideanSpace ℝ (Fin m), ‖y₀‖ = 1 → ∃ y ∈ Y, ‖y₀ - y‖ < η := by
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_sphere 0 1
  have hcov : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ⊆
      ⋃ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, Metric.ball y η := fun y hy ↦
    Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self hη⟩
  obtain ⟨b', hb'_sub, hb'_fin, hb'_cov⟩ := hcomp.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) hcov
  have he0 : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by simp
  have he0_cov := hb'_cov he0
  simp only [Set.mem_iUnion, exists_prop] at he0_cov
  obtain ⟨y₁, hy₁, _⟩ := he0_cov
  refine ⟨hb'_fin.toFinset, ⟨y₁, hb'_fin.mem_toFinset.mpr hy₁⟩, ?_, ?_⟩
  · intro y hy
    have := hb'_sub (hb'_fin.mem_toFinset.mp hy)
    simpa [mem_sphere_zero_iff_norm] using this
  · intro y₀ hy₀
    have hy₀_mem : y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      simpa [mem_sphere_zero_iff_norm] using hy₀
    have hcov₀ := hb'_cov hy₀_mem
    simp only [Set.mem_iUnion, exists_prop] at hcov₀
    obtain ⟨y, hy, hy_ball⟩ := hcov₀
    exact ⟨y, hb'_fin.mem_toFinset.mpr hy,
      by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball⟩

/-- **Sphere-net approximation of `hopfieldSqGroundEnergyN`**: if `Y` is a finite `η`-net on
`Metric.sphere 0 1 ⊆ EuclideanSpace ℝ (Fin m)`, then for `s ∈ {1, -1}`, the discrete ground-state
energy `hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s` differs from the sphere ground-state
energy `hopfieldSqGroundEnergyN X hX_ne s` by at most `η * hopfieldSqGroundEnergyN X hX_ne 1`. -/
theorem hopfieldSqDiscreteGroundEnergyN_sub_sphere_abs_le {m n : ℕ} (hn : 0 < n)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (Y : Finset (EuclideanSpace ℝ (Fin m))) (hY_ne : Y.Nonempty) (hY_sph : ∀ y ∈ Y, ‖y‖ = 1)
    {η s : ℝ} (hη : 0 ≤ η) (hs : s = 1 ∨ s = -1)
    (hnet : ∀ y₀ : EuclideanSpace ℝ (Fin m), ‖y₀‖ = 1 → ∃ y ∈ Y, ‖y₀ - y‖ ≤ η) :
    |hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s -
        hopfieldSqGroundEnergyN (m := m) X hX_ne s| ≤
      η * hopfieldSqGroundEnergyN (m := m) X hX_ne 1 := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hpt_x (G : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      |s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y) - s * ‖G.toEuclideanLin x‖| ≤
        η * ‖G.toEuclideanLin x‖ := by
    let v := G.toEuclideanLin x
    have hupper : Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y) ≤ ‖v‖ := by
      refine Finset.sup'_le hY_ne _ fun y hy ↦ ?_
      exact (real_inner_le_norm y v).trans_eq (by rw [hY_sph y hy, one_mul])
    have hlower : ‖v‖ - η * ‖v‖ ≤ Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y) := by
      by_cases hv : v = 0
      · have ⟨y, hy⟩ := hY_ne
        have : hopfieldSqHam G x y = 0 := by simp [hopfieldSqHam, v, hv]
        calc ‖v‖ - η * ‖v‖ = 0 := by simp [hv]
          _ = hopfieldSqHam G x y := this.symm
          _ ≤ Y.sup' hY_ne (fun y' ↦ hopfieldSqHam G x y') := Finset.le_sup' _ hy
      · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let y₀ : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
        have hy₀ : ‖y₀‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
        obtain ⟨y, hy, hdist⟩ := hnet y₀ hy₀
        have hy₀_inner : ⟪y₀, v⟫ = ‖v‖ := by
          simp only [y₀, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
          field_simp [hnorm.ne']
        have hdiff : ‖v‖ - hopfieldSqHam G x y ≤ η * ‖v‖ := by
          nth_rw 1 [← hy₀_inner]
          rw [hopfieldSqHam, ← inner_sub_left]
          exact (real_inner_le_norm (y₀ - y) v).trans
            (mul_le_mul_of_nonneg_right hdist (norm_nonneg v))
        linarith [Finset.le_sup' (fun y' ↦ hopfieldSqHam G x y') hy]
    have habs_v : |Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y) - ‖v‖| ≤ η * ‖v‖ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [← mul_sub, abs_mul, hs_abs, one_mul]
    exact habs_v
  have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
      |X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) -
          X.sup' hX_ne (fun x ↦ s * ‖G.toEuclideanLin x‖)| ≤
        η * X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) := by
    refine sup'_sub_sup'_abs_le X hX_ne _ _ fun x hx ↦ ?_
    exact (hpt_x G x).trans
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x' ↦ ‖G.toEuclideanLin x'‖) hx) hη)
  have hI1 := integrable_sup'_sqHam (m := m) X hX_ne Y hY_ne s
  have hI2 := integrable_sup'_sqNorm (m := m) X hX_ne s
  have hI3 := integrable_sup'_sqNorm (m := m) X hX_ne 1
  have hI3_pos : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      η * X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖))
      (TauCeti.Probability.stdGaussianMatrix m n) := by
    simpa only [one_mul] using hI3.const_mul η
  have hint_abs :
      |∫ G : Matrix (Fin m) (Fin n) ℝ,
          X.sup' hX_ne (fun x ↦ s * Y.sup' hY_ne (fun y ↦ hopfieldSqHam G x y)) -
            X.sup' hX_ne (fun x ↦ s * ‖G.toEuclideanLin x‖)
          ∂(TauCeti.Probability.stdGaussianMatrix m n)| ≤
        ∫ G : Matrix (Fin m) (Fin n) ℝ,
          η * X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖)
          ∂(TauCeti.Probability.stdGaussianMatrix m n) :=
    (abs_integral_le_integral_abs).trans (integral_mono (hI1.sub hI2).abs hI3_pos hpt)
  rw [integral_sub hI1 hI2, integral_const_mul] at hint_abs
  have hdiv := div_le_div_of_nonneg_right hint_abs hsqrt_pos.le
  rw [← abs_of_pos hsqrt_pos, ← abs_div, sub_div, abs_of_pos hsqrt_pos] at hdiv
  refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
  · rfl
  · rw [hopfieldSqGroundEnergyN_pos_eq, mul_div_assoc]

/-- **Free-to-ground sphere approximation (`eq:partfun`–`eq:limlogpartfunsqrt`)**: for any
`m, n ≥ 1`, finite nonempty `X`, `s ∈ {1, -1}`, and `ε > 0`, there is a finite nonempty net
`Y ⊆ Metric.sphere 0 1` whose zero-temperature free energy `hopfieldSqFreeEnergyN X Y s β` lies
within `ε` of `hopfieldSqGroundEnergyN X hX_ne s` for all sufficiently large `β`. -/
theorem exists_sphereNet_hopfieldSqFreeEnergyN_approx {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Finset (EuclideanSpace ℝ (Fin m)), Y.Nonempty ∧ (∀ y ∈ Y, ‖y‖ = 1) ∧
      ∀ᶠ β in atTop,
        |hopfieldSqFreeEnergyN X Y s β - hopfieldSqGroundEnergyN (m := m) X hX_ne s| < ε := by
  have hg_nn : 0 ≤ hopfieldSqGroundEnergyN (m := m) X hX_ne 1 := by
    rw [hopfieldSqGroundEnergyN_pos_eq]
    refine div_nonneg (integral_nonneg fun G ↦ ?_) (Real.sqrt_nonneg _)
    have ⟨x, hx⟩ := hX_ne
    exact le_trans (norm_nonneg _) (Finset.le_sup' (fun x' ↦ ‖G.toEuclideanLin x'‖) hx)
  set η : ℝ := (ε / 2) / (hopfieldSqGroundEnergyN (m := m) X hX_ne 1 + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by linarith)
  obtain ⟨Y, hY_ne, hY_sph, hnet⟩ := exists_sphere_eps_net hm hη
  have hdisc := hopfieldSqDiscreteGroundEnergyN_sub_sphere_abs_le hn X hX_ne Y hY_ne hY_sph
    hη.le hs (fun y₀ hy₀ ↦ let ⟨y, hy, hlt⟩ := hnet y₀ hy₀; ⟨y, hy, hlt.le⟩)
  have hdisc_lt : |hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s -
      hopfieldSqGroundEnergyN (m := m) X hX_ne s| < ε / 2 := by
    have hdenom : 0 < hopfieldSqGroundEnergyN (m := m) X hX_ne 1 + 1 := by linarith
    calc |hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s -
            hopfieldSqGroundEnergyN (m := m) X hX_ne s|
        ≤ η * hopfieldSqGroundEnergyN (m := m) X hX_ne 1 := hdisc
      _ < η * (hopfieldSqGroundEnergyN (m := m) X hX_ne 1 + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hη
      _ = ε / 2 := div_mul_cancel₀ _ hdenom.ne'
  have htend := tendsto_hopfieldSqFreeEnergyN_atTop (m := m) hn X hX_ne Y hY_ne hs
  have hbeta := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
  refine ⟨Y, hY_ne, hY_sph, ?_⟩
  filter_upwards [Filter.eventually_atTop.mpr hbeta] with β hβ
  have htri : |hopfieldSqFreeEnergyN X Y s β - hopfieldSqGroundEnergyN (m := m) X hX_ne s| ≤
      |hopfieldSqFreeEnergyN X Y s β - hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s| +
        |hopfieldSqDiscreteGroundEnergyN X hX_ne Y hY_ne s -
          hopfieldSqGroundEnergyN (m := m) X hX_ne s| :=
    abs_sub_le _ _ _
  rw [Real.dist_eq] at hβ
  linarith

private def toMatEucl {m n : ℕ} (u : EuclideanSpace ℝ (Fin m × Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u (i, j)

private lemma norm_toEuclideanLin_le_toEuclidean {m n : ℕ}
    (u : EuclideanSpace ℝ (Fin m × Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    ‖(toMatEucl u).toEuclideanLin x‖ ≤ ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg u)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (toMatEucl u).toEuclideanLin x i = ∑ j : Fin n, u (i, j) * x j := by
    simp [toMatEucl, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hrow, Real.norm_eq_abs, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n ↦ u (i, j)) (fun j ↦ x j)
  have hx_sq : ∑ j : Fin n, x j ^ 2 ≤ 1 := by
    have hnorm_sq : ∑ j : Fin n, x j ^ 2 = ‖x‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
    nlinarith [norm_nonneg x]
  refine hcs.trans (le_trans (mul_le_mul_of_nonneg_left hx_sq
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_)
  simp [Real.norm_eq_abs]

private lemma sup'_sq_eq_of_nonneg {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (S.sup' hS f) ^ 2 = S.sup' hS (fun x ↦ (f x) ^ 2) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hS f
    rw [hx₀_eq]
    exact Finset.le_sup' (fun x ↦ (f x) ^ 2) hx₀
  · refine Finset.sup'_le hS _ fun x hx ↦ ?_
    exact pow_le_pow_left₀ (hf x hx) (Finset.le_sup' f hx) 2

private lemma inf'_sq_eq_of_nonneg {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (S.inf' hS f) ^ 2 = S.inf' hS (fun x ↦ (f x) ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hS _ fun x hx ↦ ?_
    have hinf_nn : 0 ≤ S.inf' hS f := Finset.le_inf' hS _ hf
    exact pow_le_pow_left₀ hinf_nn (Finset.inf'_le f hx) 2
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hS f
    rw [hx₀_eq]
    exact Finset.inf'_le (fun x ↦ (f x) ^ 2) hx₀

private lemma inf'_eq_neg_sup'_neg {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ) :
    S.inf' hS f = -(S.sup' hS (fun x ↦ -f x)) := by
  refine le_antisymm ?_ ?_
  · rw [le_neg]; refine Finset.sup'_le hS _ fun x hx ↦ neg_le_neg (Finset.inf'_le f hx)
  · refine Finset.le_inf' hS _ fun x hx ↦ ?_
    rw [neg_le]; exact Finset.le_sup' (fun x' ↦ -f x') hx

private lemma inf'_sub_inf'_abs_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℝ) {b : ℝ} (hfg : ∀ x ∈ S, |f x - g x| ≤ b) :
    |S.inf' hS f - S.inf' hS g| ≤ b := by
  rw [inf'_eq_neg_sup'_neg S hS f, inf'_eq_neg_sup'_neg S hS g]
  have hneg : |S.sup' hS (fun x ↦ -f x) - S.sup' hS (fun x ↦ -g x)| ≤ b :=
    sup'_sub_sup'_abs_le S hS _ _ fun x hx ↦ by
      rw [show -f x - -g x = -(f x - g x) by ring, abs_neg]; exact hfg x hx
  rwa [show -S.sup' hS (fun x ↦ -f x) - -S.sup' hS (fun x ↦ -g x) =
      -(S.sup' hS (fun x ↦ -f x) - S.sup' hS (fun x ↦ -g x)) by ring, abs_neg]

/-- **Standard-to-square-root Gaussian concentration** (`hopflrdt.tex:957, 2160`): for `n ≥ 1`,
`s ∈ {1, -1}`, and any finite nonempty `X` contained in the unit ball `‖x‖ ≤ 1`,
`0 ≤ s * hopfieldGroundEnergyN X hX_ne s m - (hopfieldSqGroundEnergyN X hX_ne s) ^ 2 ≤ 1 / n`. -/
theorem hopfieldGroundEnergyN_sub_sqGroundEnergyN_sq_bounds {m n : ℕ} (hn : 0 < n)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty)
    (hX : ∀ x ∈ X, ‖x‖ ≤ 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    0 ≤ s * hopfieldGroundEnergyN X hX_ne s m -
        (hopfieldSqGroundEnergyN (m := m) X hX_ne s) ^ 2 ∧
      s * hopfieldGroundEnergyN X hX_ne s m -
        (hopfieldSqGroundEnergyN (m := m) X hX_ne s) ^ 2 ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μE : Measure (EuclideanSpace ℝ (Fin m × Fin n)) :=
    stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))
  let F : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := fun u ↦
    if s = 1 then X.sup' hX_ne (fun x ↦ ‖(toMatEucl u).toEuclideanLin x‖)
    else X.inf' hX_ne (fun x ↦ ‖(toMatEucl u).toEuclideanLin x‖)
  have hF_lip : LipschitzWith 1 F := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    have hpt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ X) :
        |‖(toMatEucl u).toEuclideanLin x‖ - ‖(toMatEucl v).toEuclideanLin x‖| ≤ dist u v := by
      have hsub : (toMatEucl u).toEuclideanLin x - (toMatEucl v).toEuclideanLin x =
          (toMatEucl (u - v)).toEuclideanLin x := by
        ext i; simp [toMatEucl, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Finset.sum_sub_distrib, sub_mul]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [hsub, dist_eq_norm]
      exact norm_toEuclideanLin_le_toEuclidean (u - v) (hX x hx)
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    dsimp only [F]
    split_ifs
    · exact sup'_sub_sup'_abs_le X hX_ne _ _ hpt
    · exact inf'_sub_inf'_abs_le X hX_ne _ _ hpt
  have hF0 : F 0 = 0 := by
    have h0 (x : EuclideanSpace ℝ (Fin n)) :
        ‖(toMatEucl (0 : EuclideanSpace ℝ (Fin m × Fin n))).toEuclideanLin x‖ = 0 := by
      have hmat : toMatEucl (0 : EuclideanSpace ℝ (Fin m × Fin n)) = 0 := by
        ext i j; simp [toMatEucl]
      rw [hmat]; simp
    dsimp only [F]
    split_ifs
    · have ⟨x₀, hx₀⟩ := hX_ne
      exact le_antisymm (Finset.sup'_le hX_ne _ fun x _ ↦ (h0 x).le)
        (le_trans (h0 x₀).ge (Finset.le_sup' (fun x ↦ ‖(toMatEucl 0).toEuclideanLin x‖) hx₀))
    · have ⟨x₀, hx₀⟩ := hX_ne
      exact le_antisymm (le_trans (Finset.inf'_le _ hx₀) (h0 x₀).le)
        (Finset.le_inf' hX_ne _ fun x _ ↦ (h0 x).ge)
  have hMemLp : MemLp F 2 μE :=
    hF_lip.comp_memLp hF0 (ProbabilityTheory.IsGaussian.memLp_two_id)
  have hVar_le : variance F μE ≤ 1 := by
    have hp := (TauCeti.Probability.poincareInequality_stdGaussian
      (E := EuclideanSpace ℝ (Fin m × Fin n))).variance_le_of_lipschitzWith zero_le_one hF_lip
      hMemLp
    simpa using hp
  have hVar_nn : 0 ≤ variance F μE := ProbabilityTheory.variance_nonneg F μE
  have hVar_eq : variance F μE = (∫ u, F u ^ 2 ∂μE) - (∫ u, F u ∂μE) ^ 2 :=
    ProbabilityTheory.variance_eq_sub hMemLp
  let toEucl : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ G p.1 p.2
  have hmp : MeasurePreserving toEucl (TauCeti.Probability.stdGaussianMatrix m n) μE :=
    TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix m n
  have htoMat (G : Matrix (Fin m) (Fin n) ℝ) : toMatEucl (toEucl G) = G := by
    ext i j; rfl
  have hI1 : ∫ u, F u ∂μE = ∫ G : Matrix (Fin m) (Fin n) ℝ, F (toEucl G)
      ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
    rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hF_lip.continuous.aestronglyMeasurable]
  have hI2 : ∫ u, F u ^ 2 ∂μE = ∫ G : Matrix (Fin m) (Fin n) ℝ, F (toEucl G) ^ 2
      ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
    have hc : Continuous (fun u ↦ F u ^ 2) := hF_lip.continuous.pow 2
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
  have hpow_eq (G : Matrix (Fin m) (Fin n) ℝ) :
      F (toEucl G) ^ 2 = s * X.sup' hX_ne (fun x ↦ s * hopfieldHam G x) := by
    dsimp only [F]; rw [htoMat]
    rcases hs with rfl | rfl
    · simp only [↓reduceIte, one_mul]
      rw [sup'_sq_eq_of_nonneg X hX_ne _ fun _ _ ↦ norm_nonneg _]
      congr 1; ext x; rw [hopfieldHam_eq_norm_sq]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hne, ↓reduceIte]
      rw [inf'_sq_eq_of_nonneg X hX_ne _ fun _ _ ↦ norm_nonneg _, inf'_eq_neg_sup'_neg]
      have hid : (fun x : EuclideanSpace ℝ (Fin n) ↦ -(‖G.toEuclideanLin x‖ ^ 2)) =
          fun x ↦ (-1 : ℝ) * hopfieldHam G x := by
        ext x; rw [hopfieldHam_eq_norm_sq]; ring
      rw [hid]; ring
  have hmean_sq : ((∫ u, F u ∂μE) ^ 2) / (n : ℝ) =
      (hopfieldSqGroundEnergyN (m := m) X hX_ne s) ^ 2 := by
    rw [hI1]
    rcases hs with rfl | rfl
    · have hid (G : Matrix (Fin m) (Fin n) ℝ) : F (toEucl G) =
          X.sup' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) := by
        dsimp only [F]; rw [htoMat]; simp only [↓reduceIte]
      simp_rw [hid]
      rw [hopfieldSqGroundEnergyN_pos_eq, div_pow, Real.sq_sqrt hn_pos.le]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have hid (G : Matrix (Fin m) (Fin n) ℝ) : F (toEucl G) =
          X.inf' hX_ne (fun x ↦ ‖G.toEuclideanLin x‖) := by
        dsimp only [F]; rw [htoMat]; simp only [hne, ↓reduceIte]
      simp_rw [hid]
      rw [← neg_sq (hopfieldSqGroundEnergyN (m := m) X hX_ne (-1)), hopfieldSqGroundEnergyN_neg_eq,
        div_pow, Real.sq_sqrt hn_pos.le]
  have hsec : (∫ u, F u ^ 2 ∂μE) / (n : ℝ) = s * hopfieldGroundEnergyN X hX_ne s m := by
    rw [hI2]
    simp_rw [hpow_eq, integral_const_mul, hopfieldGroundEnergyN]
    ring
  have hdiff_eq : variance F μE / (n : ℝ) =
      s * hopfieldGroundEnergyN X hX_ne s m -
        (hopfieldSqGroundEnergyN (m := m) X hX_ne s) ^ 2 := by
    rw [hVar_eq, sub_div, hsec, hmean_sq]
  rw [← hdiff_eq]
  exact ⟨div_nonneg hVar_nn hn_pos.le, div_le_div_of_nonneg_right hVar_le hn_pos.le⟩

/-- Asymptotic convergence `s * f_n^±(∞) - (f_{sq,n}^±(∞))^2 → 0` as `n → ∞` for unit-ball
spin sets (`hopflrdt.tex:957, 2160`). -/
theorem tendsto_sub_hopfieldGroundEnergyN_sq_zero {m : ℕ → ℕ}
    {X : ∀ n, Finset (EuclideanSpace ℝ (Fin n))} (hX_ne : ∀ n, (X n).Nonempty)
    (hX : ∀ n, ∀ x ∈ X n, ‖x‖ ≤ 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun n ↦ s * hopfieldGroundEnergyN (X n) (hX_ne n) s (m n) -
        (hopfieldSqGroundEnergyN (m := m n) (X n) (hX_ne n) s) ^ 2)
      atTop (𝓝 0) := by
  have hlo : ∀ᶠ n in atTop,
      (0 : ℝ) ≤ s * hopfieldGroundEnergyN (X n) (hX_ne n) s (m n) -
        (hopfieldSqGroundEnergyN (m := m n) (X n) (hX_ne n) s) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hopfieldGroundEnergyN_sub_sqGroundEnergyN_sq_bounds hn (X n) (hX_ne n) (hX n) hs).1
  have hhi : ∀ᶠ n in atTop,
      s * hopfieldGroundEnergyN (X n) (hX_ne n) s (m n) -
        (hopfieldSqGroundEnergyN (m := m n) (X n) (hX_ne n) s) ^ 2 ≤ 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hopfieldGroundEnergyN_sub_sqGroundEnergyN_sq_bounds hn (X n) (hX_ne n) (hX n) hs).2
  have hlim_hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

end Papers.arxiv_2312_00071
