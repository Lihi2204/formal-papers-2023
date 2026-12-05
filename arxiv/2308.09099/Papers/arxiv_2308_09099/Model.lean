module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099,
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multi-Species Sherrington–Kirkpatrick Model and TAP Fixed-Point Equations

Formalization of the multi-species Sherrington–Kirkpatrick (MSK) spin glass model, its species
partition, Hamiltonian, partition function, free energy, Gibbs expectation, species-wise overlap
vector, critical inverse temperature $\beta_c$ (`βc_nonneg`, `βc_pos`), high-temperature threshold
$\beta_0$ (`β₀_nonneg`), contraction existence and uniqueness of the TAP fixed-point equation, the
single-spin cavity identity (`βMinus_def`), the Onsager correction expansion, and canonical convex
and non-convex (bipartite) examples from Wu (`arXiv:2308.09099`, Section 1 and Section 2.1).
-/

@[expose] public section

namespace Papers.arxiv_2308_09099

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

section MSKParametersAndHamiltonian

/-- Asymptotic species-weight condition for an $m$-species MSK model ($m \ge 2$):
every species weight $\lambda_s$ lies strictly in $(0, 1)$ and $\sum_{s} \lambda_s = 1$. -/
def IsSpeciesWeights {m : ℕ} (lam : Fin m → ℝ) : Prop :=
  2 ≤ m ∧ (∀ s : Fin m, 0 < lam s ∧ lam s < 1) ∧ ∑ s : Fin m, lam s = 1

/-- Definitional unfolding of `IsSpeciesWeights`. -/
theorem isSpeciesWeights_def {m : ℕ} (lam : Fin m → ℝ) :
    IsSpeciesWeights lam =
      (2 ≤ m ∧ (∀ s : Fin m, 0 < lam s ∧ lam s < 1) ∧ ∑ s : Fin m, lam s = 1) := rfl

/-- Characterization of `IsSpeciesWeights`. -/
@[simp] theorem isSpeciesWeights_iff {m : ℕ} {lam : Fin m → ℝ} :
    IsSpeciesWeights lam ↔
      2 ≤ m ∧ (∀ s : Fin m, 0 < lam s ∧ lam s < 1) ∧ ∑ s : Fin m, lam s = 1 := Iff.rfl

/-- Diagonal matrix $\Lambda = \mathrm{diag}(\lambda_1, \dots, \lambda_m)$ of species weights. -/
def speciesWeightMatrix {m : ℕ} (lam : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal lam

/-- Definitional unfolding of `speciesWeightMatrix`. -/
theorem speciesWeightMatrix_def {m : ℕ} (lam : Fin m → ℝ) :
    speciesWeightMatrix lam = Matrix.diagonal lam := rfl

/-- Coordinate evaluation of `speciesWeightMatrix`. -/
@[simp] theorem speciesWeightMatrix_apply {m : ℕ} (lam : Fin m → ℝ) (s t : Fin m) :
    speciesWeightMatrix lam s t = if s = t then lam s else 0 :=
  Matrix.diagonal_apply lam s t

/-- Index block $I_s = \{i \in \mathrm{Fin}\, N : \mathrm{species}(i) = s\}$ of spins of species
$s$. -/
def speciesSet {N m : ℕ} (species : Fin N → Fin m) (s : Fin m) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ species i = s

/-- Definitional unfolding of `speciesSet`. -/
theorem speciesSet_def {N m : ℕ} (species : Fin N → Fin m) (s : Fin m) :
    speciesSet species s = Finset.univ.filter fun i ↦ species i = s := rfl

/-- Membership characterization for `speciesSet`. -/
@[simp] theorem mem_speciesSet_iff {N m : ℕ} {species : Fin N → Fin m} {s : Fin m} {i : Fin N} :
    i ∈ speciesSet species s ↔ species i = s := by simp [speciesSet_def]

/-- Distinct species blocks $I_s$ and $I_t$ ($s \ne t$) are disjoint. -/
theorem speciesSet_disjoint {N m : ℕ} (species : Fin N → Fin m) {s t : Fin m} (hst : s ≠ t) :
    Disjoint (speciesSet species s) (speciesSet species t) := by
  rw [Finset.disjoint_left]
  intro i his hit
  exact hst ((mem_speciesSet_iff.mp his).symm.trans (mem_speciesSet_iff.mp hit))

/-- The species blocks $I_s$ partition $\mathrm{Fin}\, N$. -/
theorem biUnion_speciesSet {N m : ℕ} (species : Fin N → Fin m) :
    Finset.univ.biUnion (speciesSet species) = Finset.univ := by ext i; simp

/-- The cardinalities of the species blocks sum to $N$. -/
theorem sum_card_speciesSet {N m : ℕ} (species : Fin N → Fin m) :
    ∑ s : Fin m, (speciesSet species s).card = N := by
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (speciesSet species) := fun _ _ _ _ hst ↦ speciesSet_disjoint species hst
  have hcard := Finset.card_biUnion hdisj
  rw [biUnion_speciesSet, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Empirical fraction $\lambda_{s, N} = |I_s| / N$ of spins belonging to species $s$. -/
noncomputable def lamN (N : ℕ) {m : ℕ} (species : Fin N → Fin m) (s : Fin m) : ℝ :=
  ((speciesSet species s).card : ℝ) / (N : ℝ)

/-- Definitional unfolding of `lamN`. -/
theorem lamN_def (N : ℕ) {m : ℕ} (species : Fin N → Fin m) (s : Fin m) :
    lamN N species s = ((speciesSet species s).card : ℝ) / (N : ℝ) := rfl

/-- Every empirical species fraction $\lambda_{s, N}$ is nonnegative. -/
theorem lamN_nonneg (N : ℕ) {m : ℕ} (species : Fin N → Fin m) (s : Fin m) :
    0 ≤ lamN N species s := by rw [lamN_def]; positivity

/-- Every empirical species fraction $\lambda_{s, N}$ is at most $1$. -/
theorem lamN_le_one (N : ℕ) {m : ℕ} (species : Fin N → Fin m) (s : Fin m) :
    lamN N species s ≤ 1 := by
  rw [lamN_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hle : ((speciesSet species s).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (speciesSet species s).card_le_univ.trans_eq (Fintype.card_fin N)
    exact (div_le_one (by positivity)).mpr hle

/-- For $N > 0$, the empirical species fractions $\lambda_{s, N}$ sum to $1$. -/
theorem sum_lamN_eq_one {N : ℕ} (hN : 0 < N) {m : ℕ} (species : Fin N → Fin m) :
    ∑ s : Fin m, lamN N species s = 1 := by
  simp only [lamN_def, ← Finset.sum_div]
  have hsum : ∑ s : Fin m, ((speciesSet species s).card : ℝ) = (N : ℝ) := by
    exact_mod_cast sum_card_speciesSet species
  rw [hsum, div_self (by positivity)]

/-- Symmetrized MSK interaction matrix $J_{i, j}$ built from inverse temperature $\beta$, system
size $N$, and upper-triangular disorder couplings $g_{i, j}$ ($i < j$). -/
noncomputable def mskCoupling (β : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i < j then (β / Real.sqrt N) * g i j
    else if j < i then (β / Real.sqrt N) * g j i
    else 0

/-- Definitional unfolding of `mskCoupling`. -/
theorem mskCoupling_def (β : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    mskCoupling β N g = Matrix.of fun i j ↦
      if i < j then (β / Real.sqrt N) * g i j
      else if j < i then (β / Real.sqrt N) * g j i
      else 0 := rfl

/-- Entrywise evaluation of `mskCoupling`. -/
@[simp] theorem mskCoupling_apply (β : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) (i j : Fin N) :
    mskCoupling β N g i j =
      if i < j then (β / Real.sqrt N) * g i j
      else if j < i then (β / Real.sqrt N) * g j i
      else 0 := rfl

/-- The MSK coupling matrix is symmetric. -/
theorem mskCoupling_isSymm (β : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    (mskCoupling β N g).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, mskCoupling_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, lt_asymm hij]
  · simp
  · simp [hji, lt_asymm hji]

/-- Diagonal entries of `mskCoupling` vanish. -/
theorem mskCoupling_diag (β : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) (i : Fin N) :
    mskCoupling β N g i i = 0 := by simp [mskCoupling_apply]

/-- Negated Ising Hamiltonian under `mskCoupling` matches the MSK Hamiltonian
$H_N(\boldsymbol{\sigma}) = \frac{\beta}{\sqrt{N}} \sum_{i < j} g_{i,j} \sigma_i \sigma_j +
h \sum_i \sigma_i$. -/
theorem neg_isingHamiltonian_mskCoupling (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) :
    -isingHamiltonian (mskCoupling β N g) (fun _ ↦ h) σ =
      (β / Real.sqrt N) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          g i j * isingSpin (σ i) * isingSpin (σ j) +
      h * ∑ i : Fin N, isingSpin (σ i) := by
  rw [isingHamiltonian_def]
  have hsplit : (∑ i : Fin N, ∑ j : Fin N,
      mskCoupling β N g i j * isingSpin (σ i) * isingSpin (σ j)) =
      2 * ((β / Real.sqrt N) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          g i j * isingSpin (σ i) * isingSpin (σ j)) := by
    have hterm : ∀ i j : Fin N,
        mskCoupling β N g i j * isingSpin (σ i) * isingSpin (σ j) =
          (if i < j then (β / Real.sqrt N) * (g i j * isingSpin (σ i) * isingSpin (σ j)) else 0) +
          (if j < i then
            (β / Real.sqrt N) * (g j i * isingSpin (σ j) * isingSpin (σ i)) else 0) := by
      intro i j; simp only [mskCoupling_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, lt_asymm hij]; ring
      · simp
      · simp [hji, lt_asymm hji]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin N, ∑ j : Fin N,
        if j < i then (β / Real.sqrt N) * (g j i * isingSpin (σ j) * isingSpin (σ i)) else 0) =
        ∑ i : Fin N, ∑ j : Fin N,
          if i < j then (β / Real.sqrt N) * (g i j * isingSpin (σ i) * isingSpin (σ j)) else 0 :=
      Finset.sum_comm
    rw [hswap, ← two_mul]; congr 1
    simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hsplit, ← Finset.mul_sum]; ring

end MSKParametersAndHamiltonian

section GibbsOverlapsAndCriticalTemperature

/-- Finite-volume MSK partition function $Z_N(\beta, h)$. -/
noncomputable def mskPartition (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) : ℝ :=
  isingPartition 1 (mskCoupling β N g) (fun _ ↦ h)

/-- Definitional unfolding of `mskPartition`. -/
theorem mskPartition_def (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    mskPartition β h N g = isingPartition 1 (mskCoupling β N g) (fun _ ↦ h) := rfl

/-- The MSK partition function is strictly positive. -/
theorem mskPartition_pos (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    0 < mskPartition β h N g := isingPartition_pos 1 (mskCoupling β N g) (fun _ ↦ h)

/-- Finite-volume MSK free energy $F_N(\beta, h) = \frac{1}{N} \log Z_N(\beta, h)$. -/
noncomputable def mskFreeEnergy (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * isingPressure 1 (mskCoupling β N g) (fun _ ↦ h)

/-- Definitional unfolding of `mskFreeEnergy`. -/
theorem mskFreeEnergy_def (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    mskFreeEnergy β h N g =
      (1 / (N : ℝ)) * isingPressure 1 (mskCoupling β N g) (fun _ ↦ h) := rfl

/-- Explicit logarithmic expression for `mskFreeEnergy`. -/
theorem mskFreeEnergy_eq_log_div (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    mskFreeEnergy β h N g = Real.log (mskPartition β h N g) / (N : ℝ) := by
  rw [mskFreeEnergy_def, isingPressure_def, mskPartition_def]; ring

/-- Finite-volume MSK Gibbs probability measure $G_N$ on `Fin N → Bool`. -/
noncomputable def mskGibbsMeasure (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    Measure (Fin N → Bool) :=
  isingGibbsMeasure 1 (mskCoupling β N g) (fun _ ↦ h)

/-- Definitional unfolding of `mskGibbsMeasure`. -/
theorem mskGibbsMeasure_def (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) :
    mskGibbsMeasure β h N g = isingGibbsMeasure 1 (mskCoupling β N g) (fun _ ↦ h) := rfl

/-- Finite-volume MSK Gibbs expectation $\langle f \rangle$ of an observable $f$. -/
noncomputable def mskExpect (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ)
    (f : (Fin N → Bool) → ℝ) : ℝ :=
  isingExpect 1 (mskCoupling β N g) (fun _ ↦ h) f

/-- Definitional unfolding of `mskExpect`. -/
theorem mskExpect_def (β h : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ)
    (f : (Fin N → Bool) → ℝ) :
    mskExpect β h N g f = isingExpect 1 (mskCoupling β N g) (fun _ ↦ h) f := rfl

/-- Species-restricted overlap
$R_{12}^{(s)} = \frac{1}{|I_s|} \sum_{i \in I_s} \sigma_i^1 \sigma_i^2$
between two configurations $\sigma_1, \sigma_2$. -/
noncomputable def speciesOverlap {N m : ℕ} (species : Fin N → Fin m)
    (σ₁ σ₂ : Fin N → Bool) (s : Fin m) : ℝ :=
  (1 / ((speciesSet species s).card : ℝ)) *
    ∑ i ∈ speciesSet species s, isingSpin (σ₁ i) * isingSpin (σ₂ i)

/-- Definitional unfolding of `speciesOverlap`. -/
theorem speciesOverlap_def {N m : ℕ} (species : Fin N → Fin m)
    (σ₁ σ₂ : Fin N → Bool) (s : Fin m) :
    speciesOverlap species σ₁ σ₂ s =
      (1 / ((speciesSet species s).card : ℝ)) *
        ∑ i ∈ speciesSet species s, isingSpin (σ₁ i) * isingSpin (σ₂ i) := rfl

/-- Symmetry of the species-restricted overlap in the two replicas. -/
theorem speciesOverlap_comm {N m : ℕ} (species : Fin N → Fin m)
    (σ₁ σ₂ : Fin N → Bool) (s : Fin m) :
    speciesOverlap species σ₁ σ₂ s = speciesOverlap species σ₂ σ₁ s := by
  simp only [speciesOverlap_def, mul_comm (isingSpin (σ₁ _))]

/-- Self-overlap on any nonempty species block equals $1$. -/
theorem speciesOverlap_self {N m : ℕ} (species : Fin N → Fin m)
    (σ : Fin N → Bool) {s : Fin m} (hs : (speciesSet species s).Nonempty) :
    speciesOverlap species σ σ s = 1 := by
  rw [speciesOverlap_def]
  have hsum : (∑ i ∈ speciesSet species s, isingSpin (σ i) * isingSpin (σ i)) =
      ((speciesSet species s).card : ℝ) := by
    have h1 : ∀ i : Fin N, isingSpin (σ i) * isingSpin (σ i) = 1 := fun i ↦ by
      cases σ i <;> norm_num
    simp [h1]
  rw [hsum, one_div_mul_cancel (by exact_mod_cast hs.card_pos.ne')]

/-- Every species overlap satisfies $|R_{12}^{(s)}| \le 1$. -/
theorem abs_speciesOverlap_le_one {N m : ℕ} (species : Fin N → Fin m)
    (σ₁ σ₂ : Fin N → Bool) (s : Fin m) :
    |speciesOverlap species σ₁ σ₂ s| ≤ 1 := by
  rw [speciesOverlap_def, abs_mul, abs_of_nonneg (by positivity)]
  rcases eq_or_ne (speciesSet species s).card 0 with hc | hc
  · simp [hc]
  · have hsum : |∑ i ∈ speciesSet species s, isingSpin (σ₁ i) * isingSpin (σ₂ i)| ≤
        ((speciesSet species s).card : ℝ) := by
      calc |∑ i ∈ speciesSet species s, isingSpin (σ₁ i) * isingSpin (σ₂ i)|
          ≤ ∑ i ∈ speciesSet species s, |isingSpin (σ₁ i) * isingSpin (σ₂ i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ((speciesSet species s).card : ℝ) := by simp [abs_mul, abs_isingSpin]
    rw [one_div_mul_eq_div]; exact (div_le_one (by positivity)).mpr hsum

/-- Symmetrized variance matrix $\Lambda^{1/2} \Delta^2 \Lambda^{1/2}$ with entries
$\sqrt{\lambda_s} \, \Delta^2_{s, t} \, \sqrt{\lambda_t}$. -/
noncomputable def symmScaledMatrix {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun s t ↦ Real.sqrt (lam s) * Δ2 s t * Real.sqrt (lam t)

/-- Definitional unfolding of `symmScaledMatrix`. -/
theorem symmScaledMatrix_def {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    symmScaledMatrix Δ2 lam =
      Matrix.of fun s t ↦ Real.sqrt (lam s) * Δ2 s t * Real.sqrt (lam t) := rfl

/-- Coordinate evaluation of `symmScaledMatrix`. -/
@[simp] theorem symmScaledMatrix_apply {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (s t : Fin m) :
    symmScaledMatrix Δ2 lam s t = Real.sqrt (lam s) * Δ2 s t * Real.sqrt (lam t) := rfl

/-- Symmetry of `symmScaledMatrix` when $\Delta^2$ is symmetric. -/
theorem symmScaledMatrix_isSymm {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ : Δ2.IsSymm) (lam : Fin m → ℝ) :
    (symmScaledMatrix Δ2 lam).IsSymm := by
  ext s t; simp only [Matrix.transpose_apply, symmScaledMatrix_apply]
  have hst : Δ2 t s = Δ2 s t := congrFun (congrFun hΔ s) t
  rw [hst]; ring

/-- Hermitian property of the real matrix `symmScaledMatrix` when $\Delta^2$ is symmetric. -/
theorem symmScaledMatrix_isHermitian {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ : Δ2.IsSymm) (lam : Fin m → ℝ) :
    (symmScaledMatrix Δ2 lam).IsHermitian := by
  ext s t; simp only [Matrix.conjTranspose_apply, star_trivial, symmScaledMatrix_apply]
  have hst : Δ2 t s = Δ2 s t := congrFun (congrFun hΔ s) t
  rw [hst]; ring

/-- Spectral radius $\rho(\Delta^2 \Lambda) = \|\Lambda^{1/2} \Delta^2 \Lambda^{1/2}\|_2$. -/
noncomputable def mskSpectralRadius {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) : ℝ :=
  ‖symmScaledMatrix Δ2 lam‖

/-- Definitional unfolding of `mskSpectralRadius`. -/
theorem mskSpectralRadius_def {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    mskSpectralRadius Δ2 lam = ‖symmScaledMatrix Δ2 lam‖ := rfl

/-- `mskSpectralRadius` is nonnegative. -/
theorem mskSpectralRadius_nonneg {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    0 ≤ mskSpectralRadius Δ2 lam := norm_nonneg _

/-- For symmetric $\Delta^2$ and $m \ge 1$, `mskSpectralRadius Δ2 lam` coincides with the Hermitian
spectral radius `IsHermitian.spectralRadius` of $\Lambda^{1/2} \Delta^2 \Lambda^{1/2}$. -/
theorem mskSpectralRadius_eq_hermitian_spectralRadius {m : ℕ} [NeZero m]
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ : Δ2.IsSymm) (lam : Fin m → ℝ) :
    mskSpectralRadius Δ2 lam = (symmScaledMatrix_isHermitian hΔ lam).spectralRadius :=
  ((symmScaledMatrix_isHermitian hΔ lam).spectralRadius_eq_l2_opNorm).symm

private lemma mulVec_mul_diagonal_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (lam w : Fin m → ℝ) (s : Fin m) :
    (A * Matrix.diagonal lam).mulVec w s = ∑ t : Fin m, A s t * (lam t * w t) := by
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

/-- Similarity correspondence of real eigenvalues between $\Lambda^{1/2} \Delta^2 \Lambda^{1/2}$
and $\Delta^2 \Lambda$ when $\lambda_s > 0$. -/
theorem eigenvalue_symmScaledMatrix_iff_mulVec_diagonal {m : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s) (μ : ℝ) :
    (∃ v : Fin m → ℝ, v ≠ 0 ∧ (symmScaledMatrix Δ2 lam).mulVec v = μ • v) ↔
      (∃ w : Fin m → ℝ, w ≠ 0 ∧ (Δ2 * Matrix.diagonal lam).mulVec w = μ • w) := by
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨fun s ↦ (Real.sqrt (lam s))⁻¹ * v s, ?_, ?_⟩
    · intro hw0; apply hv0; ext s
      have hs0 := congrFun hw0 s
      have hne : Real.sqrt (lam s) ≠ 0 := (Real.sqrt_pos.mpr (hlam s)).ne'
      simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero, hne, false_or] at hs0
      exact hs0
    · ext s
      have hvs := congrFun hv s
      simp only [Matrix.mulVec, dotProduct, symmScaledMatrix_apply, Pi.smul_apply,
        smul_eq_mul] at hvs
      rw [mulVec_mul_diagonal_apply]; simp only [Pi.smul_apply, smul_eq_mul]
      have hne : Real.sqrt (lam s) ≠ 0 := (Real.sqrt_pos.mpr (hlam s)).ne'
      have hsum : (∑ t : Fin m, Δ2 s t * (lam t * ((Real.sqrt (lam t))⁻¹ * v t))) =
          ∑ t : Fin m, Δ2 s t * Real.sqrt (lam t) * v t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsqrt : Real.sqrt (lam t) ≠ 0 := (Real.sqrt_pos.mpr (hlam t)).ne'
        have hsq : Real.sqrt (lam t) * Real.sqrt (lam t) = lam t := Real.mul_self_sqrt (hlam t).le
        calc Δ2 s t * (lam t * ((Real.sqrt (lam t))⁻¹ * v t))
            = Δ2 s t * ((Real.sqrt (lam t) * Real.sqrt (lam t)) *
                ((Real.sqrt (lam t))⁻¹ * v t)) := by rw [hsq]
          _ = Δ2 s t * Real.sqrt (lam t) * (Real.sqrt (lam t) * (Real.sqrt (lam t))⁻¹) * v t := by
              ring
          _ = Δ2 s t * Real.sqrt (lam t) * v t := by rw [mul_inv_cancel₀ hsqrt, mul_one]
      rw [hsum]
      have hfactor : (∑ t : Fin m, Real.sqrt (lam s) * Δ2 s t * Real.sqrt (lam t) * v t) =
          Real.sqrt (lam s) * ∑ t : Fin m, Δ2 s t * Real.sqrt (lam t) * v t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hfactor] at hvs
      calc ∑ t : Fin m, Δ2 s t * Real.sqrt (lam t) * v t
          = (Real.sqrt (lam s))⁻¹ * (Real.sqrt (lam s) *
              ∑ t : Fin m, Δ2 s t * Real.sqrt (lam t) * v t) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = μ * ((Real.sqrt (lam s))⁻¹ * v s) := by rw [hvs]; ring
  · rintro ⟨w, hw0, hw⟩
    refine ⟨fun s ↦ Real.sqrt (lam s) * w s, ?_, ?_⟩
    · intro hv0; apply hw0; ext s
      have hs0 := congrFun hv0 s
      have hne : Real.sqrt (lam s) ≠ 0 := (Real.sqrt_pos.mpr (hlam s)).ne'
      simp only [Pi.zero_apply, mul_eq_zero, hne, false_or] at hs0
      exact hs0
    · ext s
      have hws := congrFun hw s
      rw [mulVec_mul_diagonal_apply] at hws
      simp only [Matrix.mulVec, dotProduct, symmScaledMatrix_apply, Pi.smul_apply,
        smul_eq_mul] at hws ⊢
      have hsum : (∑ t : Fin m, Real.sqrt (lam s) * Δ2 s t * Real.sqrt (lam t) *
          (Real.sqrt (lam t) * w t)) =
          Real.sqrt (lam s) * ∑ t : Fin m, Δ2 s t * (lam t * w t) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsq : Real.sqrt (lam t) * Real.sqrt (lam t) = lam t := Real.mul_self_sqrt (hlam t).le
        calc Real.sqrt (lam s) * Δ2 s t * Real.sqrt (lam t) * (Real.sqrt (lam t) * w t)
            = Real.sqrt (lam s) * (Δ2 s t * ((Real.sqrt (lam t) * Real.sqrt (lam t)) * w t)) := by
              ring
          _ = Real.sqrt (lam s) * (Δ2 s t * (lam t * w t)) := by rw [hsq]
      rw [hsum, hws]; ring

/-- If $\Delta^2$ has at least one nonzero entry and $\lambda_s > 0$ for all $s$, then
`mskSpectralRadius Δ2 lam > 0`. -/
theorem mskSpectralRadius_pos {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s) (hΔ : ∃ s t, Δ2 s t ≠ 0) :
    0 < mskSpectralRadius Δ2 lam := by
  rw [mskSpectralRadius_def, norm_pos_iff]
  rcases hΔ with ⟨s, t, hst⟩
  intro hzero
  have hentry := congrFun (congrFun hzero s) t
  simp only [symmScaledMatrix_apply, Matrix.zero_apply, mul_eq_zero] at hentry
  have hs : Real.sqrt (lam s) ≠ 0 := (Real.sqrt_pos.mpr (hlam s)).ne'
  have ht : Real.sqrt (lam t) ≠ 0 := (Real.sqrt_pos.mpr (hlam t)).ne'
  rcases hentry with (h1 | h2) | h3
  · exact hs h1
  · exact hst h2
  · exact ht h3

/-- Critical inverse temperature $\beta_c := \rho(\Delta^2 \Lambda)^{-1/2}$. -/
noncomputable def βc {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) : ℝ :=
  (Real.sqrt (mskSpectralRadius Δ2 lam))⁻¹

/-- Definitional unfolding of `βc`. -/
theorem βc_def {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    βc Δ2 lam = (Real.sqrt (mskSpectralRadius Δ2 lam))⁻¹ := rfl

/-- `βc` is nonnegative. -/
theorem βc_nonneg {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    0 ≤ βc Δ2 lam := by rw [βc_def]; positivity

/-- When $\Delta^2 \ne 0$ and $\lambda > 0$, the critical inverse temperature $\beta_c$ is strictly
positive. -/
theorem βc_pos {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s) (hΔ : ∃ s t, Δ2 s t ≠ 0) :
    0 < βc Δ2 lam := by
  rw [βc_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (mskSpectralRadius_pos Δ2 hlam hΔ))

/-- Fundamental relation $\beta_c^2 \rho(\Delta^2 \Lambda) = 1$ when $\rho(\Delta^2 \Lambda) > 0$.
-/
theorem βc_sq_mul_mskSpectralRadius {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hρ : 0 < mskSpectralRadius Δ2 lam) :
    βc Δ2 lam ^ 2 * mskSpectralRadius Δ2 lam = 1 := by
  rw [βc_def, inv_pow, Real.sq_sqrt hρ.le, inv_mul_cancel₀ hρ.ne']

/-- Indefinite variance indicator
$\alpha(\Delta^2) := 1 + \mathbf{1}\{\Delta^2 \text{ indefinite}\}$, equal to $1$ in the convex
(positive semidefinite) case and $2$ in the non-convex (indefinite) case. -/
noncomputable def indefiniteIndicator {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) : ℝ := by
  classical exact if Δ2.PosSemidef then 1 else 2

/-- Definitional unfolding of `indefiniteIndicator`. -/
theorem indefiniteIndicator_def {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) :
    indefiniteIndicator Δ2 = by classical exact if Δ2.PosSemidef then 1 else 2 := rfl

/-- In the convex (positive semidefinite) case, `indefiniteIndicator Δ2 = 1`. -/
theorem indefiniteIndicator_eq_one_of_posSemidef {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ : Δ2.PosSemidef) : indefiniteIndicator Δ2 = 1 := by
  classical simp [indefiniteIndicator_def, hΔ]

/-- In the non-convex (not positive semidefinite) case, `indefiniteIndicator Δ2 = 2`. -/
theorem indefiniteIndicator_eq_two_of_not_posSemidef {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ : ¬ Δ2.PosSemidef) : indefiniteIndicator Δ2 = 2 := by
  classical simp [indefiniteIndicator_def, hΔ]

/-- Lower bound $1 \le \alpha(\Delta^2)$. -/
theorem one_le_indefiniteIndicator {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) :
    1 ≤ indefiniteIndicator Δ2 := by
  classical rw [indefiniteIndicator_def]; split_ifs <;> norm_num

/-- Upper bound $\alpha(\Delta^2) \le 2$. -/
theorem indefiniteIndicator_le_two {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) :
    indefiniteIndicator Δ2 ≤ 2 := by
  classical rw [indefiniteIndicator_def]; split_ifs <;> norm_num

/-- High-temperature threshold $\beta_0 := \beta_c / \sqrt{4 \alpha(\Delta^2)}$. -/
noncomputable def β₀ {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) : ℝ :=
  βc Δ2 lam / Real.sqrt (4 * indefiniteIndicator Δ2)

/-- Definitional unfolding of `β₀`. -/
theorem β₀_def {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    β₀ Δ2 lam = βc Δ2 lam / Real.sqrt (4 * indefiniteIndicator Δ2) := rfl

/-- `β₀` is nonnegative. -/
theorem β₀_nonneg {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    0 ≤ β₀ Δ2 lam := by rw [β₀_def]; exact div_nonneg (βc_nonneg Δ2 lam) (Real.sqrt_nonneg _)

/-- Strict positivity of $\beta_0$ whenever $\Delta^2 \ne 0$ and $\lambda > 0$. -/
theorem β₀_pos {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s) (hΔ : ∃ s t, Δ2 s t ≠ 0) :
    0 < β₀ Δ2 lam := by
  rw [β₀_def]
  have hα : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  exact div_pos (βc_pos Δ2 hlam hΔ) (Real.sqrt_pos.mpr hα)

/-- Since $\alpha(\Delta^2) \ge 1$, $\beta_0 \le \beta_c / 2$. -/
theorem β₀_le_half_βc {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    β₀ Δ2 lam ≤ βc Δ2 lam / 2 := by
  rw [β₀_def]
  have hsqrt : 2 ≤ Real.sqrt (4 * indefiniteIndicator Δ2) := by
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (4 * indefiniteIndicator Δ2) :=
          Real.sqrt_le_sqrt (by linarith [one_le_indefiniteIndicator Δ2])
  exact div_le_div_of_nonneg_left (βc_nonneg Δ2 lam) (by norm_num) hsqrt

/-- In the high-temperature regime $0 \le \beta < \beta_0$, the contraction factor satisfies
$\beta^2 \rho(\Delta^2 \Lambda) < 1 / 4 < 1$. -/
theorem β_sq_mul_mskSpectralRadius_lt_quarter {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam) :
    β ^ 2 * mskSpectralRadius Δ2 lam < 1 / 4 := by
  have hβ₀_pos : 0 < β₀ Δ2 lam := lt_of_le_of_lt hβ0 hβ
  have hβc_pos : 0 < βc Δ2 lam := by linarith [β₀_le_half_βc Δ2 lam]
  have hρ_pos : 0 < mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_pos, Real.sqrt_pos] at hβc_pos; exact hβc_pos
  have hβ_half : β < βc Δ2 lam / 2 := lt_of_lt_of_le hβ (β₀_le_half_βc Δ2 lam)
  have hβ_sq : β ^ 2 < βc Δ2 lam ^ 2 / 4 := by nlinarith [βc_nonneg Δ2 lam]
  calc β ^ 2 * mskSpectralRadius Δ2 lam
      < (βc Δ2 lam ^ 2 / 4) * mskSpectralRadius Δ2 lam :=
        mul_lt_mul_of_pos_right hβ_sq hρ_pos
    _ = (βc Δ2 lam ^ 2 * mskSpectralRadius Δ2 lam) / 4 := by ring
    _ = 1 / 4 := by rw [βc_sq_mul_mskSpectralRadius hρ_pos]

end GibbsOverlapsAndCriticalTemperature

section FixedPointEquation

/-- Single step of the MSK overlap fixed-point map
$T(\mathbf{q})_s = \mathbb{E}_{\eta \sim N(0,1)}
\tanh^2\!\bigl(\beta \eta \sqrt{(\Delta^2 \Lambda \mathbf{q})_s} + h\bigr)$. -/
noncomputable def fpStep {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (β h : ℝ) (q : Fin m → ℝ) (s : Fin m) : ℝ :=
  ∫ η, Real.tanh (β * η * Real.sqrt (Matrix.mulVec (Δ2 * Matrix.diagonal lam) q s) + h) ^ 2
    ∂ProbabilityTheory.gaussianReal 0 1

/-- Definitional unfolding of `fpStep`. -/
theorem fpStep_def {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (β h : ℝ) (q : Fin m → ℝ) (s : Fin m) :
    fpStep Δ2 lam β h q s =
      ∫ η, Real.tanh (β * η * Real.sqrt (Matrix.mulVec (Δ2 * Matrix.diagonal lam) q s) + h) ^ 2
        ∂ProbabilityTheory.gaussianReal 0 1 := rfl

private lemma tanh_sq_le_one (x : ℝ) : Real.tanh x ^ 2 ≤ 1 := by
  have h1 : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := Real.one_sub_tanh_sq x
  have hpos : 0 ≤ 1 / Real.cosh x ^ 2 := by positivity
  linarith

/-- Every coordinate of `fpStep` is nonnegative. -/
theorem fpStep_nonneg {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (β h : ℝ) (q : Fin m → ℝ) (s : Fin m) :
    0 ≤ fpStep Δ2 lam β h q s := integral_nonneg fun _ ↦ sq_nonneg _

/-- Every coordinate of `fpStep` is at most $1$. -/
theorem fpStep_le_one {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (β h : ℝ) (q : Fin m → ℝ) (s : Fin m) :
    fpStep Δ2 lam β h q s ≤ 1 := by
  rw [fpStep_def]
  have hint : Integrable
      (fun η : ℝ ↦
        Real.tanh (β * η * Real.sqrt (Matrix.mulVec (Δ2 * Matrix.diagonal lam) q s) + h) ^ 2)
      (gaussianReal 0 1) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun η ↦ ?_)
    · exact ((Real.continuous_tanh.comp (by fun_prop)).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact tanh_sq_le_one _
  calc ∫ η, Real.tanh (β * η * Real.sqrt (Matrix.mulVec (Δ2 * Matrix.diagonal lam) q s) + h) ^ 2
        ∂gaussianReal 0 1
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
        integral_mono hint (integrable_const 1) fun η ↦ tanh_sq_le_one _
    _ = 1 := by simp

/-- The fixed-point operator `fpStep Δ2 lam β h` maps the hypercube $[0, 1]^m$ into itself. -/
theorem fpStep_mapsTo_Icc {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (β h : ℝ) :
    Set.MapsTo (fpStep Δ2 lam β h) (Set.Icc (0 : Fin m → ℝ) 1) (Set.Icc (0 : Fin m → ℝ) 1) :=
  fun q _ ↦ ⟨fun s ↦ fpStep_nonneg Δ2 lam β h q s, fun s ↦ fpStep_le_one Δ2 lam β h q s⟩

end FixedPointEquation

section CavityIdentity

/-- Cavity inverse temperature $\beta_- := \beta \sqrt{M / (M + 1)}$ for a size-$M$ cavity
system created by removing one spin from a size-$(M + 1)$ MSK system. -/
noncomputable def βMinus (β : ℝ) (M : ℕ) : ℝ :=
  β * Real.sqrt ((M : ℝ) / ((M + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `βMinus`. -/
theorem βMinus_def (β : ℝ) (M : ℕ) :
    βMinus β M = β * Real.sqrt ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) := rfl

/-- When $\beta \ge 0$, $\beta_- \le \beta$. -/
theorem βMinus_le {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) : βMinus β M ≤ β := by
  rw [βMinus_def]
  have hfrac : (M : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_succ M)
  exact mul_le_of_le_one_right hβ (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)

/-- Scaling identity $\beta_- / \sqrt{M} = \beta / \sqrt{M + 1}$ for all $M \ge 1$. -/
theorem βMinus_div_sqrt (β : ℝ) {M : ℕ} (hM : 0 < M) :
    βMinus β M / Real.sqrt M = β / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
  rw [βMinus_def, Real.sqrt_div (Nat.cast_nonneg M)]
  have hne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'
  field_simp [hne]

/-- Restricted disorder matrix $g^{(-i)}$ on `Fin M` obtained by deleting row and column $i$. -/
def cavityCouplingG {M : ℕ} (g : Fin (M + 1) → Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) (k l : Fin M) : ℝ :=
  g (i.succAbove k) (i.succAbove l)

/-- Definitional unfolding of `cavityCouplingG`. -/
theorem cavityCouplingG_def {M : ℕ} (g : Fin (M + 1) → Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) (k l : Fin M) :
    cavityCouplingG g i k l = g (i.succAbove k) (i.succAbove l) := rfl

/-- Cavity Boltzmann tilt $\tilde{\mathcal{E}}_s(\varepsilon, \tau) =
\exp\!\bigl(\varepsilon (\frac{\beta}{\sqrt{M + 1}} \sum_{j \ne i} g_{i,j} \tau_j + h)\bigr)$
for a removed spin $\varepsilon \in \mathrm{Bool}$ at site $i$. -/
noncomputable def cavityFieldWeight (β h : ℝ) (M : ℕ) (g : Fin (M + 1) → Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) (ε : Bool) (τ : Fin M → Bool) : ℝ :=
  Real.exp (isingSpin ε *
    ((β / Real.sqrt ((M + 1 : ℕ) : ℝ)) *
      ∑ k : Fin M,
        (if i < i.succAbove k then g i (i.succAbove k) else g (i.succAbove k) i) *
          isingSpin (τ k) + h))

/-- Definitional unfolding of `cavityFieldWeight`. -/
theorem cavityFieldWeight_def (β h : ℝ) (M : ℕ) (g : Fin (M + 1) → Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) (ε : Bool) (τ : Fin M → Bool) :
    cavityFieldWeight β h M g i ε τ =
      Real.exp (isingSpin ε *
        ((β / Real.sqrt ((M + 1 : ℕ) : ℝ)) *
          ∑ k : Fin M,
            (if i < i.succAbove k then g i (i.succAbove k) else g (i.succAbove k) i) *
              isingSpin (τ k) + h)) := rfl

/-- When the disorder array $g$ is symmetric, `cavityFieldWeight` uses $g_{i, j}$ directly for
all $j \ne i$. -/
theorem cavityFieldWeight_eq_of_isSymm (β h : ℝ) (M : ℕ)
    {g : Fin (M + 1) → Fin (M + 1) → ℝ} (hg : ∀ a b, g a b = g b a)
    (i : Fin (M + 1)) (ε : Bool) (τ : Fin M → Bool) :
    cavityFieldWeight β h M g i ε τ =
      Real.exp (isingSpin ε *
        ((β / Real.sqrt ((M + 1 : ℕ) : ℝ)) *
          ∑ k : Fin M, g i (i.succAbove k) * isingSpin (τ k) + h)) := by
  rw [cavityFieldWeight_def]
  congr 1; congr 1; congr 1; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [hg]

/-- Uniform average $\mathrm{Av}\, f = \frac{1}{2}(f(\mathrm{true}) + f(\mathrm{false}))$ over the
removed Ising spin $\varepsilon \in \{-1, +1\}$. -/
noncomputable def spinAvg (f : Bool → ℝ) : ℝ := (1 / 2 : ℝ) * (f true + f false)

/-- Definitional unfolding of `spinAvg`. -/
theorem spinAvg_def (f : Bool → ℝ) : spinAvg f = (1 / 2 : ℝ) * (f true + f false) := rfl

private lemma mskCoupling_succAbove (β : ℝ) (M : ℕ) (g : Fin (M + 1) → Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) (k l : Fin M) :
    mskCoupling β (M + 1) g (i.succAbove k) (i.succAbove l) =
      mskCoupling (βMinus β M) M (cavityCouplingG g i) k l := by
  rcases eq_or_ne M 0 with rfl | hM
  · exact Fin.elim0 k
  · simp only [mskCoupling_apply, Fin.succAbove_lt_succAbove_iff, cavityCouplingG_def,
      βMinus_div_sqrt β (Nat.pos_of_ne_zero hM)]

private lemma neg_isingHamiltonian_insertNth (β h : ℝ) (M : ℕ)
    (g : Fin (M + 1) → Fin (M + 1) → ℝ) (i : Fin (M + 1)) (ε : Bool) (τ : Fin M → Bool) :
    -isingHamiltonian (mskCoupling β (M + 1) g) (fun _ ↦ h)
        (@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) =
      -isingHamiltonian (mskCoupling (βMinus β M) M (cavityCouplingG g i)) (fun _ ↦ h) τ +
        isingSpin ε *
          ((β / Real.sqrt ((M + 1 : ℕ) : ℝ)) *
            ∑ k : Fin M,
              (if i < i.succAbove k then g i (i.succAbove k) else g (i.succAbove k) i) *
                isingSpin (τ k) + h) := by
  simp only [isingHamiltonian_def]
  have houter : (∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
      mskCoupling β (M + 1) g a b *
        isingSpin ((@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) a) *
        isingSpin ((@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) b)) =
      (∑ k : Fin M, ∑ l : Fin M,
        mskCoupling (βMinus β M) M (cavityCouplingG g i) k l *
          isingSpin (τ k) * isingSpin (τ l)) +
      2 * (isingSpin ε * ((β / Real.sqrt ((M + 1 : ℕ) : ℝ)) *
        ∑ k : Fin M,
          (if i < i.succAbove k then g i (i.succAbove k) else g (i.succAbove k) i) *
            isingSpin (τ k))) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp_rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, mskCoupling_diag, zero_mul, zero_add]
    have hsymm : ∀ k : Fin M,
        mskCoupling β (M + 1) g (i.succAbove k) i * isingSpin (τ k) * isingSpin ε =
        mskCoupling β (M + 1) g i (i.succAbove k) * isingSpin ε * isingSpin (τ k) := by
      intro k
      have hs := congrFun (congrFun (mskCoupling_isSymm β (M + 1) g) i) (i.succAbove k)
      simp only [Matrix.transpose_apply] at hs; rw [hs]; ring
    simp_rw [hsymm, Finset.sum_add_distrib, mskCoupling_succAbove]
    have hcross : (∑ k : Fin M, mskCoupling β (M + 1) g i (i.succAbove k) *
        isingSpin ε * isingSpin (τ k)) =
        isingSpin ε * ((β / Real.sqrt ((M + 1 : ℕ) : ℝ)) *
          ∑ k : Fin M,
            (if i < i.succAbove k then g i (i.succAbove k) else g (i.succAbove k) i) *
              isingSpin (τ k)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mskCoupling_apply]
      split_ifs with h1 h2
      · ring
      · ring
      · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) (Fin.succAbove_ne i k)
    rw [hcross]; ring
  have hfield : (∑ a : Fin (M + 1),
      h * isingSpin ((@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) a)) =
      (∑ k : Fin M, h * isingSpin (τ k)) + h * isingSpin ε := by
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
    simp_rw [Fin.insertNth_apply_succAbove]; ring
  rw [houter, hfield]; ring

private lemma isingBoltzmannWeight_insertNth (β h : ℝ) (M : ℕ)
    (g : Fin (M + 1) → Fin (M + 1) → ℝ) (i : Fin (M + 1)) (ε : Bool) (τ : Fin M → Bool) :
    isingBoltzmannWeight 1 (mskCoupling β (M + 1) g) (fun _ ↦ h)
        (@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) =
      isingBoltzmannWeight 1 (mskCoupling (βMinus β M) M (cavityCouplingG g i)) (fun _ ↦ h) τ *
        cavityFieldWeight β h M g i ε τ := by
  simp only [isingBoltzmannWeight_def, neg_one_mul, cavityFieldWeight_def,
    neg_isingHamiltonian_insertNth, Real.exp_add]

/-- **Single-spin cavity identity**: for any system size $M + 1$, disorder $g$, inverse
temperature $\beta$, external field $h$, and site $i$,
$$\langle \sigma_i \rangle =
\frac{\langle \mathrm{Av}\, \varepsilon_s \tilde{\mathcal{E}}_s \rangle_{s-}}
{\langle \mathrm{Av}\, \tilde{\mathcal{E}}_s \rangle_{s-}}.$$ -/
theorem cavity_identity (β h : ℝ) (M : ℕ) (g : Fin (M + 1) → Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    mskExpect β h (M + 1) g (fun σ ↦ isingSpin (σ i)) =
      mskExpect (βMinus β M) h M (cavityCouplingG g i)
        (fun τ ↦ spinAvg fun ε ↦ isingSpin ε * cavityFieldWeight β h M g i ε τ) /
      mskExpect (βMinus β M) h M (cavityCouplingG g i)
        (fun τ ↦ spinAvg fun ε ↦ cavityFieldWeight β h M g i ε τ) := by
  let e : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
    Fin.insertNthEquiv (fun _ : Fin (M + 1) ↦ Bool) i
  have hsum_split : ∀ F : (Fin (M + 1) → Bool) → ℝ,
      (∑ σ : Fin (M + 1) → Bool, F σ) =
        ∑ τ : Fin M → Bool,
          (F (@Fin.insertNth _ (fun _ ↦ Bool) i true τ) +
            F (@Fin.insertNth _ (fun _ ↦ Bool) i false τ)) := by
    intro F
    rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [e, Fin.insertNthEquiv]
  have hfin_M1 : @Finset.univ (Fin (M + 1) → Bool) (Fintype.ofFinite _) = Finset.univ := by
    congr 1; exact Subsingleton.elim _ _
  have hfin_M : @Finset.univ (Fin M → Bool) (Fintype.ofFinite _) = Finset.univ := by
    congr 1; exact Subsingleton.elim _ _
  have hZ : mskPartition β h (M + 1) g =
      2 * (mskPartition (βMinus β M) h M (cavityCouplingG g i) *
        mskExpect (βMinus β M) h M (cavityCouplingG g i)
          (fun τ ↦ spinAvg fun ε ↦ cavityFieldWeight β h M g i ε τ)) := by
    rw [mskPartition_def, isingPartition_def, hfin_M1, hsum_split]
    simp_rw [isingBoltzmannWeight_insertNth, ← mul_add]
    rw [mskExpect_def, isingExpect_eq_sum, ← mskPartition_def, hfin_M,
      mul_div_cancel₀ _ (mskPartition_pos _ _ _ _).ne', Finset.mul_sum]
    congr 1; ext τ; simp only [spinAvg_def]; ring
  have hnum : (∑ ω : Fin (M + 1) → Bool,
      isingBoltzmannWeight 1 (mskCoupling β (M + 1) g) (fun _ ↦ h) ω * isingSpin (ω i)) =
      2 * (mskPartition (βMinus β M) h M (cavityCouplingG g i) *
        mskExpect (βMinus β M) h M (cavityCouplingG g i)
          (fun τ ↦ spinAvg fun ε ↦ isingSpin ε * cavityFieldWeight β h M g i ε τ)) := by
    rw [hsum_split]
    simp_rw [Fin.insertNth_apply_same, isingBoltzmannWeight_insertNth]
    rw [mskExpect_def, isingExpect_eq_sum, ← mskPartition_def, hfin_M,
      mul_div_cancel₀ _ (mskPartition_pos _ _ _ _).ne', Finset.mul_sum]
    congr 1; ext τ; simp only [spinAvg_def]; ring
  rw [mskExpect_def, isingExpect_eq_sum, ← mskPartition_def, hfin_M1, hnum, hZ]
  have hZcav_ne : mskPartition (βMinus β M) h M (cavityCouplingG g i) ≠ 0 :=
    (mskPartition_pos _ _ _ _).ne'
  have hden_ne : mskExpect (βMinus β M) h M (cavityCouplingG g i)
      (fun τ ↦ spinAvg fun ε ↦ cavityFieldWeight β h M g i ε τ) ≠ 0 := by
    intro h0; have hp := mskPartition_pos β h (M + 1) g; rw [hZ, h0, mul_zero, mul_zero] at hp
    exact lt_irrefl 0 hp
  field_simp [hZcav_ne, hden_ne]

end CavityIdentity

section OnsagerExpansionAndExamples

/-- **Onsager reaction-term expansion**:
$\beta^2 (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_s =
\beta^2 \sum_{t} \lambda_t \Delta^2_{s, t} (1 - q_t)$. -/
theorem onsagerCorrection_eq_sum {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam q : Fin m → ℝ) (β : ℝ) (s : Fin m) :
    β ^ 2 * Matrix.mulVec (Δ2 * Matrix.diagonal lam) (1 - q) s =
      β ^ 2 * ∑ t : Fin m, lam t * Δ2 s t * (1 - q t) := by
  congr 1; rw [mulVec_mul_diagonal_apply]; simp only [Pi.sub_apply, Pi.one_apply]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Two-species decoupled variance profile $\Delta^2 = \mathrm{diag}(d_1, d_2)$ representing two
independent copies of the single-species SK model. -/
def decoupledDelta2 (d₁ d₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun s t ↦ if s = t then (if s = 0 then d₁ else d₂) else 0

/-- Definitional unfolding of `decoupledDelta2`. -/
theorem decoupledDelta2_def (d₁ d₂ : ℝ) :
    decoupledDelta2 d₁ d₂ =
      Matrix.of fun s t ↦ if s = t then (if s = 0 then d₁ else d₂) else 0 := rfl

/-- Coordinate evaluation of `decoupledDelta2`. -/
@[simp] theorem decoupledDelta2_apply (d₁ d₂ : ℝ) (s t : Fin 2) :
    decoupledDelta2 d₁ d₂ s t = if s = t then (if s = 0 then d₁ else d₂) else 0 := rfl

/-- `decoupledDelta2` is symmetric. -/
theorem decoupledDelta2_isSymm (d₁ d₂ : ℝ) : (decoupledDelta2 d₁ d₂).IsSymm := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [decoupledDelta2_apply]

/-- When $d_1, d_2 \ge 0$, `decoupledDelta2 d₁ d₂` is positive semidefinite (convex MSK model), so
$\alpha(\Delta^2) = 1$. -/
theorem decoupledDelta2_posSemidef {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    (decoupledDelta2 d₁ d₂).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (decoupledDelta2_isSymm d₁ d₂) fun v ↦ ?_
  simp only [dotProduct, Matrix.mulVec, star_trivial, decoupledDelta2_apply, Fin.sum_univ_two]
  norm_num; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- In the decoupled two-species model, the Onsager correction for species $0$ depends only on
species $0$: $\beta^2 (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_0 =
\beta^2 \lambda_0 d_1 (1 - q_0)$. -/
theorem decoupled_onsagerCorrection_zero (d₁ d₂ : ℝ) (lam q : Fin 2 → ℝ) (β : ℝ) :
    β ^ 2 * Matrix.mulVec (decoupledDelta2 d₁ d₂ * Matrix.diagonal lam) (1 - q) 0 =
      β ^ 2 * (lam 0 * d₁ * (1 - q 0)) := by
  rw [onsagerCorrection_eq_sum]; simp

/-- In the decoupled two-species model, the Onsager correction for species $1$ depends only on
species $1$: $\beta^2 (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_1 =
\beta^2 \lambda_1 d_2 (1 - q_1)$. -/
theorem decoupled_onsagerCorrection_one (d₁ d₂ : ℝ) (lam q : Fin 2 → ℝ) (β : ℝ) :
    β ^ 2 * Matrix.mulVec (decoupledDelta2 d₁ d₂ * Matrix.diagonal lam) (1 - q) 1 =
      β ^ 2 * (lam 1 * d₂ * (1 - q 1)) := by
  rw [onsagerCorrection_eq_sum]; simp

/-- In the decoupled two-species model, the fixed-point map `fpStep` decouples into two
single-species SK equations. -/
theorem decoupled_fpStep_zero (d₁ d₂ : ℝ) (lam : Fin 2 → ℝ) (β h : ℝ) (q : Fin 2 → ℝ) :
    fpStep (decoupledDelta2 d₁ d₂) lam β h q 0 =
      ∫ η, Real.tanh (β * η * Real.sqrt (d₁ * lam 0 * q 0) + h) ^ 2 ∂gaussianReal 0 1 := by
  rw [fpStep_def, mulVec_mul_diagonal_apply]; simp [mul_assoc]

/-- Bipartite two-species variance profile $\Delta^2 = \begin{pmatrix} 0 & d \\ d & 0 \end{pmatrix}$
with pure inter-species interactions. -/
def bipartiteDelta2 (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun s t ↦ if s = t then 0 else d

/-- Definitional unfolding of `bipartiteDelta2`. -/
theorem bipartiteDelta2_def (d : ℝ) :
    bipartiteDelta2 d = Matrix.of fun s t ↦ if s = t then 0 else d := rfl

/-- Coordinate evaluation of `bipartiteDelta2`. -/
@[simp] theorem bipartiteDelta2_apply (d : ℝ) (s t : Fin 2) :
    bipartiteDelta2 d s t = if s = t then 0 else d := rfl

/-- `bipartiteDelta2` is symmetric. -/
theorem bipartiteDelta2_isSymm (d : ℝ) : (bipartiteDelta2 d).IsSymm := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [bipartiteDelta2_apply]

/-- For any $d > 0$, the bipartite variance profile `bipartiteDelta2 d` is **not** positive
semidefinite (indefinite / non-convex MSK model), so $\alpha(\Delta^2) = 2$. -/
theorem not_bipartiteDelta2_posSemidef {d : ℝ} (hd : 0 < d) :
    ¬ (bipartiteDelta2 d).PosSemidef := by
  intro hpsd
  have hq := hpsd.dotProduct_mulVec_nonneg ![1, -1]
  simp only [dotProduct, Matrix.mulVec, star_trivial, bipartiteDelta2_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq
  norm_num at hq; linarith

/-- In the bipartite model, the Onsager correction for species $0$ is driven exclusively by
species $1$: $\beta^2 (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_0 =
\beta^2 \lambda_1 d (1 - q_1)$. -/
theorem bipartite_onsagerCorrection_zero (d : ℝ) (lam q : Fin 2 → ℝ) (β : ℝ) :
    β ^ 2 * Matrix.mulVec (bipartiteDelta2 d * Matrix.diagonal lam) (1 - q) 0 =
      β ^ 2 * (lam 1 * d * (1 - q 1)) := by
  rw [onsagerCorrection_eq_sum]; simp

/-- In the bipartite model, the Onsager correction for species $1$ is driven exclusively by
species $0$: $\beta^2 (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_1 =
\beta^2 \lambda_0 d (1 - q_0)$. -/
theorem bipartite_onsagerCorrection_one (d : ℝ) (lam q : Fin 2 → ℝ) (β : ℝ) :
    β ^ 2 * Matrix.mulVec (bipartiteDelta2 d * Matrix.diagonal lam) (1 - q) 1 =
      β ^ 2 * (lam 0 * d * (1 - q 0)) := by
  rw [onsagerCorrection_eq_sum]; simp

/-- In the bipartite model, `fpStep` couples species $0$ to species $1$. -/
theorem bipartite_fpStep_zero (d : ℝ) (lam : Fin 2 → ℝ) (β h : ℝ) (q : Fin 2 → ℝ) :
    fpStep (bipartiteDelta2 d) lam β h q 0 =
      ∫ η, Real.tanh (β * η * Real.sqrt (d * lam 1 * q 1) + h) ^ 2 ∂gaussianReal 0 1 := by
  rw [fpStep_def, mulVec_mul_diagonal_apply]; simp [mul_assoc]

/-- Exact spectral radius $\rho(\Delta^2_{\mathrm{bip}}(d) \Lambda) = d \sqrt{\lambda_0 \lambda_1}$
for $d \ge 0$ and $\lambda_0 \ge 0$. -/
theorem bipartite_mskSpectralRadius {d : ℝ} (hd : 0 ≤ d) {lam : Fin 2 → ℝ}
    (hlam0 : 0 ≤ lam 0) :
    mskSpectralRadius (bipartiteDelta2 d) lam = d * Real.sqrt (lam 0 * lam 1) := by
  let c : ℝ := d * Real.sqrt (lam 0 * lam 1)
  have hc : 0 ≤ c := by positivity
  rw [mskSpectralRadius_def]
  apply le_antisymm
  · have hbound : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖Matrix.toEuclideanLin (symmScaledMatrix (bipartiteDelta2 d) lam) x‖ ≤ c * ‖x‖ := by
      intro x
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)),
        EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0e : (Matrix.toEuclideanLin (symmScaledMatrix (bipartiteDelta2 d) lam) x).ofLp 0 =
          c * x.ofLp 1 := by
        change ((symmScaledMatrix (bipartiteDelta2 d) lam).mulVec x.ofLp) 0 = _
        simp only [Matrix.mulVec, dotProduct, symmScaledMatrix_apply, bipartiteDelta2_apply,
          Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, zero_mul, mul_zero, zero_add]
        calc Real.sqrt (lam 0) * d * Real.sqrt (lam 1) * x.ofLp 1
            = (d * (Real.sqrt (lam 0) * Real.sqrt (lam 1))) * x.ofLp 1 := by ring
          _ = c * x.ofLp 1 := by rw [← Real.sqrt_mul hlam0 (lam 1)]
      have h1e : (Matrix.toEuclideanLin (symmScaledMatrix (bipartiteDelta2 d) lam) x).ofLp 1 =
          c * x.ofLp 0 := by
        change ((symmScaledMatrix (bipartiteDelta2 d) lam).mulVec x.ofLp) 1 = _
        simp only [Matrix.mulVec, dotProduct, symmScaledMatrix_apply, bipartiteDelta2_apply,
          Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, mul_zero, add_zero]
        calc Real.sqrt (lam 1) * d * Real.sqrt (lam 0) * x.ofLp 0
            = (d * (Real.sqrt (lam 0) * Real.sqrt (lam 1))) * x.ofLp 0 := by ring
          _ = c * x.ofLp 0 := by rw [← Real.sqrt_mul hlam0 (lam 1)]
      rw [h0e, h1e]; exact le_of_eq (by ring)
    exact LinearMap.mkContinuous_norm_le
      (Matrix.toEuclideanLin (symmScaledMatrix (bipartiteDelta2 d) lam)) hc hbound
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [e₀, Fin.sum_univ_two]
    have hop := Matrix.l2_opNorm_mulVec (symmScaledMatrix (bipartiteDelta2 d) lam) e₀
    rw [he₀, mul_one] at hop
    have hnorm_e₀ :
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
          ((symmScaledMatrix (bipartiteDelta2 d) lam).mulVec e₀.ofLp)‖ = c := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hc, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0e : ((symmScaledMatrix (bipartiteDelta2 d) lam).mulVec e₀.ofLp) 0 = 0 := by
        simp [Matrix.mulVec, dotProduct, symmScaledMatrix_apply, bipartiteDelta2_apply,
          Fin.sum_univ_two, e₀]
      have h1e : ((symmScaledMatrix (bipartiteDelta2 d) lam).mulVec e₀.ofLp) 1 = c := by
        simp only [Matrix.mulVec, dotProduct, symmScaledMatrix_apply, bipartiteDelta2_apply,
          Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, mul_zero, add_zero,
          e₀, Matrix.cons_val_zero, mul_one]
        calc Real.sqrt (lam 1) * d * Real.sqrt (lam 0)
            = d * (Real.sqrt (lam 0) * Real.sqrt (lam 1)) := by ring
          _ = c := by rw [← Real.sqrt_mul hlam0 (lam 1)]
      change ((symmScaledMatrix (bipartiteDelta2 d) lam).mulVec e₀.ofLp) 0 ^ 2 +
        ((symmScaledMatrix (bipartiteDelta2 d) lam).mulVec e₀.ofLp) 1 ^ 2 = c ^ 2
      rw [h0e, h1e]; ring
    linarith

end OnsagerExpansionAndExamples

end Papers.arxiv_2308_09099
