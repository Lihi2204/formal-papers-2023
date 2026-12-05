module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz

/-!
# Inhomogeneous Erdős–Rényi Random Graph Model, Weights, and Homomorphism Densities

Probabilistic, measure-theoretic, and graphon foundations for sparse and dense inhomogeneous
Erdős–Rényi random graphs (`arXiv:2312.02805v1`):

1. **Connectivity kernels and scaling regimes**: bounded continuous symmetric kernels `IsIERKernel`,
   coordinate-Lipschitz kernels `IsLipschitzIERKernel`, and scaling predicates `IsSparseScaling` and
   `IsDenseScaling`.
2. **Empirical vertex weights, product weak convergence, and bounded-Lipschitz discrepancy**:
   `constWeightArray`, `empiricalWeightMeasure`, `HasLimitingWeightLaw`, $m$-fold product weak
   convergence for full and injective index sums, and `blDiscrepancy`.
3. **Weighted homomorphism density and graphon bridges**: `ierHomDensity`, isomorphism invariance,
   bounds, and bridges `ierKernelToSymmKernel`, `ierKernelToGraphon`, and
   `ierHomDensity_eq_homDensity` to `TauCeti.DenseGraphLimits`.
4. **Symmetric Bernoulli adjacency ensembles and scaled operators**: `UpperTriIndex`,
   `IsSymmetricBernoulliMatrix`, `ierEdgeProb`, `IsIERAdjacencyEnsemble`, canonical `Measure.pi`
   realizations, and `sparseScaledAdj`, `denseScaledAdj`, and `zeroDiag`.

## Main declarations

* `Papers.«arxiv-2312.02805».IsIERKernel`, `IsLipschitzIERKernel`, `IsSparseScaling`,
  `IsDenseScaling`.
* `Papers.«arxiv-2312.02805».empiricalWeightMeasure`, `HasLimitingWeightLaw`, `blDiscrepancy`.
* `Papers.«arxiv-2312.02805».ierHomDensity`, `ierKernelToSymmKernel`, `ierKernelToGraphon`,
  `ierHomDensity_eq_homDensity`.
* `Papers.«arxiv-2312.02805».IsSymmetricBernoulliMatrix`, `IsIERAdjacencyEnsemble`,
  `canonicalBernoulliMeasure`, `sparseScaledAdj`, `denseScaledAdj`, `zeroDiag`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.1 (`\label{eq:formp}`, `\label{pap1-eq:A_NM_N}`, `\label{pap1-graphhomo}`) and
  Section 2.2 (`\label{item:A1}`–`\label{item:A4}`, `\label{eq:adjacency}`): model definitions,
  weighted homomorphism density, and standing assumptions A.1–A.4.
* Section 3 (`\label{pap1-weightweakconvergence}`): $m$-fold product weak convergence of empirical
  vertex weights for full and pairwise-distinct tuples.
* Section 4.1 (`\label{pap1-eq:lipschitzerrordf}`): bounded-Lipschitz empirical weight bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Connectivity kernels and scaling regimes -/

/-- Symmetric, non-negative, continuous, positively bounded connectivity kernel on `[0, ∞)²`. -/
def IsIERKernel (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y = f y x) ∧
    (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y) ∧
    ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Ici 0) ∧
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f

theorem isIERKernel_def (f : ℝ → ℝ → ℝ) :
    IsIERKernel f = ((∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y = f y x) ∧
      (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y) ∧
      ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Ici 0) ∧
      ∃ C_f : ℝ, 0 < C_f ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) := by rfl

/-- Symmetry of an `IsIERKernel` on `[0, ∞)²`. -/
theorem IsIERKernel.symm {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : f x y = f y x := hf.1 hx hy

/-- Non-negativity of an `IsIERKernel` on `[0, ∞)²`. -/
theorem IsIERKernel.nonneg {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ f x y := hf.2.1 hx hy

/-- Continuity of an `IsIERKernel` on `Ici 0 ×ˢ Ici 0`. -/
theorem IsIERKernel.continuousOn {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) :
    ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Ici 0) := hf.2.2.1

/-- Uniform positive upper bound of an `IsIERKernel` on `[0, ∞)²`. -/
theorem IsIERKernel.exists_pos_bound {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) :
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f := hf.2.2.2

/-- Connectivity kernel satisfying `IsIERKernel` and a uniform first-coordinate Lipschitz bound on
`[0, ∞)`. -/
def IsLipschitzIERKernel (f : ℝ → ℝ → ℝ) : Prop :=
  IsIERKernel f ∧ ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y →
    |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|

theorem isLipschitzIERKernel_def (f : ℝ → ℝ → ℝ) :
    IsLipschitzIERKernel f = (IsIERKernel f ∧ ∃ C_L : ℝ, 0 ≤ C_L ∧
      ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|) := by rfl

/-- Underlying `IsIERKernel` of a Lipschitz connectivity kernel. -/
theorem IsLipschitzIERKernel.isIERKernel {f : ℝ → ℝ → ℝ} (hf : IsLipschitzIERKernel f) :
    IsIERKernel f := hf.1

/-- First-coordinate Lipschitz bound of an `IsLipschitzIERKernel`. -/
theorem IsLipschitzIERKernel.exists_lipschitz {f : ℝ → ℝ → ℝ} (hf : IsLipschitzIERKernel f) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y →
      |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂| := hf.2

/-- Symmetry-implied uniform Lipschitz bound in the second coordinate on `[0, ∞)`. -/
theorem IsLipschitzIERKernel.exists_lipschitz_right {f : ℝ → ℝ → ℝ} (hf : IsLipschitzIERKernel f) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ ⦃x y₁ y₂ : ℝ⦄, 0 ≤ x → 0 ≤ y₁ → 0 ≤ y₂ →
      |f x y₁ - f x y₂| ≤ C_L * |y₁ - y₂| := by
  obtain ⟨C_L, hC0, hL⟩ := hf.exists_lipschitz
  exact ⟨C_L, hC0, fun x y₁ y₂ hx hy₁ hy₂ ↦ by
    rw [hf.isIERKernel.symm hx hy₁, hf.isIERKernel.symm hx hy₂]; exact hL hy₁ hy₂ hx⟩

/-- Sparse scaling regime `ε N ≥ 0` with `N * ε N → lam` for `lam > 0`. -/
def IsSparseScaling (ε : ℕ → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ (∀ N : ℕ, 0 ≤ ε N) ∧ Tendsto (fun N : ℕ ↦ (N : ℝ) * ε N) atTop (𝓝 lam)

theorem isSparseScaling_def (ε : ℕ → ℝ) (lam : ℝ) :
    IsSparseScaling ε lam = (0 < lam ∧ (∀ N : ℕ, 0 ≤ ε N) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * ε N) atTop (𝓝 lam)) := by rfl

/-- Under `IsSparseScaling ε lam`, the tuning parameter `ε N` converges to `0`. -/
theorem IsSparseScaling.tendsto_zero {ε : ℕ → ℝ} {lam : ℝ} (h : IsSparseScaling ε lam) :
    Tendsto ε atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun N : ℕ ↦ ((N : ℝ) * ε N) * ((N : ℝ))⁻¹) atTop (𝓝 (lam * 0)) :=
    h.2.2.mul hinv
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-- Dense scaling regime `ε N ≥ 0`, `ε N → 0`, and `N * ε N → ∞`. -/
def IsDenseScaling (ε : ℕ → ℝ) : Prop :=
  (∀ N : ℕ, 0 ≤ ε N) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto (fun N : ℕ ↦ (N : ℝ) * ε N) atTop atTop

theorem isDenseScaling_def (ε : ℕ → ℝ) :
    IsDenseScaling ε = ((∀ N : ℕ, 0 ≤ ε N) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * ε N) atTop atTop) := by rfl

/-! ### 2. Empirical weights, product weak convergence, and bounded-Lipschitz discrepancy -/

/-- Triangular weight array obtained from an `N`-independent deterministic sequence `w₀ : ℕ → ℝ`. -/
def constWeightArray (w₀ : ℕ → ℝ) : ℕ → ℕ → ℝ := fun _ i ↦ w₀ i

theorem constWeightArray_def (w₀ : ℕ → ℝ) : constWeightArray w₀ = fun _ i ↦ w₀ i := by rfl

@[simp]
theorem constWeightArray_apply (w₀ : ℕ → ℝ) (N i : ℕ) : constWeightArray w₀ N i = w₀ i := by rfl

/-- Empirical probability distribution of vertex weights `w N 0, …, w N (N - 1)`. -/
def empiricalWeightMeasure (w : ℕ → ℕ → ℝ) (N : ℕ) [NeZero N] : ProbabilityMeasure ℝ :=
  empiricalMeasureOfFintype (fun i : Fin N ↦ w N i)

theorem empiricalWeightMeasure_def (w : ℕ → ℕ → ℝ) (N : ℕ) [NeZero N] :
    empiricalWeightMeasure w N = empiricalMeasureOfFintype (fun i : Fin N ↦ w N i) := by rfl

@[simp]
theorem integral_empiricalWeightMeasure (w : ℕ → ℕ → ℝ) (N : ℕ) [NeZero N] (g : ℝ → ℝ) :
    ∫ x, g x ∂(empiricalWeightMeasure w N : Measure ℝ) = ((N : ℝ))⁻¹ * ∑ i : Fin N, g (w N i) := by
  rw [empiricalWeightMeasure_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin, smul_eq_mul]

/-- Limiting weight distribution hypothesis: non-negative triangular weights whose empirical
averages of bounded continuous functions converge to expectation under `μ_w` supported on
`[0, ∞)`. -/
def HasLimitingWeightLaw (w : ℕ → ℕ → ℝ) (μ_w : ProbabilityMeasure ℝ) : Prop :=
  (∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) ∧ (μ_w : Measure ℝ) (Iio 0) = 0 ∧
    ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ * ∑ i : Fin N, g (w N i)) atTop
        (𝓝 (∫ x, g x ∂(μ_w : Measure ℝ)))

theorem hasLimitingWeightLaw_def (w : ℕ → ℕ → ℝ) (μ_w : ProbabilityMeasure ℝ) :
    HasLimitingWeightLaw w μ_w = ((∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) ∧
      (μ_w : Measure ℝ) (Iio 0) = 0 ∧ ∀ g : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ * ∑ i : Fin N, g (w N i)) atTop
          (𝓝 (∫ x, g x ∂(μ_w : Measure ℝ)))) := by rfl

/-- Equivalence of `HasLimitingWeightLaw` with weak convergence of `empiricalWeightMeasure`. -/
theorem hasLimitingWeightLaw_iff_tendsto_empiricalWeightMeasure
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hμ : (μ_w : Measure ℝ) (Iio 0) = 0) :
    HasLimitingWeightLaw w μ_w ↔
      Tendsto (fun N : ℕ ↦ empiricalWeightMeasure w (N + 1)) atTop (𝓝 μ_w) := by
  rw [hasLimitingWeightLaw_def, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine ⟨fun h g ↦ ?_, fun h ↦ ⟨hw, hμ, fun g ↦ ?_⟩⟩
  · simpa only [integral_empiricalWeightMeasure] using (tendsto_add_atTop_iff_nat 1).mpr (h.2.2 g)
  · exact (tendsto_add_atTop_iff_nat 1).mp
      (by simpa only [integral_empiricalWeightMeasure] using h g)

/-- Weak convergence of `empiricalWeightMeasure w (N + 1)` from `HasLimitingWeightLaw w μ_w`. -/
theorem HasLimitingWeightLaw.tendsto_empiricalWeightMeasure
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (h : HasLimitingWeightLaw w μ_w) :
    Tendsto (fun N : ℕ ↦ empiricalWeightMeasure w (N + 1)) atTop (𝓝 μ_w) :=
  (hasLimitingWeightLaw_iff_tendsto_empiricalWeightMeasure h.1 h.2.1).mp h

private lemma pi_empiricalWeightMeasure_eq (w : ℕ → ℕ → ℝ) (N m : ℕ) [NeZero N] :
    Measure.pi (fun _ : Fin m ↦ (empiricalWeightMeasure w N : Measure ℝ)) =
      (empiricalMeasureOfFintype
        (fun (idx : Fin m → Fin N) (j : Fin m) ↦ w N (idx j)) : Measure (Fin m → ℝ)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [empiricalMeasureOfFintype_apply (MeasurableSet.univ_pi hs),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have h1 : ∀ j : Fin m, (empiricalWeightMeasure w N : Measure ℝ) (s j) =
      ((N : ℝ≥0∞))⁻¹ * ∑ i : Fin N, (s j).indicator (1 : ℝ → ℝ≥0∞) (w N i) := fun j ↦ by
    rw [empiricalWeightMeasure_def, empiricalMeasureOfFintype_apply (hs j), Fintype.card_fin]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.inv_pow]
  congr 1; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hmem : (fun j ↦ w N (idx j)) ∈ univ.pi s
  · rw [indicator_of_mem hmem, Pi.one_apply, Finset.prod_eq_one]
    exact fun j _ ↦ indicator_of_mem (hmem j (mem_univ j)) 1
  · rw [indicator_of_notMem hmem]
    simp only [mem_univ_pi, not_forall] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj 1)).symm

private lemma ae_forall_nonneg_pi {ι : Type*} [Fintype ι] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x : ι → ℝ ∂(Measure.pi fun _ : ι ↦ μ), ∀ i : ι, 0 ≤ x i := by
  rw [eventually_all]; intro i
  have hmp := measurePreserving_eval (fun _ : ι ↦ μ) i
  rw [ae_iff, show {x : ι → ℝ | ¬ 0 ≤ x i} = Function.eval i ⁻¹' Iio 0 by ext; simp,
    ← Measure.map_apply hmp.measurable measurableSet_Iio, hmp.map_eq]
  exact hμ

/-- Full $m$-fold product weak convergence for empirical weights on `[0, ∞)^m`. -/
theorem HasLimitingWeightLaw.tendsto_product_sum
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (m : ℕ) {g : (Fin m → ℝ) → ℝ} (hg_cont : ContinuousOn g {x : Fin m → ℝ | ∀ j, 0 ≤ x j})
    (hg_bdd : ∃ M : ℝ, ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) → |g x| ≤ M) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ m)⁻¹ * ∑ idx : Fin m → Fin N, g (fun j ↦ w N (idx j))) atTop
      (𝓝 (∫ x : Fin m → ℝ, g x ∂(Measure.pi fun _ : Fin m ↦ (μ_w : Measure ℝ)))) := by
  obtain ⟨M, hM⟩ := hg_bdd
  let clampVec : (Fin m → ℝ) → (Fin m → ℝ) := fun x j ↦ max (x j) 0
  have hclamp_cont : Continuous clampVec :=
    continuous_pi fun j ↦ (continuous_apply j).max continuous_const
  have hclamp_mem (x : Fin m → ℝ) : clampVec x ∈ {y : Fin m → ℝ | ∀ j, 0 ≤ y j} :=
    fun j ↦ le_max_right (x j) 0
  have hclamp_eq {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) : clampVec x = x :=
    funext fun j ↦ max_eq_left (hx j)
  let gBCF : BoundedContinuousFunction (Fin m → ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ g (clampVec x))
      (hg_cont.comp_continuous hclamp_cont hclamp_mem) (max M 0) fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hM _ (hclamp_mem x)).trans (le_max_left M 0)
  have hpi_lim : Tendsto (fun N : ℕ ↦ ProbabilityMeasure.pi
      (fun _ : Fin m ↦ empiricalWeightMeasure w (N + 1))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin m ↦ μ_w))) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp
      (tendsto_pi_nhds.mpr fun _ ↦ hw.tendsto_empiricalWeightMeasure)
  have hint_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpi_lim) gBCF
  have hrhs : ∫ x, gBCF x ∂(ProbabilityMeasure.pi (fun _ : Fin m ↦ μ_w) : Measure (Fin m → ℝ)) =
      ∫ x, g x ∂(Measure.pi fun _ : Fin m ↦ (μ_w : Measure ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_pi]
    exact integral_congr_ae ((ae_forall_nonneg_pi hw.2.1).mono fun x hx ↦ congrArg g (hclamp_eq hx))
  rw [hrhs] at hint_lim
  refine (tendsto_add_atTop_iff_nat 1).mp (hint_lim.congr fun N ↦ ?_)
  rw [ProbabilityMeasure.toMeasure_pi, pi_empiricalWeightMeasure_eq,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun idx _ ↦
    congrArg g (hclamp_eq fun j ↦ hw.1 (N + 1) (idx j)))

private lemma card_filter_not_injective_le (m N : ℕ) :
    ((Finset.univ : Finset (Fin m → Fin N)).filter (fun idx ↦ ¬ Function.Injective idx)).card ≤
      m ^ 2 * N ^ (m - 1) := by
  classical
  have hsub : (Finset.univ : Finset (Fin m → Fin N)).filter (fun idx ↦ ¬ Function.Injective idx) ⊆
      Finset.univ.biUnion fun p : Fin m × Fin m ↦
        if p.1 = p.2 then ∅
        else Finset.univ.filter fun idx : Fin m → Fin N ↦ idx p.1 = idx p.2 := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall,
      exists_prop] at hidx
    obtain ⟨j₁, j₂, heq, hne⟩ := hidx
    exact Finset.mem_biUnion.mpr ⟨(j₁, j₂), Finset.mem_univ _, by simp [hne, heq]⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hpair (p : Fin m × Fin m) :
      (if p.1 = p.2 then (∅ : Finset (Fin m → Fin N))
        else Finset.univ.filter fun idx : Fin m → Fin N ↦ idx p.1 = idx p.2).card ≤
        N ^ (m - 1) := by
    split_ifs with hp
    · simp
    · rw [← Fintype.card_coe]
      let restrictOut : {idx : Fin m → Fin N // idx ∈ Finset.univ.filter
          (fun idx : Fin m → Fin N ↦ idx p.1 = idx p.2)} → ({j : Fin m // j ≠ p.2} → Fin N) :=
        fun f j ↦ f.1 j.1
      have hinj : Function.Injective restrictOut := fun f₁ f₂ hf ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j = p.2
        · rw [hj, ← (Finset.mem_filter.mp f₁.2).2, ← (Finset.mem_filter.mp f₂.2).2]
          exact congrFun hf ⟨p.1, hp⟩
        · exact congrFun hf ⟨j, hj⟩)
      have hcard_sub : Fintype.card {j : Fin m // j ≠ p.2} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      exact (Fintype.card_le_of_injective restrictOut hinj).trans_eq
        (by rw [Fintype.card_fun, Fintype.card_fin, hcard_sub])
  calc ∑ p : Fin m × Fin m, _
      ≤ ∑ _p : Fin m × Fin m, N ^ (m - 1) := Finset.sum_le_sum fun p _ ↦ hpair p
    _ = m ^ 2 * N ^ (m - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq]

/-- Injective $m$-fold product weak convergence for empirical weights over pairwise-distinct vertex
tuples `Function.Injective`. -/
theorem HasLimitingWeightLaw.tendsto_injective_sum
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (m : ℕ) {g : (Fin m → ℝ) → ℝ} (hg_cont : ContinuousOn g {x : Fin m → ℝ | ∀ j, 0 ≤ x j})
    (hg_bdd : ∃ M : ℝ, ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) → |g x| ≤ M) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ m)⁻¹ *
      ∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter Function.Injective,
        g (fun j ↦ w N (idx j))) atTop
      (𝓝 (∫ x : Fin m → ℝ, g x ∂(Measure.pi fun _ : Fin m ↦ (μ_w : Measure ℝ)))) := by
  classical
  have hfull := hw.tendsto_product_sum m hg_cont hg_bdd
  rcases lt_or_ge m 2 with hm | hm
  · refine hfull.congr fun N ↦ congrArg _ ((Finset.sum_subset
      (Finset.filter_subset Function.Injective Finset.univ) fun idx _ hnot ↦ ?_).symm)
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j₁ j₂ _ ↦ by omega⟩) hnot
  · obtain ⟨M, hM⟩ := hg_bdd
    let M₀ : ℝ := max M 0
    have hupper0 : Tendsto (fun N : ℕ ↦ (M₀ * (m : ℝ) ^ 2) * ((N : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (M₀ * (m : ℝ) ^ 2)
    have hdiff_zero : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ m)⁻¹ *
        ∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter (fun idx ↦ ¬ Function.Injective idx),
          g (fun j ↦ w N (idx j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper0
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hN_pos m))]
      set bad := (Finset.univ : Finset (Fin m → Fin N)).filter fun idx ↦ ¬ Function.Injective idx
      have hsum_le : |∑ idx ∈ bad, g (fun j ↦ w N (idx j))| ≤
          ((m ^ 2 * N ^ (m - 1) : ℕ) : ℝ) * M₀ := by
        calc |∑ idx ∈ bad, g (fun j ↦ w N (idx j))|
            ≤ ∑ idx ∈ bad, |g (fun j ↦ w N (idx j))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _idx ∈ bad, M₀ := Finset.sum_le_sum fun idx _ ↦
              (hM _ fun j ↦ hw.1 N (idx j)).trans (le_max_left M 0)
          _ = (bad.card : ℝ) * M₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((m ^ 2 * N ^ (m - 1) : ℕ) : ℝ) * M₀ := by
              gcongr; exact_mod_cast card_filter_not_injective_le m N
      have hpow : (N : ℝ) ^ m = (N : ℝ) ^ (m - 1) * (N : ℝ) := by
        conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
      calc ((N : ℝ) ^ m)⁻¹ * |∑ idx ∈ bad, g (fun j ↦ w N (idx j))|
          ≤ ((N : ℝ) ^ m)⁻¹ * (((m ^ 2 * N ^ (m - 1) : ℕ) : ℝ) * M₀) := by gcongr
        _ = (M₀ * (m : ℝ) ^ 2) * (N : ℝ)⁻¹ := by rw [hpow]; push_cast; field_simp [hN_pos.ne']
    have hsplit (N : ℕ) : ((N : ℝ) ^ m)⁻¹ *
        ∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter Function.Injective,
          g (fun j ↦ w N (idx j)) =
      ((N : ℝ) ^ m)⁻¹ * ∑ idx : Fin m → Fin N, g (fun j ↦ w N (idx j)) -
        ((N : ℝ) ^ m)⁻¹ * ∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter
          (fun idx ↦ ¬ Function.Injective idx), g (fun j ↦ w N (idx j)) := by
      rw [← mul_sub, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin m → Fin N)) Function.Injective]; ring
    simpa only [sub_zero, ← hsplit] using hfull.sub hdiff_zero

/-- Bounded-Lipschitz discrepancy between two probability measures on `ℝ`, defined as the supremum
of `|∫ h dμ - ∫ h dν|` over `1`-Lipschitz functions `h : ℝ → ℝ` with `∀ x, |h x| ≤ 1`. -/
def blDiscrepancy (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  sSup {|∫ x, h x ∂(μ : Measure ℝ) - ∫ x, h x ∂(ν : Measure ℝ)| |
    (h : ℝ → ℝ) (_ : LipschitzWith 1 h) (_ : ∀ x, |h x| ≤ 1)}

theorem blDiscrepancy_def (μ ν : ProbabilityMeasure ℝ) :
    blDiscrepancy μ ν = sSup {|∫ x, h x ∂(μ : Measure ℝ) - ∫ x, h x ∂(ν : Measure ℝ)| |
      (h : ℝ → ℝ) (_ : LipschitzWith 1 h) (_ : ∀ x, |h x| ≤ 1)} := by rfl

private lemma forall_le_two_blDiscrepancySet (μ ν : ProbabilityMeasure ℝ)
    {h : ℝ → ℝ} (hhL : LipschitzWith 1 h) (hhb : ∀ x, |h x| ≤ 1) :
    |∫ x, h x ∂(μ : Measure ℝ) - ∫ x, h x ∂(ν : Measure ℝ)| ≤ 2 := by
  have hbd (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : |∫ x, h x ∂ρ| ≤ 1 := by
    have hint : Integrable h ρ := Integrable.of_bound hhL.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hhb x)
    calc |∫ x, h x ∂ρ| ≤ ∫ x, ‖h x‖ ∂ρ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm h
      _ ≤ ∫ _x, (1 : ℝ) ∂ρ := integral_mono hint.norm (integrable_const 1)
          fun x ↦ by simpa [Real.norm_eq_abs] using hhb x
      _ = 1 := by simp
  linarith [abs_sub (∫ x, h x ∂(μ : Measure ℝ)) (∫ x, h x ∂(ν : Measure ℝ)),
    hbd (μ : Measure ℝ), hbd (ν : Measure ℝ)]

private lemma bddAbove_blDiscrepancySet (μ ν : ProbabilityMeasure ℝ) :
    BddAbove {|∫ x, h x ∂(μ : Measure ℝ) - ∫ x, h x ∂(ν : Measure ℝ)| |
      (h : ℝ → ℝ) (_ : LipschitzWith 1 h) (_ : ∀ x, |h x| ≤ 1)} :=
  ⟨2, by rintro _ ⟨h, hhL, hhb, rfl⟩; exact forall_le_two_blDiscrepancySet μ ν hhL hhb⟩

private lemma zero_mem_blDiscrepancySet (μ ν : ProbabilityMeasure ℝ) :
    (0 : ℝ) ∈ {|∫ x, h x ∂(μ : Measure ℝ) - ∫ x, h x ∂(ν : Measure ℝ)| |
      (h : ℝ → ℝ) (_ : LipschitzWith 1 h) (_ : ∀ x, |h x| ≤ 1)} :=
  ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), fun _ ↦ by simp, by simp⟩

/-- `blDiscrepancy` is always non-negative. -/
theorem blDiscrepancy_nonneg (μ ν : ProbabilityMeasure ℝ) : 0 ≤ blDiscrepancy μ ν :=
  le_csSup (bddAbove_blDiscrepancySet μ ν) (zero_mem_blDiscrepancySet μ ν)

@[simp]
theorem blDiscrepancy_self (μ : ProbabilityMeasure ℝ) : blDiscrepancy μ μ = 0 := by
  refine le_antisymm (csSup_le ⟨0, zero_mem_blDiscrepancySet μ μ⟩ ?_) (blDiscrepancy_nonneg μ μ)
  rintro _ ⟨_, _, _, rfl⟩; simp

/-- Any `1`-Lipschitz function bounded by `1` has integral discrepancy at most `blDiscrepancy`. -/
theorem abs_integral_sub_le_blDiscrepancy (μ ν : ProbabilityMeasure ℝ)
    {h : ℝ → ℝ} (hhL : LipschitzWith 1 h) (hhb : ∀ x, |h x| ≤ 1) :
    |∫ x, h x ∂(μ : Measure ℝ) - ∫ x, h x ∂(ν : Measure ℝ)| ≤ blDiscrepancy μ ν :=
  le_csSup (bddAbove_blDiscrepancySet μ ν) ⟨h, hhL, hhb, rfl⟩

/-- Under `HasLimitingWeightLaw w μ_w`, `blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w → 0`.
-/
theorem tendsto_blDiscrepancy_zero_of_hasLimitingWeightLaw
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w) :
    Tendsto (fun N : ℕ ↦ blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w) atTop (𝓝 0) := by
  have hKR :=
    (TauCeti.tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz
      (R := 1) zero_lt_one).mp hw.tendsto_empiricalWeightMeasure
  refine squeeze_zero (fun _ ↦ blDiscrepancy_nonneg _ _) (fun N ↦ ?_)
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hKR)
  set S := ⨆ (f : ℝ → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ 1),
    ENNReal.ofReal |∫ x, f x ∂(empiricalWeightMeasure w (N + 1) : Measure ℝ) -
      ∫ x, f x ∂(μ_w : Measure ℝ)|
  have hS_ne_top : S ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2))
    (iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hfb ↦ ENNReal.ofReal_le_ofReal <|
      forall_le_two_blDiscrepancySet _ _ hf fun x ↦ by simpa [Real.norm_eq_abs] using hfb x)
  refine csSup_le ⟨0, zero_mem_blDiscrepancySet _ _⟩ ?_
  rintro _ ⟨h, hhL, hhb, rfl⟩
  rw [← ENNReal.toReal_ofReal (abs_nonneg _)]
  exact ENNReal.toReal_mono hS_ne_top (le_iSup_of_le h (le_iSup_of_le hhL
    (le_iSup_of_le (fun x ↦ by simpa [Real.norm_eq_abs] using hhb x) le_rfl)))

/-- Quantitative bounded-Lipschitz empirical weight bound on `[0, ∞)` for functions bounded by
`M ≥ 0` and `L`-Lipschitz on `[0, ∞)`. -/
theorem abs_empirical_sub_integral_le_blDiscrepancy {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {N : ℕ} (hw : ∀ j : Fin (N + 1), 0 ≤ w (N + 1) j) (hμ : (μ_w : Measure ℝ) (Iio 0) = 0)
    {h : ℝ → ℝ} {M L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ⦃x : ℝ⦄, 0 ≤ x → |h x| ≤ M)
    (hL : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → |h x - h y| ≤ L * |x - y|) :
    |(((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), h (w (N + 1) j) - ∫ y, h y ∂(μ_w : Measure ℝ)| ≤
      max M L * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w := by
  let K : ℝ := max M L
  have hK0 : 0 ≤ K := le_max_of_le_left hM0
  let h₀ : ℝ → ℝ := fun x ↦ h (max x 0)
  have hh₀_bdd (x : ℝ) : |h₀ x| ≤ K := (hM (le_max_right x 0)).trans (le_max_left M L)
  have hh₀_lip (x y : ℝ) : |h₀ x - h₀ y| ≤ K * |x - y| := by
    have hmax_lip : |max x 0 - max y 0| ≤ |x - y| := by
      simpa [Real.dist_eq] using ((LipschitzWith.id).max_const 0).dist_le_mul x y
    exact (hL (le_max_right x 0) (le_max_right y 0)).trans
      (mul_le_mul (le_max_right M L) hmax_lip (abs_nonneg _) hK0)
  have hemp : (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), h (w (N + 1) j) =
      ∫ x, h₀ x ∂(empiricalWeightMeasure w (N + 1) : Measure ℝ) := by
    rw [integral_empiricalWeightMeasure]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by simp only [h₀, max_eq_left (hw j)])
  have hlim_int : ∫ y, h y ∂(μ_w : Measure ℝ) = ∫ y, h₀ y ∂(μ_w : Measure ℝ) := by
    have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := by
      rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = Iio 0 by ext; simp]; exact hμ
    exact integral_congr_ae (hae.mono fun y hy ↦ by simp only [h₀, max_eq_left hy])
  rw [hemp, hlim_int]
  rcases hK0.eq_or_lt with hK_eq | hK_pos
  · have hzero : h₀ = 0 := funext fun x ↦ abs_nonpos_iff.mp (hK_eq ▸ hh₀_bdd x)
    simp only [hzero, Pi.zero_apply, integral_zero, sub_self, abs_zero]
    exact mul_nonneg hK0 (blDiscrepancy_nonneg _ _)
  · let h₁ : ℝ → ℝ := fun x ↦ K⁻¹ * h₀ x
    have hh₁_lip : LipschitzWith 1 h₁ := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, h₁, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hK_pos)]
      exact (inv_mul_le_iff₀ hK_pos).mpr (hh₀_lip x y)
    have hh₁_bdd (x : ℝ) : |h₁ x| ≤ 1 := by
      simp only [h₁, abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
      exact (inv_mul_le_iff₀ hK_pos).mpr (by simpa using hh₀_bdd x)
    have hscale (ρ : Measure ℝ) : ∫ x, h₀ x ∂ρ = K * ∫ x, h₁ x ∂ρ := by
      rw [← integral_const_mul]; congr 1; ext x; dsimp [h₁]; field_simp [hK_pos.ne']
    rw [hscale, hscale, ← mul_sub, abs_mul, abs_of_pos hK_pos]
    exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_blDiscrepancy _ _ hh₁_lip hh₁_bdd) hK0

/-- Specialization of `abs_empirical_sub_integral_le_blDiscrepancy` under `HasLimitingWeightLaw`. -/
theorem HasLimitingWeightLaw.abs_empirical_sub_integral_le_blDiscrepancy
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (N : ℕ) {h : ℝ → ℝ} {M L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ⦃x : ℝ⦄, 0 ≤ x → |h x| ≤ M)
    (hL : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → |h x - h y| ≤ L * |x - y|) :
    |(((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), h (w (N + 1) j) - ∫ y, h y ∂(μ_w : Measure ℝ)| ≤
      max M L * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w :=
  Papers.arxiv_2312_02805.abs_empirical_sub_integral_le_blDiscrepancy
    (hw.1 (N + 1)) hw.2.1 hM0 hM hL

/-! ### 3. Homomorphism density and `SymmKernel` / `Graphon` bridges -/

/-- Weighted graph homomorphism density `t(H, f, μ_w)` over the product measure `μ_w^V`. -/
def ierHomDensity {V : Type*} [Fintype V] (H : SimpleGraph V) (f : ℝ → ℝ → ℝ)
    (μ_w : ProbabilityMeasure ℝ) : ℝ :=
  let _ := Classical.decRel H.Adj
  ∫ x : V → ℝ,
    (∏ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun a b ↦ (f (x a) (x b) + f (x b) (x a)) / 2, fun a b ↦ by ring⟩ e)
    ∂(Measure.pi fun _ : V ↦ (μ_w : Measure ℝ))

theorem ierHomDensity_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) :
    ierHomDensity H f μ_w = ∫ x : V → ℝ,
      (∏ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun a b ↦ (f (x a) (x b) + f (x b) (x a)) / 2, fun a b ↦ by ring⟩ e)
      ∂(Measure.pi fun _ : V ↦ (μ_w : Measure ℝ)) := by
  dsimp only [ierHomDensity]; congr 1; ext x; exact Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl

@[simp]
theorem ierHomDensity_bot {V : Type*} [Fintype V] (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) :
    ierHomDensity (⊥ : SimpleGraph V) f μ_w = 1 := by
  rw [ierHomDensity_def]
  refine (integral_congr_ae (ae_of_all _ fun _ ↦ Finset.prod_eq_one fun e he ↦ ?_)).trans (by simp)
  exact absurd ((@SimpleGraph.mem_edgeFinset V ⊥ e (⊥ : SimpleGraph V).fintypeEdgeSet).mp he)
    (by simp)

/-- Invariance of `ierHomDensity` under graph isomorphism `H ≃g H'`. -/
theorem ierHomDensity_congr_equiv {V V' : Type*} [Fintype V] [Fintype V']
    {H : SimpleGraph V} {H' : SimpleGraph V'} (iso : H ≃g H') (f : ℝ → ℝ → ℝ)
    (μ_w : ProbabilityMeasure ℝ) :
    ierHomDensity H f μ_w = ierHomDensity H' f μ_w := by
  classical
  rw [ierHomDensity_def, ierHomDensity_def]
  have hmp := measurePreserving_piCongrLeft (fun _ : V' ↦ (μ_w : Measure ℝ)) iso.toEquiv
  rw [← hmp.integral_comp']; congr 1; ext x
  have hedge : H'.edgeFinset =
      H.edgeFinset.map ⟨Sym2.map iso.toEquiv, Sym2.map.injective iso.toEquiv.injective⟩ := by
    ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    induction e using Sym2.ind with
    | _ u' v' =>
      refine ⟨fun h ↦ ⟨s(iso.symm u', iso.symm v'), ?_, by simp⟩, fun ⟨e₀, he₀, heq⟩ ↦ ?_⟩
      · simpa [SimpleGraph.mem_edgeSet] using iso.symm.map_rel_iff.mpr h
      · induction e₀ using Sym2.ind with
        | _ u v => rw [← heq]; exact iso.map_rel_iff.mpr he₀
  have hval (v : V) : Equiv.piCongrLeft (fun _ : V' ↦ ℝ) iso.toEquiv x (iso v) = x v :=
    Equiv.piCongrLeft_apply_apply (P := fun _ : V' ↦ ℝ) (e := iso.toEquiv) x v
  rw [hedge, Finset.prod_map]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b => simp [MeasurableEquiv.coe_piCongrLeft, hval a, hval b]

/-- Canonical extension of an `IsIERKernel` on `[0, ∞)²` to a `TauCeti.DenseGraphLimits.SymmKernel`
on `(ℝ, μ)` via coordinate clamping `x ↦ max x 0`. -/
def ierKernelToSymmKernel (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f) (μ : Measure ℝ) :
    TauCeti.DenseGraphLimits.SymmKernel ℝ μ where
  toFun x y := f (max x 0) (max y 0)
  symm' x y := hf.symm (le_max_right x 0) (le_max_right y 0)
  meas' := (hf.continuousOn.comp_continuous
    ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
    fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩).measurable
  bdd' := by
    obtain ⟨C_f, _, hC⟩ := hf.exists_pos_bound
    exact ⟨C_f, fun x y ↦ by
      rw [abs_of_nonneg (hf.nonneg (le_max_right x 0) (le_max_right y 0))]
      exact hC (le_max_right x 0) (le_max_right y 0)⟩

@[simp]
theorem ierKernelToSymmKernel_apply (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f) (μ : Measure ℝ)
    (x y : ℝ) : ierKernelToSymmKernel f hf μ x y = f (max x 0) (max y 0) := by rfl

/-- On `[0, ∞)²`, `ierKernelToSymmKernel` coincides with `f`. -/
theorem ierKernelToSymmKernel_apply_of_nonneg (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f) (μ : Measure ℝ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ierKernelToSymmKernel f hf μ x y = f x y := by simp [max_eq_left hx, max_eq_left hy]

/-- Non-negativity `0 ≤ ierHomDensity H f μ_w` for an `IsIERKernel` and `μ_w` on `[0, ∞)`. -/
theorem ierHomDensity_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V)
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Iio 0) = 0) :
    0 ≤ ierHomDensity H f μ_w := by
  classical
  rw [ierHomDensity_def]
  refine integral_nonneg_of_ae ((ae_forall_nonneg_pi hμ).mono fun x hx ↦
    Finset.prod_nonneg fun e _ ↦ ?_)
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    exact div_nonneg (add_nonneg (hf.nonneg (hx a) (hx b)) (hf.nonneg (hx b) (hx a))) (by norm_num)

/-- Uniform upper bound `ierHomDensity H f μ_w ≤ C_f ^ H.edgeFinset.card`. -/
theorem ierHomDensity_le_pow_card_edgeFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Iio 0) = 0) {C_f : ℝ}
    (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) :
    ierHomDensity H f μ_w ≤ C_f ^ H.edgeFinset.card := by
  rw [ierHomDensity_def]
  let gClamp : (V → ℝ) → ℝ := fun x ↦ ∏ e ∈ H.edgeFinset,
    Sym2.lift ⟨fun a b ↦ f (max (x a) 0) (max (x b) 0),
      fun a b ↦ hf.symm (le_max_right _ _) (le_max_right _ _)⟩ e
  have hg_meas : Measurable gClamp := Finset.measurable_prod _ fun e _ ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      have hpair : Continuous fun x : V → ℝ ↦ (max (x a) 0, max (x b) 0) :=
        ((continuous_apply a).max continuous_const).prodMk
          ((continuous_apply b).max continuous_const)
      exact (hf.continuousOn.comp_continuous hpair
        fun x ↦ ⟨le_max_right (x a) 0, le_max_right (x b) 0⟩).measurable
  have hg_nonneg (x : V → ℝ) : 0 ≤ gClamp x := Finset.prod_nonneg fun e _ ↦ by
    induction e using Sym2.ind with
    | _ _ _ => exact hf.nonneg (le_max_right _ _) (le_max_right _ _)
  have hg_le (x : V → ℝ) : gClamp x ≤ C_f ^ H.edgeFinset.card := by
    dsimp only [gClamp]
    calc ∏ e ∈ H.edgeFinset, _ ≤ ∏ _e ∈ H.edgeFinset, (C_f : ℝ) := by
          gcongr with e _
          · intro e₀ _; induction e₀ using Sym2.ind with
            | _ _ _ => exact hf.nonneg (le_max_right _ _) (le_max_right _ _)
          · induction e using Sym2.ind with
            | _ _ _ => exact hC (le_max_right _ _) (le_max_right _ _)
      _ = C_f ^ H.edgeFinset.card := Finset.prod_const C_f
  have hae_eq : (fun x : V → ℝ ↦ ∏ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun a b ↦ (f (x a) (x b) + f (x b) (x a)) / 2, fun a b ↦ by ring⟩ e) =ᵐ[
        Measure.pi fun _ : V ↦ (μ_w : Measure ℝ)] gClamp :=
    (ae_forall_nonneg_pi hμ).mono fun x hx ↦ Finset.prod_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, max_eq_left (hx a), max_eq_left (hx b), hf.symm (hx a) (hx b)]
        ring
  have hint : Integrable gClamp (Measure.pi fun _ : V ↦ (μ_w : Measure ℝ)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max (C_f ^ H.edgeFinset.card) 0)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
        exact (hg_le x).trans (le_max_left _ _))
  rw [integral_congr_ae hae_eq]
  exact (integral_mono hint (integrable_const _) hg_le).trans_eq (by simp)

/-- Canonical extension of a `[0, 1]`-bounded `IsIERKernel` to a `TauCeti.DenseGraphLimits.Graphon`
on `(ℝ, μ_w)`. -/
def ierKernelToGraphon (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f)
    (hle : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ 1) (μ_w : ProbabilityMeasure ℝ) :
    TauCeti.DenseGraphLimits.Graphon ℝ (μ_w : Measure ℝ) where
  toSymmKernel := ierKernelToSymmKernel f hf (μ_w : Measure ℝ)
  mem01' x y := ⟨hf.nonneg (le_max_right x 0) (le_max_right y 0),
    hle (le_max_right x 0) (le_max_right y 0)⟩

@[simp]
theorem ierKernelToGraphon_apply (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f)
    (hle : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ 1) (μ_w : ProbabilityMeasure ℝ) (x y : ℝ) :
    ierKernelToGraphon f hf hle μ_w x y = f (max x 0) (max y 0) := by rfl

/-- Bridge identifying `ierHomDensity` with `TauCeti.DenseGraphLimits.homDensity` for `[0, 1]`
kernels. -/
theorem ierHomDensity_eq_homDensity {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    (hle : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ 1) {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Iio 0) = 0) :
    ierHomDensity H f μ_w =
      TauCeti.DenseGraphLimits.homDensity H (ierKernelToGraphon f hf hle μ_w) := by
  rw [ierHomDensity_def, TauCeti.DenseGraphLimits.homDensity_def]
  refine integral_congr_ae ((ae_forall_nonneg_pi hμ).mono fun x hx ↦
    Finset.prod_congr rfl fun e _ ↦ ?_)
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk, TauCeti.DenseGraphLimits.edgeFactor_mk, ierKernelToGraphon_apply,
      max_eq_left (hx a), max_eq_left (hx b), hf.symm (hx a) (hx b)]
    ring

/-! ### 4. Symmetric Bernoulli adjacency ensembles and scaled operators -/

/-- Upper-triangular matrix index type `{ij : Fin N × Fin N // ij.2 ≤ ij.1}`. -/
abbrev UpperTriIndex (N : ℕ) : Type := {ij : Fin N × Fin N // ij.2 ≤ ij.1}

theorem upperTriIndex_def (N : ℕ) : UpperTriIndex N = {ij : Fin N × Fin N // ij.2 ≤ ij.1} := by rfl

/-- Canonical symmetric projection of `(i, j) : Fin N × Fin N` onto `UpperTriIndex N`. -/
def upperTriOfPair {N : ℕ} (i j : Fin N) : UpperTriIndex N :=
  if h : j ≤ i then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

theorem upperTriOfPair_def {N : ℕ} (i j : Fin N) :
    upperTriOfPair i j = if h : j ≤ i then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩ := by rfl

/-- Symmetry `upperTriOfPair i j = upperTriOfPair j i`. -/
theorem upperTriOfPair_symm {N : ℕ} (i j : Fin N) : upperTriOfPair i j = upperTriOfPair j i := by
  rw [upperTriOfPair_def, upperTriOfPair_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [not_le.mpr hij, hij.le]
  · simp
  · simp [hji.le, not_le.mpr hji]

@[simp]
theorem upperTriOfPair_coe {N : ℕ} (e : UpperTriIndex N) : upperTriOfPair e.1.1 e.1.2 = e := by
  rw [upperTriOfPair_def]; split_ifs with h
  · rfl
  · exact absurd e.2 h

private lemma isHermitian_of_isSymm_real {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA

private lemma isSymm_of_isHermitian_real {n : Type*} {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA

/-- Symmetric `{0, 1}`-valued random `N × N` matrix with independent upper-triangular entries
`{M ω i j : i ≥ j}` of marginal edge probabilities `p i j`. -/
def IsSymmetricBernoulliMatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (M : Ω → Matrix (Fin N) (Fin N) ℝ) (p : Fin N → Fin N → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1) ∧
    (∀ ω, (M ω).IsSymm ∧ ∀ i j, M ω i j = 0 ∨ M ω i j = 1) ∧
    (∀ i j, Measurable fun ω ↦ M ω i j) ∧
    iIndepFun (fun e : UpperTriIndex N ↦ fun ω ↦ M ω e.1.1 e.1.2) P ∧
    ∀ e : UpperTriIndex N, P.real {ω | M ω e.1.1 e.1.2 = 1} = p e.1.1 e.1.2

theorem isSymmetricBernoulliMatrix_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (M : Ω → Matrix (Fin N) (Fin N) ℝ) (p : Fin N → Fin N → ℝ) :
    IsSymmetricBernoulliMatrix P M p =
      (IsProbabilityMeasure P ∧ (∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1) ∧
        (∀ ω, (M ω).IsSymm ∧ ∀ i j, M ω i j = 0 ∨ M ω i j = 1) ∧
        (∀ i j, Measurable fun ω ↦ M ω i j) ∧
        iIndepFun (fun e : UpperTriIndex N ↦ fun ω ↦ M ω e.1.1 e.1.2) P ∧
        ∀ e : UpperTriIndex N, P.real {ω | M ω e.1.1 e.1.2 = 1} = p e.1.1 e.1.2) := by rfl

/-- Matrix symmetry `(M ω).IsSymm` of a symmetric Bernoulli random matrix. -/
theorem IsSymmetricBernoulliMatrix.isSymm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) (ω : Ω) : (M ω).IsSymm := (h.2.2.1 ω).1

/-- Real symmetric Bernoulli matrices are Hermitian. -/
theorem IsSymmetricBernoulliMatrix.isHermitian {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) (ω : Ω) : (M ω).IsHermitian :=
  isHermitian_of_isSymm_real (h.isSymm ω)

/-- Squared entries of a `{0, 1}` Bernoulli matrix equal the entries themselves. -/
theorem IsSymmetricBernoulliMatrix.entry_sq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) (ω : Ω) (i j : Fin N) :
    (M ω i j) ^ 2 = M ω i j := by
  rcases (h.2.2.1 ω).2 i j with h0 | h1 <;> simp [*]

/-- Marginal probability `P.real {ω | M ω i j = 1} = p i j` for all `i, j : Fin N`. -/
theorem IsSymmetricBernoulliMatrix.prob_entry_eq_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) (i j : Fin N) :
    P.real {ω | M ω i j = 1} = p i j := by
  by_cases hij : j ≤ i
  · exact h.2.2.2.2.2 ⟨(i, j), hij⟩
  · have hset : {ω | M ω i j = 1} = {ω | M ω j i = 1} := by ext ω; simp [(h.isSymm ω).apply i j]
    rw [hset, h.2.2.2.2.2 ⟨(j, i), le_of_not_ge hij⟩, (h.2.1 i j).1]

/-- Entrywise integrability of a symmetric Bernoulli matrix. -/
theorem IsSymmetricBernoulliMatrix.integrable_entry {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) (i j : Fin N) :
    Integrable (fun ω ↦ M ω i j) P := by
  have := h.1
  refine Integrable.of_bound (h.2.2.2.1 i j).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rcases (h.2.2.1 ω).2 i j with h0 | h1 <;> simp [*]

/-- Expected value `∫ ω, M ω i j ∂P = p i j` of any entry of a symmetric Bernoulli matrix. -/
theorem IsSymmetricBernoulliMatrix.integral_entry {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) (i j : Fin N) :
    ∫ ω, M ω i j ∂P = p i j := by
  have := h.1
  let s : Set Ω := (fun ω ↦ M ω i j) ⁻¹' ({1} : Set ℝ)
  have hcongr : ∫ ω, M ω i j ∂P = ∫ ω, s.indicator (1 : Ω → ℝ) ω ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by rcases (h.2.2.1 ω).2 i j with h0 | h1 <;> simp [s, *])
  rw [hcongr, integral_indicator_one ((h.2.2.2.1 i j) (measurableSet_singleton 1))]
  exact h.prob_entry_eq_one i j

/-- Clamped inhomogeneous Erdős–Rényi connection probability `(ε_N * f (w_N i) (w_N j)) ∧ 1`. -/
def ierEdgeProb (ε_N : ℝ) (f : ℝ → ℝ → ℝ) (w_N : ℕ → ℝ) (i j : ℕ) : ℝ :=
  min (max (ε_N * f (w_N i) (w_N j)) 0) 1

theorem ierEdgeProb_def (ε_N : ℝ) (f : ℝ → ℝ → ℝ) (w_N : ℕ → ℝ) (i j : ℕ) :
    ierEdgeProb ε_N f w_N i j = min (max (ε_N * f (w_N i) (w_N j)) 0) 1 := by rfl

/-- `ierEdgeProb` always lies in `[0, 1]`. -/
theorem ierEdgeProb_mem_Icc (ε_N : ℝ) (f : ℝ → ℝ → ℝ) (w_N : ℕ → ℝ) (i j : ℕ) :
    0 ≤ ierEdgeProb ε_N f w_N i j ∧ ierEdgeProb ε_N f w_N i j ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- Upper bound `ierEdgeProb ε_N f w_N i j ≤ ε_N * f (w_N i) (w_N j)` for non-negative inputs. -/
theorem ierEdgeProb_le_mul {ε_N : ℝ} {f : ℝ → ℝ → ℝ} {w_N : ℕ → ℝ} {i j : ℕ}
    (hε : 0 ≤ ε_N) (hf : IsIERKernel f) (hi : 0 ≤ w_N i) (hj : 0 ≤ w_N j) :
    ierEdgeProb ε_N f w_N i j ≤ ε_N * f (w_N i) (w_N j) := by
  rw [ierEdgeProb_def, max_eq_left (mul_nonneg hε (hf.nonneg hi hj))]; exact min_le_left _ _

@[simp]
theorem ierEdgeProb_eq_mul_of_le_one {ε_N : ℝ} {f : ℝ → ℝ → ℝ} {w_N : ℕ → ℝ} {i j : ℕ}
    (h0 : 0 ≤ ε_N * f (w_N i) (w_N j)) (h1 : ε_N * f (w_N i) (w_N j) ≤ 1) :
    ierEdgeProb ε_N f w_N i j = ε_N * f (w_N i) (w_N j) := by
  rw [ierEdgeProb_def, max_eq_left h0, min_eq_left h1]

/-- Sequence of inhomogeneous Erdős–Rényi random adjacency matrices across dimensions `N : ℕ`. -/
def IsIERAdjacencyEnsemble {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (ε : ℕ → ℝ) (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ N : ℕ, IsSymmetricBernoulliMatrix (P N) (M N)
    (fun i j ↦ ierEdgeProb (ε N) f (w N) i.val j.val)

theorem isIERAdjacencyEnsemble_def {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (ε : ℕ → ℝ) (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ) :
    IsIERAdjacencyEnsemble P M ε f w = ∀ N : ℕ, IsSymmetricBernoulliMatrix (P N) (M N)
      (fun i j ↦ ierEdgeProb (ε N) f (w N) i.val j.val) := by rfl

/-- Level-`N` `IsSymmetricBernoulliMatrix` projection of `IsIERAdjacencyEnsemble`. -/
theorem IsIERAdjacencyEnsemble.symmBernoulli {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) :
    IsSymmetricBernoulliMatrix (P N) (M N)
      (fun i j ↦ ierEdgeProb (ε N) f (w N) i.val j.val) := hM N

/-- Clamping map from `ℝ` into `unitInterval` (`[0, 1]`). -/
def clampUnitInterval (t : ℝ) : unitInterval :=
  ⟨min (max t 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem clampUnitInterval_def (t : ℝ) :
    clampUnitInterval t =
      ⟨min (max t 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩ := by rfl

/-- For `t ∈ [0, 1]`, `clampUnitInterval t` coerces back to `t`. -/
theorem coe_clampUnitInterval_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (clampUnitInterval t : ℝ) = t := by
  rw [clampUnitInterval_def]; change min (max t 0) 1 = t; rw [max_eq_left h0, min_eq_left h1]

/-- Canonical finite product sample space `UpperTriIndex N → Bool`. -/
abbrev canonicalBernoulliSpace (N : ℕ) : Type := UpperTriIndex N → Bool

theorem canonicalBernoulliSpace_def (N : ℕ) :
    canonicalBernoulliSpace N = (UpperTriIndex N → Bool) := by rfl

/-- Canonical independent product probability measure on `canonicalBernoulliSpace N`. -/
def canonicalBernoulliMeasure {N : ℕ} (p : Fin N → Fin N → ℝ) :
    Measure (canonicalBernoulliSpace N) :=
  Measure.pi fun e : UpperTriIndex N ↦
    bernoulliMeasure true false (clampUnitInterval (p e.1.1 e.1.2))

theorem canonicalBernoulliMeasure_def {N : ℕ} (p : Fin N → Fin N → ℝ) :
    canonicalBernoulliMeasure p = Measure.pi fun e : UpperTriIndex N ↦
      bernoulliMeasure true false (clampUnitInterval (p e.1.1 e.1.2)) := by rfl

/-- Canonical `Measure.pi` Bernoulli measure is a probability measure. -/
instance instIsProbabilityMeasureCanonicalBernoulliMeasure {N : ℕ} (p : Fin N → Fin N → ℝ) :
    IsProbabilityMeasure (canonicalBernoulliMeasure p) := by
  rw [canonicalBernoulliMeasure_def]; infer_instance

/-- Canonical symmetric `{0, 1}` matrix associated to `ω : canonicalBernoulliSpace N`. -/
def canonicalBernoulliMatrix (N : ℕ) (ω : canonicalBernoulliSpace N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if ω (upperTriOfPair i j) then 1 else 0

theorem canonicalBernoulliMatrix_def (N : ℕ) (ω : canonicalBernoulliSpace N) :
    canonicalBernoulliMatrix N ω = Matrix.of fun i j ↦ if ω (upperTriOfPair i j) then 1 else 0 := by
  rfl

@[simp]
theorem canonicalBernoulliMatrix_apply_upper (N : ℕ) (ω : canonicalBernoulliSpace N)
    (e : UpperTriIndex N) :
    canonicalBernoulliMatrix N ω e.1.1 e.1.2 = if ω e then 1 else 0 := by
  rw [canonicalBernoulliMatrix_def, Matrix.of_apply, upperTriOfPair_coe]

/-- Canonical `Measure.pi` realization of `IsSymmetricBernoulliMatrix`. -/
theorem isSymmetricBernoulliMatrix_canonical {N : ℕ} {p : Fin N → Fin N → ℝ}
    (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1) :
    IsSymmetricBernoulliMatrix (canonicalBernoulliMeasure p) (canonicalBernoulliMatrix N) p := by
  refine ⟨inferInstance, hp, fun ω ↦ ⟨?_, fun i j ↦ ?_⟩, fun _ _ ↦ measurable_of_countable _,
    ?_, fun e ↦ ?_⟩
  · ext i j
    simp only [canonicalBernoulliMatrix_def, transpose_apply, of_apply, upperTriOfPair_symm j i]
  · simp only [canonicalBernoulliMatrix_def, of_apply]; split_ifs <;> simp
  · simp_rw [canonicalBernoulliMatrix_apply_upper, canonicalBernoulliMeasure_def]
    exact iIndepFun_pi (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
  · simp_rw [canonicalBernoulliMatrix_apply_upper]
    have hset : {ω : canonicalBernoulliSpace N | (if ω e then (1 : ℝ) else 0) = 1} =
        Function.eval e ⁻¹' ({true} : Set Bool) := by ext ω; cases ω e <;> simp
    have hmp := measurePreserving_eval (fun e' : UpperTriIndex N ↦
      bernoulliMeasure true false (clampUnitInterval (p e'.1.1 e'.1.2))) e
    rw [hset, canonicalBernoulliMeasure_def, measureReal_def,
      ← Measure.map_apply hmp.measurable (measurableSet_singleton true), hmp.map_eq,
      ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
      coe_clampUnitInterval_of_mem (hp e.1.1 e.1.2).2.1 (hp e.1.1 e.1.2).2.2]

/-- Canonical `Measure.pi` realization of `IsIERAdjacencyEnsemble`. -/
theorem isIERAdjacencyEnsemble_canonical {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hf : IsIERKernel f) (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) :
    IsIERAdjacencyEnsemble
      (fun N ↦ canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε N) f (w N) i.val j.val)
      canonicalBernoulliMatrix ε f w :=
  fun N ↦ isSymmetricBernoulliMatrix_canonical fun i j ↦
    ⟨by simp only [ierEdgeProb_def, hf.symm (hw N i) (hw N j)],
      (ierEdgeProb_mem_Icc (ε N) f (w N) i.val j.val).1,
      (ierEdgeProb_mem_Icc (ε N) f (w N) i.val j.val).2⟩

/-- Sparse-regime scaled adjacency matrix `(√lam)⁻¹ • M`. -/
def sparseScaledAdj (lam : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (Real.sqrt lam)⁻¹ • M

theorem sparseScaledAdj_def (lam : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    sparseScaledAdj lam M = (Real.sqrt lam)⁻¹ • M := by rfl

@[simp]
theorem sparseScaledAdj_apply (lam : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    sparseScaledAdj lam M i j = (Real.sqrt lam)⁻¹ * M i j := by rfl

/-- Dense-regime variance-scaled adjacency matrix `(√(N * ε_N * (1 - ε_N)))⁻¹ • M`. -/
def denseScaledAdj (N : ℕ) (ε_N : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (Real.sqrt ((N : ℝ) * ε_N * (1 - ε_N)))⁻¹ • M

theorem denseScaledAdj_def (N : ℕ) (ε_N : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    denseScaledAdj N ε_N M = (Real.sqrt ((N : ℝ) * ε_N * (1 - ε_N)))⁻¹ • M := by rfl

@[simp]
theorem denseScaledAdj_apply (N : ℕ) (ε_N : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    denseScaledAdj N ε_N M i j = (Real.sqrt ((N : ℝ) * ε_N * (1 - ε_N)))⁻¹ * M i j := by rfl

/-- Matrix obtained from `A` by setting all diagonal entries to `0`. -/
def zeroDiag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else A i j

theorem zeroDiag_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    zeroDiag A = Matrix.of fun i j ↦ if i = j then 0 else A i j := by rfl

@[simp]
theorem zeroDiag_apply_diag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    zeroDiag A i i = 0 := by simp [zeroDiag_def]

@[simp]
theorem zeroDiag_apply_of_ne {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N} (hij : i ≠ j) :
    zeroDiag A i j = A i j := by simp [zeroDiag_def, hij]

/-- `sparseScaledAdj` preserves Hermiticity of real symmetric matrices. -/
theorem isHermitian_sparseScaledAdj (lam : ℝ) {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) : (sparseScaledAdj lam M).IsHermitian :=
  isHermitian_of_isSymm_real (by ext i j; simp [sparseScaledAdj_def, hM.apply i j])

/-- `denseScaledAdj` preserves Hermiticity of real symmetric matrices. -/
theorem isHermitian_denseScaledAdj (N : ℕ) (ε_N : ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) : (denseScaledAdj N ε_N M).IsHermitian :=
  isHermitian_of_isSymm_real (by ext i j; simp [denseScaledAdj_def, hM.apply i j])

/-- `zeroDiag` preserves symmetry. -/
theorem isSymm_zeroDiag {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (zeroDiag A).IsSymm := by
  ext i j; by_cases h : i = j
  · subst h; simp [zeroDiag_def]
  · simp [zeroDiag_def, h, Ne.symm h, hA.apply i j]

/-- `zeroDiag` preserves Hermiticity on real matrices. -/
theorem isHermitian_zeroDiag {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (zeroDiag A).IsHermitian :=
  isHermitian_of_isSymm_real (isSymm_zeroDiag (isSymm_of_isHermitian_real hA))

/-- Hermiticity of `sparseScaledAdj lam (M N ω)` for an `IsIERAdjacencyEnsemble`. -/
theorem IsIERAdjacencyEnsemble.isHermitian_sparseScaledAdj {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (lam : ℝ) (N : ℕ) (ω : Ω N) :
    (sparseScaledAdj lam (M N ω)).IsHermitian :=
  Papers.arxiv_2312_02805.isHermitian_sparseScaledAdj lam ((hM.symmBernoulli N).isSymm ω)

/-- Hermiticity of `denseScaledAdj N (ε N) (M N ω)` for an `IsIERAdjacencyEnsemble`. -/
theorem IsIERAdjacencyEnsemble.isHermitian_denseScaledAdj {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) (ω : Ω N) :
    (denseScaledAdj N (ε N) (M N ω)).IsHermitian :=
  Papers.arxiv_2312_02805.isHermitian_denseScaledAdj N (ε N) ((hM.symmBernoulli N).isSymm ω)

/-- Hermiticity of the centered dense-scaled adjacency matrix for an `IsIERAdjacencyEnsemble`. -/
theorem IsIERAdjacencyEnsemble.isHermitian_centered_denseScaledAdj {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) (ω : Ω N) :
    (denseScaledAdj N (ε N)
      (M N ω - Matrix.of fun i j ↦ ierEdgeProb (ε N) f (w N) i.val j.val)).IsHermitian :=
  Papers.arxiv_2312_02805.isHermitian_denseScaledAdj N (ε N)
    (by ext i j; simp [((hM.symmBernoulli N).isSymm ω).apply i j, ((hM.symmBernoulli N).2.1 j i).1])

end Papers.arxiv_2312_02805

end
