module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099 (v1),
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.GaussianSmartPath
public import Papers.arxiv_2308_09099.OverlapMomentBounds

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Gaussian Envelope, Truncation, and Separable Derivative Products

This module formalizes Talagrand's Gaussian smart-path derivative identity, the smooth Gaussian
derivative moment hypothesis for cavity test functions, independent species-wise Gaussian probes,
sub-Gaussian-square growth envelopes, smooth bump truncations, and separable derivative products for
the multi-species Sherrington--Kirkpatrick (MSK) model, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09099.lem_derivative_smart_path`: Gaussian smart-path derivative formula
  expressing $\phi'(r) = \frac{1}{2} \sum_{i, j} (\mathbb{E}[u_i u_j] - \mathbb{E}[v_i v_j])
  \mathbb{E}[\partial_i \partial_j F(u^r)]$.
- `Papers.arxiv_2308_09099.HasGaussianDerivMoments`: smoothness and Gaussian derivative
  integrability condition $U \in C^\infty(\mathbb{R})$ with $\mathbb{E}|U^{(\ell)}(z)|^k < \infty$
  for all $\ell, k \ge 1$ and every real Gaussian distribution.
- `Papers.arxiv_2308_09099.IsMskProbe`: independent centered Gaussian probe vector
  $\{\eta_j^s\}_{j=1}^N$ with variances $\Delta^2_{s, t(j)}$, independent of the MSK disorder.
- `Papers.arxiv_2308_09099.centeredSpin`: centered spin $\bar{\sigma}_j = \sigma_j -
  \langle \sigma_j \rangle$.
- `Papers.arxiv_2308_09099.truncSmoothU`: smooth compactly supported bump truncation of $U$ with
  uniform sub-Gaussian-square derivative moments (`integral_centered_truncSmoothU_pow_le`).
- `Papers.arxiv_2308_09099.sepDerivProd`: separable product $\prod_\ell f^{(o_\ell)}(x_\ell)$ with
  second-order directional derivative recursion (`sepDerivProd_fderiv2`) and bounded $C^2$ norms
  (`sepDerivProd_c2_bounds`).

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Section 2):
- `\label{lem:derivative}` (`main.tex:292-298`): `lem_derivative_smart_path`.
- `\eqref{cond:der}` (`main.tex:181-183`): `HasGaussianDerivMoments`.
- Probe and centered-spin definitions (`main.tex:183-189`, `main.tex:305-316`): `IsMskProbe`,
  `centeredSpin`, `upperDisorder`, `matOfUpper`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### 1. Smart-Path Derivative Lemma and Probe Definitions -/

section SmartPathAndProbeDefs

/-- Gaussian smart-path derivative formula for $u^r_i = \sqrt{r} u_i + \sqrt{1 - r} v_i$ on
$r \in (0, 1)$ with independent centered Gaussian vectors $u, v$ and $F \in C^2(\mathbb{R}^I)$ of
polynomial growth up to second order. -/
theorem lem_derivative_smart_path
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {u v : Ω → (ι → ℝ)} (hu : HasGaussianLaw u P) (hv : HasGaussianLaw v P)
    (hu_mean : ∀ i : ι, ∫ ω, u ω i ∂P = 0) (hv_mean : ∀ i : ι, ∫ ω, v ω i ∂P = 0)
    (huv : IndepFun u v P)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_poly : ∃ (C : ℝ) (m : ℕ), ∀ x : ι → ℝ,
      |F x| ≤ C * (1 + ‖x‖) ^ m ∧ ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m ∧
        ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * (1 + ‖x‖) ^ m)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun s ↦ ∫ ω, F (gaussianSmartPath u v s ω) ∂P) r =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        ((∫ ω, u ω i * u ω j ∂P) - (∫ ω, v ω i * v ω j ∂P)) *
          ∫ ω, fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1))
            (gaussianSmartPath u v r ω) (Pi.single i 1) ∂P :=
  (hasDerivAt_integral_gaussianSmartPath hu hv hu_mean hv_mean huv hF hF_poly hr).deriv

/-- Smoothness and Gaussian derivative moment condition on $U : \mathbb{R} \to \mathbb{R}$:
$U \in C^\infty(\mathbb{R})$ and $\mathbb{E}|U^{(\ell)}(z)|^k < \infty$ for all integers
$\ell, k \ge 1$ and every real Gaussian distribution $\mathcal{N}(\mu, v)$. -/
def HasGaussianDerivMoments (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) U ∧
    ∀ (ℓ k : ℕ), 1 ≤ ℓ → 1 ≤ k →
      ∀ (μ : ℝ) (v : ℝ≥0),
        Integrable (fun x : ℝ ↦ |iteratedDeriv ℓ U x| ^ k) (gaussianReal μ v)

/-- Definitional unfolding of `HasGaussianDerivMoments`. -/
theorem hasGaussianDerivMoments_def (U : ℝ → ℝ) :
    HasGaussianDerivMoments U =
      (ContDiff ℝ (⊤ : ℕ∞) U ∧
        ∀ (ℓ k : ℕ), 1 ≤ ℓ → 1 ≤ k →
          ∀ (μ : ℝ) (v : ℝ≥0),
            Integrable (fun x : ℝ ↦ |iteratedDeriv ℓ U x| ^ k) (gaussianReal μ v)) := by rfl

@[simp]
theorem hasGaussianDerivMoments_iff {U : ℝ → ℝ} :
    HasGaussianDerivMoments U ↔
      ContDiff ℝ (⊤ : ℕ∞) U ∧
        ∀ (ℓ k : ℕ), 1 ≤ ℓ → 1 ≤ k →
          ∀ (μ : ℝ) (v : ℝ≥0),
            Integrable (fun x : ℝ ↦ |iteratedDeriv ℓ U x| ^ k) (gaussianReal μ v) := by
  exact Iff.rfl

/-- Upper-triangular disorder array $\{g_{i, j}\}_{i < j}$ governing the MSK Hamiltonian. -/
def upperDisorder {N : ℕ} (g : Fin N → Fin N → ℝ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) : ℝ :=
  g p.1.1 p.1.2

/-- Definitional unfolding of `upperDisorder`. -/
theorem upperDisorder_def {N : ℕ} (g : Fin N → Fin N → ℝ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) :
    upperDisorder g p = g p.1.1 p.1.2 := by rfl

@[simp]
theorem upperDisorder_apply {N : ℕ} (g : Fin N → Fin N → ℝ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) :
    upperDisorder g p = g p.1.1 p.1.2 := by rfl

/-- Canonical extension of an upper-triangular disorder tuple to a symmetric $N \times N$ array
with zero diagonal. -/
def matOfUpper {N : ℕ} (u : {p : Fin N × Fin N // p.1 < p.2} → ℝ) (i j : Fin N) : ℝ :=
  if hij : i < j then u ⟨(i, j), hij⟩
  else if hji : j < i then u ⟨(j, i), hji⟩
  else 0

/-- Definitional unfolding of `matOfUpper`. -/
theorem matOfUpper_def {N : ℕ} (u : {p : Fin N × Fin N // p.1 < p.2} → ℝ) (i j : Fin N) :
    matOfUpper u i j =
      if hij : i < j then u ⟨(i, j), hij⟩
      else if hji : j < i then u ⟨(j, i), hji⟩
      else 0 := by rfl

/-- Entrywise continuity of `matOfUpper`. -/
theorem continuous_matOfUpper_apply {N : ℕ} (i j : Fin N) :
    Continuous (fun u : {p : Fin N × Fin N // p.1 < p.2} → ℝ ↦ matOfUpper u i j) := by
  simp only [matOfUpper_def]
  split_ifs with hij hji
  · exact continuous_apply (⟨(i, j), hij⟩ : {p : Fin N × Fin N // p.1 < p.2})
  · exact continuous_apply (⟨(j, i), hji⟩ : {p : Fin N × Fin N // p.1 < p.2})
  · exact continuous_const

/-- `mskCoupling` depends on $g$ only through `upperDisorder g`. -/
theorem mskCoupling_matOfUpper {N : ℕ} (β : ℝ) (g : Fin N → Fin N → ℝ) :
    mskCoupling β N (matOfUpper (upperDisorder g)) = mskCoupling β N g := by
  ext i j
  simp only [mskCoupling_apply, matOfUpper_def, upperDisorder_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji, lt_asymm hji]

/-- `mskExpect` depends on $g$ only through `upperDisorder g`. -/
theorem mskExpect_matOfUpper {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    (f : (Fin N → Bool) → ℝ) :
    mskExpect β h N (matOfUpper (upperDisorder g)) f = mskExpect β h N g f := by
  simp only [mskExpect_def, mskCoupling_matOfUpper]

/-- `mskField` depends on $g$ only through `upperDisorder g`. -/
theorem mskField_matOfUpper {N : ℕ} (β : ℝ) (g : Fin N → Fin N → ℝ) :
    mskField β N (matOfUpper (upperDisorder g)) = mskField β N g := by
  ext σ
  simp only [mskField_def, matOfUpper_def, upperDisorder_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  simp [hij]

/-- Independent centered Gaussian probe vector $\{\eta_j^s\}_{j=1}^N$ for species $s$, with
variances $\mathbb{E}[(\eta_j^s)^2] = \Delta^2_{s, \mathrm{species}(j)}$ and independent of the
upper-triangular MSK disorder `upperDisorder (g ω)`. -/
def IsMskProbe {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (species : Fin N → Fin m)
    (s : Fin m) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : Ω → Fin N → Fin N → ℝ) (η : Ω → Fin N → ℝ) : Prop :=
  (∀ j : Fin N, Measurable (fun ω ↦ η ω j)) ∧
    iIndepFun (fun (j : Fin N) (ω : Ω) ↦ η ω j) P ∧
    (∀ j : Fin N,
      HasLaw (fun ω ↦ η ω j) (gaussianReal 0 (Real.toNNReal (Δ2 s (species j)))) P) ∧
    IndepFun (fun ω ↦ upperDisorder (g ω)) η P

/-- Definitional unfolding of `IsMskProbe`. -/
theorem isMskProbe_def {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (species : Fin N → Fin m)
    (s : Fin m) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : Ω → Fin N → Fin N → ℝ) (η : Ω → Fin N → ℝ) :
    IsMskProbe Δ2 species s P g η =
      ((∀ j : Fin N, Measurable (fun ω ↦ η ω j)) ∧
        iIndepFun (fun (j : Fin N) (ω : Ω) ↦ η ω j) P ∧
        (∀ j : Fin N,
          HasLaw (fun ω ↦ η ω j) (gaussianReal 0 (Real.toNNReal (Δ2 s (species j)))) P) ∧
        IndepFun (fun ω ↦ upperDisorder (g ω)) η P) := by rfl

@[simp]
theorem isMskProbe_iff {m N : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ} {species : Fin N → Fin m}
    {s : Fin m} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ} :
    IsMskProbe Δ2 species s P g η ↔
      (∀ j : Fin N, Measurable (fun ω ↦ η ω j)) ∧
        iIndepFun (fun (j : Fin N) (ω : Ω) ↦ η ω j) P ∧
        (∀ j : Fin N,
          HasLaw (fun ω ↦ η ω j) (gaussianReal 0 (Real.toNNReal (Δ2 s (species j)))) P) ∧
        IndepFun (fun ω ↦ upperDisorder (g ω)) η P := by exact Iff.rfl

/-- Centered spin $\bar{\sigma}_j = \sigma_j - \langle \sigma_j \rangle$ under the finite-volume
MSK Gibbs expectation. -/
noncomputable def centeredSpin {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) (j : Fin N) : ℝ :=
  isingSpin (σ j) - mskExpect β h N g (fun τ ↦ isingSpin (τ j))

/-- Definitional unfolding of `centeredSpin`. -/
theorem centeredSpin_def {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) (j : Fin N) :
    centeredSpin β h g σ j =
      isingSpin (σ j) - mskExpect β h N g (fun τ ↦ isingSpin (τ j)) := by rfl

@[simp]
theorem centeredSpin_apply {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) (j : Fin N) :
    centeredSpin β h g σ j =
      isingSpin (σ j) - mskExpect β h N g (fun τ ↦ isingSpin (τ j)) := by rfl

/-- `centeredSpin` depends on $g$ only through `upperDisorder g`. -/
theorem centeredSpin_matOfUpper {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) (j : Fin N) :
    centeredSpin β h (matOfUpper (upperDisorder g)) σ j = centeredSpin β h g σ j := by
  simp only [centeredSpin_def, mskExpect_matOfUpper]

/-- Expressing `mskExpect` as a finite sum weighted by `replicaWeight`. -/
theorem mskExpect_eq_sum_replicaWeight {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    (f : (Fin N → Bool) → ℝ) :
    mskExpect β h N g f =
      ∑ σ : Fin N → Bool, replicaWeight h (mskField β N g) σ * f σ := by
  have hfin : @Finset.univ (Fin N → Bool) (Fintype.ofFinite _) = Finset.univ := by
    congr 1; exact Subsingleton.elim _ _
  have hfeq : (fun τ : Fin N → Bool ↦
      β / Real.sqrt N *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          g i j * isingSpin (τ i) * isingSpin (τ j)) = mskField β N g := by
    ext τ; exact (mskField_def β N g τ).symm
  rw [mskExpect_def, isingExpect_eq_sum, ← mskPartition_def, hfin, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hw := replicaWeight_eq_gibbs (β := β) (h := h) g σ
  rw [hfeq] at hw
  rw [hw]; ring

/-- Every Gibbs magnetization satisfies $|\langle \sigma_j \rangle| \le 1$. -/
theorem abs_mskExpect_spin_le_one {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ) (j : Fin N) :
    |mskExpect β h N g (fun τ ↦ isingSpin (τ j))| ≤ 1 := by
  rw [mskExpect_eq_sum_replicaWeight]
  obtain ⟨hw_nn, _, hw_sum⟩ := replicaWeight_bounds h (mskField β N g)
  calc |∑ σ : Fin N → Bool, replicaWeight h (mskField β N g) σ * isingSpin (σ j)|
      ≤ ∑ σ : Fin N → Bool, |replicaWeight h (mskField β N g) σ * isingSpin (σ j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Fin N → Bool, replicaWeight h (mskField β N g) σ := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nn σ), abs_isingSpin, mul_one]
    _ = 1 := hw_sum

/-- Uniform bound $|\bar{\sigma}_j| \le 2$. -/
theorem abs_centeredSpin_le_two {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) (j : Fin N) :
    |centeredSpin β h g σ j| ≤ 2 := by
  rw [centeredSpin_def]
  have h1 : |isingSpin (σ j)| = 1 := abs_isingSpin (σ j)
  have h2 := abs_mskExpect_spin_le_one β h g j
  linarith [abs_sub (isingSpin (σ j)) (mskExpect β h N g (fun τ ↦ isingSpin (τ j)))]

/-- Under the Gibbs weights `replicaWeight`, the centered spin has mean zero. -/
theorem sum_replicaWeight_centeredSpin_eq_zero {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    (j : Fin N) :
    ∑ σ : Fin N → Bool, replicaWeight h (mskField β N g) σ * centeredSpin β h g σ j = 0 := by
  obtain ⟨_, _, hw_sum⟩ := replicaWeight_bounds h (mskField β N g)
  simp only [centeredSpin_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
    mskExpect_eq_sum_replicaWeight, sub_self]

end SmartPathAndProbeDefs

/-! ### 2. Sub-Gaussian-Square Envelope and Smooth Truncation -/

section SubGaussianEnvelopeAndTruncation

private lemma prod_nonneg_le_sum_pow {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ)
    (hb : ∀ ℓ, 0 ≤ b ℓ) :
    ∏ ℓ : Fin n, b ℓ ≤ ∑ ℓ : Fin n, b ℓ ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_max⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  calc ∏ ℓ : Fin n, b ℓ
      ≤ ∏ _ℓ : Fin n, b ℓ₀ :=
        Finset.prod_le_prod₀ (fun ℓ _ ↦ hb ℓ) (fun ℓ _ ↦ hℓ₀_max ℓ (Finset.mem_univ ℓ))
    _ = b ℓ₀ ^ n := by simp
    _ ≤ ∑ ℓ : Fin n, b ℓ ^ n :=
        Finset.single_le_sum (fun ℓ _ ↦ pow_nonneg (hb ℓ) n) hℓ₀_mem

private lemma sum_nonneg_pow_le {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    (∑ i : ι, a i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i : ι, a i ^ m := by
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hsum_le : ∑ i : ι, a i ≤ (Fintype.card ι : ℝ) * a i₀ := by
    calc ∑ i : ι, a i ≤ ∑ _i : ι, a i₀ :=
          Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
      _ = (Fintype.card ι : ℝ) * a i₀ := by simp [nsmul_eq_mul]
  calc (∑ i : ι, a i) ^ m
      ≤ ((Fintype.card ι : ℝ) * a i₀) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ ha i) hsum_le m
    _ = (Fintype.card ι : ℝ) ^ m * a i₀ ^ m := mul_pow _ _ m
    _ ≤ (Fintype.card ι : ℝ) ^ m * ∑ i : ι, a i ^ m :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ pow_nonneg (ha i) m) hi₀_mem) (by positivity)

/-- Every $C^\infty$ real function has $C^\infty$ iterated derivatives of all orders. -/
theorem contDiff_iteratedDeriv_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m f) := by
  have hiter : ∀ k : ℕ, iteratedDeriv k (iteratedDeriv m f) = iteratedDeriv (k + m) f := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]
  refine contDiff_of_differentiable_iteratedDeriv fun k _ ↦ ?_
  rw [hiter k]
  exact hf.differentiable_iteratedDeriv (k + m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))

/-- Every function satisfying `HasGaussianDerivMoments` has sub-Gaussian-square growth
$|U^{(\ell)}(x)| \le C \exp(x^2 / (2 W))$ at every derivative order $\ell$ and scale $W > 0$. -/
theorem exists_abs_iteratedDeriv_le_exp {U : ℝ → ℝ} (hU : HasGaussianDerivMoments U)
    (ℓ : ℕ) {W : ℝ} (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv ℓ U x| ≤ C * Real.exp (x ^ 2 / (2 * W)) := by
  let vW : ℝ≥0 := ⟨W, hW.le⟩
  have hvW_ne : vW ≠ 0 := fun h0 ↦ hW.ne' (congrArg NNReal.toReal h0)
  have hint_g : Integrable (fun t : ℝ ↦ |iteratedDeriv (ℓ + 1) U t| ^ (1 : ℕ))
      (gaussianReal 0 vW) :=
    hU.2 (ℓ + 1) 1 (Nat.succ_pos ℓ) le_rfl 0 vW
  have hint_vol :
      Integrable (fun t : ℝ ↦ |iteratedDeriv (ℓ + 1) U t| * gaussianPDFReal 0 vW t) := by
    rw [gaussianReal_of_var_ne_zero 0 hvW_ne,
      integrable_withDensity_iff (measurable_gaussianPDF 0 vW)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hint_g
    refine hint_g.congr (Eventually.of_forall fun t ↦ ?_)
    simp [toReal_gaussianPDF]
  set I : ℝ := ∫ t : ℝ, |iteratedDeriv (ℓ + 1) U t| * gaussianPDFReal 0 vW t
  have hI_nn : 0 ≤ I := integral_nonneg fun t ↦
    mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 vW t)
  set C : ℝ := |iteratedDeriv ℓ U 0| + Real.sqrt (2 * Real.pi * W) * I
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv ℓ U) := contDiff_iteratedDeriv_of_smooth hU.1 ℓ
  have hf_deriv : deriv (iteratedDeriv ℓ U) = iteratedDeriv (ℓ + 1) U :=
    (iteratedDeriv_succ (n := ℓ) (f := U)).symm
  have hf'_cont : Continuous (iteratedDeriv (ℓ + 1) U) :=
    (contDiff_iteratedDeriv_of_smooth hU.1 (ℓ + 1)).continuous
  have hftc : iteratedDeriv ℓ U x - iteratedDeriv ℓ U 0 =
      ∫ t in (0 : ℝ)..x, iteratedDeriv (ℓ + 1) U t :=
    (intervalIntegral.integral_deriv_eq_sub' (iteratedDeriv ℓ U) hf_deriv
      (fun y _ ↦ (hf_cd.differentiable (by simp)) y) hf'_cont.continuousOn).symm
  have hpt_le : ∀ t ∈ Set.uIoc (0 : ℝ) x,
      |iteratedDeriv (ℓ + 1) U t| ≤ Real.sqrt (2 * Real.pi * W) * Real.exp (x ^ 2 / (2 * W)) *
        (|iteratedDeriv (ℓ + 1) U t| * gaussianPDFReal 0 vW t) := by
    intro t ht
    have ht_sq : t ^ 2 ≤ x ^ 2 := by
      rw [Set.mem_uIoc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * W) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hW)
    have hpdf : gaussianPDFReal 0 vW t =
        (Real.sqrt (2 * Real.pi * W))⁻¹ * Real.exp (-t ^ 2 / (2 * W)) := by
      rw [gaussianPDFReal_def]
      simp only [sub_zero, vW]
      rfl
    rw [hpdf]
    have hexp_ge : 1 ≤ Real.exp (x ^ 2 / (2 * W)) * Real.exp (-t ^ 2 / (2 * W)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have : 0 ≤ (x ^ 2 - t ^ 2) / (2 * W) := div_nonneg (by linarith) (by positivity)
      linarith [show x ^ 2 / (2 * W) + -t ^ 2 / (2 * W) = (x ^ 2 - t ^ 2) / (2 * W) by ring]
    have hprod_eq : Real.sqrt (2 * Real.pi * W) * Real.exp (x ^ 2 / (2 * W)) *
        (|iteratedDeriv (ℓ + 1) U t| *
          ((Real.sqrt (2 * Real.pi * W))⁻¹ * Real.exp (-t ^ 2 / (2 * W)))) =
        |iteratedDeriv (ℓ + 1) U t| *
          (Real.exp (x ^ 2 / (2 * W)) * Real.exp (-t ^ 2 / (2 * W))) := by
      calc Real.sqrt (2 * Real.pi * W) * Real.exp (x ^ 2 / (2 * W)) *
            (|iteratedDeriv (ℓ + 1) U t| *
              ((Real.sqrt (2 * Real.pi * W))⁻¹ * Real.exp (-t ^ 2 / (2 * W))))
          = (Real.sqrt (2 * Real.pi * W) * (Real.sqrt (2 * Real.pi * W))⁻¹) *
              |iteratedDeriv (ℓ + 1) U t| *
              (Real.exp (x ^ 2 / (2 * W)) * Real.exp (-t ^ 2 / (2 * W))) := by ring
        _ = |iteratedDeriv (ℓ + 1) U t| *
              (Real.exp (x ^ 2 / (2 * W)) * Real.exp (-t ^ 2 / (2 * W))) := by
              rw [mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    rw [hprod_eq]
    exact le_mul_of_one_le_right (abs_nonneg _) hexp_ge
  have hint_diff : |iteratedDeriv ℓ U x - iteratedDeriv ℓ U 0| ≤
      Real.sqrt (2 * Real.pi * W) * I * Real.exp (x ^ 2 / (2 * W)) := by
    rw [hftc, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..x, iteratedDeriv (ℓ + 1) U t‖
        ≤ ∫ t in Set.uIoc (0 : ℝ) x, ‖iteratedDeriv (ℓ + 1) U t‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ t in Set.uIoc (0 : ℝ) x,
            Real.sqrt (2 * Real.pi * W) * Real.exp (x ^ 2 / (2 * W)) *
              (|iteratedDeriv (ℓ + 1) U t| * gaussianPDFReal 0 vW t) := by
          refine setIntegral_mono_on hf'_cont.norm.integrableOn_uIoc
            (hint_vol.const_mul _).integrableOn measurableSet_uIoc fun t ht ↦ ?_
          simpa only [Real.norm_eq_abs] using hpt_le t ht
      _ ≤ ∫ t : ℝ,
            Real.sqrt (2 * Real.pi * W) * Real.exp (x ^ 2 / (2 * W)) *
              (|iteratedDeriv (ℓ + 1) U t| * gaussianPDFReal 0 vW t) :=
          setIntegral_le_integral (hint_vol.const_mul _)
            (Eventually.of_forall fun t ↦ mul_nonneg (by positivity)
              (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 vW t)))
      _ = Real.sqrt (2 * Real.pi * W) * I * Real.exp (x ^ 2 / (2 * W)) := by
          rw [integral_const_mul]; dsimp only [I]; ring
  have hexp1 : 1 ≤ Real.exp (x ^ 2 / (2 * W)) :=
    Real.one_le_exp (div_nonneg (sq_nonneg x) (by positivity))
  have h0_le : |iteratedDeriv ℓ U 0| ≤ |iteratedDeriv ℓ U 0| * Real.exp (x ^ 2 / (2 * W)) :=
    le_mul_of_one_le_right (abs_nonneg _) hexp1
  have htri : |iteratedDeriv ℓ U x| ≤
      |iteratedDeriv ℓ U x - iteratedDeriv ℓ U 0| + |iteratedDeriv ℓ U 0| := by
    simpa using abs_add_le (iteratedDeriv ℓ U x - iteratedDeriv ℓ U 0) (iteratedDeriv ℓ U 0)
  dsimp only [C]
  linarith

private noncomputable def stdCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma stdCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : stdCutoff x = 1 := by
  apply stdCutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, stdCutoff] using hx

private lemma stdCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : stdCutoff x = 0 := by
  apply stdCutoff.zero_of_le_dist
  simpa [Real.dist_eq, stdCutoff] using hx

private lemma iteratedDeriv_eq_zero_of_eventually_zero {f : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] 0) (m : ℕ) : iteratedDeriv m f x = 0 := by
  have heq : iteratedDeriv m f x = iteratedDeriv m (0 : ℝ → ℝ) x := h.iteratedDeriv_eq m
  rw [heq]
  induction m with
  | zero => rfl
  | succ m _ => simp

private lemma exists_abs_iteratedDeriv_stdCutoff_le (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |iteratedDeriv m stdCutoff x| ≤ B := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) stdCutoff := stdCutoff.contDiff
  have hcont : Continuous (fun y : ℝ ↦ |iteratedDeriv m stdCutoff y|) :=
    ((contDiff_iteratedDeriv_of_smooth hcd m).continuous).abs
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-3 : ℝ) ≤ 3)) hcont.continuousOn
  refine ⟨|iteratedDeriv m stdCutoff x₀|, abs_nonneg _, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ 3
  · rw [abs_le] at hx
    exact hx₀ hx
  · push Not at hx
    have hzero : (stdCutoff : ℝ → ℝ) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : ℝ | 2 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds (show 2 < |x| by linarith)] with y hy
      exact stdCutoff_eq_zero (le_of_lt hy)
    rw [iteratedDeriv_eq_zero_of_eventually_zero hzero m, abs_zero]
    exact abs_nonneg _

/-- Smooth compactly supported cutoff `χ(x / R) * U(x)` agreeing with `U` on `[-R, R]` and
vanishing outside `(-2 R, 2 R)`. -/
noncomputable def truncSmoothU (U : ℝ → ℝ) (R x : ℝ) : ℝ :=
  stdCutoff (R⁻¹ * x) * U x

/-- Smoothness of `truncSmoothU U R` for smooth `U`. -/
theorem contDiff_truncSmoothU {U : ℝ → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (truncSmoothU U R) :=
  (stdCutoff.contDiff.comp (contDiff_const.mul contDiff_id)).mul hU

/-- `truncSmoothU U R` agrees with `U` on `|x| ≤ R` whenever `1 ≤ R`. -/
theorem truncSmoothU_eq_of_abs_le (U : ℝ → ℝ) {R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R) :
    truncSmoothU U R x = U x := by
  have hR_pos : 0 < R := by linarith
  have h1 : |R⁻¹ * x| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hR_pos, inv_mul_le_iff₀ hR_pos, mul_one]
    exact hx
  simp [truncSmoothU, stdCutoff_eq_one h1]

/-- Pointwise domination `|truncSmoothU U R x| ≤ |U x|`. -/
theorem abs_truncSmoothU_le (U : ℝ → ℝ) (R x : ℝ) : |truncSmoothU U R x| ≤ |U x| := by
  simp only [truncSmoothU, abs_mul, abs_of_nonneg (stdCutoff.nonneg' _)]
  exact mul_le_of_le_one_left (abs_nonneg _) stdCutoff.le_one

/-- For fixed `R ≥ 1` and order `m`, the `m`-th derivative of `truncSmoothU U R` is globally
bounded on `ℝ`. -/
theorem exists_abs_iteratedDeriv_truncSmoothU_le_const {U : ℝ → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    {R : ℝ} (hR : 1 ≤ R) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv m (truncSmoothU U R) x| ≤ M := by
  have hR_pos : 0 < R := by linarith
  have hcd := contDiff_truncSmoothU hU R
  have hcont : Continuous (fun y : ℝ ↦ |iteratedDeriv m (truncSmoothU U R) y|) :=
    ((contDiff_iteratedDeriv_of_smooth hcd m).continuous).abs
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -(3 * R) ≤ 3 * R)) hcont.continuousOn
  refine ⟨|iteratedDeriv m (truncSmoothU U R) x₀|, abs_nonneg _, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ 3 * R
  · rw [abs_le] at hx
    exact hx₀ hx
  · push Not at hx
    have hzero : truncSmoothU U R =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : ℝ | 2 * R < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds (show 2 * R < |x| by linarith)] with y hy
      have h2 : 2 ≤ |R⁻¹ * y| := by
        rw [abs_mul, abs_inv, abs_of_pos hR_pos, le_inv_mul_iff₀ hR_pos, mul_comm]
        exact hy.le
      simp [truncSmoothU, stdCutoff_eq_zero h2]
    rw [iteratedDeriv_eq_zero_of_eventually_zero hzero m, abs_zero]
    exact abs_nonneg _

private lemma exists_abs_iteratedDeriv_truncSmoothU_le_exp {U : ℝ → ℝ}
    (hU : HasGaussianDerivMoments U) (ℓ : ℕ) {W : ℝ} (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ x : ℝ,
      |iteratedDeriv ℓ (truncSmoothU U R) x| ≤ C * Real.exp (x ^ 2 / (2 * W)) := by
  choose B hB_nn hB using fun i : ℕ ↦ exists_abs_iteratedDeriv_stdCutoff_le i
  choose D hD_nn hD using fun i : ℕ ↦ exists_abs_iteratedDeriv_le_exp hU i hW
  set C : ℝ := ∑ i ∈ Finset.range (ℓ + 1), (ℓ.choose i : ℝ) * B i * D (ℓ - i)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) (hD_nn (ℓ - i))
  refine ⟨C, hC_nn, fun {R} hR x ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hR_inv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hR_inv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
  let fR : ℝ → ℝ := fun y ↦ stdCutoff (R⁻¹ * y)
  have hfR_cd : ContDiff ℝ ℓ fR :=
    (stdCutoff.contDiff (n := ℓ)).comp (contDiff_const.mul contDiff_id)
  have hU_cd : ContDiff ℝ ℓ U := hU.1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hmul_eq : truncSmoothU U R = fR * U := rfl
  rw [hmul_eq, iteratedDeriv_mul hfR_cd.contDiffAt hU_cd.contDiffAt]
  calc |∑ i ∈ Finset.range (ℓ + 1), (ℓ.choose i : ℝ) * iteratedDeriv i fR x *
          iteratedDeriv (ℓ - i) U x|
      ≤ ∑ i ∈ Finset.range (ℓ + 1),
          |(ℓ.choose i : ℝ) * iteratedDeriv i fR x * iteratedDeriv (ℓ - i) U x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (ℓ + 1),
          (ℓ.choose i : ℝ) * B i * (D (ℓ - i) * Real.exp (x ^ 2 / (2 * W))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcomp : iteratedDeriv i fR x = (R⁻¹) ^ i * iteratedDeriv i stdCutoff (R⁻¹ * x) := by
          have hc := iteratedDeriv_comp_const_mul (n := i) (stdCutoff.contDiff (n := i)) R⁻¹
          exact congrFun hc x
        rw [abs_mul, abs_mul, Nat.abs_cast, hcomp, abs_mul, abs_of_nonneg (pow_nonneg hR_inv_nn i)]
        have hpow1 : (R⁻¹) ^ i ≤ 1 := pow_le_one₀ hR_inv_nn hR_inv_le
        have h1 : (R⁻¹) ^ i * |iteratedDeriv i stdCutoff (R⁻¹ * x)| ≤ B i :=
          (mul_le_mul hpow1 (hB i (R⁻¹ * x)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (hD (ℓ - i) x) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB_nn i))
    _ = C * Real.exp (x ^ 2 / (2 * W)) := by
        dsimp only [C]; simp_rw [← mul_assoc, ← Finset.sum_mul]

/-- Uniform `R`-independent Gaussian `p`-th moment bound for all derivatives up to order `oMax` of
the centered smooth truncation `x ↦ truncSmoothU U R x - ∫ z, truncSmoothU U R (z * σ₀) ∂N(0,1)`,
uniform over all `σ₀^2 ≤ Vmax` and variances `v ≤ Vmax`. -/
theorem integral_centered_truncSmoothU_pow_le {U : ℝ → ℝ} (hU : HasGaussianDerivMoments U)
    (oMax p : ℕ) (hp : 1 ≤ p) (Vmax : ℝ) (hVmax : 0 ≤ Vmax) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {o : ℕ}, o ≤ oMax → ∀ {σ₀ : ℝ} {v : ℝ≥0},
      σ₀ ^ 2 ≤ Vmax → (v : ℝ) ≤ Vmax →
      let cR := ∫ z : ℝ, truncSmoothU U R (z * σ₀) ∂gaussianReal 0 1
      let VR : ℝ → ℝ := fun x ↦ truncSmoothU U R x - cR
      ∫ x : ℝ, |iteratedDeriv o VR x| ^ p ∂gaussianReal 0 v ≤ K := by
  let W : ℝ := 2 * (p : ℝ) * (Vmax + 1)
  have hW_pos : 0 < W := by positivity
  choose C hC_nn hC using fun o : ℕ ↦ exists_abs_iteratedDeriv_truncSmoothU_le_exp hU o hW_pos
  have hc_mgf_lt : (p : ℝ) * Vmax / (2 * W) < 1 / 2 := by
    dsimp only [W]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
  have hmgf := (gaussianReal_mgf_sq hc_mgf_lt).2
  have hc0_lt : Vmax / (2 * W) < 1 / 2 := by
    dsimp only [W]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
  have hmgf0 := (gaussianReal_mgf_sq hc0_lt).2
  let Mexp : ℝ := (1 - 2 * ((p : ℝ) * Vmax / (2 * W))) ^ (-(1 / 2 : ℝ))
  let Mexp0 : ℝ := (1 - 2 * (Vmax / (2 * W))) ^ (-(1 / 2 : ℝ))
  have hMexp_nn : 0 ≤ Mexp := Real.rpow_nonneg (by linarith) _
  have hMexp0_nn : 0 ≤ Mexp0 := Real.rpow_nonneg (by linarith) _
  let K : ℝ := ∑ o ∈ Finset.range (oMax + 1),
    (2 : ℝ) ^ p * (C o ^ p * Mexp + (C 0 * Mexp0) ^ p)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun o _ ↦
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (pow_nonneg (hC_nn o) p) hMexp_nn)
      (pow_nonneg (mul_nonneg (hC_nn 0) hMexp0_nn) p))
  refine ⟨K, hK_nn, fun {R} hR {o} ho {σ₀} {v} hσ₀ hv ↦ ?_⟩
  intro cR VR
  have hmap_v :
      (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) = gaussianReal 0 v := by
    have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (v : ℝ))
    simp only [mul_zero, mul_one] at hm
    convert hm using 2
    ext; exact (Real.sq_sqrt v.coe_nonneg).symm
  have hcR_le : |cR| ≤ C 0 * Mexp0 := by
    dsimp only [cR]
    calc |∫ z : ℝ, truncSmoothU U R (z * σ₀) ∂gaussianReal 0 1|
        ≤ ∫ z : ℝ, |truncSmoothU U R (z * σ₀)| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, C 0 * Real.exp ((Vmax / (2 * W)) * z ^ 2) ∂gaussianReal 0 1 := by
          have hint1 : Integrable (fun z : ℝ ↦ |truncSmoothU U R (z * σ₀)|) (gaussianReal 0 1) := by
            obtain ⟨M₀, _, hM₀⟩ := exists_abs_iteratedDeriv_truncSmoothU_le_const hU.1 hR 0
            refine Integrable.of_bound
              ((((contDiff_truncSmoothU hU.1 R).continuous.comp
                (continuous_id.mul continuous_const)).abs).aestronglyMeasurable) M₀
              (ae_of_all _ fun z ↦ ?_)
            rw [Real.norm_eq_abs, abs_abs]
            simpa using hM₀ (z * σ₀)
          refine integral_mono hint1 ((gaussianReal_mgf_sq hc0_lt).1.const_mul _) fun z ↦ ?_
          have h0 := hC 0 hR (z * σ₀)
          simp only [iteratedDeriv_zero] at h0
          refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hC_nn 0))
          rw [mul_pow]
          have hsq : z ^ 2 * σ₀ ^ 2 ≤ Vmax * z ^ 2 := by nlinarith [sq_nonneg z]
          calc z ^ 2 * σ₀ ^ 2 / (2 * W) ≤ (Vmax * z ^ 2) / (2 * W) :=
                div_le_div_of_nonneg_right hsq (by positivity)
            _ = (Vmax / (2 * W)) * z ^ 2 := by ring
      _ = C 0 * Mexp0 := by rw [integral_const_mul, hmgf0]
  have hVR_bound : ∀ x : ℝ, |iteratedDeriv o VR x| ^ p ≤
      (2 : ℝ) ^ p * (C o ^ p * Real.exp (((p : ℝ) / (2 * W)) * x ^ 2) + (C 0 * Mexp0) ^ p) := by
    intro x
    have hpt : |iteratedDeriv o VR x| ≤
        C o * Real.exp (x ^ 2 / (2 * W)) + C 0 * Mexp0 := by
      rcases eq_or_ne o 0 with rfl | ho_pos
      · simp only [iteratedDeriv_zero, VR]
        have h1 := hC 0 hR x
        simp only [iteratedDeriv_zero] at h1
        linarith [abs_sub (truncSmoothU U R x) cR]
      · have hsub : iteratedDeriv o VR x = iteratedDeriv o (truncSmoothU U R) x := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ho_pos
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hd : deriv VR = deriv (truncSmoothU U R) := by
            ext y; dsimp only [VR]; exact deriv_sub_const cR
          rw [hd]
        rw [hsub]
        linarith [hC o hR x, mul_nonneg (hC_nn 0) hMexp0_nn]
    let pair : Fin 2 → ℝ := ![C o * Real.exp (x ^ 2 / (2 * W)), C 0 * Mexp0]
    have hsum_pow := sum_nonneg_pow_le pair
      (fun i ↦ by
        fin_cases i
        · exact mul_nonneg (hC_nn o) (Real.exp_pos _).le
        · exact mul_nonneg (hC_nn 0) hMexp0_nn) p
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, pair, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hsum_pow
    have hexp_p : (C o * Real.exp (x ^ 2 / (2 * W))) ^ p =
        C o ^ p * Real.exp (((p : ℝ) / (2 * W)) * x ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hexp_p] at hsum_pow
    exact (pow_le_pow_left₀ (abs_nonneg _) hpt p).trans hsum_pow
  have hVR_cont : Continuous (fun x : ℝ ↦ |iteratedDeriv o VR x| ^ p) := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) VR := (contDiff_truncSmoothU hU.1 R).sub contDiff_const
    exact (((contDiff_iteratedDeriv_of_smooth hcd o).continuous).abs).pow p
  have hint_v : Integrable (fun x : ℝ ↦ |iteratedDeriv o VR x| ^ p) (gaussianReal 0 v) := by
    obtain ⟨Mo, _, hMo⟩ := exists_abs_iteratedDeriv_truncSmoothU_le_const hU.1 hR o
    refine Integrable.of_bound hVR_cont.aestronglyMeasurable ((Mo + |cR|) ^ p)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
    rcases eq_or_ne o 0 with rfl | ho_pos
    · simp only [iteratedDeriv_zero, VR]
      have h0 := hMo x; simp only [iteratedDeriv_zero] at h0
      linarith [abs_sub (truncSmoothU U R x) cR]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ho_pos
      have hd : deriv VR = deriv (truncSmoothU U R) := by ext y; exact deriv_sub_const cR
      rw [iteratedDeriv_succ', hd, ← iteratedDeriv_succ']
      linarith [hMo x, abs_nonneg cR]
  have hpull : ∫ x : ℝ, |iteratedDeriv o VR x| ^ p ∂gaussianReal 0 v =
      ∫ z : ℝ, |iteratedDeriv o VR (Real.sqrt (v : ℝ) * z)| ^ p ∂gaussianReal 0 1 := by
    rw [← hmap_v, integral_map (by fun_prop) hVR_cont.aestronglyMeasurable]
  rw [hpull]
  have hint_pull : Integrable
      (fun z : ℝ ↦ |iteratedDeriv o VR (Real.sqrt (v : ℝ) * z)| ^ p) (gaussianReal 0 1) := by
    rw [← hmap_v] at hint_v
    exact (integrable_map_measure hVR_cont.aestronglyMeasurable (by fun_prop)).mp hint_v
  have hint_maj : Integrable
      (fun z : ℝ ↦ (2 : ℝ) ^ p *
        (C o ^ p * Real.exp (((p : ℝ) * Vmax / (2 * W)) * z ^ 2) + (C 0 * Mexp0) ^ p))
      (gaussianReal 0 1) :=
    ((((gaussianReal_mgf_sq hc_mgf_lt).1.const_mul (C o ^ p)).add
      (integrable_const _)).const_mul ((2 : ℝ) ^ p))
  have hle_o : ∫ z : ℝ, |iteratedDeriv o VR (Real.sqrt (v : ℝ) * z)| ^ p ∂gaussianReal 0 1 ≤
      (2 : ℝ) ^ p * (C o ^ p * Mexp + (C 0 * Mexp0) ^ p) := by
    calc ∫ z : ℝ, |iteratedDeriv o VR (Real.sqrt (v : ℝ) * z)| ^ p ∂gaussianReal 0 1
        ≤ ∫ z : ℝ, (2 : ℝ) ^ p *
            (C o ^ p * Real.exp (((p : ℝ) * Vmax / (2 * W)) * z ^ 2) + (C 0 * Mexp0) ^ p)
            ∂gaussianReal 0 1 := by
          refine integral_mono hint_pull hint_maj fun z ↦ ?_
          refine (hVR_bound _).trans (mul_le_mul_of_nonneg_left (add_le_add_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (hC_nn o) p)) _)
            (by positivity))
          rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
          have hvz : (v : ℝ) * z ^ 2 ≤ Vmax * z ^ 2 :=
            mul_le_mul_of_nonneg_right hv (sq_nonneg z)
          calc ((p : ℝ) / (2 * W)) * ((v : ℝ) * z ^ 2)
              = ((p : ℝ) * ((v : ℝ) * z ^ 2)) / (2 * W) := by ring
            _ ≤ ((p : ℝ) * (Vmax * z ^ 2)) / (2 * W) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hvz (Nat.cast_nonneg p)) (by positivity)
            _ = ((p : ℝ) * Vmax / (2 * W)) * z ^ 2 := by ring
      _ = (2 : ℝ) ^ p * (C o ^ p * Mexp + (C 0 * Mexp0) ^ p) := by
          rw [integral_const_mul, integral_add
            ((gaussianReal_mgf_sq hc_mgf_lt).1.const_mul _) (integrable_const _),
            integral_const_mul, hmgf, integral_const]
          simp [Mexp]
  refine hle_o.trans ?_
  dsimp only [K]
  exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (pow_nonneg (hC_nn i) p) hMexp_nn)
      (pow_nonneg (mul_nonneg (hC_nn 0) hMexp0_nn) p)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ho))

/-- Dominated convergence of the Gaussian integrals
`∫ z, truncSmoothU U (n + 1) (z * σ₀) ∂N(0,1)` to `∫ z, U (z * σ₀) ∂N(0,1)` as `n → ∞`. -/
theorem tendsto_integral_truncSmoothU_gaussian {U : ℝ → ℝ} (hU : HasGaussianDerivMoments U)
    (σ₀ : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ z : ℝ, truncSmoothU U ((n : ℝ) + 1) (z * σ₀) ∂gaussianReal 0 1)
      Filter.atTop (nhds (∫ z : ℝ, U (z * σ₀) ∂gaussianReal 0 1)) := by
  let Vmax : ℝ := σ₀ ^ 2 + 1
  have hVmax_nn : 0 ≤ Vmax := by positivity
  have hW1 : (0 : ℝ) < 2 * Vmax + 1 := by positivity
  obtain ⟨D0, hD0_nn, hD0⟩ := exists_abs_iteratedDeriv_le_exp hU 0 hW1
  have hc_lt : Vmax / (2 * (2 * Vmax + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hmaj_int : Integrable
      (fun z : ℝ ↦ D0 * Real.exp ((Vmax / (2 * (2 * Vmax + 1))) * z ^ 2))
      (gaussianReal 0 1) := (gaussianReal_mgf_sq hc_lt).1.const_mul D0
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ D0 * Real.exp ((Vmax / (2 * (2 * Vmax + 1))) * z ^ 2))
    (Eventually.of_forall fun n ↦
      (((contDiff_truncSmoothU hU.1 _).continuous.comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable))
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ ?_)
    hmaj_int
    (Eventually.of_forall fun z ↦ ?_)
  · rw [Real.norm_eq_abs]
    have h1 := abs_truncSmoothU_le U ((n : ℝ) + 1) (z * σ₀)
    have h2 := hD0 (z * σ₀); simp only [iteratedDeriv_zero] at h2
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD0_nn))
    rw [mul_pow]
    have hsq : z ^ 2 * σ₀ ^ 2 ≤ Vmax * z ^ 2 := by dsimp [Vmax]; nlinarith [sq_nonneg z]
    calc z ^ 2 * σ₀ ^ 2 / (2 * (2 * Vmax + 1))
        ≤ (Vmax * z ^ 2) / (2 * (2 * Vmax + 1)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = (Vmax / (2 * (2 * Vmax + 1))) * z ^ 2 := by ring
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt |z * σ₀|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hle : |z * σ₀| ≤ (n : ℝ) + 1 := by
      have : |z * σ₀| < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
      linarith
    exact (truncSmoothU_eq_of_abs_le U (by linarith [Nat.cast_nonneg (α := ℝ) n]) hle).symm

end SubGaussianEnvelopeAndTruncation

/-! ### 3. Separable Derivative Products -/

section SeparableDerivProducts

private def sepProd {n : ℕ} (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ ℓ : Fin n, g ℓ (x ℓ)

private lemma contDiff_sepProd {n : ℕ} {g : Fin n → ℝ → ℝ} {k : WithTop ℕ∞}
    (hg : ∀ ℓ : Fin n, ContDiff ℝ k (g ℓ)) :
    ContDiff ℝ k (sepProd g) := by
  suffices hfin : ∀ s : Finset (Fin n),
      ContDiff ℝ k (fun x : Fin n → ℝ ↦ ∏ ℓ ∈ s, g ℓ (x ℓ)) from hfin Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    have heq : (fun x : Fin n → ℝ ↦ ∏ ℓ ∈ insert a s, g ℓ (x ℓ)) =
        fun x ↦ g a (x a) * ∏ ℓ ∈ s, g ℓ (x ℓ) := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact ((hg a).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) a)).mul ih

private lemma hasFDerivAt_sepProd {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ ℓ : Fin n, Differentiable ℝ (g ℓ)) (x : Fin n → ℝ) :
    HasFDerivAt (sepProd g)
      (∑ j : Fin n,
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).smulRight
          (deriv (g j) (x j) * ∏ ℓ ∈ Finset.univ.erase j, g ℓ (x ℓ))) x := by
  have hfac : ∀ ℓ : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ g ℓ (y ℓ))
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) ℓ).smulRight
        (deriv (g ℓ) (x ℓ))) x := by
    intro ℓ
    have hd := (hg ℓ (x ℓ)).hasDerivAt.hasFDerivAt.comp x
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) ℓ).hasFDerivAt)
    refine hd.congr_fderiv ?_
    ext v; simp
  suffices hfin : ∀ s : Finset (Fin n),
      HasFDerivAt (fun y : Fin n → ℝ ↦ ∏ ℓ ∈ s, g ℓ (y ℓ))
        (∑ j ∈ s,
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).smulRight
            (deriv (g j) (x j) * ∏ ℓ ∈ s.erase j, g ℓ (x ℓ))) x from hfin Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasFDerivAt_const (1 : ℝ) x)
  | insert a s ha ih =>
    have heq : (fun y : Fin n → ℝ ↦ ∏ ℓ ∈ insert a s, g ℓ (y ℓ)) =
        fun y ↦ g a (y a) * ∏ ℓ ∈ s, g ℓ (y ℓ) := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    refine ((hfac a).mul ih).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hja : a ≠ j := fun h ↦ ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hja, Finset.prod_insert (by simp [Finset.mem_erase, ha])]
      ring

private lemma fderiv_sepProd_single {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ ℓ : Fin n, Differentiable ℝ (g ℓ)) (x : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (sepProd g) x (Pi.single j 1) = sepProd (Function.update g j (deriv (g j))) x := by
  rw [(hasFDerivAt_sepProd hg x).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [sepProd]
  rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ Function.update g j (deriv (g j)) ℓ (x ℓ))
    (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]

/-- Separable product of univariate iterated derivatives
`sepDerivProd f o x = ∏ ℓ : Fin n, iteratedDeriv (o ℓ) f (x ℓ)`. -/
noncomputable def sepDerivProd {n : ℕ} (f : ℝ → ℝ) (o : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ ℓ : Fin n, iteratedDeriv (o ℓ) f (x ℓ)

/-- Definitional unfolding of `sepDerivProd`. -/
theorem sepDerivProd_def {n : ℕ} (f : ℝ → ℝ) (o : Fin n → ℕ) (x : Fin n → ℝ) :
    sepDerivProd f o x = ∏ ℓ : Fin n, iteratedDeriv (o ℓ) f (x ℓ) := by rfl

@[simp]
theorem sepDerivProd_apply {n : ℕ} (f : ℝ → ℝ) (o : Fin n → ℕ) (x : Fin n → ℝ) :
    sepDerivProd f o x = ∏ ℓ : Fin n, iteratedDeriv (o ℓ) f (x ℓ) := by rfl

/-- Smoothness of `sepDerivProd f o` when `f` is smooth. -/
theorem contDiff_sepDerivProd {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (o : Fin n → ℕ) {k : ℕ∞} :
    ContDiff ℝ (k : WithTop ℕ∞) (sepDerivProd f o) :=
  contDiff_sepProd fun ℓ ↦
    (contDiff_iteratedDeriv_of_smooth hf (o ℓ)).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Second coordinate partial derivative of `sepDerivProd f o` increments the derivative orders at
coordinates `j` and `i`. -/
theorem sepDerivProd_fderiv2 {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (o : Fin n → ℕ) (x : Fin n → ℝ) (i j : Fin n) :
    fderiv ℝ (fun y ↦ fderiv ℝ (sepDerivProd f o) y (Pi.single j 1)) x (Pi.single i 1) =
      sepDerivProd f (fun ℓ ↦
        o ℓ + ((if ℓ = j then 1 else 0) + (if ℓ = i then 1 else 0))) x := by
  have hdiff : ∀ m : ℕ, Differentiable ℝ (iteratedDeriv m f) :=
    fun m ↦ (contDiff_iteratedDeriv_of_smooth hf m).differentiable (by simp)
  have hseq : sepDerivProd f o = sepProd (fun ℓ ↦ iteratedDeriv (o ℓ) f) := rfl
  have hup1 : Function.update (fun ℓ : Fin n ↦ iteratedDeriv (o ℓ) f) j
      (deriv (iteratedDeriv (o j) f)) =
      fun ℓ : Fin n ↦ iteratedDeriv (o ℓ + if ℓ = j then 1 else 0) f := by
    ext ℓ y
    by_cases hℓ : ℓ = j
    · subst hℓ; simp [iteratedDeriv_succ]
    · simp [hℓ]
  have hrew1 : (fun y ↦ fderiv ℝ (sepDerivProd f o) y (Pi.single j 1)) =
      sepProd (fun ℓ ↦ iteratedDeriv (o ℓ + if ℓ = j then 1 else 0) f) := by
    ext y
    rw [hseq, fderiv_sepProd_single (fun ℓ ↦ hdiff (o ℓ)) y j, hup1]
  rw [hrew1, fderiv_sepProd_single (fun ℓ ↦ hdiff _) x i]
  change _ = sepProd _ x
  congr 1
  ext ℓ y
  by_cases hℓ : ℓ = i
  · subst hℓ
    simp only [Function.update_self, ↓reduceIte]
    rw [← Nat.add_assoc, ← iteratedDeriv_succ]
  · simp [hℓ]

/-- Uniform $C^2$ norm bounds (polynomial growth of degree $0$) for `sepDerivProd f o` whenever all
iterated derivatives of `f` are bounded. -/
theorem sepDerivProd_c2_bounds {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfb : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv m f y| ≤ M)
    (o : Fin n → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ,
      |sepDerivProd f o x| ≤ C * (1 + ‖x‖) ^ (0 : ℕ) ∧
      ‖fderiv ℝ (sepDerivProd f o) x‖ ≤ C * (1 + ‖x‖) ^ (0 : ℕ) ∧
      ‖iteratedFDeriv ℝ 2 (sepDerivProd f o) x‖ ≤ C * (1 + ‖x‖) ^ (0 : ℕ) := by
  choose M hM_nn hM using hfb
  let A : ℝ := 1 + ∑ ℓ : Fin n, (M (o ℓ) + M (o ℓ + 1) + M (o ℓ + 2))
  have hA_ge1 : 1 ≤ A := by
    dsimp only [A]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun ℓ _ ↦
      add_nonneg (add_nonneg (hM_nn (o ℓ)) (hM_nn (o ℓ + 1))) (hM_nn (o ℓ + 2))]
  have hfac_le : ∀ (d : Fin n → ℕ), (∀ ℓ, d ℓ ≤ 2) → ∀ (ℓ : Fin n) (y : ℝ),
      |iteratedDeriv (o ℓ + d ℓ) f y| ≤ A := by
    intro d hd ℓ y
    have hdℓ : d ℓ ≤ 2 := hd ℓ
    have hle : M (o ℓ + d ℓ) ≤ M (o ℓ) + M (o ℓ + 1) + M (o ℓ + 2) := by
      have hd_cases : d ℓ = 0 ∨ d ℓ = 1 ∨ d ℓ = 2 := by omega
      rcases hd_cases with h0 | h1 | h2
      · rw [h0, add_zero]; linarith [hM_nn (o ℓ + 1), hM_nn (o ℓ + 2)]
      · rw [h1]; linarith [hM_nn (o ℓ), hM_nn (o ℓ + 2)]
      · rw [h2]; linarith [hM_nn (o ℓ), hM_nn (o ℓ + 1)]
    have hsum := Finset.single_le_sum
      (f := fun k : Fin n ↦ M (o k) + M (o k + 1) + M (o k + 2))
      (fun k _ ↦ add_nonneg (add_nonneg (hM_nn _) (hM_nn _)) (hM_nn _)) (Finset.mem_univ ℓ)
    dsimp only [A]
    linarith [hM (o ℓ + d ℓ) y]
  have hprod_le : ∀ (d : Fin n → ℕ), (∀ ℓ, d ℓ ≤ 2) → ∀ x : Fin n → ℝ,
      |sepDerivProd f (fun ℓ ↦ o ℓ + d ℓ) x| ≤ A ^ n := by
    intro d hd x
    rw [sepDerivProd_def, Finset.abs_prod]
    calc ∏ ℓ : Fin n, |iteratedDeriv (o ℓ + d ℓ) f (x ℓ)|
        ≤ ∏ _ℓ : Fin n, A := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun ℓ _ ↦ hfac_le d hd ℓ (x ℓ)
      _ = A ^ n := by simp
  let C : ℝ := ((n : ℝ) + 1) ^ 2 * A ^ n
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  simp only [pow_zero, mul_one]
  let F := sepDerivProd f o
  have hF_cd : ContDiff ℝ 2 F := contDiff_sepDerivProd hf o (k := 2)
  have h0 : |F x| ≤ C := by
    have h1 := hprod_le (fun _ ↦ 0) (fun _ ↦ Nat.zero_le 2) x
    simp only [add_zero] at h1
    have hsq : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [C, F]
    nlinarith [pow_nonneg (by linarith : 0 ≤ A) n]
  have h1 : ‖fderiv ℝ F x‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    conv_lhs => arg 1; arg 2; rw [hv_sum]
    rw [map_sum, Real.norm_eq_abs]
    calc |∑ j : Fin n, fderiv ℝ F x (v j • Pi.single j 1)|
        ≤ ∑ j : Fin n, |v j * fderiv ℝ F x (Pi.single j 1)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [map_smul, smul_eq_mul]
      _ ≤ ∑ _j : Fin n, ‖v‖ * A ^ n := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hfj : fderiv ℝ F x (Pi.single j 1) =
              sepDerivProd f (fun ℓ ↦ o ℓ + if ℓ = j then 1 else 0) x := by
            change fderiv ℝ (sepProd (fun ℓ ↦ iteratedDeriv (o ℓ) f)) x (Pi.single j 1) =
              sepProd (fun ℓ ↦ iteratedDeriv (o ℓ + if ℓ = j then 1 else 0) f) x
            rw [fderiv_sepProd_single
              (fun ℓ ↦ (contDiff_iteratedDeriv_of_smooth hf (o ℓ)).differentiable (by simp)) x j]
            congr 1; ext ℓ y
            by_cases hℓ : ℓ = j
            · subst hℓ; simp [iteratedDeriv_succ]
            · simp [hℓ]
          rw [hfj]
          exact mul_le_mul (norm_le_pi_norm v j)
            (hprod_le (fun ℓ ↦ if ℓ = j then 1 else 0) (fun ℓ ↦ by split_ifs <;> omega) x)
            (abs_nonneg _) (norm_nonneg v)
      _ = (n : ℝ) * A ^ n * ‖v‖ := by simp [nsmul_eq_mul]; ring
      _ ≤ C * ‖v‖ := by
          dsimp only [C]
          have hle : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith) n)) (norm_nonneg v)
  have h2 : ‖iteratedFDeriv ℝ 2 F x‖ ≤ C := by
    have hnorm2 : ‖iteratedFDeriv ℝ 2 F x‖ = ‖fderiv ℝ (fderiv ℝ F) x‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
        show (1 : ℕ) = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
    rw [hnorm2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hu_sum : u = ∑ i : Fin n, u i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
    have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    have hexp : fderiv ℝ (fderiv ℝ F) x u v =
        ∑ i : Fin n, ∑ j : Fin n, u i * v j *
          fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) := by
      conv_lhs => rw [hu_sum, hv_sum]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Real.norm_eq_abs, hexp]
    have hentry : ∀ i j : Fin n,
        |fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1)| ≤ A ^ n := by
      intro i j
      have hclm : fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) =
          fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x (Pi.single i 1) := by
        have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x
          (((hF_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
        change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ F)
          x (Pi.single i 1)
        rw [hcomp.fderiv]; rfl
      rw [hclm]
      dsimp only [F]
      rw [sepDerivProd_fderiv2 hf o x i j]
      exact hprod_le (fun ℓ ↦ (if ℓ = j then 1 else 0) + (if ℓ = i then 1 else 0))
        (fun ℓ ↦ by split_ifs <;> omega) x
    calc |∑ i : Fin n, ∑ j : Fin n, u i * v j *
            fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1)|
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            |u i * v j * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖u‖ * ‖v‖ * A ^ n := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v j)
            (abs_nonneg _) (norm_nonneg u)) (hentry i j) (abs_nonneg _)
            (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      _ = (n : ℝ) ^ 2 * A ^ n * ‖u‖ * ‖v‖ := by simp [nsmul_eq_mul]; ring
      _ ≤ C * ‖u‖ * ‖v‖ := by
          dsimp only [C]
          have hle : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have huv_nn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
          calc (n : ℝ) ^ 2 * A ^ n * ‖u‖ * ‖v‖
              = ((n : ℝ) ^ 2 * A ^ n) * (‖u‖ * ‖v‖) := by ring
            _ ≤ (((n : ℝ) + 1) ^ 2 * A ^ n) * (‖u‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith) n)) huv_nn
            _ = (((n : ℝ) + 1) ^ 2 * A ^ n) * ‖u‖ * ‖v‖ := by ring
  exact ⟨h0, h1, h2⟩

/-- Pointwise bound `|sepDerivProd f o x| ≤ ∑ ℓ, |iteratedDeriv (o ℓ) f (x ℓ)| ^ n` for `0 < n`. -/
theorem abs_sepDerivProd_le_sum_pow {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ)
    (o : Fin n → ℕ) (x : Fin n → ℝ) :
    |sepDerivProd f o x| ≤ ∑ ℓ : Fin n, |iteratedDeriv (o ℓ) f (x ℓ)| ^ n := by
  rw [sepDerivProd_def, Finset.abs_prod]
  exact prod_nonneg_le_sum_pow hn _ fun _ ↦ abs_nonneg _

end SeparableDerivProducts

end Papers.arxiv_2308_09099
