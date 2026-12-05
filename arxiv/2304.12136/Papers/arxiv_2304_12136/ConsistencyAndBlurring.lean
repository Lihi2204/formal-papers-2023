module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick N. Raanes, Andreas S. Stordal, Rolf J. Lorentzen, "Review of ensemble gradients for
robust optimisation", arXiv:2304.12136 (v1), https://arxiv.org/abs/2304.12136. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2304_12136.Defs
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.StrongLaw

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Strong Consistency of Sample Covariances and Implicit Gaussian Blurring

This module formalizes the strong consistency of ensemble covariances and regression gradients
(Section 2.3, `eq:ensgrad_consistent`) and implicit Gaussian blurring / location-family
differentiation (Section 2.4, `eq:exp_grad_exp`) from Raanes, Stordal, and Lorentzen
(*Review of ensemble gradients for robust optimisation*, `arXiv:2304.12136v1`):

1. **Strong consistency of sample covariances and the ensemble regression gradient**
   (Section 2.3, `eq:ensgrad_consistent`):
   - `tendsto_sampleCrossCov_ae`: for i.i.d. square-integrable random vectors $u_0, u_1, \dots$
     in $\mathbb{R}^d$ and measurable $f$ with square-integrable coordinates, the sample
     cross-covariance $\bar{C}_{f, u}^{(N)}$ converges almost surely to $C_{f, u}$ as
     $N \to \infty$ (via the strong law of large numbers `ProbabilityTheory.strong_law_ae`).
   - `tendsto_sampleCov_ae`: the sample covariance $\bar{C}_u^{(N)}$ converges almost surely to
     the true covariance matrix $C_u$.
   - `tendsto_ensembleGrad_ae`: when $C_u$ is positive definite, $\bar{C}_u^{(N)}$ is eventually
     invertible almost surely so $(\bar{C}_u^{(N)})^+ = (\bar{C}_u^{(N)})^{-1}$, and the ensemble
     regression gradient $\bar{\nabla}^{(N)} f = f(U_N) \tilde{U}_N^+$ converges almost surely to
     the exact regression matrix $C_{f, u} C_u^{-1}$ (`eq:ensgrad_consistent`).
2. **Implicit Gaussian blurring / location-family differentiation** (Section 2.4,
   `eq:exp_grad_exp`):
   - `hasFDerivAt_integral_translate`: for any probability measure $\nu$ (in particular a location
     kernel $p_0(u - \theta)$ or centered Gaussian $\mathcal{N}(0, C_u)$) and differentiable $f$
     with bounded Fréchet derivative,
     $\nabla_\theta \mathbb{E}[f(Z + \theta)] = \mathbb{E}[\nabla f(Z + \theta)]$
     (`eq:exp_grad_exp`).
   - `hasFDerivAt_gaussianBlurred`: specialization to `multivariateGaussian θ C_u` (which equals
     $\mathcal{N}(\theta, C_u)$ whenever $C_u$ is positive semidefinite), showing that gradient
     descent with the asymptotic ensemble gradient optimizes the Gaussian-blurred objective
     $\theta \mapsto \mathbb{E}_{u \sim \mathcal{N}(\theta, C_u)}[\mathcal{L}(u)]$.

## Main declarations

- `Papers.arxiv_2304_12136.ensemblePrefix`,
  `Papers.arxiv_2304_12136.tendsto_sampleCrossCov_entry_ae`,
  `Papers.arxiv_2304_12136.tendsto_sampleCrossCov_ae`,
  `Papers.arxiv_2304_12136.tendsto_sampleCov_ae`,
  `Papers.arxiv_2304_12136.tendsto_ensembleGrad_ae`,
  `Papers.arxiv_2304_12136.tendsto_row_mul_pinv_ae`.
- `Papers.arxiv_2304_12136.hasFDerivAt_integral_translate`,
  `Papers.arxiv_2304_12136.hasFDerivAt_gaussianBlurred`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{eq:ensgrad_consistent}` (Section 2.3): `tendsto_sampleCrossCov_ae`,
  `tendsto_sampleCov_ae`, `tendsto_ensembleGrad_ae`.
- `\label{eq:exp_grad_exp}` (Section 2.4): `hasFDerivAt_integral_translate`,
  `hasFDerivAt_gaussianBlurred`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix MatrixOrder Topology RealInnerProductSpace

/-! ### Strong consistency of sample covariances and ensemble gradients (Section 2.3) -/

section EnsemblePrefixDefs

variable {Ω d : Type*}

/-- Prefix ensemble matrix `Matrix d (Fin N) ℝ` formed from the first `N` realizations of an
infinite sequence `Useq : ℕ → Ω → (d → ℝ)`. -/
def ensemblePrefix (Useq : ℕ → Ω → (d → ℝ)) (N : ℕ) (ω : Ω) : Matrix d (Fin N) ℝ :=
  fun i k ↦ Useq k.val ω i

theorem ensemblePrefix_def (Useq : ℕ → Ω → (d → ℝ)) (N : ℕ) (ω : Ω) :
    ensemblePrefix Useq N ω = fun i k ↦ Useq k.val ω i := rfl

@[simp, grind =]
theorem ensemblePrefix_apply (Useq : ℕ → Ω → (d → ℝ)) (N : ℕ) (ω : Ω) (i : d) (k : Fin N) :
    ensemblePrefix Useq N ω i k = Useq k.val ω i := rfl

end EnsemblePrefixDefs

section AsymptoticConsistency

variable {Ω d p : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendsto_nat_div_sub_one :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (N : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  have hdiv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (1 - (N : ℝ)⁻¹)) atTop (𝓝 (1 / (1 - 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  rw [sub_zero, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp [hN0, hN1]

private lemma tendsto_empCov_entry_ae
    {Aseq Bseq : ℕ → Ω → ℝ}
    (hA : MemLp (Aseq 0) 2 P) (hB : MemLp (Bseq 0) 2 P)
    (hident : ∀ k : ℕ, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω))
      (fun ω ↦ (Aseq 0 ω, Bseq 0 ω)) P P)
    (hindep : Pairwise fun k l : ℕ ↦
      IndepFun (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (Aseq l ω, Bseq l ω)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        ((N : ℝ) - 1)⁻¹ *
          ∑ k : Fin N,
            Aseq k.val ω * (Bseq k.val ω - (N : ℝ)⁻¹ * ∑ m : Fin N, Bseq m.val ω))
      atTop (𝓝 (cov[Aseq 0, Bseq 0; P])) := by
  have hprod_meas : Measurable fun q : ℝ × ℝ ↦ q.1 * q.2 := measurable_fst.mul measurable_snd
  have h1 := ProbabilityTheory.strong_law_ae
    (fun k ω ↦ Aseq k ω * Bseq k ω)
    (hA.integrable_mul hB)
    (fun k l hkl ↦ (hindep hkl).comp hprod_meas hprod_meas)
    (fun k ↦ (hident k).comp hprod_meas)
  have h2 := ProbabilityTheory.strong_law_ae
    Aseq
    (hA.integrable one_le_two)
    (fun k l hkl ↦ (hindep hkl).comp measurable_fst measurable_fst)
    (fun k ↦ (hident k).comp measurable_fst)
  have h3 := ProbabilityTheory.strong_law_ae
    Bseq
    (hB.integrable one_le_two)
    (fun k l hkl ↦ (hindep hkl).comp measurable_snd measurable_snd)
    (fun k ↦ (hident k).comp measurable_snd)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  have hsub : Tendsto
      (fun N : ℕ ↦
        (∑ k ∈ Finset.range N, Aseq k ω * Bseq k ω) / (N : ℝ) -
          ((∑ k ∈ Finset.range N, Aseq k ω) / (N : ℝ)) *
            ((∑ k ∈ Finset.range N, Bseq k ω) / (N : ℝ)))
      atTop
      (𝓝 ((∫ ω', Aseq 0 ω' * Bseq 0 ω' ∂P) -
        (∫ ω', Aseq 0 ω' ∂P) * (∫ ω', Bseq 0 ω' ∂P))) := by
    have h1' : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, Aseq k ω * Bseq k ω) / (N : ℝ))
        atTop (𝓝 (∫ ω', Aseq 0 ω' * Bseq 0 ω' ∂P)) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using hω1
    have h2' : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, Aseq k ω) / (N : ℝ))
        atTop (𝓝 (∫ ω', Aseq 0 ω' ∂P)) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using hω2
    have h3' : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, Bseq k ω) / (N : ℝ))
        atTop (𝓝 (∫ ω', Bseq 0 ω' ∂P)) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using hω3
    exact h1'.sub (h2'.mul h3')
  rw [covariance_eq_sub hA hB]
  have hlim : Tendsto
      (fun N : ℕ ↦
        ((N : ℝ) / ((N : ℝ) - 1)) *
          ((∑ k ∈ Finset.range N, Aseq k ω * Bseq k ω) / (N : ℝ) -
            ((∑ k ∈ Finset.range N, Aseq k ω) / (N : ℝ)) *
              ((∑ k ∈ Finset.range N, Bseq k ω) / (N : ℝ))))
      atTop
      (𝓝 (1 * ((∫ ω', Aseq 0 ω' * Bseq 0 ω' ∂P) -
        (∫ ω', Aseq 0 ω' ∂P) * (∫ ω', Bseq 0 ω' ∂P)))) :=
    tendsto_nat_div_sub_one.mul hsub
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsum_eq : ∀ g : ℕ → ℝ, ∑ k : Fin N, g k.val = ∑ k ∈ Finset.range N, g k :=
    fun g ↦ Fin.sum_univ_eq_sum_range g N
  have hexp :
      ∑ k : Fin N, Aseq k.val ω * (Bseq k.val ω - (N : ℝ)⁻¹ * ∑ m : Fin N, Bseq m.val ω) =
        (∑ k ∈ Finset.range N, Aseq k ω * Bseq k ω) -
          (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, Aseq k ω) * (∑ k ∈ Finset.range N, Bseq k ω) := by
    have h1 : ∀ k : Fin N,
        Aseq k.val ω * (Bseq k.val ω - (N : ℝ)⁻¹ * ∑ m : Fin N, Bseq m.val ω) =
          Aseq k.val ω * Bseq k.val ω -
            Aseq k.val ω * ((N : ℝ)⁻¹ * ∑ m : Fin N, Bseq m.val ω) := fun k ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum_eq (fun k ↦ Aseq k ω * Bseq k ω), hsum_eq (fun k ↦ Aseq k ω),
      hsum_eq (fun k ↦ Bseq k ω)]
    ring
  rw [hexp]
  field_simp [hN0, hN1]

/-- **Entrywise strong consistency of the sample cross-covariance** (Section 2.3):
for pairwise independent, identically distributed random vectors $u_0, u_1, \dots$ and measurable
$f$ with square-integrable coordinates,
$\bar{C}_{f, u}^{(N)} \to C_{f, u}$ almost surely as $N \to \infty$. -/
theorem tendsto_sampleCrossCov_entry_ae
    {Useq : ℕ → Ω → (d → ℝ)} (f : (d → ℝ) → (p → ℝ)) (j : p) (i : d)
    (hfu : MemLp (fun ω ↦ f (Useq 0 ω) j) 2 P)
    (hu : MemLp (fun ω ↦ Useq 0 ω i) 2 P)
    (hident : ∀ k : ℕ, IdentDistrib (Useq k) (Useq 0) P P)
    (hindep : Pairwise fun k l : ℕ ↦ IndepFun (Useq k) (Useq l) P)
    (hf_meas : Measurable fun u : d → ℝ ↦ f u j) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sampleCrossCov f (ensemblePrefix Useq N ω) j i) atTop
      (𝓝 (cov[fun ω ↦ f (Useq 0 ω) j, fun ω ↦ Useq 0 ω i; P])) := by
  have hpair_meas : Measurable fun u : d → ℝ ↦ (f u j, u i) :=
    hf_meas.prodMk (measurable_pi_apply i)
  have h := tendsto_empCov_entry_ae (P := P)
    (Aseq := fun k ω ↦ f (Useq k ω) j) (Bseq := fun k ω ↦ Useq k ω i)
    hfu hu
    (fun k ↦ (hident k).comp hpair_meas)
    (fun k l hkl ↦ (hindep hkl).comp hpair_meas hpair_meas)
  filter_upwards [h] with ω hω
  refine hω.congr fun N ↦ ?_
  simp only [sampleCrossCov_apply, Fintype.card_fin, ensemblePrefix_apply, centeredMatrix_apply,
    ensembleMean_apply]

/-- **Matrix-valued strong consistency of the sample cross-covariance** (Section 2.3):
$\bar{C}_{f, u}^{(N)} \xrightarrow{\mathrm{a.s.}} C_{f, u}$ in `Matrix p d ℝ`. -/
theorem tendsto_sampleCrossCov_ae [Finite d] [Finite p]
    {Useq : ℕ → Ω → (d → ℝ)} (f : (d → ℝ) → (p → ℝ))
    (hfu : ∀ j : p, MemLp (fun ω ↦ f (Useq 0 ω) j) 2 P)
    (hu : ∀ i : d, MemLp (fun ω ↦ Useq 0 ω i) 2 P)
    (hident : ∀ k : ℕ, IdentDistrib (Useq k) (Useq 0) P P)
    (hindep : Pairwise fun k l : ℕ ↦ IndepFun (Useq k) (Useq l) P)
    (hf_meas : ∀ j : p, Measurable fun u : d → ℝ ↦ f u j) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sampleCrossCov f (ensemblePrefix Useq N ω)) atTop
      (𝓝 (Matrix.of fun (j : p) (i : d) ↦
        cov[fun ω ↦ f (Useq 0 ω) j, fun ω ↦ Useq 0 ω i; P])) := by
  have hall : ∀ (j : p) (i : d), ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ sampleCrossCov f (ensemblePrefix Useq N ω) j i) atTop
        (𝓝 (cov[fun ω ↦ f (Useq 0 ω) j, fun ω ↦ Useq 0 ω i; P])) :=
    fun j i ↦ tendsto_sampleCrossCov_entry_ae f j i (hfu j) (hu i) hident hindep (hf_meas j)
  have hpi : ∀ᵐ ω ∂P, ∀ (j : p) (i : d),
      Tendsto (fun N : ℕ ↦ sampleCrossCov f (ensemblePrefix Useq N ω) j i) atTop
        (𝓝 (cov[fun ω ↦ f (Useq 0 ω) j, fun ω ↦ Useq 0 ω i; P])) :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦ hall j i
  filter_upwards [hpi] with ω hω
  exact tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun i ↦ hω j i

/-- **Strong consistency of the sample covariance matrix** (Section 2.3):
$\bar{C}_u^{(N)} \xrightarrow{\mathrm{a.s.}} C_u$ in `Matrix d d ℝ`. -/
theorem tendsto_sampleCov_ae [Finite d]
    {Useq : ℕ → Ω → (d → ℝ)}
    (hu : ∀ i : d, MemLp (fun ω ↦ Useq 0 ω i) 2 P)
    (hident : ∀ k : ℕ, IdentDistrib (Useq k) (Useq 0) P P)
    (hindep : Pairwise fun k l : ℕ ↦ IndepFun (Useq k) (Useq l) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sampleCov (ensemblePrefix Useq N ω)) atTop
      (𝓝 (Matrix.of fun (i j : d) ↦
        cov[fun ω ↦ Useq 0 ω i, fun ω ↦ Useq 0 ω j; P])) := by
  have h := tendsto_sampleCrossCov_ae (P := P) (Useq := Useq) (id : (d → ℝ) → (d → ℝ))
    hu hu hident hindep (fun i ↦ measurable_pi_apply i)
  filter_upwards [h] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact sampleCrossCov_id_eq_sampleCov (ensemblePrefix Useq N ω)

private lemma continuous_matrix_mul [Fintype d] :
    Continuous (fun q : Matrix p d ℝ × Matrix d d ℝ ↦ q.1 * q.2) := by
  refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
  change Continuous fun q : Matrix p d ℝ × Matrix d d ℝ ↦ ∑ k : d, q.1 j k * q.2 k i
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  have hc1 : Continuous fun q : Matrix p d ℝ × Matrix d d ℝ ↦ q.1 j k :=
    (continuous_apply k).comp ((continuous_apply j).comp continuous_fst)
  have hc2 : Continuous fun q : Matrix p d ℝ × Matrix d d ℝ ↦ q.2 k i :=
    (continuous_apply i).comp ((continuous_apply k).comp continuous_snd)
  exact hc1.mul hc2

/-- **Strong consistency of the ensemble regression gradient** (`eq:ensgrad_consistent`,
Section 2.3): for i.i.d. square-integrable control realizations $u_0, u_1, \dots$ whose true
covariance matrix $C_u$ is positive definite, and measurable $f$ with square-integrable
coordinates, the ensemble regression gradient converges almost surely to the exact regression
coefficient matrix:
$\bar{\nabla}^{(N)} f \xrightarrow{\mathrm{a.s.}} C_{f, u} C_u^{-1}$. -/
theorem tendsto_ensembleGrad_ae [Fintype d] [Finite p] [DecidableEq d]
    {Useq : ℕ → Ω → (d → ℝ)} (f : (d → ℝ) → (p → ℝ))
    (hfu : ∀ j : p, MemLp (fun ω ↦ f (Useq 0 ω) j) 2 P)
    (hu : ∀ i : d, MemLp (fun ω ↦ Useq 0 ω i) 2 P)
    (hident : ∀ k : ℕ, IdentDistrib (Useq k) (Useq 0) P P)
    (hindep : Pairwise fun k l : ℕ ↦ IndepFun (Useq k) (Useq l) P)
    (hf_meas : ∀ j : p, Measurable fun u : d → ℝ ↦ f u j)
    (hCu : (Matrix.of fun (i j : d) ↦
      cov[fun ω ↦ Useq 0 ω i, fun ω ↦ Useq 0 ω j; P]).PosDef) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ ensembleGrad f (ensemblePrefix Useq N ω)) atTop
      (𝓝 ((Matrix.of fun (j : p) (i : d) ↦
        cov[fun ω ↦ f (Useq 0 ω) j, fun ω ↦ Useq 0 ω i; P]) *
        (Matrix.of fun (i j : d) ↦
          cov[fun ω ↦ Useq 0 ω i, fun ω ↦ Useq 0 ω j; P])⁻¹)) := by
  have h1 := tendsto_sampleCrossCov_ae f hfu hu hident hindep hf_meas
  have h2 := tendsto_sampleCov_ae hu hident hindep
  filter_upwards [h1, h2] with ω hω1 hω2
  have hinv : Tendsto (fun N : ℕ ↦ (sampleCov (ensemblePrefix Useq N ω))⁻¹) atTop
      (𝓝 (Matrix.of fun (i j : d) ↦
        cov[fun ω ↦ Useq 0 ω i, fun ω ↦ Useq 0 ω j; P])⁻¹) :=
    hCu.tendsto_inv hω2
  have hunit : ∀ᶠ N : ℕ in atTop, IsUnit (sampleCov (ensemblePrefix Useq N ω)) :=
    hCu.eventually_isUnit hω2
  have hmul := (continuous_matrix_mul (d := d) (p := p)).continuousAt.tendsto.comp
    (hω1.prodMk_nhds hinv)
  refine hmul.congr' ?_
  filter_upwards [hunit, eventually_ge_atTop 2] with N hNunit hN2
  have hcard : 2 ≤ Fintype.card (Fin N) := by simpa using hN2
  dsimp only [Function.comp_def]
  rw [← hNunit.pinv_eq_inv, sampleCrossCov_mul_sampleCov_pinv hcard]

/-- **Strong consistency of row-wise LLS regression against a general scalar response sequence**
(used for paired and StoSAG asymptotics in Sections 4.2–4.3): for pairwise independent,
identically distributed pairs `(Y_k, u_k)` with `u_0` having positive-definite covariance `C_u`,
the row product `[Y_0, …, Y_{N-1}] * \tilde{U}_N^+` converges almost surely to
`\mathrm{Cov}(Y_0, u_0) C_u^{-1}`. -/
theorem tendsto_row_mul_pinv_ae [Fintype d] [DecidableEq d]
    {Yseq : ℕ → Ω → ℝ} {Useq : ℕ → Ω → (d → ℝ)}
    (hY : MemLp (Yseq 0) 2 P)
    (hU : ∀ i : d, MemLp (fun ω ↦ Useq 0 ω i) 2 P)
    (hident : ∀ k : ℕ, IdentDistrib (fun ω ↦ (Yseq k ω, Useq k ω))
      (fun ω ↦ (Yseq 0 ω, Useq 0 ω)) P P)
    (hindep : Pairwise fun k l : ℕ ↦
      IndepFun (fun ω ↦ (Yseq k ω, Useq k ω)) (fun ω ↦ (Yseq l ω, Useq l ω)) P)
    (hCu : (Matrix.of fun (i j : d) ↦
      cov[fun ω ↦ Useq 0 ω i, fun ω ↦ Useq 0 ω j; P]).PosDef) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        (Matrix.of fun (_ : Unit) (k : Fin N) ↦ Yseq k.val ω) *
          (centeredMatrix (ensemblePrefix Useq N ω)).pinv)
      atTop
      (𝓝 ((Matrix.of fun (_ : Unit) (i : d) ↦ cov[Yseq 0, fun ω ↦ Useq 0 ω i; P]) *
        (Matrix.of fun (i j : d) ↦
          cov[fun ω ↦ Useq 0 ω i, fun ω ↦ Useq 0 ω j; P])⁻¹)) := by
  have hcross_entry : ∀ i : d, ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        ((((N : ℝ) - 1)⁻¹) •
          ((Matrix.of fun (_ : Unit) (k : Fin N) ↦ Yseq k.val ω) *
            (centeredMatrix (ensemblePrefix Useq N ω))ᵀ)) () i)
      atTop (𝓝 (cov[Yseq 0, fun ω ↦ Useq 0 ω i; P])) := fun i ↦ by
    have hproj : Measurable fun q : ℝ × (d → ℝ) ↦ (q.1, q.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have h := tendsto_empCov_entry_ae (P := P)
      (Aseq := Yseq) (Bseq := fun k ω ↦ Useq k ω i) hY (hU i)
      (fun k ↦ (hident k).comp hproj)
      (fun k l hkl ↦ (hindep hkl).comp hproj hproj)
    filter_upwards [h] with ω hω
    refine hω.congr fun N ↦ ?_
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      centeredMatrix_apply, ensembleMean_apply, ensemblePrefix_apply, Fintype.card_fin,
      smul_eq_mul]
  have hcross : ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        (((N : ℝ) - 1)⁻¹) •
          ((Matrix.of fun (_ : Unit) (k : Fin N) ↦ Yseq k.val ω) *
            (centeredMatrix (ensemblePrefix Useq N ω))ᵀ))
      atTop (𝓝 (Matrix.of fun (_ : Unit) (i : d) ↦ cov[Yseq 0, fun ω ↦ Useq 0 ω i; P])) := by
    have hpi := ae_all_iff.mpr hcross_entry
    filter_upwards [hpi] with ω hω
    exact tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun i ↦ by cases u; exact hω i
  have hcov := tendsto_sampleCov_ae (P := P) (Useq := Useq) hU
    (fun k ↦ (hident k).comp measurable_snd)
    (fun k l hkl ↦ (hindep hkl).comp measurable_snd measurable_snd)
  filter_upwards [hcross, hcov] with ω hω1 hω2
  have hinv := hCu.tendsto_inv hω2
  have hunit := hCu.eventually_isUnit hω2
  have hmul := (continuous_matrix_mul (d := d) (p := Unit)).continuousAt.tendsto.comp
    (hω1.prodMk_nhds hinv)
  refine hmul.congr' ?_
  filter_upwards [hunit, eventually_ge_atTop 2] with N hNunit hN2
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  dsimp only [Function.comp_def]
  rw [← hNunit.pinv_eq_inv, sampleCov_def, Fintype.card_fin,
    pinv_smul (inv_ne_zero hN1), inv_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hN1, one_smul, Matrix.mul_assoc, transpose_mul_mul_transpose_pinv]

end AsymptoticConsistency

/-! ### Implicit Gaussian blurring / differentiation under the expectation (Section 2.4) -/

section ImplicitBlurring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Differentiating a location-family expectation** (`eq:exp_grad_exp`, Section 2.4):
for any probability measure $\nu$ on $E$ and differentiable $f : E \to F$ with uniformly bounded
Fréchet derivative $\|D f(x)\| \le L$ and integrable $z \mapsto f(z + \theta_0)$,
the blurred map $\theta \mapsto \int f(z + \theta) \, d\nu(z)$ has Fréchet derivative
$\int D f(z + \theta_0) \, d\nu(z)$ at $\theta_0$. -/
theorem hasFDerivAt_integral_translate [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [SecondCountableTopology (E →L[ℝ] F)]
    {ν : Measure E} [IsProbabilityMeasure ν]
    {f : E → F} {L : ℝ} (θ₀ : E)
    (hf : Differentiable ℝ f)
    (hL : ∀ x : E, ‖fderiv ℝ f x‖ ≤ L)
    (hint : Integrable (fun z : E ↦ f (z + θ₀)) ν) :
    HasFDerivAt (fun θ : E ↦ ∫ z : E, f (z + θ) ∂ν)
      (∫ z : E, fderiv ℝ f (z + θ₀) ∂ν) θ₀ := by
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun z : E ↦ f (z + θ)) ν :=
    Eventually.of_forall fun θ ↦
      (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun z : E ↦ fderiv ℝ f (z + θ₀)) ν :=
    ((measurable_fderiv ℝ f).comp (measurable_id.add_const θ₀)).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂ν, ∀ θ ∈ Metric.ball θ₀ 1, ‖fderiv ℝ f (z + θ)‖ ≤ L :=
    ae_of_all _ fun z θ _ ↦ hL (z + θ)
  have hdiff : ∀ᵐ z ∂ν, ∀ θ ∈ Metric.ball θ₀ 1,
      HasFDerivAt (fun θ' : E ↦ f (z + θ')) (fderiv ℝ f (z + θ)) θ :=
    ae_of_all _ fun z θ _ ↦ by
      have h1 : HasFDerivAt (fun θ' : E ↦ z + θ') (ContinuousLinearMap.id ℝ E) θ :=
        (hasFDerivAt_id θ).const_add z
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        (hf (z + θ)).hasFDerivAt.comp θ h1
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds θ₀ zero_lt_one) hF_meas hint hF'_meas hbound
    (integrable_const L) hdiff

/-- **Implicit Gaussian blurring identity** (`eq:exp_grad_exp`, Section 2.4):
for differentiable $f : \mathrm{EuclideanSpace}\,\mathbb{R}\,d \to \mathbb{R}$ with bounded
Fréchet derivative and any matrix $C_u : \mathrm{Matrix}\,d\,d\,\mathbb{R}$ (where
`multivariateGaussian θ C_u` is $\mathcal{N}(\theta, C_u)$ with covariance $C_u$ whenever
`C_u.PosSemidef`), the gradient with respect to $\theta$ of
$\theta \mapsto \int f(u) \, d(\mathrm{multivariateGaussian}\,\theta\,C_u)$ equals
$\int \nabla f(u) \, d(\mathrm{multivariateGaussian}\,\theta\,C_u)$. -/
theorem hasFDerivAt_gaussianBlurred {d : Type*} [Fintype d] [DecidableEq d]
    (θ₀ : EuclideanSpace ℝ d) (C_u : Matrix d d ℝ)
    {f : EuclideanSpace ℝ d → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f)
    (hL : ∀ u : EuclideanSpace ℝ d, ‖fderiv ℝ f u‖ ≤ L) :
    HasFDerivAt (fun θ : EuclideanSpace ℝ d ↦ ∫ u, f u ∂(multivariateGaussian θ C_u))
      (∫ u, fderiv ℝ f u ∂(multivariateGaussian θ₀ C_u)) θ₀ := by
  have hmap : ∀ θ : EuclideanSpace ℝ d,
      multivariateGaussian θ C_u = (multivariateGaussian 0 C_u).map (fun z ↦ z + θ) := fun θ ↦ by
    rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    simp [add_comm]
  have hfun : (fun θ : EuclideanSpace ℝ d ↦ ∫ u, f u ∂(multivariateGaussian θ C_u)) =
      fun θ ↦ ∫ z, f (z + θ) ∂(multivariateGaussian 0 C_u) := by
    ext θ
    rw [hmap θ, integral_map (by fun_prop) hf.continuous.aestronglyMeasurable]
  have hder : (∫ u, fderiv ℝ f u ∂(multivariateGaussian θ₀ C_u)) =
      ∫ z, fderiv ℝ f (z + θ₀) ∂(multivariateGaussian 0 C_u) := by
    rw [hmap θ₀, integral_map (by fun_prop) (measurable_fderiv ℝ f).aestronglyMeasurable]
  have hint :
      Integrable (fun z : EuclideanSpace ℝ d ↦ f (z + θ₀)) (multivariateGaussian 0 C_u) := by
    have hlip : ∀ z : EuclideanSpace ℝ d, ‖f (z + θ₀)‖ ≤ |f θ₀| + L * ‖z‖ := fun z ↦ by
      have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
        (fun x _ ↦ hf x) (fun x _ ↦ hL x) convex_univ (Set.mem_univ θ₀) (Set.mem_univ (z + θ₀))
      rw [add_sub_cancel_right, Real.norm_eq_abs] at hd
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (f (z + θ₀)) (f θ₀)]
    have hdom : Integrable (fun z : EuclideanSpace ℝ d ↦ |f θ₀| + L * ‖z‖)
        (multivariateGaussian 0 C_u) :=
      (integrable_const |f θ₀|).add
        ((IsGaussian.integrable_id (μ := multivariateGaussian 0 C_u)).norm.const_mul L)
    exact hdom.mono' (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (ae_of_all _ hlip)
  rw [hfun, hder]
  exact hasFDerivAt_integral_translate θ₀ hf hL hint

end ImplicitBlurring

end Papers.arxiv_2304_12136
