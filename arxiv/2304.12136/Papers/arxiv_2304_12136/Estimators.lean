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

/-!
# Robust Control Objectives and EnOpt / StoSAG Gradient Estimators

This module defines the robust objective function and all ensemble gradient estimators compared
across Sections 3–7 of Raanes, Stordal, and Lorentzen (*Review of ensemble gradients for robust
optimisation*, `arXiv:2304.12136v1`):

- **Row evaluations and robust objective** (`scalarRow`, `pairedRow`, `baseRow`,
  `robustObjective`): the empirical robust average $\mathcal{L}(\mathbf{u}) =
  \frac{1}{M} \sum_m \ell(\mathbf{x}_m, \mathbf{u})$ (`eq:Loss`).
- **Two-step orthogonal decorrelation and pooled sample helpers** (`decorrelateProject`,
  `decorrelateScale`, `decorrelateEnsemble`, `centeredBaseVec`, `pooledControlEnsemble`,
  `pooledParamEnsemble`, `pooledCrossCov`): building blocks for Section 5.3 (`sub:decorrelating`)
  and Section 6.2 (`sub:ratio_averages`).
- **Gradient estimators and Tikhonov filter** (`scalarEnsembleGrad`, `plainEnOptGrad`,
  `plainEnOptGrad_eq_avg`, `fragileGrad`, `pairedGrad`, `stosagGrad`,
  `stosagGrad_eq_pairedGrad_sub`, `decorrelatedGrad`, `averageLLSGrad`, `generalizedStosagGrad`,
  `hybridStosagGrad`, `twoSidedGrad`, `mirroredGrad`, `tikhonovPinvSingular`,
  `tikhonovPinvSingular_zero_lam`).

## Main declarations

- `Papers.arxiv_2304_12136.scalarRow`, `Papers.arxiv_2304_12136.pairedRow`,
  `Papers.arxiv_2304_12136.baseRow`, `Papers.arxiv_2304_12136.robustObjective`.
- `Papers.arxiv_2304_12136.decorrelateProject`, `Papers.arxiv_2304_12136.decorrelateScale`,
  `Papers.arxiv_2304_12136.decorrelateEnsemble`, `Papers.arxiv_2304_12136.centeredBaseVec`.
- `Papers.arxiv_2304_12136.pooledControlEnsemble`,
  `Papers.arxiv_2304_12136.pooledParamEnsemble`, `Papers.arxiv_2304_12136.pooledCrossCov`.
- `Papers.arxiv_2304_12136.scalarEnsembleGrad`, `Papers.arxiv_2304_12136.plainEnOptGrad`,
  `Papers.arxiv_2304_12136.plainEnOptGrad_eq_avg`, `Papers.arxiv_2304_12136.fragileGrad`,
  `Papers.arxiv_2304_12136.pairedGrad`, `Papers.arxiv_2304_12136.stosagGrad`,
  `Papers.arxiv_2304_12136.stosagGrad_eq_pairedGrad_sub`,
  `Papers.arxiv_2304_12136.decorrelatedGrad`, `Papers.arxiv_2304_12136.averageLLSGrad`,
  `Papers.arxiv_2304_12136.generalizedStosagGrad`, `Papers.arxiv_2304_12136.hybridStosagGrad`,
  `Papers.arxiv_2304_12136.twoSidedGrad`, `Papers.arxiv_2304_12136.mirroredGrad`,
  `Papers.arxiv_2304_12136.tikhonovPinvSingular`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{eq:Loss}`, `\label{eq:ensgrad_Loss}` (Section 3), `\label{eq:ensgrad_StoSAG}` (Section 4):
  `robustObjective`, `plainEnOptGrad`, `fragileGrad`, `pairedGrad`, `stosagGrad`.
- `\label{sub:decorrelating}` (Section 5.3): `decorrelateProject`, `decorrelateScale`,
  `decorrelateEnsemble`, `centeredBaseVec`, `decorrelatedGrad`.
- `\label{eq:ensgrad_distributed}`, `\label{eq:ensgrad_mirrored}`
  (Section 6): `averageLLSGrad`, `generalizedStosagGrad`, `pooledControlEnsemble`,
  `pooledParamEnsemble`, `pooledCrossCov`, `hybridStosagGrad`, `twoSidedGrad`, `mirroredGrad`.
- Section 7.1 (`sub:experiment_description`): `tikhonovPinvSingular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open Matrix Finset
open scoped Matrix

/-! ### Robust control objectives and ensemble helpers (Sections 3–6) -/

section RobustObjectiveDefs

variable {dx du M N : Type*}

/-- Scalar row-vector evaluation $\ell(\mathbf{x}, \mathbf{U})$ viewed as a `1 × N` matrix
(`Matrix Unit N ℝ`). -/
def scalarRow (f : (du → ℝ) → ℝ) (U : Matrix du N ℝ) : Matrix Unit N ℝ :=
  fun _ n ↦ f (fun i ↦ U i n)

theorem scalarRow_def (f : (du → ℝ) → ℝ) (U : Matrix du N ℝ) :
    scalarRow f U = fun _ n ↦ f (fun i ↦ U i n) := rfl

@[simp, grind =]
theorem scalarRow_apply (f : (du → ℝ) → ℝ) (U : Matrix du N ℝ) (u : Unit) (n : N) :
    scalarRow f U u n = f (fun i ↦ U i n) := rfl

/-- Paired column evaluation $\ell(\mathbf{X}, \mathbf{U})$ as a `1 × M` row matrix whose
`m`-th entry is $\ell(\mathbf{x}_m, \mathbf{u}_m)$. -/
def pairedRow (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) : Matrix Unit M ℝ :=
  fun _ m ↦ loss (fun i ↦ X i m) (fun j ↦ U j m)

theorem pairedRow_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) :
    pairedRow loss X U = fun _ m ↦ loss (fun i ↦ X i m) (fun j ↦ U j m) := rfl

@[simp, grind =]
theorem pairedRow_apply (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (u : Unit) (m : M) :
    pairedRow loss X U u m = loss (fun i ↦ X i m) (fun j ↦ U j m) := rfl

/-- Fixed-control evaluation $\ell(\mathbf{X}, \boldsymbol{\mu})$ as a `1 × M` row matrix whose
`m`-th entry is $\ell(\mathbf{x}_m, \boldsymbol{\mu})$. -/
def baseRow (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (μ : du → ℝ) : Matrix Unit M ℝ :=
  fun _ m ↦ loss (fun i ↦ X i m) μ

theorem baseRow_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (μ : du → ℝ) :
    baseRow loss X μ = fun _ m ↦ loss (fun i ↦ X i m) μ := rfl

@[simp, grind =]
theorem baseRow_apply (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (μ : du → ℝ) (u : Unit) (m : M) :
    baseRow loss X μ u m = loss (fun i ↦ X i m) μ := rfl

/-- **Robust objective function** (Section 3, `eq:Loss`):
$\mathcal{L}(\mathbf{u}) = \frac{1}{M} \sum_m \ell(\mathbf{x}_m, \mathbf{u})$. -/
noncomputable def robustObjective [Fintype M] (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (u : du → ℝ) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ * ∑ m : M, loss (fun i ↦ X i m) u

theorem robustObjective_def [Fintype M] (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) :
    robustObjective loss X = fun u ↦ (Fintype.card M : ℝ)⁻¹ * ∑ m : M, loss (fun i ↦ X i m) u :=
  rfl

@[simp, grind =]
theorem robustObjective_apply [Fintype M] (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (u : du → ℝ) :
    robustObjective loss X u = (Fintype.card M : ℝ)⁻¹ * ∑ m : M, loss (fun i ↦ X i m) u := rfl

/-- **Orthogonal decorrelation projection** (first step of Section 5.3, `sub:decorrelating`):
given a vector $\boldsymbol{\psi} \in \mathbb{R}^M$ (centered $\ell(\mathbf{X}, \boldsymbol{\mu})$),
projects each row of $\mathbf{U}$ onto the orthogonal complement of $\boldsymbol{\psi}$:
$\mathbf{U}_{\mathrm{proj}} = \mathbf{U} - \mathbf{U} \boldsymbol{\psi}
\boldsymbol{\psi}^{\mathsf{T}} / \|\boldsymbol{\psi}\|_2^2$. -/
noncomputable def decorrelateProject [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) :
    Matrix du M ℝ :=
  fun i m ↦ U i m - ((U *ᵥ ψ) i / (ψ ⬝ᵥ ψ)) * ψ m

theorem decorrelateProject_def [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) :
    decorrelateProject U ψ = fun i m ↦ U i m - ((U *ᵥ ψ) i / (ψ ⬝ᵥ ψ)) * ψ m := rfl

@[simp, grind =]
theorem decorrelateProject_apply [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) (i : du) (m : M) :
    decorrelateProject U ψ i m = U i m - ((U *ᵥ ψ) i / (ψ ⬝ᵥ ψ)) * ψ m := rfl

/-- Row-wise standard-deviation rescaling factor restoring the sample variance of row `i` after
orthogonal projection onto $\boldsymbol{\psi}^\perp$ (Section 5.3, `sub:decorrelating`). -/
noncomputable def decorrelateScale [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) (i : du) : ℝ :=
  Real.sqrt ((∑ m : M, centeredMatrix U i m ^ 2) /
    (∑ m : M, centeredMatrix (decorrelateProject U ψ) i m ^ 2))

theorem decorrelateScale_def [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) :
    decorrelateScale U ψ = fun i ↦
      Real.sqrt ((∑ m : M, centeredMatrix U i m ^ 2) /
        (∑ m : M, centeredMatrix (decorrelateProject U ψ) i m ^ 2)) := rfl

@[simp, grind =]
theorem decorrelateScale_apply [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) (i : du) :
    decorrelateScale U ψ i =
      Real.sqrt ((∑ m : M, centeredMatrix U i m ^ 2) /
        (∑ m : M, centeredMatrix (decorrelateProject U ψ) i m ^ 2)) := rfl

/-- **Decorrelated control ensemble** (Section 5.3, `sub:decorrelating`):
first projects each row of $\mathbf{U}$ orthogonally to $\boldsymbol{\psi}$
(`decorrelateProject`), then translates and rescales each row so that it has the same sample mean
and sample variance as the original $\mathbf{U}$ (whenever the projected row is non-constant). -/
noncomputable def decorrelateEnsemble [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) :
    Matrix du M ℝ :=
  fun i m ↦ ensembleMean U i +
    decorrelateScale U ψ i * centeredMatrix (decorrelateProject U ψ) i m

theorem decorrelateEnsemble_def [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) :
    decorrelateEnsemble U ψ = fun i m ↦
      ensembleMean U i +
        decorrelateScale U ψ i * centeredMatrix (decorrelateProject U ψ) i m := rfl

@[simp, grind =]
theorem decorrelateEnsemble_apply [Fintype M] (U : Matrix du M ℝ) (ψ : M → ℝ) (i : du) (m : M) :
    decorrelateEnsemble U ψ i m =
      ensembleMean U i +
        decorrelateScale U ψ i * centeredMatrix (decorrelateProject U ψ) i m := rfl

/-- Centered base vector $\boldsymbol{\psi}_m = \ell(\mathbf{x}_m, \boldsymbol{\mu}) -
\frac{1}{M} \sum_k \ell(\mathbf{x}_k, \boldsymbol{\mu})$ used in Section 5.3. -/
noncomputable def centeredBaseVec [Fintype M] (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (μ : du → ℝ) : M → ℝ :=
  fun m ↦ centeredMatrix (baseRow loss X μ) () m

theorem centeredBaseVec_def [Fintype M] (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (μ : du → ℝ) :
    centeredBaseVec loss X μ = fun m ↦ centeredMatrix (baseRow loss X μ) () m := rfl

@[simp, grind =]
theorem centeredBaseVec_apply [Fintype M] (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (μ : du → ℝ) (m : M) :
    centeredBaseVec loss X μ m = centeredMatrix (baseRow loss X μ) () m := rfl

/-- Pooled control ensemble formed by concatenating the sub-ensembles `Us m` over the sigma index
`Σ m : M, Nm m` (Section 6.2, `sub:ratio_averages`). -/
def pooledControlEnsemble {Nm : M → Type*} (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    Matrix du (Σ m : M, Nm m) ℝ :=
  fun i p ↦ Us p.1 i p.2

theorem pooledControlEnsemble_def {Nm : M → Type*} (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    pooledControlEnsemble Us = fun i p ↦ Us p.1 i p.2 := rfl

@[simp, grind =]
theorem pooledControlEnsemble_apply {Nm : M → Type*} (Us : ∀ m : M, Matrix du (Nm m) ℝ)
    (i : du) (p : Σ m : M, Nm m) :
    pooledControlEnsemble Us i p = Us p.1 i p.2 := rfl

/-- Pooled uncertain-parameter ensemble repeating each column `X · m` across the sub-ensemble
`Nm m` (Section 6.2, `sub:ratio_averages`). -/
def pooledParamEnsemble {Nm : M → Type*} (X : Matrix dx M ℝ) :
    Matrix dx (Σ m : M, Nm m) ℝ :=
  fun i p ↦ X i p.1

theorem pooledParamEnsemble_def {Nm : M → Type*} (X : Matrix dx M ℝ) :
    pooledParamEnsemble (Nm := Nm) X = fun i p ↦ X i p.1 := rfl

@[simp, grind =]
theorem pooledParamEnsemble_apply {Nm : M → Type*} (X : Matrix dx M ℝ)
    (i : dx) (p : Σ m : M, Nm m) :
    pooledParamEnsemble (Nm := Nm) X i p = X i p.1 := rfl

/-- Pooled cross-covariance estimator formed by merging all sub-samples across `Σ m : M, Nm m`
into a single sample cross-covariance (Section 6.2, `sub:ratio_averages`). -/
noncomputable def pooledCrossCov [Fintype M] {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) : Matrix Unit du ℝ :=
  (((Fintype.card (Σ m : M, Nm m) : ℝ) - 1)⁻¹) •
    (pairedRow loss (pooledParamEnsemble X) (pooledControlEnsemble Us) *
      (centeredMatrix (pooledControlEnsemble Us))ᵀ)

theorem pooledCrossCov_def [Fintype M] {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    pooledCrossCov loss X Us =
      (((Fintype.card (Σ m : M, Nm m) : ℝ) - 1)⁻¹) •
        (pairedRow loss (pooledParamEnsemble X) (pooledControlEnsemble Us) *
          (centeredMatrix (pooledControlEnsemble Us))ᵀ) := rfl

@[simp, grind =]
theorem pooledCrossCov_apply [Fintype M] {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) (u : Unit) (i : du) :
    pooledCrossCov loss X Us u i =
      ((Fintype.card (Σ m : M, Nm m) : ℝ) - 1)⁻¹ *
        ∑ p : Σ m : M, Nm m,
          loss (fun k ↦ X k p.1) (fun j ↦ Us p.1 j p.2) *
            centeredMatrix (pooledControlEnsemble Us) i p := by
  simp [pooledCrossCov_def, Matrix.smul_apply, Matrix.mul_apply, pairedRow_apply]

end RobustObjectiveDefs

/-! ### EnOpt, paired, StoSAG, generalized, and two-sided estimators (Sections 3–7) -/

section RobustEstimators

variable {dx du M N : Type*} [Fintype du] [Fintype M] [Fintype N]

/-- Scalar ensemble gradient $\bar{\nabla} L \in \mathbb{R}^{1 \times d_u}$ as a row vector
`Matrix Unit du ℝ`. -/
noncomputable def scalarEnsembleGrad (L : (du → ℝ) → ℝ) (U : Matrix du N ℝ) :
    Matrix Unit du ℝ :=
  ensembleGrad (fun u (_ : Unit) ↦ L u) U

theorem scalarEnsembleGrad_def (L : (du → ℝ) → ℝ) (U : Matrix du N ℝ) :
    scalarEnsembleGrad L U = scalarRow L U * (centeredMatrix U).pinv := rfl

/-- **Plain (unpaired) EnOpt gradient** (Section 3.2, `eq:ensgrad_Loss`):
$\bar{\nabla} \mathcal{L} =
\frac{1}{M} \sum_m \ell(\mathbf{x}_m, \mathbf{U}) \tilde{\mathbf{U}}^+$. -/
noncomputable def plainEnOptGrad (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du N ℝ) : Matrix Unit du ℝ :=
  scalarEnsembleGrad (robustObjective loss X) U

theorem plainEnOptGrad_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du N ℝ) :
    plainEnOptGrad loss X U = scalarEnsembleGrad (robustObjective loss X) U := rfl

/-- **Distributivity of the plain EnOpt gradient over the uncertain-parameter average**
(Section 3.2 `eq:ensgrad_Loss` and Section 6.1 `eq:ensgrad_distributed`):
$\bar{\nabla} \mathcal{L} = \frac{1}{M} \sum_m \bar{\nabla} \ell_{|\mathbf{x}_m}$. -/
theorem plainEnOptGrad_eq_avg (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du N ℝ) :
    plainEnOptGrad loss X U =
      ((Fintype.card M : ℝ)⁻¹) •
        ∑ m : M, scalarEnsembleGrad (fun u ↦ loss (fun i ↦ X i m) u) U := by
  ext u j
  simp only [plainEnOptGrad_def, scalarEnsembleGrad_def, Matrix.mul_apply, scalarRow_apply,
    robustObjective_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  calc
    ∑ n : N, (Fintype.card M : ℝ)⁻¹ * (∑ m : M, loss (fun i ↦ X i m) (fun k ↦ U k n)) *
        (centeredMatrix U).pinv n j
        = ∑ n : N, ∑ m : M, (Fintype.card M : ℝ)⁻¹ *
            (loss (fun i ↦ X i m) (fun k ↦ U k n) * (centeredMatrix U).pinv n j) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ m : M, ∑ n : N, (Fintype.card M : ℝ)⁻¹ *
            (loss (fun i ↦ X i m) (fun k ↦ U k n) * (centeredMatrix U).pinv n j) :=
          Finset.sum_comm
    _ = ∑ m : M, (Fintype.card M : ℝ)⁻¹ *
          ∑ n : N, loss (fun i ↦ X i m) (fun k ↦ U k n) * (centeredMatrix U).pinv n j := by
          refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm

/-- **Fragile (mean-model) gradient** (Section 4.1, `eq:grad_fragile1`):
$\bar{\nabla} \ell_{|\bar{\mathbf{x}}} =
\ell(\bar{\mathbf{x}}, \mathbf{U}) \tilde{\mathbf{U}}^+$. -/
noncomputable def fragileGrad (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du N ℝ) : Matrix Unit du ℝ :=
  scalarEnsembleGrad (fun u ↦ loss (ensembleMean X) u) U

theorem fragileGrad_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du N ℝ) :
    fragileGrad loss X U =
      scalarRow (fun u ↦ loss (ensembleMean X) u) U * (centeredMatrix U).pinv := rfl

/-- **Paired EnOpt gradient** (Section 4.2, `eq:ensgrad_paired`):
$\bar{\nabla} \mathcal{L}_{\mathrm{Paired}} =
\ell(\mathbf{X}, \mathbf{U}) \tilde{\mathbf{U}}^+$. -/
noncomputable def pairedGrad (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) : Matrix Unit du ℝ :=
  pairedRow loss X U * (centeredMatrix U).pinv

theorem pairedGrad_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) :
    pairedGrad loss X U = pairedRow loss X U * (centeredMatrix U).pinv := rfl

/-- **StoSAG gradient** (Section 4.3, `eq:ensgrad_StoSAG`):
$\bar{\nabla} \mathcal{L}_{\mathrm{StoSAG}} =
[\ell(\mathbf{X}, \mathbf{U}) - \ell(\mathbf{X}, \boldsymbol{\mu})] \tilde{\mathbf{U}}^+$. -/
noncomputable def stosagGrad (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) : Matrix Unit du ℝ :=
  (pairedRow loss X U - baseRow loss X μ) * (centeredMatrix U).pinv

theorem stosagGrad_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) :
    stosagGrad loss X U μ =
      (pairedRow loss X U - baseRow loss X μ) * (centeredMatrix U).pinv := rfl

/-- **StoSAG = Paired minus base-term correction** (Sections 4.3, 5.2, and Appendix C):
$\bar{\nabla} \mathcal{L}_{\mathrm{StoSAG}} = \bar{\nabla} \mathcal{L}_{\mathrm{Paired}} -
\ell(\mathbf{X}, \boldsymbol{\mu}) \tilde{\mathbf{U}}^+$. -/
theorem stosagGrad_eq_pairedGrad_sub (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) :
    stosagGrad loss X U μ =
      pairedGrad loss X U - baseRow loss X μ * (centeredMatrix U).pinv := by
  rw [stosagGrad_def, pairedGrad_def, Matrix.sub_mul]

/-- **Decorrelated paired gradient** (Section 5.3, `sub:decorrelating`): applies `pairedGrad` with
the mean- and variance-preserving decorrelated ensemble
`decorrelateEnsemble U (centeredBaseVec loss X μ)`. -/
noncomputable def decorrelatedGrad (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) : Matrix Unit du ℝ :=
  pairedGrad loss X (decorrelateEnsemble U (centeredBaseVec loss X μ))

theorem decorrelatedGrad_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) :
    decorrelatedGrad loss X U μ =
      pairedGrad loss X (decorrelateEnsemble U (centeredBaseVec loss X μ)) := rfl

/-- **Average LLS gradient** (Section 6.1, `eq:ensgrad_distributed`):
for each $\mathbf{x}_m$ with its own sub-ensemble $\mathbf{U}_m \in \mathbb{R}^{d_u \times N_m}$,
$\frac{1}{M} \sum_m \bar{\nabla} \ell_{|\mathbf{x}_m}(\mathbf{U}_m)$. -/
noncomputable def averageLLSGrad {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) : Matrix Unit du ℝ :=
  ((Fintype.card M : ℝ)⁻¹) •
    ∑ m : M, scalarEnsembleGrad (fun u ↦ loss (fun i ↦ X i m) u) (Us m)

theorem averageLLSGrad_def {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    averageLLSGrad loss X Us =
      ((Fintype.card M : ℝ)⁻¹) •
        ∑ m : M, scalarEnsembleGrad (fun u ↦ loss (fun i ↦ X i m) u) (Us m) := rfl

/-- **Generalized StoSAG (ratio-of-averages) gradient** (Section 6.2, `eq:ensgrad_multiplex`):
$(\sum_m \bar{\mathbf{c}}_m) (\sum_m \bar{C}_{u, m})^+$. -/
noncomputable def generalizedStosagGrad {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) : Matrix Unit du ℝ :=
  (∑ m : M, sampleCrossCov (fun u (_ : Unit) ↦ loss (fun i ↦ X i m) u) (Us m)) *
    (∑ m : M, sampleCov (Us m)).pinv

theorem generalizedStosagGrad_def {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    generalizedStosagGrad loss X Us =
      (∑ m : M, sampleCrossCov (fun u (_ : Unit) ↦ loss (fun i ↦ X i m) u) (Us m)) *
        (∑ m : M, sampleCov (Us m)).pinv := rfl

/-- **Hybrid generalized StoSAG gradient** (Section 6.2, `sub:ratio_averages`):
replaces the covariance average $\frac{1}{M} \sum_m \bar{C}_{u, m}$ by the pooled covariance
$\bar{C}_u^{\mathrm{pool}}$ across all sub-samples while retaining the average of per-member
cross-covariances $\frac{1}{M} \sum_m \bar{\mathbf{c}}_m$. -/
noncomputable def hybridStosagGrad {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) : Matrix Unit du ℝ :=
  (((Fintype.card M : ℝ)⁻¹) •
    ∑ m : M, sampleCrossCov (fun u (_ : Unit) ↦ loss (fun i ↦ X i m) u) (Us m)) *
    (sampleCov (pooledControlEnsemble Us)).pinv

theorem hybridStosagGrad_def {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    hybridStosagGrad loss X Us =
      (((Fintype.card M : ℝ)⁻¹) •
        ∑ m : M, sampleCrossCov (fun u (_ : Unit) ↦ loss (fun i ↦ X i m) u) (Us m)) *
        (sampleCov (pooledControlEnsemble Us)).pinv := rfl

/-- **Two-sided StoSAG gradient** (Section 6.3, `eq:ensgrad_2s`):
$\bar{\nabla}_{\mathrm{Two\text{-}sided}} \mathcal{L} =
[\ell(\mathbf{X}, \mathbf{V}) - \ell(\mathbf{X}, \mathbf{W})] (\mathbf{V} - \mathbf{W})^+$. -/
noncomputable def twoSidedGrad (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (V W : Matrix du M ℝ) : Matrix Unit du ℝ :=
  (pairedRow loss X V - pairedRow loss X W) * (V - W).pinv

theorem twoSidedGrad_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (V W : Matrix du M ℝ) :
    twoSidedGrad loss X V W = (pairedRow loss X V - pairedRow loss X W) * (V - W).pinv := rfl

/-- **Mirrored two-sided StoSAG gradient** (Section 6.4, `eq:ensgrad_mirrored`):
$\frac{1}{2} [\ell(\mathbf{X}, \boldsymbol{\mu} + \tilde{\mathbf{U}}) -
\ell(\mathbf{X}, \boldsymbol{\mu} - \tilde{\mathbf{U}})] \tilde{\mathbf{U}}^+$. -/
noncomputable def mirroredGrad (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) : Matrix Unit du ℝ :=
  ((2 : ℝ)⁻¹) •
    ((pairedRow loss X (Matrix.of fun i m ↦ μ i + centeredMatrix U i m) -
      pairedRow loss X (Matrix.of fun i m ↦ μ i - centeredMatrix U i m)) *
      (centeredMatrix U).pinv)

theorem mirroredGrad_def (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) :
    mirroredGrad loss X U μ =
      ((2 : ℝ)⁻¹) •
        ((pairedRow loss X (Matrix.of fun i m ↦ μ i + centeredMatrix U i m) -
          pairedRow loss X (Matrix.of fun i m ↦ μ i - centeredMatrix U i m)) *
          (centeredMatrix U).pinv) := rfl

/-- **Tikhonov-regularized singular-value weight** (Section 7.1):
for singular value `s`, largest singular value `s₁`, and regularization parameter `lam`,
$s / (s^2 + (\lambda s_1)^2)$. -/
noncomputable def tikhonovPinvSingular (lam s₁ s : ℝ) : ℝ :=
  s / (s ^ 2 + (lam * s₁) ^ 2)

theorem tikhonovPinvSingular_def (lam s₁ s : ℝ) :
    tikhonovPinvSingular lam s₁ s = s / (s ^ 2 + (lam * s₁) ^ 2) := rfl

@[simp, grind =]
theorem tikhonovPinvSingular_zero_lam (s₁ s : ℝ) :
    tikhonovPinvSingular 0 s₁ s = s⁻¹ := by
  simp only [tikhonovPinvSingular_def, zero_mul, sq, mul_zero, add_zero]
  by_cases hs : s = 0
  · simp [hs]
  · field_simp [hs]

end RobustEstimators

end Papers.arxiv_2304_12136
