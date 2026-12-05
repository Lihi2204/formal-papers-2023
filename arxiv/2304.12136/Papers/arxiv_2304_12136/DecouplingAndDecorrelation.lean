module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick N. Raanes, Andreas S. Stordal, Rolf J. Lorentzen, "Review of ensemble gradients for
robust optimisation", arXiv:2304.12136 (v1), https://arxiv.org/abs/2304.12136. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2304_12136.Estimators
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Analytic Robust Gradient, Coupling Formulation, and Orthogonal Decorrelation

This module formalizes Sections 3.1 and 5 of Raanes, Stordal, and Lorentzen (*Review of ensemble
gradients for robust optimisation*, `arXiv:2304.12136v1`):

- **Analytic gradient of the robust objective** (Section 3.1, `hasFDerivAt_robustObjective`,
  `fderiv_robustObjective`): $\nabla \mathcal{L}(\mathbf{u}) = \frac{1}{M} \sum_m
  \frac{\partial \ell}{\partial \mathbf{u}}(\mathbf{x}_m, \mathbf{u})$ (`eq:Grad`).
- **Deterministic coupling / pairing view** (Sections 5.1–5.2, `pairedObjective`,
  `stosagObjective`, `pairedGrad_eq_scalarEnsembleGrad_pairedObjective`,
  `stosagGrad_eq_scalarEnsembleGrad_stosagObjective`, `hasFDerivAt_pairedObjective`):
  interpolating $\mathbf{x}_m = \boldsymbol{\phi}(\mathbf{u}_m)$ recovers `pairedGrad` and
  `stosagGrad` via the single ensemble-gradient operator $\bar{\nabla}$ (`eq:Loss_paired`,
  `eq:total`, `eq:Loss_StoSAG`), and the chain rule gives the total derivative decomposition
  $\nabla \mathcal{L}_{\mathrm{Paired}} = \partial_{\mathbf{u}} \ell + \partial_{\mathbf{x}} \ell
  \circ D\boldsymbol{\phi}$.
- **Decorrelation projection and mean/variance preservation** (Section 5.3, `sub:decorrelating`,
  `decorrelateProject_mulVec_eq_zero`, `ensembleMean_decorrelateProject`,
  `centeredMatrix_decorrelateProject_mulVec_eq_zero`, `ensembleMean_decorrelateEnsemble`,
  `centeredMatrix_decorrelateEnsemble_apply`, `sampleCov_decorrelateEnsemble_diag`,
  `decorrelateEnsemble_mulVec_eq_zero`, `centeredMatrix_decorrelateEnsemble_mulVec_eq_zero`,
  `baseRow_mul_pinv_decorrelateEnsemble_eq_zero`, `decorrelatedGrad_eq_stosagGrad_decorrelate`):
  projecting each row of $\mathbf{U}$ orthogonally to the centered vector $\boldsymbol{\psi}$ and
  translating/rescaling to match the original row means and variances preserves both sample means
  and sample variances while placing $\boldsymbol{\psi}$ in the left kernel of
  $(\tilde{\mathbf{U}}')^+$.

## Main declarations

- `Papers.arxiv_2304_12136.hasFDerivAt_robustObjective`,
  `Papers.arxiv_2304_12136.fderiv_robustObjective`.
- `Papers.arxiv_2304_12136.pairedObjective`, `Papers.arxiv_2304_12136.stosagObjective`,
  `Papers.arxiv_2304_12136.pairedGrad_eq_scalarEnsembleGrad_pairedObjective`,
  `Papers.arxiv_2304_12136.stosagGrad_eq_scalarEnsembleGrad_stosagObjective`,
  `Papers.arxiv_2304_12136.hasFDerivAt_pairedObjective`.
- `Papers.arxiv_2304_12136.decorrelateProject_mulVec_eq_zero`,
  `Papers.arxiv_2304_12136.ensembleMean_decorrelateEnsemble`,
  `Papers.arxiv_2304_12136.sampleCov_decorrelateEnsemble_diag`,
  `Papers.arxiv_2304_12136.decorrelateEnsemble_mulVec_eq_zero`,
  `Papers.arxiv_2304_12136.centeredMatrix_decorrelateEnsemble_mulVec_eq_zero`,
  `Papers.arxiv_2304_12136.baseRow_mul_pinv_decorrelateEnsemble_eq_zero`,
  `Papers.arxiv_2304_12136.decorrelatedGrad_eq_stosagGrad_decorrelate`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{eq:Grad}` (Section 3.1): `hasFDerivAt_robustObjective`, `fderiv_robustObjective`.
- `\label{eq:Loss_paired}`, `\label{eq:Loss_StoSAG}` (Sections 5.1–5.2):
  `pairedObjective`, `stosagObjective`, `pairedGrad_eq_scalarEnsembleGrad_pairedObjective`,
  `stosagGrad_eq_scalarEnsembleGrad_stosagObjective`, `hasFDerivAt_pairedObjective`.
- `\label{sub:decorrelating}` (Section 5.3): `decorrelateProject_mulVec_eq_zero`,
  `ensembleMean_decorrelateEnsemble`, `sampleCov_decorrelateEnsemble_diag`,
  `decorrelateEnsemble_mulVec_eq_zero`, `centeredMatrix_decorrelateEnsemble_mulVec_eq_zero`,
  `baseRow_mul_pinv_decorrelateEnsemble_eq_zero`, `decorrelatedGrad_eq_stosagGrad_decorrelate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open Matrix Finset
open scoped Matrix

/-! ### Analytic gradient of the robust objective (Section 3.1, `eq:Grad`) -/

section AnalyticGradient

variable {dx du M : Type*} [Finite du] [Fintype M]

/-- The Fréchet derivative of the robust objective $\mathcal{L}(u) = \frac{1}{M} \sum_m
\ell(x_m, u)$ is the average of the partial Fréchet derivatives (`eq:Grad`). -/
theorem hasFDerivAt_robustObjective {loss : (dx → ℝ) → (du → ℝ) → ℝ} (X : Matrix dx M ℝ)
    {u : du → ℝ} {D : M → (du → ℝ) →L[ℝ] ℝ}
    (hD : ∀ m : M, HasFDerivAt (fun v ↦ loss (fun i ↦ X i m) v) (D m) u) :
    HasFDerivAt (robustObjective loss X) (((Fintype.card M : ℝ)⁻¹) • ∑ m : M, D m) u := by
  have : Fintype du := Fintype.ofFinite du
  have hsum : HasFDerivAt (fun v ↦ ∑ m : M, loss (fun i ↦ X i m) v) (∑ m : M, D m) u := by
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hD m
  exact hsum.const_smul ((Fintype.card M : ℝ)⁻¹)

/-- Coordinate form of `fderiv` for the robust objective (`eq:Grad`). -/
theorem fderiv_robustObjective {loss : (dx → ℝ) → (du → ℝ) → ℝ} (X : Matrix dx M ℝ) {u : du → ℝ}
    (hdiff : ∀ m : M, DifferentiableAt ℝ (fun v ↦ loss (fun i ↦ X i m) v) u) :
    fderiv ℝ (robustObjective loss X) u =
      ((Fintype.card M : ℝ)⁻¹) • ∑ m : M, fderiv ℝ (fun v ↦ loss (fun i ↦ X i m) v) u :=
  (hasFDerivAt_robustObjective X fun m ↦ (hdiff m).hasFDerivAt).fderiv

end AnalyticGradient

/-! ### Decoupling the pairing via an explicit coupling map (Section 5) -/

section Decoupling

variable {dx du M : Type*}

/-- The coupled/paired objective $\mathcal{L}_{\mathrm{Paired}}(u) = \ell(\phi(u), u)$
(Section 5, `eq:Loss_paired`). -/
def pairedObjective (loss : (dx → ℝ) → (du → ℝ) → ℝ) (φ : (du → ℝ) → (dx → ℝ)) (u : du → ℝ) : ℝ :=
  loss (φ u) u

theorem pairedObjective_def (loss : (dx → ℝ) → (du → ℝ) → ℝ) (φ : (du → ℝ) → (dx → ℝ)) :
    pairedObjective loss φ = fun u ↦ loss (φ u) u := rfl

@[simp, grind =]
theorem pairedObjective_apply (loss : (dx → ℝ) → (du → ℝ) → ℝ) (φ : (du → ℝ) → (dx → ℝ))
    (u : du → ℝ) :
    pairedObjective loss φ u = loss (φ u) u := rfl

/-- The StoSAG-corrected objective
$\mathcal{L}_{\mathrm{StoSAG}}(u) = \mathcal{L}_{\mathrm{Paired}}(u) - \ell(\phi(u), \mu)$
(Section 5.2, `eq:Loss_StoSAG`). -/
def stosagObjective (loss : (dx → ℝ) → (du → ℝ) → ℝ) (φ : (du → ℝ) → (dx → ℝ)) (μ u : du → ℝ) :
    ℝ :=
  pairedObjective loss φ u - loss (φ u) μ

theorem stosagObjective_def (loss : (dx → ℝ) → (du → ℝ) → ℝ) (φ : (du → ℝ) → (dx → ℝ))
    (μ : du → ℝ) :
    stosagObjective loss φ μ = fun u ↦ pairedObjective loss φ u - loss (φ u) μ := rfl

@[simp, grind =]
theorem stosagObjective_apply (loss : (dx → ℝ) → (du → ℝ) → ℝ) (φ : (du → ℝ) → (dx → ℝ))
    (μ u : du → ℝ) :
    stosagObjective loss φ μ u = pairedObjective loss φ u - loss (φ u) μ := rfl

/-- Whenever $\phi$ interpolates the pairing $\phi(u_m) = x_m$ for all $m$, applying the ensemble
gradient operator $\bar{\nabla}$ to $\mathcal{L}_{\mathrm{Paired}}$ recovers `pairedGrad`
(Section 5, below `eq:Loss_paired`). -/
theorem pairedGrad_eq_scalarEnsembleGrad_pairedObjective [Fintype du] [Fintype M]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (φ : (du → ℝ) → (dx → ℝ))
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ)
    (hφ : ∀ m : M, φ (fun j ↦ U j m) = fun i ↦ X i m) :
    scalarEnsembleGrad (pairedObjective loss φ) U = pairedGrad loss X U := by
  rw [scalarEnsembleGrad_def, pairedGrad_def]
  congr 1
  ext _ m
  simp [scalarRow_apply, pairedRow_apply, pairedObjective_apply, hφ m]

/-- Whenever $\phi$ interpolates $\phi(u_m) = x_m$ for all $m$, applying $\bar{\nabla}$ to
$\mathcal{L}_{\mathrm{StoSAG}}$ recovers `stosagGrad` (Section 5.2, below `eq:Loss_StoSAG`). -/
theorem stosagGrad_eq_scalarEnsembleGrad_stosagObjective [Fintype du] [Fintype M]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (φ : (du → ℝ) → (dx → ℝ))
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ)
    (hφ : ∀ m : M, φ (fun j ↦ U j m) = fun i ↦ X i m) :
    scalarEnsembleGrad (stosagObjective loss φ μ) U = stosagGrad loss X U μ := by
  rw [scalarEnsembleGrad_def, stosagGrad_def]
  congr 1
  ext _ m
  simp [scalarRow_apply, pairedRow_apply, baseRow_apply, stosagObjective_apply,
    pairedObjective_apply, hφ m]

/-- **Total derivative decomposition of the paired objective** (Section 5.1, `eq:total`):
if $\ell$ is jointly Fréchet differentiable at $(\phi(u), u)$ with partial derivatives
$D_x, D_u$ and $\phi$ has derivative $D\phi$ at $u$, then
$D(\mathcal{L}_{\mathrm{Paired}})(u) = D_u + D_x \circ D\phi$. -/
theorem hasFDerivAt_pairedObjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {loss : E → F → ℝ} {φ : F → E} {u : F}
    {Dx : E →L[ℝ] ℝ} {Du : F →L[ℝ] ℝ} {Dφ : F →L[ℝ] E}
    (hloss : HasFDerivAt (Function.uncurry loss)
      (Dx.comp (ContinuousLinearMap.fst ℝ E F) +
        Du.comp (ContinuousLinearMap.snd ℝ E F)) (φ u, u))
    (hφ : HasFDerivAt φ Dφ u) :
    HasFDerivAt (fun v ↦ loss (φ v) v) (Du + Dx.comp Dφ) u := by
  have hpair : HasFDerivAt (fun v ↦ (φ v, v)) (Dφ.prod (ContinuousLinearMap.id ℝ F)) u :=
    hφ.prodMk (hasFDerivAt_id u)
  have hcomp := HasFDerivAt.comp (g := Function.uncurry loss) (f := fun v ↦ (φ v, v)) u hloss hpair
  have hder :
      (Dx.comp (ContinuousLinearMap.fst ℝ E F) +
        Du.comp (ContinuousLinearMap.snd ℝ E F)).comp
        (Dφ.prod (ContinuousLinearMap.id ℝ F)) = Du + Dx.comp Dφ := by
    ext v
    simp [add_comm]
  simpa only [Function.comp_def, Function.uncurry_apply_pair, hder] using hcomp

end Decoupling

/-! ### Decorrelation projection and variance-rescaling identities (Section 5.3) -/

section Decorrelation

variable {dx du M : Type*} [Fintype M]

/-- Every row of the orthogonal projection `decorrelateProject U ψ` is orthogonal to `ψ` whenever
`ψ ⬝ᵥ ψ ≠ 0` (equivalently `ψ ≠ 0`). -/
theorem decorrelateProject_mulVec_eq_zero (U : Matrix du M ℝ) {ψ : M → ℝ}
    (hψ : ψ ⬝ᵥ ψ ≠ 0) :
    decorrelateProject U ψ *ᵥ ψ = 0 := by
  ext i
  have hexp :
      ∑ m : M, (U i m - ((U *ᵥ ψ) i / (ψ ⬝ᵥ ψ)) * ψ m) * ψ m =
        (U *ᵥ ψ) i - ((U *ᵥ ψ) i / (ψ ⬝ᵥ ψ)) * (ψ ⬝ᵥ ψ) := by
    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
  calc
    (decorrelateProject U ψ *ᵥ ψ) i
        = ∑ m : M, (U i m - ((U *ᵥ ψ) i / (ψ ⬝ᵥ ψ)) * ψ m) * ψ m := by
          simp only [Matrix.mulVec, dotProduct, decorrelateProject_apply]
    _ = (U *ᵥ ψ) i - ((U *ᵥ ψ) i / (ψ ⬝ᵥ ψ)) * (ψ ⬝ᵥ ψ) := hexp
    _ = 0 := by rw [div_mul_cancel₀ _ hψ, sub_self]

/-- When `ψ` has zero sum (i.e. is centered), `decorrelateProject U ψ` preserves the ensemble
mean of `U`. -/
theorem ensembleMean_decorrelateProject (U : Matrix du M ℝ) {ψ : M → ℝ}
    (hψ0 : ∑ m : M, ψ m = 0) :
    ensembleMean (decorrelateProject U ψ) = ensembleMean U := by
  ext i
  simp only [ensembleMean_apply, decorrelateProject_apply, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hψ0, mul_zero, sub_zero]

/-- When `ψ` is centered and nonzero, the centered projected anomalies are orthogonal to `ψ`:
`centeredMatrix (decorrelateProject U ψ) *ᵥ ψ = 0`. -/
theorem centeredMatrix_decorrelateProject_mulVec_eq_zero
    (U : Matrix du M ℝ) {ψ : M → ℝ} (hψ0 : ∑ m : M, ψ m = 0) (hψ : ψ ⬝ᵥ ψ ≠ 0) :
    centeredMatrix (decorrelateProject U ψ) *ᵥ ψ = 0 := by
  ext i
  have h1i : (decorrelateProject U ψ *ᵥ ψ) i = 0 :=
    congrFun (decorrelateProject_mulVec_eq_zero U hψ) i
  simp only [Matrix.mulVec, dotProduct, centeredMatrix_apply, Pi.zero_apply,
    sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hψ0, mul_zero, sub_zero]
  simpa [Matrix.mulVec, dotProduct] using h1i

/-- The full two-step `decorrelateEnsemble U ψ` preserves the row-wise ensemble mean of `U` for
every nonempty `M` (Section 5.3, `sub:decorrelating`). -/
theorem ensembleMean_decorrelateEnsemble [Nonempty M] (U : Matrix du M ℝ) (ψ : M → ℝ) :
    ensembleMean (decorrelateEnsemble U ψ) = ensembleMean U := by
  have hcard : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i
  simp only [ensembleMean_apply, decorrelateEnsemble_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_centeredMatrix_row,
    mul_zero, add_zero]
  field_simp [hcard]

/-- Centered anomalies of `decorrelateEnsemble U ψ` equal the row-wise rescaled anomalies of
`decorrelateProject U ψ`. -/
theorem centeredMatrix_decorrelateEnsemble_apply [Nonempty M] (U : Matrix du M ℝ) (ψ : M → ℝ)
    (i : du) (m : M) :
    centeredMatrix (decorrelateEnsemble U ψ) i m =
      decorrelateScale U ψ i * centeredMatrix (decorrelateProject U ψ) i m := by
  rw [centeredMatrix_apply, decorrelateEnsemble_apply, ensembleMean_decorrelateEnsemble]
  ring

/-- **Row-wise sample variance preservation** (Section 5.3, `sub:decorrelating`):
whenever the projected row `i` has nonzero variance, `decorrelateEnsemble U ψ` has the exact same
diagonal sample variance as `U`. -/
theorem sampleCov_decorrelateEnsemble_diag [Nonempty M] (U : Matrix du M ℝ) (ψ : M → ℝ) (i : du)
    (hvar : ∑ m : M, centeredMatrix (decorrelateProject U ψ) i m ^ 2 ≠ 0) :
    sampleCov (decorrelateEnsemble U ψ) i i = sampleCov U i i := by
  simp only [sampleCov_apply]
  congr 1
  simp_rw [centeredMatrix_decorrelateEnsemble_apply]
  have hsum :
      ∑ m : M, (decorrelateScale U ψ i * centeredMatrix (decorrelateProject U ψ) i m) *
          (decorrelateScale U ψ i * centeredMatrix (decorrelateProject U ψ) i m) =
        decorrelateScale U ψ i ^ 2 *
          ∑ m : M, centeredMatrix (decorrelateProject U ψ) i m ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum, decorrelateScale_apply]
  have hnum_nonneg : 0 ≤ ∑ m : M, centeredMatrix U i m ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hden_nonneg : 0 ≤ ∑ m : M, centeredMatrix (decorrelateProject U ψ) i m ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  rw [Real.sq_sqrt (div_nonneg hnum_nonneg hden_nonneg), div_mul_cancel₀ _ hvar]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- When `ψ` is centered and nonzero, the centered anomalies of the full rescaled
`decorrelateEnsemble U ψ` remain orthogonal to `ψ`. -/
theorem centeredMatrix_decorrelateEnsemble_mulVec_eq_zero [Nonempty M]
    (U : Matrix du M ℝ) {ψ : M → ℝ} (hψ0 : ∑ m : M, ψ m = 0) (hψ : ψ ⬝ᵥ ψ ≠ 0) :
    centeredMatrix (decorrelateEnsemble U ψ) *ᵥ ψ = 0 := by
  ext i
  have h1i : (centeredMatrix (decorrelateProject U ψ) *ᵥ ψ) i = 0 :=
    congrFun (centeredMatrix_decorrelateProject_mulVec_eq_zero U hψ0 hψ) i
  simp only [Matrix.mulVec, dotProduct, centeredMatrix_decorrelateEnsemble_apply, Pi.zero_apply,
    mul_assoc, ← Finset.mul_sum]
  rw [show ∑ x : M, centeredMatrix (decorrelateProject U ψ) i x * ψ x = 0 from h1i, mul_zero]

/-- When `ψ` is centered and nonzero, every row of `decorrelateEnsemble U ψ` is orthogonal to
`ψ`. -/
theorem decorrelateEnsemble_mulVec_eq_zero [Nonempty M] (U : Matrix du M ℝ) {ψ : M → ℝ}
    (hψ0 : ∑ m : M, ψ m = 0) (hψ : ψ ⬝ᵥ ψ ≠ 0) :
    decorrelateEnsemble U ψ *ᵥ ψ = 0 := by
  ext i
  have h1i : (centeredMatrix (decorrelateEnsemble U ψ) *ᵥ ψ) i = 0 :=
    congrFun (centeredMatrix_decorrelateEnsemble_mulVec_eq_zero U hψ0 hψ) i
  simp only [Matrix.mulVec, dotProduct, centeredMatrix_decorrelateEnsemble_apply] at h1i
  simp only [Matrix.mulVec, dotProduct, decorrelateEnsemble_apply, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hψ0, mul_zero, zero_add, Pi.zero_apply]
  exact h1i

/-- Therefore `ψ` lies in the left kernel of `(centeredMatrix (decorrelateEnsemble U ψ)).pinv`,
and consequently the entire base row $\ell(\mathbf{X}, \boldsymbol{\mu})$ is annihilated by
$(\tilde{\mathbf{U}}')^+$ whenever
$\boldsymbol{\psi} = \widetilde{\ell(\mathbf{X}, \boldsymbol{\mu})} \neq 0$. -/
theorem baseRow_mul_pinv_decorrelateEnsemble_eq_zero [Fintype du] [Nonempty M]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ)
    (hψ : centeredBaseVec loss X μ ⬝ᵥ centeredBaseVec loss X μ ≠ 0) :
    baseRow loss X μ *
        (centeredMatrix (decorrelateEnsemble U (centeredBaseVec loss X μ))).pinv = 0 := by
  let ψ := centeredBaseVec loss X μ
  have hψ0 : ∑ m : M, ψ m = 0 := by
    simp only [ψ, centeredBaseVec_apply]
    exact sum_centeredMatrix_row (baseRow loss X μ) ()
  have horth : centeredMatrix (decorrelateEnsemble U ψ) *ᵥ ψ = 0 :=
    centeredMatrix_decorrelateEnsemble_mulVec_eq_zero U hψ0 hψ
  have hpinv_ψ : ψ ᵥ* (centeredMatrix (decorrelateEnsemble U ψ)).pinv = 0 :=
    vecMul_pinv_eq_zero_of_mulVec_eq_zero horth
  have hbase_split :
      baseRow loss X μ =
        (Matrix.of fun _ m ↦ ψ m) +
          (Matrix.of fun u (_ : M) ↦ ensembleMean (baseRow loss X μ) u) := by
    ext u m
    cases u
    simp [ψ, centeredBaseVec_apply, centeredMatrix_apply]
  rw [hbase_split, Matrix.add_mul, constCols_mul_pinv_centered, add_zero]
  ext u j
  cases u
  simpa [Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct] using congrFun hpinv_ψ j

/-- For a nonzero centered base vector $\boldsymbol{\psi}$, the decorrelated paired gradient
automatically equals the StoSAG gradient evaluated on the decorrelated ensemble $\mathbf{U}'$. -/
theorem decorrelatedGrad_eq_stosagGrad_decorrelate [Fintype du] [Nonempty M]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ)
    (hψ : centeredBaseVec loss X μ ⬝ᵥ centeredBaseVec loss X μ ≠ 0) :
    decorrelatedGrad loss X U μ =
      stosagGrad loss X (decorrelateEnsemble U (centeredBaseVec loss X μ)) μ := by
  rw [stosagGrad_eq_pairedGrad_sub, baseRow_mul_pinv_decorrelateEnsemble_eq_zero loss X U μ hψ,
    sub_zero, decorrelatedGrad_def]

end Decorrelation

end Papers.arxiv_2304_12136
