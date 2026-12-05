module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2312_07312.Setup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Explicit Spherical-Polar Coordinate Ansatz and Curvature

Coordinate-chart formalization of the isotropic and homogeneous cosmological affine ansatz in
spherical-polar coordinates $(t, r, \theta, \varphi)$ from Section 2 (`sec:setup`) and Appendix A
(`app:parallel-tensor`) of *Inflationary scenarios in an effective polynomial affine model of
gravity* (`arXiv:2312.07312v1`).

## Main declarations

- **Domains & witnesses**: `polarSpatialDomain`, `polarSpacetimeDomain`, `polarSpatialWitness`,
  `polarSpacetimeWitness`, and non-vacuity for $\kappa \in \{1, 0, -1\}$.
- **Spatial metric & connection**: `polarSpatialMetric`, `polarSpatialInvMetric`,
  `polarSpatialMetric_mul_inv`, `polarSpatialMetricDeriv`, `polarSpatialChristoffel`,
  `polarSpatialChristoffel_eq_leviCivita`, `polarSpatialMetric_parallel`, `polarSpatialRicci`,
  `polarSpatialRicci_eq`.
- **4D cosmological ansatz & curvature**: `polarAnsatzConn`, `polarAnsatzRicci`,
  `polarAnsatzRicci_zero_zero`, `polarAnsatzRicci_zero_succ`, `polarAnsatzRicci_succ_zero`,
  `polarAnsatzRicci_succ_succ`.
- **Isotropic $(0,2)$-tensors & erratum verification**: `polarIsoTensor`,
  `polarIsoTensor_parallel_iff`, `polarIsoTensor_codazzi_iff`,
  `codazziTensorS_polarAnsatzRicci_eq`, `codazziTensorS_polarAnsatzRicci_eq_one`, and explicit
  counterexamples showing `eq:S-tensor-components` omits the $1/\mathcal{V}(\phi)$ factor of
  `eq:our-codazzi` at $\mathcal{V} = 2$.

## Source correspondence

- `aff_inflation.tex`:
  - `eq:ansatz-connection` (`aff_inflation.tex:253-286`): 4D connection ansatz and 3D polar
    Christoffel symbols $\gamma_i{}^j{}_k$.
  - `aff_inflation.tex:293-305`: 4D Ricci tensor components $\mathcal{R}_{tt}, \mathcal{R}_{ij}$
    and `eq:S-tensor-components`.
  - `app:parallel-tensor` (`aff_inflation.tex:784-796`): component expansion
    `eq:parallel-000`–`eq:parallel-i0j` of $\nabla_\lambda T_{\mu\nu} = 0$.

## Formalization Notes

- `eq:S-tensor-components` (`aff_inflation.tex:302-304`) omits the $1/\mathcal{V}(\phi)$ factor
  present in `eq:our-codazzi` (`aff_inflation.tex:243`). Disproved at $\mathcal{V} = 2$ and
  repaired for arbitrary $\mathcal{V} \ne 0$ (matching verbatim when $\mathcal{V} = 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07312

/-! ### 1. Coordinate Partial Derivatives and Tensor Differential Operators -/

section CoordinateCalculus

/-- Coordinate partial derivative $\partial_i F(x) = DF(x)(e_i)$ on `Fin n → ℝ`. -/
def coordDeriv {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single i 1)

theorem coordDeriv_def {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv i F x = fderiv ℝ F x (Pi.single i 1) := by rfl

/-- Coordinate Ricci tensor of an affine connection $\Gamma_\mu{}^\lambda{}_\nu$ on `Fin n → ℝ`:
$\mathrm{Ric}_{\mu\nu} = \sum_\lambda (\partial_\lambda \Gamma_\mu{}^\lambda{}_\nu -
\partial_\mu \Gamma_\lambda{}^\lambda{}_\nu + \sum_\sigma (\Gamma_\mu{}^\sigma{}_\nu
\Gamma_\lambda{}^\lambda{}_\sigma - \Gamma_\lambda{}^\sigma{}_\nu
\Gamma_\mu{}^\lambda{}_\sigma))$. -/
def coordRicci {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  ∑ lam : Fin n,
    (coordDeriv lam (fun y ↦ Γ y μ lam ν) x - coordDeriv μ (fun y ↦ Γ y lam lam ν) x +
      ∑ sig : Fin n, (Γ x μ sig ν * Γ x lam lam sig - Γ x lam sig ν * Γ x μ lam sig))

theorem coordRicci_def {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ ν : Fin n) :
    coordRicci Γ x μ ν =
      ∑ lam : Fin n,
        (coordDeriv lam (fun y ↦ Γ y μ lam ν) x - coordDeriv μ (fun y ↦ Γ y lam lam ν) x +
          ∑ sig : Fin n, (Γ x μ sig ν * Γ x lam lam sig - Γ x lam sig ν * Γ x μ lam sig)) := by
  rfl

/-- Coordinate covariant derivative $\nabla_\lambda T_{\mu\nu}$ (`aff_inflation.tex:784`)
of a $(0,2)$-tensor field $T$ with respect to an affine connection $\Gamma$:
$\nabla_\lambda T_{\mu\nu} = \partial_\lambda T_{\mu\nu} - \Gamma_\lambda{}^\sigma{}_\mu
T_{\sigma\nu} - \Gamma_\lambda{}^\sigma{}_\nu T_{\mu\sigma}$. -/
def coordCovDeriv2 {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (T : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (lam μ ν : Fin n) : ℝ :=
  coordDeriv lam (fun y ↦ T y μ ν) x -
    ∑ sig : Fin n, Γ x lam sig μ * T x sig ν -
    ∑ sig : Fin n, Γ x lam sig ν * T x μ sig

theorem coordCovDeriv2_def {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (T : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (lam μ ν : Fin n) :
    coordCovDeriv2 Γ T x lam μ ν =
      coordDeriv lam (fun y ↦ T y μ ν) x -
        ∑ sig : Fin n, Γ x lam sig μ * T x sig ν -
        ∑ sig : Fin n, Γ x lam sig ν * T x μ sig := by
  rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma sum_fin4_succ (f : Fin 4 → ℝ) :
    (∑ μ : Fin 4, f μ) = f 0 + ∑ i : Fin 3, f i.succ :=
  Fin.sum_univ_succ f

private def coordProj (n : ℕ) (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i

private def tailCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.succ

private lemma update_eq_add_smul_single {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    Function.update x i s = x + (s - x i) • Pi.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i 1) (x i) := by
  have h : (fun s : ℝ ↦ Function.update x i s) =
      fun s ↦ x + (s - x i) • Pi.single i (1 : ℝ) :=
    funext (update_eq_add_smul_single x i)
  rw [h]
  simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const
    (Pi.single i (1 : ℝ))).const_add x

private lemma coordDeriv_eq_of_hasDerivAt {n : ℕ} {F : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {i : Fin n} {d : ℝ} (hF : DifferentiableAt ℝ F x)
    (hd : HasDerivAt (fun s ↦ F (Function.update x i s)) d (x i)) :
    coordDeriv i F x = d := by
  have hFx : DifferentiableAt ℝ F (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hF
  have hcomp : HasDerivAt (fun s ↦ F (Function.update x i s))
      ((fderiv ℝ F (Function.update x i (x i))) (Pi.single i 1)) (x i) :=
    hFx.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i)
  simp only [Function.update_eq_self] at hcomp
  exact hcomp.unique hd

private lemma coordDeriv_eq_zero_of_const_update {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {i : Fin n} (hconst : ∀ s, F (Function.update x i s) = F x) :
    coordDeriv i F x = 0 := by
  by_cases hF : DifferentiableAt ℝ F x
  · refine coordDeriv_eq_of_hasDerivAt hF ?_
    simp only [hconst]
    exact hasDerivAt_const (x i) (F x)
  · simp [coordDeriv_def, fderiv_zero_of_not_differentiableAt hF]

private lemma coordDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    coordDeriv i (fun _ ↦ c) x = 0 := by
  simp [coordDeriv_def]

private lemma coordDeriv_tail_zero {F : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ} :
    coordDeriv 0 (fun y ↦ F (Fin.tail y)) x = 0 := by
  refine coordDeriv_eq_zero_of_const_update fun s ↦ ?_
  have htail : Fin.tail (Function.update x 0 s) = Fin.tail x := by
    ext i; simp [Fin.tail]
  rw [htail]

private lemma coordDeriv_tail_succ {F : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F (Fin.tail x)) (i : Fin 3) :
    coordDeriv i.succ (fun y ↦ F (Fin.tail y)) x = coordDeriv i F (Fin.tail x) := by
  have hcomp : HasFDerivAt (fun y ↦ F (Fin.tail y))
      ((fderiv ℝ F (Fin.tail x)).comp tailCLM) x :=
    hF.hasFDerivAt.comp x tailCLM.hasFDerivAt
  rw [coordDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, coordDeriv_def]
  congr 1
  ext j
  simp [tailCLM, Pi.single_apply]

private lemma coordDeriv_time_zero {φ : ℝ → ℝ} {x : Fin 4 → ℝ} {φ' : ℝ}
    (hφ : HasDerivAt φ φ' (x 0)) :
    coordDeriv 0 (fun y ↦ φ (y 0)) x = φ' := by
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ φ (y 0)) x :=
    hφ.differentiableAt.comp x (coordProj 4 0).differentiableAt
  refine coordDeriv_eq_of_hasDerivAt hdiff ?_
  simpa using hφ

private lemma coordDeriv_time_succ {φ : ℝ → ℝ} {x : Fin 4 → ℝ} (i : Fin 3) :
    coordDeriv i.succ (fun y ↦ φ (y 0)) x = 0 := by
  refine coordDeriv_eq_zero_of_const_update fun s ↦ ?_
  rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]

private lemma coordDeriv_mul_time_spatial_zero {φ : ℝ → ℝ} {ψ : (Fin 3 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (x 0))
    (hψ : DifferentiableAt ℝ ψ (Fin.tail x)) :
    coordDeriv 0 (fun y ↦ φ (y 0) * ψ (Fin.tail y)) x = φ' * ψ (Fin.tail x) := by
  have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ φ (y 0)) x :=
    hφ.differentiableAt.comp x (coordProj 4 0).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ ψ (Fin.tail y)) x :=
    hψ.comp x tailCLM.differentiableAt
  refine coordDeriv_eq_of_hasDerivAt (hdiff1.mul hdiff2) ?_
  have hupd (s : ℝ) : Fin.tail (Function.update x 0 s) = Fin.tail x := by
    ext i; simp [Fin.tail]
  simp_rw [Function.update_self, hupd]
  exact hφ.mul_const (ψ (Fin.tail x))

private lemma coordDeriv_mul_time_spatial_succ {φ : ℝ → ℝ} {ψ : (Fin 3 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hφ : DifferentiableAt ℝ φ (x 0))
    (hψ : DifferentiableAt ℝ ψ (Fin.tail x)) (i : Fin 3) :
    coordDeriv i.succ (fun y ↦ φ (y 0) * ψ (Fin.tail y)) x =
      φ (x 0) * coordDeriv i ψ (Fin.tail x) := by
  have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ φ (y 0)) x :=
    hφ.comp x (coordProj 4 0).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ ψ (Fin.tail y)) x :=
    hψ.comp x tailCLM.differentiableAt
  have hf : HasFDerivAt (fun y ↦ φ (y 0) * ψ (Fin.tail y))
      (φ (x 0) • fderiv ℝ (fun y ↦ ψ (Fin.tail y)) x +
        ψ (Fin.tail x) • fderiv ℝ (fun y ↦ φ (y 0)) x) x :=
    hdiff1.hasFDerivAt.mul hdiff2.hasFDerivAt
  rw [coordDeriv_def, hf.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 : (fderiv ℝ (fun y : Fin 4 → ℝ ↦ φ (y 0)) x) (Pi.single i.succ 1) = 0 :=
    coordDeriv_time_succ i
  have h2 : (fderiv ℝ (fun y : Fin 4 → ℝ ↦ ψ (Fin.tail y)) x) (Pi.single i.succ 1) =
      coordDeriv i ψ (Fin.tail x) :=
    coordDeriv_tail_succ hψ i
  rw [h1, h2]
  ring

end CoordinateCalculus

/-! ### 2. Spherical-Polar Domains and Witnesses -/

section Domains

/-- Coordinate regularity domain for the spherical-polar 3-metric on $(r, \theta, \varphi)$:
$r > 0$, $1 - \kappa r^2 > 0$, and $\sin\theta \ne 0$. -/
def polarSpatialDomain (κ : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < 1 - κ * x 0 ^ 2 ∧ Real.sin (x 1) ≠ 0}

theorem polarSpatialDomain_def (κ : ℝ) :
    polarSpatialDomain κ = {x | 0 < x 0 ∧ 0 < 1 - κ * x 0 ^ 2 ∧ Real.sin (x 1) ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_polarSpatialDomain_iff (κ : ℝ) (x : Fin 3 → ℝ) :
    x ∈ polarSpatialDomain κ ↔ 0 < x 0 ∧ 0 < 1 - κ * x 0 ^ 2 ∧ Real.sin (x 1) ≠ 0 := by
  rfl

/-- Coordinate regularity domain for the 4D spacetime spherical-polar chart
$(t, r, \theta, \varphi)$: $(r, \theta, \varphi) \in \mathrm{polarSpatialDomain}\;\kappa$. -/
def polarSpacetimeDomain (κ : ℝ) : Set (Fin 4 → ℝ) :=
  {x | Fin.tail x ∈ polarSpatialDomain κ}

theorem polarSpacetimeDomain_def (κ : ℝ) :
    polarSpacetimeDomain κ = {x : Fin 4 → ℝ | Fin.tail x ∈ polarSpatialDomain κ} := by
  rfl

@[simp, grind =]
theorem mem_polarSpacetimeDomain_iff (κ : ℝ) (x : Fin 4 → ℝ) :
    x ∈ polarSpacetimeDomain κ ↔ 0 < x 1 ∧ 0 < 1 - κ * x 1 ^ 2 ∧ Real.sin (x 2) ≠ 0 := by
  rfl

/-- Canonical interior point $(r, \theta, \varphi) = (1/2, \pi/2, 0)$ of the spatial chart. -/
def polarSpatialWitness : Fin 3 → ℝ := ![1 / 2, Real.pi / 2, 0]

/-- Canonical interior point $(t, r, \theta, \varphi) = (0, 1/2, \pi/2, 0)$ of the 4D chart. -/
def polarSpacetimeWitness : Fin 4 → ℝ := ![0, 1 / 2, Real.pi / 2, 0]

theorem polarSpatialWitness_mem {κ : ℝ} (hκ : κ = 1 ∨ κ = 0 ∨ κ = -1) :
    polarSpatialWitness ∈ polarSpatialDomain κ := by
  rw [mem_polarSpatialDomain_iff]
  simp only [polarSpatialWitness, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by norm_num, ?_, by simp [Real.sin_pi_div_two]⟩
  rcases hκ with rfl | rfl | rfl <;> norm_num

theorem polarSpacetimeWitness_mem {κ : ℝ} (hκ : κ = 1 ∨ κ = 0 ∨ κ = -1) :
    polarSpacetimeWitness ∈ polarSpacetimeDomain κ := by
  have htail : Fin.tail polarSpacetimeWitness = polarSpatialWitness := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  rw [polarSpacetimeDomain_def, Set.mem_ofPred_eq, htail]
  exact polarSpatialWitness_mem hκ

theorem polarSpatialDomain_nonempty {κ : ℝ} (hκ : κ = 1 ∨ κ = 0 ∨ κ = -1) :
    (polarSpatialDomain κ).Nonempty :=
  ⟨polarSpatialWitness, polarSpatialWitness_mem hκ⟩

theorem polarSpacetimeDomain_nonempty {κ : ℝ} (hκ : κ = 1 ∨ κ = 0 ∨ κ = -1) :
    (polarSpacetimeDomain κ).Nonempty :=
  ⟨polarSpacetimeWitness, polarSpacetimeWitness_mem hκ⟩

end Domains

/-! ### 3. Spatial Constant-Curvature Metric, Inverse Metric, and Derivatives -/

section SpatialMetric

/-- Spatial constant-curvature 3-metric $S_{ij} = \mathrm{diag}\!\left(\frac{1}{1-\kappa r^2},\,
r^2,\, r^2\sin^2\theta\right)$ (`aff_inflation.tex:260-267`). -/
def polarSpatialMetric (κ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  Matrix.diagonal ![1 / (1 - κ * x 0 ^ 2), x 0 ^ 2, x 0 ^ 2 * Real.sin (x 1) ^ 2] i j

theorem polarSpatialMetric_def (κ : ℝ) (x : Fin 3 → ℝ) :
    polarSpatialMetric κ x =
      Matrix.diagonal ![1 / (1 - κ * x 0 ^ 2), x 0 ^ 2, x 0 ^ 2 * Real.sin (x 1) ^ 2] := by
  rfl

@[simp, grind =]
theorem polarSpatialMetric_apply (κ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    polarSpatialMetric κ x i j =
      if i = j then
        ![1 / (1 - κ * x 0 ^ 2), x 0 ^ 2, x 0 ^ 2 * Real.sin (x 1) ^ 2] i
      else 0 := by
  rfl

theorem polarSpatialMetric_symm (κ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    polarSpatialMetric κ x i j = polarSpatialMetric κ x j i := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> simp

theorem polarSpatialMetric_posDef {κ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ polarSpatialDomain κ)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * polarSpatialMetric κ x i j * v j := by
  rw [mem_polarSpatialDomain_iff] at hx
  rcases hx with ⟨hr, hκ, hsin⟩
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, v i * polarSpatialMetric κ x i j * v j =
      v 0 ^ 2 * (1 / (1 - κ * x 0 ^ 2)) + v 1 ^ 2 * x 0 ^ 2 +
        v 2 ^ 2 * (x 0 ^ 2 * Real.sin (x 1) ^ 2) := by
    simp only [Fin.sum_univ_three, polarSpatialMetric_apply]
    norm_num
    ring
  rw [hsum]
  have h0 : 0 ≤ v 0 ^ 2 * (1 / (1 - κ * x 0 ^ 2)) :=
    mul_nonneg (sq_nonneg _) (one_div_nonneg.mpr hκ.le)
  have h1 : 0 ≤ v 1 ^ 2 * x 0 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ v 2 ^ 2 * (x 0 ^ 2 * Real.sin (x 1) ^ 2) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [h]
  rcases hv' with hv0 | hv1 | hv2
  · have : 0 < v 0 ^ 2 * (1 / (1 - κ * x 0 ^ 2)) :=
      mul_pos (sq_pos_of_ne_zero hv0) (one_div_pos.mpr hκ)
    linarith
  · have : 0 < v 1 ^ 2 * x 0 ^ 2 := mul_pos (sq_pos_of_ne_zero hv1) (sq_pos_of_ne_zero hr.ne')
    linarith
  · have : 0 < v 2 ^ 2 * (x 0 ^ 2 * Real.sin (x 1) ^ 2) :=
      mul_pos (sq_pos_of_ne_zero hv2)
        (mul_pos (sq_pos_of_ne_zero hr.ne') (sq_pos_of_ne_zero hsin))
    linarith

/-- Inverse spatial constant-curvature 3-metric
$S^{ij} = \mathrm{diag}\!\left(1 - \kappa r^2,\, \frac{1}{r^2},\,
\frac{1}{r^2\sin^2\theta}\right)$. -/
def polarSpatialInvMetric (κ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  Matrix.diagonal ![1 - κ * x 0 ^ 2, 1 / (x 0 ^ 2), 1 / (x 0 ^ 2 * Real.sin (x 1) ^ 2)] i j

theorem polarSpatialInvMetric_def (κ : ℝ) (x : Fin 3 → ℝ) :
    polarSpatialInvMetric κ x =
      Matrix.diagonal ![1 - κ * x 0 ^ 2, 1 / (x 0 ^ 2), 1 / (x 0 ^ 2 * Real.sin (x 1) ^ 2)] := by
  rfl

@[simp, grind =]
theorem polarSpatialInvMetric_apply (κ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    polarSpatialInvMetric κ x i j =
      if i = j then
        ![1 - κ * x 0 ^ 2, 1 / (x 0 ^ 2), 1 / (x 0 ^ 2 * Real.sin (x 1) ^ 2)] i
      else 0 := by
  rfl

theorem polarSpatialInvMetric_symm (κ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    polarSpatialInvMetric κ x i j = polarSpatialInvMetric κ x j i := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> simp

theorem polarSpatialMetric_mul_inv {κ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ polarSpatialDomain κ)
    (i j : Fin 3) :
    ∑ k : Fin 3, polarSpatialMetric κ x i k * polarSpatialInvMetric κ x k j =
      if i = j then 1 else 0 := by
  rw [mem_polarSpatialDomain_iff] at hx
  rcases hx with ⟨hr, hκ, hsin⟩
  simp_rw [Fin.sum_univ_three]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [polarSpatialMetric_apply, polarSpatialInvMetric_apply, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero,
      zero_add] <;>
    field_simp [hr.ne', hκ.ne', hsin]

theorem polarSpatialInvMetric_mul {κ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ polarSpatialDomain κ)
    (i j : Fin 3) :
    ∑ k : Fin 3, polarSpatialInvMetric κ x i k * polarSpatialMetric κ x k j =
      if i = j then 1 else 0 := by
  rw [mem_polarSpatialDomain_iff] at hx
  rcases hx with ⟨hr, hκ, hsin⟩
  simp_rw [Fin.sum_univ_three]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [polarSpatialMetric_apply, polarSpatialInvMetric_apply, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero,
      zero_add] <;>
    field_simp [hr.ne', hκ.ne', hsin]

theorem polarSpatialMetric_matrix_mul_inv {κ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ polarSpatialDomain κ) :
    Matrix.of (polarSpatialMetric κ x) * Matrix.of (polarSpatialInvMetric κ x) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact polarSpatialMetric_mul_inv hx i j

theorem polarSpatialInvMetric_matrix_mul {κ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ polarSpatialDomain κ) :
    Matrix.of (polarSpatialInvMetric κ x) * Matrix.of (polarSpatialMetric κ x) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact polarSpatialInvMetric_mul hx i j

/-- Coordinate partial derivative $\partial_i S_{jk}(x)$ of the spatial 3-metric. -/
def polarSpatialMetricDeriv (κ : ℝ) (x : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  coordDeriv i (fun y ↦ polarSpatialMetric κ y j k) x

theorem polarSpatialMetricDeriv_def (κ : ℝ) (x : Fin 3 → ℝ) (i j k : Fin 3) :
    polarSpatialMetricDeriv κ x i j k = coordDeriv i (fun y ↦ polarSpatialMetric κ y j k) x := by
  rfl

private lemma polarSpatialMetric_differentiableAt {κ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ polarSpatialDomain κ) (j k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ polarSpatialMetric κ y j k) x := by
  rw [mem_polarSpatialDomain_iff] at hx
  rcases hx with ⟨_, hκ, _⟩
  have hproj0 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 0) x :=
    (coordProj 3 0).differentiableAt
  have hproj1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) x :=
    (coordProj 3 1).differentiableAt
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [polarSpatialMetric_apply, ↓reduceIte, Fin.reduceEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · have hden : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ 1 - κ * y 0 ^ 2) x :=
      (differentiableAt_const (1 : ℝ)).sub ((hproj0.pow 2).const_mul κ)
    simp only [one_div]
    exact hden.fun_inv hκ.ne'
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact hproj0.pow 2
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact (hproj0.pow 2).mul (hproj1.sin.pow 2)

theorem polarSpatialMetricDeriv_eq {κ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ polarSpatialDomain κ)
    (i j k : Fin 3) :
    polarSpatialMetricDeriv κ x i j k =
      if i = 0 ∧ j = 0 ∧ k = 0 then 2 * κ * x 0 / (1 - κ * x 0 ^ 2) ^ 2
      else if i = 0 ∧ j = 1 ∧ k = 1 then 2 * x 0
      else if i = 0 ∧ j = 2 ∧ k = 2 then 2 * x 0 * Real.sin (x 1) ^ 2
      else if i = 1 ∧ j = 2 ∧ k = 2 then 2 * x 0 ^ 2 * Real.sin (x 1) * Real.cos (x 1)
      else 0 := by
  have hdiff := polarSpatialMetric_differentiableAt hx j k
  rw [mem_polarSpatialDomain_iff] at hx
  rcases hx with ⟨_, hκ, _⟩
  rw [polarSpatialMetricDeriv_def]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte]
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialMetric κ (Function.update x 0 s) 0 0) =
        fun s ↦ (1 - κ * s ^ 2)⁻¹ := by
      ext s; simp
    rw [hfun]
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - κ * s ^ 2) (-(κ * (2 * x 0))) (x 0) := by
      simpa using ((hasDerivAt_pow 2 (x 0)).const_mul κ).const_sub 1
    convert hden.inv hκ.ne' using 1
    ring
  all_goals
    try
      exact coordDeriv_eq_zero_of_const_update fun s ↦ by
        simp [Function.update]
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialMetric κ (Function.update x 0 s) 1 1) = fun s ↦ s ^ 2 := by
      ext s; simp
    rw [hfun]
    simpa using hasDerivAt_pow 2 (x 0)
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialMetric κ (Function.update x 0 s) 2 2) =
        fun s ↦ s ^ 2 * Real.sin (x 1) ^ 2 := by
      ext s; simp
    rw [hfun]
    simpa using (hasDerivAt_pow 2 (x 0)).mul_const (Real.sin (x 1) ^ 2)
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialMetric κ (Function.update x 1 s) 2 2) =
        fun s ↦ x 0 ^ 2 * Real.sin s ^ 2 := by
      ext s; simp
    rw [hfun]
    have hsin2 : HasDerivAt (fun s ↦ Real.sin s ^ 2)
        (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
      convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1
      ring
    convert hsin2.const_mul (x 0 ^ 2) using 1
    ring

end SpatialMetric

/-! ### 4. Spatial Christoffel Symbols, Metric Compatibility, and Spatial Ricci Curvature -/

section SpatialConnection

/-- Spatial Christoffel symbols $\gamma_i{}^j{}_k$ (`aff_inflation.tex:270-285`), with first
lower index `i`, middle upper index `j`, and second lower index `k`. -/
def polarSpatialChristoffel (κ : ℝ) (x : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  if j = 0 then
    if i = 0 ∧ k = 0 then κ * x 0 / (1 - κ * x 0 ^ 2)
    else if i = 1 ∧ k = 1 then -x 0 * (1 - κ * x 0 ^ 2)
    else if i = 2 ∧ k = 2 then -x 0 * (1 - κ * x 0 ^ 2) * Real.sin (x 1) ^ 2
    else 0
  else if j = 1 then
    if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then 1 / x 0
    else if i = 2 ∧ k = 2 then -Real.cos (x 1) * Real.sin (x 1)
    else 0
  else
    if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 1 / x 0
    else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then Real.cos (x 1) / Real.sin (x 1)
    else 0

theorem polarSpatialChristoffel_def (κ : ℝ) (x : Fin 3 → ℝ) (i j k : Fin 3) :
    polarSpatialChristoffel κ x i j k =
      if j = 0 then
        if i = 0 ∧ k = 0 then κ * x 0 / (1 - κ * x 0 ^ 2)
        else if i = 1 ∧ k = 1 then -x 0 * (1 - κ * x 0 ^ 2)
        else if i = 2 ∧ k = 2 then -x 0 * (1 - κ * x 0 ^ 2) * Real.sin (x 1) ^ 2
        else 0
      else if j = 1 then
        if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then 1 / x 0
        else if i = 2 ∧ k = 2 then -Real.cos (x 1) * Real.sin (x 1)
        else 0
      else
        if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 1 / x 0
        else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then Real.cos (x 1) / Real.sin (x 1)
        else 0 := by
  rfl

@[simp, grind =]
theorem polarSpatialChristoffel_apply (κ : ℝ) (x : Fin 3 → ℝ) (i j k : Fin 3) :
    polarSpatialChristoffel κ x i j k =
      if j = 0 then
        if i = 0 ∧ k = 0 then κ * x 0 / (1 - κ * x 0 ^ 2)
        else if i = 1 ∧ k = 1 then -x 0 * (1 - κ * x 0 ^ 2)
        else if i = 2 ∧ k = 2 then -x 0 * (1 - κ * x 0 ^ 2) * Real.sin (x 1) ^ 2
        else 0
      else if j = 1 then
        if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then 1 / x 0
        else if i = 2 ∧ k = 2 then -Real.cos (x 1) * Real.sin (x 1)
        else 0
      else
        if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 1 / x 0
        else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then Real.cos (x 1) / Real.sin (x 1)
        else 0 := by
  rfl

theorem polarSpatialChristoffel_symm (κ : ℝ) (x : Fin 3 → ℝ) (i j k : Fin 3) :
    polarSpatialChristoffel κ x i j k = polarSpatialChristoffel κ x k j i := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;> simp

/-- **Koszul / Levi-Civita verification**: `polarSpatialChristoffel` agrees with
$\frac{1}{2} \sum_l S^{jl}(\partial_i S_{lk} + \partial_k S_{il} - \partial_l S_{ik})$ on
`polarSpatialDomain κ`. -/
theorem polarSpatialChristoffel_eq_leviCivita {κ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ polarSpatialDomain κ) (i j k : Fin 3) :
    polarSpatialChristoffel κ x i j k =
      (1 / 2 : ℝ) * ∑ l : Fin 3, polarSpatialInvMetric κ x j l *
        (polarSpatialMetricDeriv κ x i l k + polarSpatialMetricDeriv κ x k i l -
          polarSpatialMetricDeriv κ x l i k) := by
  have hx' := hx
  rw [mem_polarSpatialDomain_iff] at hx'
  rcases hx' with ⟨hr, hκ, hsin⟩
  simp_rw [polarSpatialMetricDeriv_eq hx, Fin.sum_univ_three]
  rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [polarSpatialChristoffel_apply, polarSpatialInvMetric_apply, Fin.reduceEq,
      and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, sub_self]
  all_goals field_simp [hr.ne', hκ.ne', hsin]
  all_goals ring

/-- **Metric compatibility of the spatial connection**: $\nabla_i S_{jk} = 0$ on
`polarSpatialDomain κ`. -/
theorem polarSpatialMetric_parallel {κ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ polarSpatialDomain κ)
    (i j k : Fin 3) :
    polarSpatialMetricDeriv κ x i j k -
      ∑ l : Fin 3, polarSpatialChristoffel κ x i l j * polarSpatialMetric κ x l k -
      ∑ l : Fin 3, polarSpatialChristoffel κ x i l k * polarSpatialMetric κ x j l = 0 := by
  have hx' := hx
  rw [mem_polarSpatialDomain_iff] at hx'
  rcases hx' with ⟨hr, hκ, hsin⟩
  have hκ' : 1 - x 0 ^ 2 * κ ≠ 0 := by linarith
  rw [polarSpatialMetricDeriv_eq hx]
  simp_rw [Fin.sum_univ_three]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [polarSpatialChristoffel_apply, polarSpatialMetric_apply, Fin.reduceEq,
      and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul,
      add_zero, zero_add, sub_self] <;>
    (field_simp [hr.ne', hκ.ne', hκ', hsin]; ring)

private lemma polarSpatialChristoffel_differentiableAt {κ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ polarSpatialDomain κ) (i j k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ polarSpatialChristoffel κ y i j k) x := by
  rw [mem_polarSpatialDomain_iff] at hx
  rcases hx with ⟨hr, hκ, hsin⟩
  have hproj0 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 0) x :=
    (coordProj 3 0).differentiableAt
  have hproj1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) x :=
    (coordProj 3 1).differentiableAt
  have hden : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ 1 - κ * y 0 ^ 2) x :=
    (differentiableAt_const (1 : ℝ)).sub ((hproj0.pow 2).const_mul κ)
  have h000 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ κ * y 0 / (1 - κ * y 0 ^ 2)) x := by
    simp only [div_eq_mul_inv]
    exact (hproj0.const_mul κ).fun_mul (hden.fun_inv hκ.ne')
  have hinvr : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ 1 / y 0) x := by
    simp only [one_div]
    exact hproj0.fun_inv hr.ne'
  have hcot : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ Real.cos (y 1) / Real.sin (y 1)) x := by
    simp only [div_eq_mul_inv]
    exact hproj1.cos.fun_mul (hproj1.sin.fun_inv hsin)
  rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [polarSpatialChristoffel_apply, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte]
  all_goals first
    | exact differentiableAt_const 0
    | exact h000
    | exact hinvr
    | exact hcot
    | exact hproj0.neg.mul hden
    | exact (hproj0.neg.mul hden).mul (hproj1.sin.pow 2)
    | exact hproj1.cos.neg.mul hproj1.sin

private lemma polarSpatialChristoffel_deriv {κ : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ polarSpatialDomain κ) (l i j k : Fin 3) :
    coordDeriv l (fun y ↦ polarSpatialChristoffel κ y i j k) x =
      if l = 0 then
        if j = 0 then
          if i = 0 ∧ k = 0 then κ * (1 + κ * x 0 ^ 2) / (1 - κ * x 0 ^ 2) ^ 2
          else if i = 1 ∧ k = 1 then 3 * κ * x 0 ^ 2 - 1
          else if i = 2 ∧ k = 2 then (3 * κ * x 0 ^ 2 - 1) * Real.sin (x 1) ^ 2
          else 0
        else if j = 1 ∧ ((i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0)) then -(1 / x 0 ^ 2)
        else if j = 2 ∧ ((i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0)) then -(1 / x 0 ^ 2)
        else 0
      else if l = 1 then
        if j = 0 ∧ i = 2 ∧ k = 2 then
          -2 * x 0 * (1 - κ * x 0 ^ 2) * Real.sin (x 1) * Real.cos (x 1)
        else if j = 1 ∧ i = 2 ∧ k = 2 then Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2
        else if j = 2 ∧ ((i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1)) then -(1 / Real.sin (x 1) ^ 2)
        else 0
      else 0 := by
  have hdiff := polarSpatialChristoffel_differentiableAt hx i j k
  rw [mem_polarSpatialDomain_iff] at hx
  rcases hx with ⟨hr, hκ, hsin⟩
  rcases fin3_cases l with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte]
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 0 s) 0 0 0) =
        fun s ↦ κ * s / (1 - κ * s ^ 2) := by
      ext s; simp only [polarSpatialChristoffel_apply, ↓reduceIte, and_self, Function.update_self]
    rw [hfun]
    have hnum : HasDerivAt (fun s : ℝ ↦ κ * s) (κ * 1) (x 0) :=
      (hasDerivAt_id (x 0)).const_mul κ
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - κ * s ^ 2) (-(κ * (2 * x 0))) (x 0) := by
      simpa using ((hasDerivAt_pow 2 (x 0)).const_mul κ).const_sub 1
    convert hnum.div hden hκ.ne' using 1
    ring
  all_goals
    try exact coordDeriv_eq_zero_of_const_update fun s ↦ by simp [Function.update]
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 0 s) 1 0 1) =
        fun s ↦ κ * s ^ 3 - s := by
      ext s; simp; ring
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ κ * s ^ 3 - s) (3 * κ * x 0 ^ 2 - 1) (x 0) := by
      convert ((hasDerivAt_pow 3 (x 0)).const_mul κ).sub (hasDerivAt_id (x 0)) using 1
      · ext s; simp
      · ring
    exact hd
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 0 s) 2 0 2) =
        fun s ↦ (κ * s ^ 3 - s) * Real.sin (x 1) ^ 2 := by
      ext s; simp; ring
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ κ * s ^ 3 - s) (3 * κ * x 0 ^ 2 - 1) (x 0) := by
      convert ((hasDerivAt_pow 3 (x 0)).const_mul κ).sub (hasDerivAt_id (x 0)) using 1
      · ext s; simp
      · ring
    exact hd.mul_const (Real.sin (x 1) ^ 2)
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 0 s) 0 1 1) =
        fun s ↦ s⁻¹ := by
      ext s; simp
    rw [hfun]
    simpa [one_div] using hasDerivAt_inv hr.ne'
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 0 s) 1 1 0) =
        fun s ↦ s⁻¹ := by
      ext s; simp
    rw [hfun]
    simpa [one_div] using hasDerivAt_inv hr.ne'
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 0 s) 0 2 2) =
        fun s ↦ s⁻¹ := by
      ext s; simp
    rw [hfun]
    simpa [one_div] using hasDerivAt_inv hr.ne'
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 0 s) 2 2 0) =
        fun s ↦ s⁻¹ := by
      ext s; simp
    rw [hfun]
    simpa [one_div] using hasDerivAt_inv hr.ne'
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 1 s) 2 0 2) =
        fun s ↦ -x 0 * (1 - κ * x 0 ^ 2) * Real.sin s ^ 2 := by
      ext s; simp
    rw [hfun]
    have hsin2 : HasDerivAt (fun s ↦ Real.sin s ^ 2)
        (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
      convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1
      ring
    convert hsin2.const_mul (-x 0 * (1 - κ * x 0 ^ 2)) using 1
    ring
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 1 s) 2 1 2) =
        fun s ↦ -Real.cos s * Real.sin s := by
      ext s; simp
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ -Real.cos s * Real.sin s)
        (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) (x 1) := by
      convert ((Real.hasDerivAt_cos (x 1)).neg).mul (Real.hasDerivAt_sin (x 1)) using 1
      simp; ring
    exact hd
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 1 s) 1 2 2) =
        fun s ↦ Real.cos s / Real.sin s := by
      ext s; simp
    rw [hfun]
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hsin using 1
    have hsc := Real.sin_sq_add_cos_sq (x 1)
    field_simp [hsin]
    linarith
  · refine coordDeriv_eq_of_hasDerivAt hdiff ?_
    have hfun : (fun s ↦ polarSpatialChristoffel κ (Function.update x 1 s) 2 2 1) =
        fun s ↦ Real.cos s / Real.sin s := by
      ext s; simp
    rw [hfun]
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hsin using 1
    have hsc := Real.sin_sq_add_cos_sq (x 1)
    field_simp [hsin]
    linarith

/-- Spatial Ricci tensor $R^{(S)}_{ij} = \mathrm{coordRicci}(\gamma)_{ij}$. -/
def polarSpatialRicci (κ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  coordRicci (polarSpatialChristoffel κ) x i j

theorem polarSpatialRicci_def (κ : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    polarSpatialRicci κ x i j = coordRicci (polarSpatialChristoffel κ) x i j := by rfl

private lemma one_div_sin_sq_eq (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    1 / Real.sin θ ^ 2 = 1 + (Real.cos θ / Real.sin θ) * (Real.cos θ / Real.sin θ) := by
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp [hsin]
  linarith

/-- **Constant-curvature spatial Ricci identity**: $R^{(S)}_{ij} = 2\kappa S_{ij}$ on
`polarSpatialDomain κ`. -/
theorem polarSpatialRicci_eq {κ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ polarSpatialDomain κ)
    (i j : Fin 3) :
    polarSpatialRicci κ x i j = 2 * κ * polarSpatialMetric κ x i j := by
  have hx' := hx
  rw [mem_polarSpatialDomain_iff] at hx'
  rcases hx' with ⟨hr, hκ, hsin⟩
  have hκ' : 1 - x 0 ^ 2 * κ ≠ 0 := by linarith
  rw [polarSpatialRicci_def, coordRicci_def]
  simp_rw [polarSpatialChristoffel_deriv hx, Fin.sum_univ_three]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [polarSpatialMetric_apply, polarSpatialChristoffel_apply, Fin.reduceEq, ↓reduceIte,
      and_self, and_true, and_false, or_self, or_true, or_false, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      sub_self]
  · field_simp [hr.ne', hκ.ne', hκ']; ring
  · field_simp [hr.ne', hsin]; ring
  · field_simp [hr.ne', hsin]; ring
  · rw [one_div_sin_sq_eq (x 1) hsin]
    field_simp [hr.ne', hκ.ne', hκ']
    ring
  · field_simp [hr.ne', hκ.ne', hκ', hsin]; ring

end SpatialConnection

/-! ### 5. Full 4D Cosmological Ansatz Connection and Ricci Tensor -/

section SpacetimeAnsatz

/-- Full 4D isotropic and homogeneous affine connection (`eq:ansatz-connection`,
`aff_inflation.tex:255-257`):
$\Gamma_t{}^t{}_t = f(t)$, $\Gamma_i{}^t{}_j = g(t) S_{ij}$,
$\Gamma_t{}^i{}_j = \Gamma_j{}^i{}_t = h(t)\delta^i_j$,
$\Gamma_i{}^j{}_k = \gamma_i{}^j{}_k$. -/
def polarAnsatzConn (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (μ lam ν : Fin 4) : ℝ :=
  Fin.cases
    (Fin.cases
      (Fin.cases (f (x 0)) (fun _ ↦ 0) ν)
      (fun l ↦ Fin.cases 0 (fun j ↦ if l = j then h (x 0) else 0) ν)
      lam)
    (fun i ↦ Fin.cases
      (Fin.cases 0 (fun j ↦ g (x 0) * polarSpatialMetric κ (Fin.tail x) i j) ν)
      (fun l ↦ Fin.cases
        (if l = i then h (x 0) else 0)
        (fun k ↦ polarSpatialChristoffel κ (Fin.tail x) i l k)
        ν)
      lam)
    μ

theorem polarAnsatzConn_def (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (μ lam ν : Fin 4) :
    polarAnsatzConn κ f g h x μ lam ν =
      Fin.cases
        (Fin.cases
          (Fin.cases (f (x 0)) (fun _ ↦ 0) ν)
          (fun l ↦ Fin.cases 0 (fun j ↦ if l = j then h (x 0) else 0) ν)
          lam)
        (fun i ↦ Fin.cases
          (Fin.cases 0 (fun j ↦ g (x 0) * polarSpatialMetric κ (Fin.tail x) i j) ν)
          (fun l ↦ Fin.cases
            (if l = i then h (x 0) else 0)
            (fun k ↦ polarSpatialChristoffel κ (Fin.tail x) i l k)
            ν)
          lam)
        μ := by
  rfl

@[simp, grind =]
theorem polarAnsatzConn_zero_zero_zero (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) :
    polarAnsatzConn κ f g h x 0 0 0 = f (x 0) := by rfl

@[simp, grind =]
theorem polarAnsatzConn_zero_zero_succ (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (j : Fin 3) :
    polarAnsatzConn κ f g h x 0 0 j.succ = 0 := by rfl

@[simp, grind =]
theorem polarAnsatzConn_zero_succ_zero (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (l : Fin 3) :
    polarAnsatzConn κ f g h x 0 l.succ 0 = 0 := by rfl

@[simp, grind =]
theorem polarAnsatzConn_zero_succ_succ (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (l j : Fin 3) :
    polarAnsatzConn κ f g h x 0 l.succ j.succ = if l = j then h (x 0) else 0 := by rfl

@[simp, grind =]
theorem polarAnsatzConn_succ_zero_zero (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    polarAnsatzConn κ f g h x i.succ 0 0 = 0 := by rfl

@[simp, grind =]
theorem polarAnsatzConn_succ_zero_succ (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) :
    polarAnsatzConn κ f g h x i.succ 0 j.succ =
      g (x 0) * polarSpatialMetric κ (Fin.tail x) i j := by
  rfl

@[simp, grind =]
theorem polarAnsatzConn_succ_succ_zero (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (i l : Fin 3) :
    polarAnsatzConn κ f g h x i.succ l.succ 0 = if l = i then h (x 0) else 0 := by rfl

@[simp, grind =]
theorem polarAnsatzConn_succ_succ_succ (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (i l k : Fin 3) :
    polarAnsatzConn κ f g h x i.succ l.succ k.succ =
      polarSpatialChristoffel κ (Fin.tail x) i l k := by
  rfl

theorem polarAnsatzConn_symm (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (μ lam ν : Fin 4) :
    polarAnsatzConn κ f g h x μ lam ν = polarAnsatzConn κ f g h x ν lam μ := by
  cases μ using Fin.cases <;> cases lam using Fin.cases <;> cases ν using Fin.cases
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrArg (g (x 0) * ·) (polarSpatialMetric_symm κ (Fin.tail x) _ _)
  · rfl
  · exact polarSpatialChristoffel_symm κ (Fin.tail x) _ _ _

/-- 4D coordinate Ricci tensor $\mathcal{R}_{\mu\nu}$ of the cosmological ansatz connection
`polarAnsatzConn`. -/
def polarAnsatzRicci (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  coordRicci (polarAnsatzConn κ f g h) x μ ν

theorem polarAnsatzRicci_def (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    polarAnsatzRicci κ f g h x μ ν = coordRicci (polarAnsatzConn κ f g h) x μ ν := by rfl

/-- $(t,t)$-component of the 4D ansatz Ricci tensor for arbitrary gauge function `f`:
$\mathcal{R}_{tt} = -3(\dot{h} + h^2 - f h)$. -/
theorem polarAnsatzRicci_zero_zero_general {κ : ℝ} {f g h : ℝ → ℝ} {x : Fin 4 → ℝ}
    {f' h' : ℝ} (hf : HasDerivAt f f' (x 0)) (hh : HasDerivAt h h' (x 0)) :
    polarAnsatzRicci κ f g h x 0 0 = -3 * (h' + h (x 0) ^ 2 - f (x 0) * h (x 0)) := by
  have hf0 : coordDeriv 0 (fun y ↦ polarAnsatzConn κ f g h y 0 0 0) x = f' :=
    coordDeriv_time_zero hf
  have hh0 (l : Fin 3) : coordDeriv 0 (fun y ↦ polarAnsatzConn κ f g h y l.succ l.succ 0) x =
      h' := by
    simpa [polarAnsatzConn_succ_succ_zero] using coordDeriv_time_zero hh
  have hc0 (l : Fin 3) :
      coordDeriv l.succ (fun y ↦ polarAnsatzConn κ f g h y 0 l.succ 0) x = 0 := by
    simp [polarAnsatzConn_zero_succ_zero, coordDeriv_const]
  rw [polarAnsatzRicci_def, coordRicci_def, sum_fin4_succ]
  simp_rw [sum_fin4_succ]
  rw [hf0]
  simp_rw [hc0, hh0]
  simp only [polarAnsatzConn_zero_zero_zero, polarAnsatzConn_zero_succ_zero,
    polarAnsatzConn_succ_zero_zero, polarAnsatzConn_succ_succ_zero,
    polarAnsatzConn_zero_succ_succ, Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero,
    Fin.sum_univ_three]
  ring

/-- $(t,t)$-component of the 4D ansatz Ricci tensor in the $f = 0$ gauge (`aff_inflation.tex:295`):
$\mathcal{R}_{tt} = -3(\dot{h} + h^2)$. -/
theorem polarAnsatzRicci_zero_zero_eq {κ : ℝ} {g h : ℝ → ℝ} {x : Fin 4 → ℝ} {h' : ℝ}
    (hh : HasDerivAt h h' (x 0)) :
    polarAnsatzRicci κ 0 g h x 0 0 = -3 * (h' + h (x 0) ^ 2) := by
  change polarAnsatzRicci κ (fun _ ↦ (0 : ℝ)) g h x 0 0 = -3 * (h' + h (x 0) ^ 2)
  simpa using polarAnsatzRicci_zero_zero_general (hasDerivAt_const (x 0) (0 : ℝ)) hh

@[simp]
theorem polarAnsatzRicci_zero_zero {κ : ℝ} {g h : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hh : DifferentiableAt ℝ h (x 0)) :
    polarAnsatzRicci κ 0 g h x 0 0 = -3 * (deriv h (x 0) + h (x 0) ^ 2) :=
  polarAnsatzRicci_zero_zero_eq hh.hasDerivAt

/-- Mixed $(t,j)$-component of the 4D ansatz Ricci tensor vanishes: $\mathcal{R}_{tj} = 0$. -/
@[simp, grind =]
theorem polarAnsatzRicci_zero_succ (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (j : Fin 3) :
    polarAnsatzRicci κ f g h x 0 j.succ = 0 := by
  have hd0 : coordDeriv 0 (fun y ↦ polarAnsatzConn κ f g h y 0 0 j.succ) x = 0 := by
    simp [polarAnsatzConn_zero_zero_succ, coordDeriv_const]
  have hd1 (l : Fin 3) :
      coordDeriv l.succ (fun y ↦ polarAnsatzConn κ f g h y 0 l.succ j.succ) x = 0 := by
    simpa [polarAnsatzConn_zero_succ_succ] using
      coordDeriv_time_succ (φ := fun t ↦ if l = j then h t else 0) l
  have hd2 (l : Fin 3) :
      coordDeriv 0 (fun y ↦ polarAnsatzConn κ f g h y l.succ l.succ j.succ) x = 0 := by
    simpa [polarAnsatzConn_succ_succ_succ] using
      coordDeriv_tail_zero (F := fun z ↦ polarSpatialChristoffel κ z l l j) (x := x)
  rw [polarAnsatzRicci_def, coordRicci_def, sum_fin4_succ]
  simp_rw [sum_fin4_succ]
  rw [hd0]
  simp_rw [hd1, hd2]
  simp only [polarAnsatzConn_zero_zero_succ, polarAnsatzConn_zero_succ_succ,
    polarAnsatzConn_succ_succ_succ, polarAnsatzConn_zero_zero_zero,
    polarAnsatzConn_zero_succ_zero, polarAnsatzConn_succ_zero_succ,
    polarAnsatzConn_succ_succ_zero, mul_zero, zero_mul, sub_zero, zero_add]
  have hsum1 :
      ∑ l : Fin 3, ∑ k : Fin 3,
        (if k = j then h (x 0) else 0) * polarSpatialChristoffel κ (Fin.tail x) l l k =
      h (x 0) * ∑ k : Fin 3, polarSpatialChristoffel κ (Fin.tail x) k k j := by
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp only [↓reduceIte, Finset.mul_sum]
    · intro b _ hb; simp [hb]
    · simp
  have hsum2 :
      ∑ l : Fin 3, ∑ k : Fin 3,
        polarSpatialChristoffel κ (Fin.tail x) l k j * (if l = k then h (x 0) else 0) =
      h (x 0) * ∑ k : Fin 3, polarSpatialChristoffel κ (Fin.tail x) k k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte, mul_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, zero_add]
  rw [hsum1, hsum2, sub_self]

/-- Mixed $(i,t)$-component of the 4D ansatz Ricci tensor vanishes: $\mathcal{R}_{it} = 0$. -/
@[simp, grind =]
theorem polarAnsatzRicci_succ_zero (κ : ℝ) (f g h : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    polarAnsatzRicci κ f g h x i.succ 0 = 0 := by
  have hd0 : coordDeriv 0 (fun y ↦ polarAnsatzConn κ f g h y i.succ 0 0) x = 0 := by
    simp [polarAnsatzConn_succ_zero_zero, coordDeriv_const]
  have hd1 : coordDeriv i.succ (fun y ↦ polarAnsatzConn κ f g h y 0 0 0) x = 0 := by
    simpa [polarAnsatzConn_zero_zero_zero] using coordDeriv_time_succ (φ := f) i
  have hd2 (l : Fin 3) :
      coordDeriv l.succ (fun y ↦ polarAnsatzConn κ f g h y i.succ l.succ 0) x = 0 := by
    simpa [polarAnsatzConn_succ_succ_zero] using
      coordDeriv_time_succ (φ := fun t ↦ if l = i then h t else 0) l
  have hd3 (l : Fin 3) :
      coordDeriv i.succ (fun y ↦ polarAnsatzConn κ f g h y l.succ l.succ 0) x = 0 := by
    simpa [polarAnsatzConn_succ_succ_zero] using coordDeriv_time_succ (φ := h) i
  rw [polarAnsatzRicci_def, coordRicci_def, sum_fin4_succ]
  simp_rw [sum_fin4_succ]
  rw [hd0, hd1]
  simp_rw [hd2, hd3]
  simp only [polarAnsatzConn_succ_zero_zero, polarAnsatzConn_zero_zero_zero,
    polarAnsatzConn_zero_zero_succ, polarAnsatzConn_succ_succ_zero,
    polarAnsatzConn_zero_succ_zero, polarAnsatzConn_succ_zero_succ,
    polarAnsatzConn_succ_succ_succ, mul_zero, zero_mul, sub_zero, zero_add]
  have hsum1 :
      ∑ l : Fin 3, ∑ k : Fin 3,
        (if k = i then h (x 0) else 0) * polarSpatialChristoffel κ (Fin.tail x) l l k =
      h (x 0) * ∑ l : Fin 3, polarSpatialChristoffel κ (Fin.tail x) l l i := by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp only [↓reduceIte, Finset.mul_sum]
    · intro b _ hb; simp [hb]
    · simp
  have hsum2 :
      ∑ l : Fin 3, ∑ k : Fin 3,
        (if k = l then h (x 0) else 0) * polarSpatialChristoffel κ (Fin.tail x) i l k =
      h (x 0) * ∑ l : Fin 3, polarSpatialChristoffel κ (Fin.tail x) l l i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte]
      rw [polarSpatialChristoffel_symm]
    · intro b _ hb; simp [hb]
    · simp
  simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, zero_add]
  rw [hsum1, hsum2, sub_self]

/-- Spatial $(i,j)$-component of the 4D ansatz Ricci tensor for arbitrary gauge function `f`:
$\mathcal{R}_{ij} = (\dot{g} + gh + fg + 2\kappa)\, S_{ij}$. -/
theorem polarAnsatzRicci_succ_succ_general {κ : ℝ} {f g h : ℝ → ℝ} {x : Fin 4 → ℝ}
    {g' : ℝ} (hx : x ∈ polarSpacetimeDomain κ) (hg : HasDerivAt g g' (x 0)) (i j : Fin 3) :
    polarAnsatzRicci κ f g h x i.succ j.succ =
      (g' + g (x 0) * h (x 0) + f (x 0) * g (x 0) + 2 * κ) *
        polarSpatialMetric κ (Fin.tail x) i j := by
  have hxsp : Fin.tail x ∈ polarSpatialDomain κ := hx
  have hSdiff : DifferentiableAt ℝ (fun z ↦ polarSpatialMetric κ z i j) (Fin.tail x) :=
    polarSpatialMetric_differentiableAt hxsp i j
  have hd0 : coordDeriv 0 (fun y ↦ polarAnsatzConn κ f g h y i.succ 0 j.succ) x =
      g' * polarSpatialMetric κ (Fin.tail x) i j := by
    simpa [polarAnsatzConn_succ_zero_succ] using
      coordDeriv_mul_time_spatial_zero (ψ := fun z ↦ polarSpatialMetric κ z i j) hg hSdiff
  have hd_lam0 : coordDeriv i.succ (fun y ↦ polarAnsatzConn κ f g h y 0 0 j.succ) x = 0 := by
    simp [polarAnsatzConn_zero_zero_succ, coordDeriv_const]
  have hd_conn1 (l : Fin 3) :
      coordDeriv l.succ (fun y ↦ polarAnsatzConn κ f g h y i.succ l.succ j.succ) x =
        coordDeriv l (fun z ↦ polarSpatialChristoffel κ z i l j) (Fin.tail x) := by
    simpa [polarAnsatzConn_succ_succ_succ] using
      coordDeriv_tail_succ (polarSpatialChristoffel_differentiableAt hxsp i l j) l
  have hd_conn2 (l : Fin 3) :
      coordDeriv i.succ (fun y ↦ polarAnsatzConn κ f g h y l.succ l.succ j.succ) x =
        coordDeriv i (fun z ↦ polarSpatialChristoffel κ z l l j) (Fin.tail x) := by
    simpa [polarAnsatzConn_succ_succ_succ] using
      coordDeriv_tail_succ (polarSpatialChristoffel_differentiableAt hxsp l l j) i
  have hricS :
      ∑ l : Fin 3,
        (coordDeriv l (fun z ↦ polarSpatialChristoffel κ z i l j) (Fin.tail x) -
          coordDeriv i (fun z ↦ polarSpatialChristoffel κ z l l j) (Fin.tail x) +
          ∑ s : Fin 3,
            (polarSpatialChristoffel κ (Fin.tail x) i s j *
                polarSpatialChristoffel κ (Fin.tail x) l l s -
              polarSpatialChristoffel κ (Fin.tail x) l s j *
                polarSpatialChristoffel κ (Fin.tail x) i l s)) =
      2 * κ * polarSpatialMetric κ (Fin.tail x) i j := by
    simpa [polarSpatialRicci_def, coordRicci_def] using polarSpatialRicci_eq hxsp i j
  have hc1 : ∑ sig : Fin 3,
      (if sig = j then h (x 0) else 0) * (g (x 0) * polarSpatialMetric κ (Fin.tail x) i sig) =
      g (x 0) * h (x 0) * polarSpatialMetric κ (Fin.tail x) i j := by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; ring
    · intro b _ hb; simp [hb]
    · simp
  have hc2 : ∑ l : Fin 3,
      (g (x 0) * polarSpatialMetric κ (Fin.tail x) l j) * (if l = i then h (x 0) else 0) =
      g (x 0) * h (x 0) * polarSpatialMetric κ (Fin.tail x) i j := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; rw [polarSpatialMetric_symm]; ring
    · intro b _ hb; simp [hb]
    · simp
  have hterm (l : Fin 3) :
      coordDeriv l.succ (fun y ↦ polarAnsatzConn κ f g h y i.succ l.succ j.succ) x -
        coordDeriv i.succ (fun y ↦ polarAnsatzConn κ f g h y l.succ l.succ j.succ) x +
        (polarAnsatzConn κ f g h x i.succ 0 j.succ *
            polarAnsatzConn κ f g h x l.succ l.succ 0 -
          polarAnsatzConn κ f g h x l.succ 0 j.succ *
            polarAnsatzConn κ f g h x i.succ l.succ 0 +
          ∑ s : Fin 3,
            (polarAnsatzConn κ f g h x i.succ s.succ j.succ *
                polarAnsatzConn κ f g h x l.succ l.succ s.succ -
              polarAnsatzConn κ f g h x l.succ s.succ j.succ *
                polarAnsatzConn κ f g h x i.succ l.succ s.succ)) =
      (coordDeriv l (fun z ↦ polarSpatialChristoffel κ z i l j) (Fin.tail x) -
        coordDeriv i (fun z ↦ polarSpatialChristoffel κ z l l j) (Fin.tail x) +
        ∑ s : Fin 3,
          (polarSpatialChristoffel κ (Fin.tail x) i s j *
              polarSpatialChristoffel κ (Fin.tail x) l l s -
            polarSpatialChristoffel κ (Fin.tail x) l s j *
              polarSpatialChristoffel κ (Fin.tail x) i l s)) +
        (g (x 0) * polarSpatialMetric κ (Fin.tail x) i j * h (x 0) -
          g (x 0) * polarSpatialMetric κ (Fin.tail x) l j * (if l = i then h (x 0) else 0)) := by
    rw [hd_conn1 l, hd_conn2 l]
    simp only [polarAnsatzConn_succ_zero_succ, polarAnsatzConn_succ_succ_zero,
      polarAnsatzConn_succ_succ_succ, ↓reduceIte]
    ring
  rw [polarAnsatzRicci_def, coordRicci_def, sum_fin4_succ]
  simp_rw [sum_fin4_succ]
  rw [hd0, hd_lam0]
  simp_rw [hterm]
  simp only [polarAnsatzConn_succ_zero_succ, polarAnsatzConn_zero_zero_zero,
    polarAnsatzConn_zero_succ_succ, polarAnsatzConn_zero_zero_succ,
    polarAnsatzConn_succ_succ_succ, mul_zero, zero_mul, sub_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have htr3 : ∑ l : Fin 3, g (x 0) * polarSpatialMetric κ (Fin.tail x) i j * h (x 0) =
      3 * g (x 0) * h (x 0) * polarSpatialMetric κ (Fin.tail x) i j := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hricS
  rw [Finset.sum_const_zero, hc1, htr3, hc2]
  linarith [hricS]

/-- Spatial $(i,j)$-component of the 4D ansatz Ricci tensor in the $f = 0$ gauge
(`aff_inflation.tex:297`): $\mathcal{R}_{ij} = (\dot{g} + gh + 2\kappa)\, S_{ij}$. -/
theorem polarAnsatzRicci_succ_succ_eq {κ : ℝ} {g h : ℝ → ℝ} {x : Fin 4 → ℝ} {g' : ℝ}
    (hx : x ∈ polarSpacetimeDomain κ) (hg : HasDerivAt g g' (x 0)) (i j : Fin 3) :
    polarAnsatzRicci κ 0 g h x i.succ j.succ =
      (g' + g (x 0) * h (x 0) + 2 * κ) * polarSpatialMetric κ (Fin.tail x) i j := by
  simpa using polarAnsatzRicci_succ_succ_general (f := 0) hx hg i j

@[simp]
theorem polarAnsatzRicci_succ_succ {κ : ℝ} {g h : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ polarSpacetimeDomain κ) (hg : DifferentiableAt ℝ g (x 0)) (i j : Fin 3) :
    polarAnsatzRicci κ 0 g h x i.succ j.succ =
      (deriv g (x 0) + g (x 0) * h (x 0) + 2 * κ) * polarSpatialMetric κ (Fin.tail x) i j :=
  polarAnsatzRicci_succ_succ_eq hx hg.hasDerivAt i j

end SpacetimeAnsatz

/-! ### 6. Isotropic $(0,2)$-Tensors, Parallelism, Codazzi Equation, and Erratum Verification -/

section IsoTensorAndErratum

/-- Isotropic and homogeneous symmetric $(0,2)$-tensor field on the spherical-polar chart
(`aff_inflation.tex:782`): $T_{tt} = \alpha(t)$, $T_{ij} = \beta(t)\, S_{ij}$,
$T_{ti} = T_{it} = 0$. -/
def polarIsoTensor (α β : ℝ → ℝ) (κ : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  Fin.cases
    (Fin.cases (α (x 0)) (fun _ ↦ 0) ν)
    (fun i ↦ Fin.cases 0 (fun j ↦ β (x 0) * polarSpatialMetric κ (Fin.tail x) i j) ν)
    μ

theorem polarIsoTensor_def (α β : ℝ → ℝ) (κ : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    polarIsoTensor α β κ x μ ν =
      Fin.cases
        (Fin.cases (α (x 0)) (fun _ ↦ 0) ν)
        (fun i ↦ Fin.cases 0 (fun j ↦ β (x 0) * polarSpatialMetric κ (Fin.tail x) i j) ν)
        μ := by
  rfl

@[simp, grind =]
theorem polarIsoTensor_zero_zero (α β : ℝ → ℝ) (κ : ℝ) (x : Fin 4 → ℝ) :
    polarIsoTensor α β κ x 0 0 = α (x 0) := by rfl

@[simp, grind =]
theorem polarIsoTensor_zero_succ (α β : ℝ → ℝ) (κ : ℝ) (x : Fin 4 → ℝ) (j : Fin 3) :
    polarIsoTensor α β κ x 0 j.succ = 0 := by rfl

@[simp, grind =]
theorem polarIsoTensor_succ_zero (α β : ℝ → ℝ) (κ : ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    polarIsoTensor α β κ x i.succ 0 = 0 := by rfl

@[simp, grind =]
theorem polarIsoTensor_succ_succ (α β : ℝ → ℝ) (κ : ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) :
    polarIsoTensor α β κ x i.succ j.succ =
      β (x 0) * polarSpatialMetric κ (Fin.tail x) i j := by rfl

theorem polarIsoTensor_symm (α β : ℝ → ℝ) (κ : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    polarIsoTensor α β κ x μ ν = polarIsoTensor α β κ x ν μ := by
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · rfl
  · rfl
  · rfl
  · exact congrArg (β (x 0) * ·) (polarSpatialMetric_symm κ (Fin.tail x) _ _)

private lemma polarSpatialMetric_zero_zero_ne_zero {κ : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ polarSpacetimeDomain κ) :
    polarSpatialMetric κ (Fin.tail x) 0 0 ≠ 0 := by
  rw [mem_polarSpacetimeDomain_iff] at hx
  simp only [polarSpatialMetric_apply, ↓reduceIte, Matrix.cons_val_zero, Fin.tail]
  exact one_div_ne_zero hx.2.1.ne'

private lemma covDeriv2_iso_000 {κ : ℝ} {f g h α β : ℝ → ℝ} {x : Fin 4 → ℝ} {α' : ℝ}
    (hα : HasDerivAt α α' (x 0)) :
    coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x 0 0 0 =
      α' - 2 * f (x 0) * α (x 0) := by
  have hd : coordDeriv 0 (fun y ↦ polarIsoTensor α β κ y 0 0) x = α' :=
    coordDeriv_time_zero hα
  rw [coordCovDeriv2_def, hd]
  simp [sum_fin4_succ]
  ring

private lemma covDeriv2_iso_00j {κ : ℝ} (f g h α β : ℝ → ℝ) (x : Fin 4 → ℝ) (j : Fin 3) :
    coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x 0 0 j.succ = 0 := by
  have hd : coordDeriv 0 (fun y ↦ polarIsoTensor α β κ y 0 j.succ) x = 0 := by
    simp [polarIsoTensor_zero_succ, coordDeriv_const]
  rw [coordCovDeriv2_def, hd]
  simp [sum_fin4_succ]

private lemma covDeriv2_iso_0i0 {κ : ℝ} (f g h α β : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x 0 i.succ 0 = 0 := by
  have hd : coordDeriv 0 (fun y ↦ polarIsoTensor α β κ y i.succ 0) x = 0 := by
    simp [polarIsoTensor_succ_zero, coordDeriv_const]
  rw [coordCovDeriv2_def, hd]
  simp [sum_fin4_succ]

private lemma covDeriv2_iso_0ij {κ : ℝ} {f g h α β : ℝ → ℝ} {x : Fin 4 → ℝ} {β' : ℝ}
    (hx : x ∈ polarSpacetimeDomain κ) (hβ : HasDerivAt β β' (x 0)) (i j : Fin 3) :
    coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x 0 i.succ j.succ =
      (β' - 2 * h (x 0) * β (x 0)) * polarSpatialMetric κ (Fin.tail x) i j := by
  have hxsp : Fin.tail x ∈ polarSpatialDomain κ := hx
  have hd : coordDeriv 0 (fun y ↦ polarIsoTensor α β κ y i.succ j.succ) x =
      β' * polarSpatialMetric κ (Fin.tail x) i j := by
    simpa [polarIsoTensor_succ_succ] using
      coordDeriv_mul_time_spatial_zero (ψ := fun z ↦ polarSpatialMetric κ z i j) hβ
        (polarSpatialMetric_differentiableAt hxsp i j)
  rw [coordCovDeriv2_def, hd]
  simp only [sum_fin4_succ, polarAnsatzConn_zero_zero_succ, polarIsoTensor_zero_succ,
    polarAnsatzConn_zero_succ_succ, polarIsoTensor_succ_succ, polarIsoTensor_succ_zero,
    mul_zero, zero_add]
  have hs1 : ∑ l : Fin 3, (if l = i then h (x 0) else 0) *
      (β (x 0) * polarSpatialMetric κ (Fin.tail x) l j) =
      h (x 0) * β (x 0) * polarSpatialMetric κ (Fin.tail x) i j := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro b _ hb; simp [hb]
    · simp
  have hs2 : ∑ l : Fin 3, (if l = j then h (x 0) else 0) *
      (β (x 0) * polarSpatialMetric κ (Fin.tail x) i l) =
      h (x 0) * β (x 0) * polarSpatialMetric κ (Fin.tail x) i j := by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; ring
    · intro b _ hb; simp [hb]
    · simp
  rw [hs1, hs2]
  ring

private lemma covDeriv2_iso_k00 {κ : ℝ} (f g h α β : ℝ → ℝ) (x : Fin 4 → ℝ) (k : Fin 3) :
    coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x k.succ 0 0 = 0 := by
  have hd : coordDeriv k.succ (fun y ↦ polarIsoTensor α β κ y 0 0) x = 0 := by
    simpa [polarIsoTensor_zero_zero] using coordDeriv_time_succ (φ := α) k
  rw [coordCovDeriv2_def, hd]
  simp [sum_fin4_succ]

private lemma covDeriv2_iso_k0j {κ : ℝ} (f g h α β : ℝ → ℝ) (x : Fin 4 → ℝ) (k j : Fin 3) :
    coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x k.succ 0 j.succ =
      -(h (x 0) * β (x 0) + g (x 0) * α (x 0)) * polarSpatialMetric κ (Fin.tail x) k j := by
  have hd : coordDeriv k.succ (fun y ↦ polarIsoTensor α β κ y 0 j.succ) x = 0 := by
    simp [polarIsoTensor_zero_succ, coordDeriv_const]
  rw [coordCovDeriv2_def, hd]
  simp only [sum_fin4_succ, polarAnsatzConn_succ_zero_zero, polarIsoTensor_zero_zero,
    polarAnsatzConn_succ_succ_zero, polarIsoTensor_succ_succ, polarAnsatzConn_succ_zero_succ,
    polarIsoTensor_zero_succ, polarAnsatzConn_succ_succ_succ, mul_zero, zero_add, zero_sub]
  have hs : ∑ l : Fin 3, (if l = k then h (x 0) else 0) *
      (β (x 0) * polarSpatialMetric κ (Fin.tail x) l j) =
      h (x 0) * β (x 0) * polarSpatialMetric κ (Fin.tail x) k j := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; ring
    · intro b _ hb; simp [hb]
    · simp
  rw [hs]
  ring

private lemma covDeriv2_iso_ki0 {κ : ℝ} (f g h α β : ℝ → ℝ) (x : Fin 4 → ℝ) (k i : Fin 3) :
    coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x k.succ i.succ 0 =
      -(h (x 0) * β (x 0) + g (x 0) * α (x 0)) * polarSpatialMetric κ (Fin.tail x) k i := by
  have hd : coordDeriv k.succ (fun y ↦ polarIsoTensor α β κ y i.succ 0) x = 0 := by
    simp [polarIsoTensor_succ_zero, coordDeriv_const]
  have hs : ∑ l : Fin 3, (if l = k then h (x 0) else 0) *
      (β (x 0) * polarSpatialMetric κ (Fin.tail x) i l) =
      h (x 0) * β (x 0) * polarSpatialMetric κ (Fin.tail x) k i := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; rw [polarSpatialMetric_symm]; ring
    · intro b _ hb; simp [hb]
    · simp
  rw [coordCovDeriv2_def, hd]
  simp only [sum_fin4_succ, polarAnsatzConn_succ_zero_succ, polarIsoTensor_zero_zero,
    polarAnsatzConn_succ_succ_succ, polarIsoTensor_succ_zero, polarAnsatzConn_succ_zero_zero,
    polarAnsatzConn_succ_succ_zero, polarIsoTensor_succ_succ, mul_zero, zero_add, zero_sub]
  rw [hs]
  ring

private lemma covDeriv2_iso_kij {κ : ℝ} {f g h α β : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ polarSpacetimeDomain κ) (hβ : DifferentiableAt ℝ β (x 0)) (k i j : Fin 3) :
    coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x k.succ i.succ j.succ =
      0 := by
  have hxsp : Fin.tail x ∈ polarSpatialDomain κ := hx
  have hd : coordDeriv k.succ (fun y ↦ polarIsoTensor α β κ y i.succ j.succ) x =
      β (x 0) * polarSpatialMetricDeriv κ (Fin.tail x) k i j := by
    simpa [polarIsoTensor_succ_succ, polarSpatialMetricDeriv_def] using
      coordDeriv_mul_time_spatial_succ (ψ := fun z ↦ polarSpatialMetric κ z i j) hβ
        (polarSpatialMetric_differentiableAt hxsp i j) k
  rw [coordCovDeriv2_def, hd]
  simp only [sum_fin4_succ, polarAnsatzConn_succ_zero_succ, polarIsoTensor_zero_succ,
    polarAnsatzConn_succ_succ_succ, polarIsoTensor_succ_succ, polarIsoTensor_succ_zero,
    mul_zero, zero_add]
  have hpar := polarSpatialMetric_parallel hxsp k i j
  have hs1 : ∑ l : Fin 3, polarSpatialChristoffel κ (Fin.tail x) k l i *
      (β (x 0) * polarSpatialMetric κ (Fin.tail x) l j) =
      β (x 0) * ∑ l : Fin 3,
        polarSpatialChristoffel κ (Fin.tail x) k l i * polarSpatialMetric κ (Fin.tail x) l j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hs2 : ∑ l : Fin 3, polarSpatialChristoffel κ (Fin.tail x) k l j *
      (β (x 0) * polarSpatialMetric κ (Fin.tail x) i l) =
      β (x 0) * ∑ l : Fin 3,
        polarSpatialChristoffel κ (Fin.tail x) k l j * polarSpatialMetric κ (Fin.tail x) i l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hs1, hs2]
  linear_combination β (x 0) * hpar

/-- **Parallel isotropic $(0,2)$-tensor equations** (`eq:parallel-000`–`eq:parallel-i0j`,
`aff_inflation.tex:788-796`): in the $f = 0$ gauge on `polarSpacetimeDomain κ`,
$\nabla_\lambda T_{\mu\nu} = 0$ if and only if
$\dot{\alpha}(t) = 0$, $\dot{\beta}(t) - 2 h(t)\beta(t) = 0$, and
$h(t)\beta(t) + g(t)\alpha(t) = 0$. -/
theorem polarIsoTensor_parallel_iff {κ : ℝ} {g h α β : ℝ → ℝ} {x : Fin 4 → ℝ}
    {α' β' : ℝ} (hx : x ∈ polarSpacetimeDomain κ)
    (hα : HasDerivAt α α' (x 0)) (hβ : HasDerivAt β β' (x 0)) :
    (∀ lam μ ν : Fin 4,
      coordCovDeriv2 (polarAnsatzConn κ 0 g h) (polarIsoTensor α β κ) x lam μ ν = 0) ↔
      α' = 0 ∧ β' - 2 * h (x 0) * β (x 0) = 0 ∧ h (x 0) * β (x 0) + g (x 0) * α (x 0) = 0 := by
  have hS00 := polarSpatialMetric_zero_zero_ne_zero hx
  constructor
  · intro hpar
    have h000 := hpar 0 0 0
    rw [covDeriv2_iso_000 hα] at h000
    have h011 := hpar 0 (0 : Fin 3).succ (0 : Fin 3).succ
    rw [covDeriv2_iso_0ij hx hβ] at h011
    have h101 := hpar (0 : Fin 3).succ 0 (0 : Fin 3).succ
    rw [covDeriv2_iso_k0j] at h101
    refine ⟨by simpa using h000, ?_, ?_⟩
    · exact (mul_eq_zero.mp h011).resolve_right hS00
    · have hneg := (mul_eq_zero.mp h101).resolve_right hS00
      linarith
  · rintro ⟨h1, h2, h3⟩ lam μ ν
    cases lam using Fin.cases <;> cases μ using Fin.cases <;> cases ν using Fin.cases
    · rw [covDeriv2_iso_000 hα]; simpa using h1
    · exact covDeriv2_iso_00j _ _ _ _ _ _ _
    · exact covDeriv2_iso_0i0 _ _ _ _ _ _ _
    · rw [covDeriv2_iso_0ij hx hβ, h2, zero_mul]
    · exact covDeriv2_iso_k00 _ _ _ _ _ _ _
    · rw [covDeriv2_iso_k0j, h3]; ring
    · rw [covDeriv2_iso_ki0, h3]; ring
    · exact covDeriv2_iso_kij hx hβ.differentiableAt _ _ _

/-- **Codazzi condition for an isotropic $(0,2)$-tensor**: on `polarSpacetimeDomain κ`,
$\nabla_\mu T_{\nu\gamma} - \nabla_\nu T_{\mu\gamma} = 0$ if and only if
$\dot{\beta}(t) - h(t)\beta(t) + g(t)\alpha(t) = 0$. -/
theorem polarIsoTensor_codazzi_iff {κ : ℝ} {f g h α β : ℝ → ℝ} {x : Fin 4 → ℝ} {β' : ℝ}
    (hx : x ∈ polarSpacetimeDomain κ) (hβ : HasDerivAt β β' (x 0)) :
    (∀ μ ν γ : Fin 4,
      coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x μ ν γ -
        coordCovDeriv2 (polarAnsatzConn κ f g h) (polarIsoTensor α β κ) x ν μ γ = 0) ↔
      β' - h (x 0) * β (x 0) + g (x 0) * α (x 0) = 0 := by
  have hS00 := polarSpatialMetric_zero_zero_ne_zero hx
  constructor
  · intro hcod
    have h011 := hcod 0 (0 : Fin 3).succ (0 : Fin 3).succ
    rw [covDeriv2_iso_0ij hx hβ, covDeriv2_iso_k0j] at h011
    have hfac : (β' - h (x 0) * β (x 0) + g (x 0) * α (x 0)) *
        polarSpatialMetric κ (Fin.tail x) 0 0 = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_right hS00
  · intro heq μ ν γ
    cases μ using Fin.cases <;> cases ν using Fin.cases <;> cases γ using Fin.cases
    · exact sub_self _
    · exact sub_self _
    · rw [covDeriv2_iso_0i0, covDeriv2_iso_k00, sub_self]
    · rw [covDeriv2_iso_0ij hx hβ, covDeriv2_iso_k0j]
      linear_combination polarSpatialMetric κ (Fin.tail x) _ _ * heq
    · rw [covDeriv2_iso_k00, covDeriv2_iso_0i0, sub_self]
    · rw [covDeriv2_iso_k0j, covDeriv2_iso_0ij hx hβ]
      linear_combination -(polarSpatialMetric κ (Fin.tail x) _ _ * heq)
    · rw [covDeriv2_iso_ki0, covDeriv2_iso_ki0, polarSpatialMetric_symm, sub_self]
    · rw [covDeriv2_iso_kij hx hβ.differentiableAt,
        covDeriv2_iso_kij hx hβ.differentiableAt, sub_self]

/-- **Repaired $\mathcal{S}$-tensor components (`eq:our-codazzi` vs `eq:S-tensor-components`)**:
for a time-dependent scalar field $\phi = \phi(t)$ (`dphi = Fin.cases φ' (fun _ ↦ 0)`) and $f = 0$,
`codazziTensorS` from `Setup.lean` equals `(1 / V)` times the isotropic $(0,2)$-tensor with
components $\alpha = -3(\dot{h} + h^2) - C\dot{\phi}^2$ and
$\beta = \dot{g} + gh + 2\kappa$. -/
theorem codazziTensorS_polarAnsatzRicci_eq {κ : ℝ} {g h : ℝ → ℝ} {x : Fin 4 → ℝ}
    {g' h' : ℝ} (φ' C V : ℝ) (hx : x ∈ polarSpacetimeDomain κ)
    (hg : HasDerivAt g g' (x 0)) (hh : HasDerivAt h h' (x 0)) (μ ν : Fin 4) :
    codazziTensorS (polarAnsatzRicci κ 0 g h x) (Fin.cases φ' (fun _ ↦ 0)) C V μ ν =
      polarIsoTensor
        (fun _ ↦ (-3 * (h' + h (x 0) ^ 2) - C * φ' ^ 2) / V)
        (fun _ ↦ (g' + g (x 0) * h (x 0) + 2 * κ) / V)
        κ x μ ν := by
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · rw [codazziTensorS_apply, polarAnsatzRicci_zero_zero_eq hh, polarIsoTensor_zero_zero]
    simp only [Fin.cases_zero]
    ring
  · simp [codazziTensorS_apply]
  · simp [codazziTensorS_apply]
  · rw [codazziTensorS_apply, polarAnsatzRicci_succ_succ_eq hx hg, polarIsoTensor_succ_succ]
    simp only [Fin.cases_succ, mul_zero, sub_zero]
    ring

/-- When $\mathcal{V}(\phi) = 1$, `codazziTensorS` matches `eq:S-tensor-components`
(`aff_inflation.tex:302-304`) verbatim. -/
theorem codazziTensorS_polarAnsatzRicci_eq_one {κ : ℝ} {g h : ℝ → ℝ} {x : Fin 4 → ℝ}
    {g' h' : ℝ} (φ' C : ℝ) (hx : x ∈ polarSpacetimeDomain κ)
    (hg : HasDerivAt g g' (x 0)) (hh : HasDerivAt h h' (x 0)) (μ ν : Fin 4) :
    codazziTensorS (polarAnsatzRicci κ 0 g h x) (Fin.cases φ' (fun _ ↦ 0)) C 1 μ ν =
      polarIsoTensor
        (fun _ ↦ -3 * (h' + h (x 0) ^ 2) - C * φ' ^ 2)
        (fun _ ↦ g' + g (x 0) * h (x 0) + 2 * κ)
        κ x μ ν := by
  simpa using codazziTensorS_polarAnsatzRicci_eq φ' C 1 hx hg hh μ ν

/-- **Erratum counterexample for `eq:S-tensor-components` (`aff_inflation.tex:302`)**:
for $\kappa = 0$, $g = 0$, $h = 1$, $\dot{\phi} = 1$, $C = 1$, and $\mathcal{V}(\phi) = 2$ at
`polarSpacetimeWitness`, `eq:our-codazzi` gives $\mathcal{S}_{tt} = -2$, whereas the
$1/\mathcal{V}(\phi)$-omitting formula in `eq:S-tensor-components` gives $-4$. -/
theorem erratum_S_tensor_components_zero_zero_at_two :
    let g : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ := fun _ ↦ 1
    let x := polarSpacetimeWitness
    codazziTensorS (polarAnsatzRicci 0 0 g h x) (Fin.cases 1 (fun _ ↦ 0)) 1 2 0 0 ≠
      -3 * (0 + h (x 0) ^ 2) - 1 * (1 : ℝ) ^ 2 := by
  intro g h x
  have hh : HasDerivAt h 0 (x 0) := hasDerivAt_const (x 0) 1
  rw [codazziTensorS_apply, polarAnsatzRicci_zero_zero_eq hh]
  norm_num [h]

/-- **Erratum counterexample for spatial component (`aff_inflation.tex:304`)**:
for $\kappa = 1$, $g = 0$, $h = 0$, $C = 1$, and $\mathcal{V}(\phi) = 2$ at
`polarSpacetimeWitness`, `eq:our-codazzi` gives $\mathcal{S}_{11} = \frac{4}{3}$, whereas the
$1/\mathcal{V}(\phi)$-omitting formula gives $\frac{8}{3}$. -/
theorem erratum_S_tensor_components_succ_succ_at_two :
    let g : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ := fun _ ↦ 0
    let x := polarSpacetimeWitness
    codazziTensorS (polarAnsatzRicci 1 0 g h x) (Fin.cases 0 (fun _ ↦ 0)) 1 2 1 1 ≠
      (0 + g (x 0) * h (x 0) + 2 * 1) * polarSpatialMetric 1 (Fin.tail x) 0 0 := by
  intro g h x
  have hx : x ∈ polarSpacetimeDomain 1 := polarSpacetimeWitness_mem (Or.inl rfl)
  have hg : HasDerivAt g 0 (x 0) := hasDerivAt_const (x 0) 0
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  rw [h1, codazziTensorS_apply, polarAnsatzRicci_succ_succ_eq hx hg]
  have hS00 : polarSpatialMetric 1 (Fin.tail x) 0 0 = 4 / 3 := by
    simp [x, polarSpacetimeWitness]
    norm_num
  simp only [Fin.cases_succ, mul_zero, sub_zero, g, h]
  rw [hS00]
  norm_num

end IsoTensorAndErratum

end Papers.arxiv_2312_07312
