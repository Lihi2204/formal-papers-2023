module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Ming Zhong, "Learning
   Collective Behaviors from Observation", arXiv:2311.00875 (v1),
   https://arxiv.org/abs/2311.00875. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2311_00875.Models

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variational Loss Functionals, Coercivity Condition, and Normal Equations

This module formalizes the empirical and population variational loss functionals, the weighted
$L^2(\rho)$ norm on interaction kernels, the first-order coercivity condition (Definition 3.1 in
Lu, Zhong, Tang, and Maggioni, PNAS 2019), the coercivity risk inequality, the normal-equation
linear system equivalence $A\vec{\alpha} = \vec{b}$, a non-degenerate two-agent witness, and a
compiling counterexample documenting the missing square in the weighted $L^2(\rho)$ integrand of
Section 3.1 (`arXiv:2311.00875v1`).

## Main declarations

- `Papers.arxiv_2311_00875.empiricalLoss`: finite-sample variational error functional
  $\mathcal{E}_{L, M}(\varphi)$.
- `Papers.arxiv_2311_00875.populationLoss`: expected variational error functional
  $\mathcal{E}_L(\varphi)$.
- `Papers.arxiv_2311_00875.weightedL2NormSq`,
  `Papers.arxiv_2311_00875.weightedL2Norm`:
  weighted $L^2(\rho)$ seminorm squared $\int r^2 |\varphi_1(r) - \varphi_2(r)|^2 \, d\rho(r)$
  and its square root.
- `Papers.arxiv_2311_00875.SatisfiesFirstOrderCoercivity`:
  first-order coercivity condition on a hypothesis class $\mathcal{H}$.
- `Papers.arxiv_2311_00875.coercivity_le_populationLoss`:
  coercivity lower bound
  $C_{L, N, \mathcal{H}} \|\varphi(\cdot)\cdot - \phi(\cdot)\cdot\|_{L^2(\rho)}^2 \le
  \mathcal{E}_L(\varphi)$.
- `Papers.arxiv_2311_00875.normalGramMatrix`,
  `Papers.arxiv_2311_00875.normalRhsVector`,
  `Papers.arxiv_2311_00875.empiricalLoss_linearComb_eq`,
  `Papers.arxiv_2311_00875.isMinimizer_linearComb_iff_normalEq`:
  symmetric positive semidefinite Gram matrix $A$, quadratic expansion of the empirical loss on
  finite-dimensional spans, and equivalence between global minimization and
  $A\vec{\alpha} = \vec{b}$.
- `Papers.arxiv_2311_00875.exists_nontrivial_firstOrder_coercivity_witness`:
  non-degenerate two-agent witness in $\mathbb{R}^2$ satisfying coercivity and normal-equation
  recovery.
- `Papers.arxiv_2311_00875.errata_l2norm_scaling_counterexample`:
  counterexample showing that omitting the square in $\int |\varphi(r)| r \, d\rho(r)$ violates
  quadratic scaling and fails the coercivity inequality for large kernels.

## Source correspondence

Compiled source `main.tex` (`arXiv:2311.00875v1`):
- Section 3.1 (`\label{eq:lf_first_order_simple}`, line 257): `empiricalLoss`, `populationLoss`.
- Section 3.1 (`\label{eq:l2norm}`, line 281): `weightedL2NormSq`, `weightedL2Norm`.
- Section 3.1 (`\label{def:cd}`, line 284): `SatisfiesFirstOrderCoercivity`.
- Section 3.1 (line 292): `coercivity_le_populationLoss`.
- Section 3.1 (lines 303--311, Algorithm 1): `linearCombKernel`, `normalGramMatrix`,
  `normalRhsVector`, `normalGramMatrix_isSymm`, `normalGramMatrix_posSemidef`,
  `empiricalLoss_linearComb_eq`, `isMinimizer_linearComb_iff_normalEq`.

## Formalization Notes

In Section 3.1 (`\label{eq:l2norm}`, line 281), the weighted $L^2(\rho)$ norm squared is printed
as $\int_{r \in \mathrm{supp}(\rho)} |\phi_1(r) - \phi_2(r)| r \, d\rho(r)$ without squaring the
integrand $|\phi_1(r) - \phi_2(r)| r$. `weightedL2NormSq` uses the squared integrand
$r^2 |\phi_1(r) - \phi_2(r)|^2$ required by quadratic scaling in `\label{def:cd}` and line 292;
`errata_l2norm_scaling_counterexample` demonstrates the failure of the unsquared expression.
See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2311_00875

/-! ### 1. Empirical and population variational loss functionals -/

/-- Empirical variational loss functional
$\mathcal{E}_{L, M}(\varphi) = \frac{1}{LM}\sum_{l=1}^L \sum_{m=1}^M
\|\dot{\mathbf{X}}_l^m - \mathbf{f}_\varphi(\mathbf{X}_l^m)\|_{\mathcal{S}}^2$. -/
noncomputable def empiricalLoss {N d L M : ℕ}
    (Xobs XdotObs : Fin L → Fin M → SystemState N d) (φ : ℝ → ℝ) : ℝ :=
  ((L * M : ℝ)⁻¹) * ∑ l : Fin L, ∑ m : Fin M,
    systemNormSq (XdotObs l m - firstOrderRhs φ (Xobs l m))

/-- Definitional unfolding of `empiricalLoss`. -/
lemma empiricalLoss_def {N d L M : ℕ}
    (Xobs XdotObs : Fin L → Fin M → SystemState N d) (φ : ℝ → ℝ) :
    empiricalLoss Xobs XdotObs φ =
      ((L * M : ℝ)⁻¹) * ∑ l : Fin L, ∑ m : Fin M,
        systemNormSq (XdotObs l m - firstOrderRhs φ (Xobs l m)) := rfl

/-- Nonnegativity of `empiricalLoss`. -/
lemma empiricalLoss_nonneg {N d L M : ℕ}
    (Xobs XdotObs : Fin L → Fin M → SystemState N d) (φ : ℝ → ℝ) :
    0 ≤ empiricalLoss Xobs XdotObs φ := by
  rw [empiricalLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ systemNormSq_nonneg _)

/-- Population (expected) variational loss functional
$\mathcal{E}_L(\varphi) = \frac{1}{L}\sum_{l=1}^L \mathbb{E}_{\mathbf{X}_0 \sim \mu_0}
[\|\dot{\mathbf{X}}_l(\mathbf{X}_0) -
  \mathbf{f}_\varphi(\mathbf{X}_l(\mathbf{X}_0))\|_{\mathcal{S}}^2]$. -/
noncomputable def populationLoss {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω)
    {N d L : ℕ} (X Xdot : Fin L → Ω → SystemState N d) (φ : ℝ → ℝ) : ℝ :=
  ((L : ℝ)⁻¹) * ∑ l : Fin L, ∫ ω, systemNormSq (Xdot l ω - firstOrderRhs φ (X l ω)) ∂μ₀

/-- Definitional unfolding of `populationLoss`. -/
lemma populationLoss_def {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω)
    {N d L : ℕ} (X Xdot : Fin L → Ω → SystemState N d) (φ : ℝ → ℝ) :
    populationLoss μ₀ X Xdot φ =
      ((L : ℝ)⁻¹) * ∑ l : Fin L, ∫ ω, systemNormSq (Xdot l ω - firstOrderRhs φ (X l ω)) ∂μ₀ :=
  rfl

/-- Nonnegativity of `populationLoss`. -/
lemma populationLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω)
    {N d L : ℕ} (X Xdot : Fin L → Ω → SystemState N d) (φ : ℝ → ℝ) :
    0 ≤ populationLoss μ₀ X Xdot φ := by
  rw [populationLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ systemNormSq_nonneg _)

/-! ### 2. Weighted $L^2(\rho)$ norm and first-order coercivity condition -/

/-- Squared weighted $L^2(\rho)$ norm
$\|\varphi_1(\cdot)\cdot - \varphi_2(\cdot)\cdot\|_{L^2(\rho)}^2 =
  \int r^2 (\varphi_1(r) - \varphi_2(r))^2 \, d\rho(r)$. -/
noncomputable def weightedL2NormSq (ρ : Measure ℝ) (φ₁ φ₂ : ℝ → ℝ) : ℝ :=
  ∫ r, r ^ 2 * (φ₁ r - φ₂ r) ^ 2 ∂ρ

/-- Weighted $L^2(\rho)$ norm
$\|\varphi_1(\cdot)\cdot - \varphi_2(\cdot)\cdot\|_{L^2(\rho)} =
  \sqrt{\int r^2 (\varphi_1(r) - \varphi_2(r))^2 \, d\rho(r)}$. -/
noncomputable def weightedL2Norm (ρ : Measure ℝ) (φ₁ φ₂ : ℝ → ℝ) : ℝ :=
  Real.sqrt (weightedL2NormSq ρ φ₁ φ₂)

/-- Definitional unfolding of `weightedL2NormSq`. -/
lemma weightedL2NormSq_def (ρ : Measure ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    weightedL2NormSq ρ φ₁ φ₂ = ∫ r, r ^ 2 * (φ₁ r - φ₂ r) ^ 2 ∂ρ := rfl

/-- Nonnegativity of `weightedL2NormSq`. -/
lemma weightedL2NormSq_nonneg (ρ : Measure ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    0 ≤ weightedL2NormSq ρ φ₁ φ₂ := by
  rw [weightedL2NormSq_def]
  exact integral_nonneg fun r ↦ mul_nonneg (sq_nonneg r) (sq_nonneg _)

/-- Nonnegativity of `weightedL2Norm`. -/
lemma weightedL2Norm_nonneg (ρ : Measure ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    0 ≤ weightedL2Norm ρ φ₁ φ₂ :=
  Real.sqrt_nonneg _

/-- Squaring `weightedL2Norm` recovers `weightedL2NormSq`. -/
@[simp, grind =]
lemma weightedL2Norm_sq (ρ : Measure ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    weightedL2Norm ρ φ₁ φ₂ ^ 2 = weightedL2NormSq ρ φ₁ φ₂ :=
  Real.sq_sqrt (weightedL2NormSq_nonneg ρ φ₁ φ₂)

/-- Rewriting `weightedL2NormSq ρ (φ - φ₀) 0` as `weightedL2NormSq ρ φ φ₀`. -/
lemma weightedL2NormSq_sub_zero (ρ : Measure ℝ) (φ φ₀ : ℝ → ℝ) :
    weightedL2NormSq ρ (φ - φ₀) 0 = weightedL2NormSq ρ φ φ₀ := by
  simp [weightedL2NormSq_def]

/-- Quadratic scaling of `weightedL2NormSq` under scalar multiplication. -/
lemma weightedL2NormSq_smul (ρ : Measure ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    weightedL2NormSq ρ (c • φ) 0 = c ^ 2 * weightedL2NormSq ρ φ 0 := by
  have hfun : (fun r ↦ r ^ 2 * ((c • φ) r - (0 : ℝ → ℝ) r) ^ 2) =
      fun r ↦ c ^ 2 * (r ^ 2 * (φ r - (0 : ℝ → ℝ) r) ^ 2) := by
    ext r
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_zero]
    ring
  simp only [weightedL2NormSq_def, hfun, integral_const_mul]

/-- First-order coercivity condition (`\label{def:cd}`, Definition 3.1 in Lu et al., PNAS 2019):
there exists $C_{L, N, \mathcal{H}} > 0$ such that for all $\varphi \in \mathcal{H}$,
$C_{L, N, \mathcal{H}} \|\varphi(\cdot)\cdot\|_{L^2(\rho)}^2 \le
  \frac{1}{L}\sum_{l=1}^L \mathbb{E}[\|\mathbf{f}_\varphi(\mathbf{X}_l)\|_{\mathcal{S}}^2]$.
-/
def SatisfiesFirstOrderCoercivity {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω)
    {N d L : ℕ} (X : Fin L → Ω → SystemState N d)
    (ρ : Measure ℝ) (H : Set (ℝ → ℝ)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ φ ∈ H,
    C * weightedL2NormSq ρ φ 0 ≤
      ((L : ℝ)⁻¹) * ∑ l : Fin L, ∫ ω, systemNormSq (firstOrderRhs φ (X l ω)) ∂μ₀

/-- Coercivity risk bound (Section 3.1, eq. 292): when $\dot{\mathbf{X}}_l =
\mathbf{f}_{\phi_0}(\mathbf{X}_l)$ and coercivity holds with constant $C$ on $\mathcal{H}$
containing $\varphi - \phi_0$,
$C \|\varphi(\cdot)\cdot - \phi_0(\cdot)\cdot\|_{L^2(\rho)}^2 \le \mathcal{E}_L(\varphi)$. -/
theorem coercivity_le_populationLoss {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω)
    {N d L : ℕ} {X Xdot : Fin L → Ω → SystemState N d}
    {ρ : Measure ℝ} {H : Set (ℝ → ℝ)} {C : ℝ} {φ₀ φ : ℝ → ℝ}
    (hode : ∀ l ω, Xdot l ω = firstOrderRhs φ₀ (X l ω))
    (hcoerc : SatisfiesFirstOrderCoercivity μ₀ X ρ H C)
    (hmem : φ - φ₀ ∈ H) :
    C * weightedL2NormSq ρ φ φ₀ ≤ populationLoss μ₀ X Xdot φ := by
  have h1 := hcoerc.2 (φ - φ₀) hmem
  rw [weightedL2NormSq_sub_zero] at h1
  have h2 : ∀ l : Fin L, ∀ ω : Ω,
      systemNormSq (firstOrderRhs (φ - φ₀) (X l ω)) =
        systemNormSq (Xdot l ω - firstOrderRhs φ (X l ω)) := by
    intro l ω
    rw [hode l ω, firstOrderRhs_sub]
    have hneg : firstOrderRhs φ (X l ω) - firstOrderRhs φ₀ (X l ω) =
        -(firstOrderRhs φ₀ (X l ω) - firstOrderRhs φ (X l ω)) := by
      abel
    rw [hneg]
    simp only [systemNormSq_def, Pi.neg_apply, norm_neg]
  calc
    C * weightedL2NormSq ρ φ φ₀
      ≤ ((L : ℝ)⁻¹) * ∑ l : Fin L, ∫ ω, systemNormSq (firstOrderRhs (φ - φ₀) (X l ω)) ∂μ₀ := h1
    _ = populationLoss μ₀ X Xdot φ := by
        simp only [populationLoss_def, h2]

/-! ### 3. Basis expansion and normal-equation linear system (Section 3.1, Algorithm 1) -/

/-- Linear combination $\varphi_{\vec{\alpha}}(r) = \sum_{\eta=1}^n \alpha_\eta \psi_\eta(r)$
of basis functions $\{\psi_1, \dots, \psi_n\}$. -/
noncomputable def linearCombKernel {n : ℕ} (ψ : Fin n → ℝ → ℝ) (α : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ η : Fin n, α η * ψ η r

private lemma systemInner_sum_left {N d : ℕ} {ι : Type*} (s : Finset ι)
    (U : ι → SystemState N d) (V : SystemState N d) :
    systemInner (∑ k ∈ s, U k) V = ∑ k ∈ s, systemInner (U k) V := by
  simp only [systemInner_def, Finset.sum_apply, sum_inner, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma systemInner_sum_right {N d : ℕ} {ι : Type*} (s : Finset ι)
    (U : SystemState N d) (V : ι → SystemState N d) :
    systemInner U (∑ k ∈ s, V k) = ∑ k ∈ s, systemInner U (V k) := by
  rw [systemInner_comm, systemInner_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ systemInner_comm _ _

private lemma sum_comm_fin {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

/-- Linearity of `firstOrderRhs` on a finite linear combination of basis kernels. -/
lemma firstOrderRhs_linearCombKernel {N d n : ℕ} (ψ : Fin n → ℝ → ℝ) (α : Fin n → ℝ)
    (X : SystemState N d) :
    firstOrderRhs (linearCombKernel ψ α) X =
      ∑ η : Fin n, α η • firstOrderRhs (ψ η) X := by
  ext i : 1
  simp only [firstOrderRhs_apply, linearCombKernel, Finset.sum_apply, Pi.smul_apply,
    Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← Finset.smul_sum, smul_comm]

/-- Normal-equation Gram matrix $A \in \mathbb{R}^{n \times n}$ with entries
$A_{i,j} = \frac{1}{LM}\sum_{l,m} \langle \mathbf{f}_{\psi_i}(\mathbf{X}_l^m),
\mathbf{f}_{\psi_j}(\mathbf{X}_l^m) \rangle_{\mathcal{S}}$. -/
noncomputable def normalGramMatrix {N d L M n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (Xobs : Fin L → Fin M → SystemState N d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ((L * M : ℝ)⁻¹) * ∑ l : Fin L, ∑ m : Fin M,
      systemInner (firstOrderRhs (ψ i) (Xobs l m)) (firstOrderRhs (ψ j) (Xobs l m))

/-- Normal-equation right-hand side vector $\vec{b} \in \mathbb{R}^n$ with entries
$b_i = \frac{1}{LM}\sum_{l,m} \langle \mathbf{f}_{\psi_i}(\mathbf{X}_l^m),
\dot{\mathbf{X}}_l^m \rangle_{\mathcal{S}}$. -/
noncomputable def normalRhsVector {N d L M n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (Xobs XdotObs : Fin L → Fin M → SystemState N d) : Fin n → ℝ :=
  fun i ↦ ((L * M : ℝ)⁻¹) * ∑ l : Fin L, ∑ m : Fin M,
    systemInner (firstOrderRhs (ψ i) (Xobs l m)) (XdotObs l m)

/-- Symmetry of the normal-equation Gram matrix $A$. -/
theorem normalGramMatrix_isSymm {N d L M n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (Xobs : Fin L → Fin M → SystemState N d) :
    (normalGramMatrix ψ Xobs).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, normalGramMatrix, Matrix.of_apply, systemInner_comm]

/-- Quadratic-form identity $\vec{\alpha}^T A \vec{\alpha} =
\frac{1}{LM}\sum_{l,m} \|\mathbf{f}_{\varphi_{\vec{\alpha}}}(\mathbf{X}_l^m)\|_{\mathcal{S}}^2$. -/
lemma quadForm_normalGramMatrix_eq {N d L M n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (Xobs : Fin L → Fin M → SystemState N d) (α : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, α i * normalGramMatrix ψ Xobs i j * α j) =
      ((L * M : ℝ)⁻¹) * ∑ l : Fin L, ∑ m : Fin M,
        systemNormSq (firstOrderRhs (linearCombKernel ψ α) (Xobs l m)) := by
  have hinner_expand : ∀ l : Fin L, ∀ m : Fin M,
      systemNormSq (firstOrderRhs (linearCombKernel ψ α) (Xobs l m)) =
        ∑ i : Fin n, ∑ j : Fin n,
          α i * systemInner (firstOrderRhs (ψ i) (Xobs l m))
            (firstOrderRhs (ψ j) (Xobs l m)) * α j := by
    intro l m
    rw [systemNormSq_eq_systemInner, firstOrderRhs_linearCombKernel, systemInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [systemInner_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [systemInner_smul_left, systemInner_smul_right]
    ring
  simp_rw [hinner_expand, normalGramMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  have hL :
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin L, ∑ m : Fin M,
        α i * (((L * M : ℝ)⁻¹) * systemInner (firstOrderRhs (ψ i) (Xobs l m))
          (firstOrderRhs (ψ j) (Xobs l m))) * α j) =
      ∑ p : Fin n × Fin n, ∑ q : Fin L × Fin M,
        ((L * M : ℝ)⁻¹) * (α p.1 * systemInner (firstOrderRhs (ψ p.1) (Xobs q.1 q.2))
          (firstOrderRhs (ψ p.2) (Xobs q.1 q.2)) * α p.2) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ Finset.sum_congr rfl fun (j : Fin n) _ ↦
      Finset.sum_congr rfl fun (l : Fin L) _ ↦ Finset.sum_congr rfl fun (m : Fin M) _ ↦ ?_
    ring
  have hR :
      (∑ l : Fin L, ∑ m : Fin M, ∑ i : Fin n, ∑ j : Fin n,
        ((L * M : ℝ)⁻¹) * (α i * systemInner (firstOrderRhs (ψ i) (Xobs l m))
          (firstOrderRhs (ψ j) (Xobs l m)) * α j)) =
      ∑ q : Fin L × Fin M, ∑ p : Fin n × Fin n,
        ((L * M : ℝ)⁻¹) * (α p.1 * systemInner (firstOrderRhs (ψ p.1) (Xobs q.1 q.2))
          (firstOrderRhs (ψ p.2) (Xobs q.1 q.2)) * α p.2) := by
    simp only [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

/-- Positive semidefiniteness of the normal-equation Gram matrix $A$. -/
theorem normalGramMatrix_posSemidef {N d L M n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (Xobs : Fin L → Fin M → SystemState N d) :
    (normalGramMatrix ψ Xobs).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨normalGramMatrix_isSymm ψ Xobs, fun α ↦ ?_⟩
  have hstar : star α = α := rfl
  have hdot : star α ⬝ᵥ (normalGramMatrix ψ Xobs).mulVec α =
      ∑ i : Fin n, ∑ j : Fin n, α i * normalGramMatrix ψ Xobs i j * α j := by
    simp only [hstar, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot, quadForm_normalGramMatrix_eq]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ systemNormSq_nonneg _)

/-- Exact quadratic expansion of `empiricalLoss` on $\mathrm{span}\{\psi_1, \dots, \psi_n\}$
(Section 3.1, eqs. 305--309):
$\mathcal{E}_{L,M}(\varphi_{\vec{\alpha}}) =
  \sum_{i,j} \alpha_i A_{i,j} \alpha_j - 2 \sum_i \alpha_i b_i + \mathcal{E}_{L,M}(0)$. -/
theorem empiricalLoss_linearComb_eq {N d L M n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (Xobs XdotObs : Fin L → Fin M → SystemState N d) (α : Fin n → ℝ) :
    empiricalLoss Xobs XdotObs (linearCombKernel ψ α) =
      (∑ i : Fin n, ∑ j : Fin n, α i * normalGramMatrix ψ Xobs i j * α j) -
        2 * (∑ i : Fin n, α i * normalRhsVector ψ Xobs XdotObs i) +
        empiricalLoss Xobs XdotObs 0 := by
  have hcross :
      (∑ i : Fin n, α i * normalRhsVector ψ Xobs XdotObs i) =
        ((L * M : ℝ)⁻¹) * ∑ l : Fin L, ∑ m : Fin M,
          systemInner (XdotObs l m) (firstOrderRhs (linearCombKernel ψ α) (Xobs l m)) := by
    have hinner_cross : ∀ l : Fin L, ∀ m : Fin M,
        systemInner (XdotObs l m) (firstOrderRhs (linearCombKernel ψ α) (Xobs l m)) =
          ∑ i : Fin n, α i * systemInner (firstOrderRhs (ψ i) (Xobs l m)) (XdotObs l m) := by
      intro l m
      rw [firstOrderRhs_linearCombKernel, systemInner_sum_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [systemInner_smul_right, systemInner_comm]
    simp_rw [hinner_cross, normalRhsVector, Finset.mul_sum]
    conv_lhs => rw [sum_comm_fin]
    refine Finset.sum_congr rfl fun (l : Fin L) _ ↦ ?_
    conv_lhs => rw [sum_comm_fin]
    refine Finset.sum_congr rfl fun (m : Fin M) _ ↦ ?_
    refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
    ring
  rw [quadForm_normalGramMatrix_eq, hcross]
  simp only [empiricalLoss_def, systemNormSq_sub_eq, firstOrderRhs_zero, sub_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add, mul_inv]
  have htwo :
      (L : ℝ)⁻¹ * (M : ℝ)⁻¹ *
        ∑ l : Fin L, ∑ m : Fin M,
          2 * systemInner (XdotObs l m) (firstOrderRhs (linearCombKernel ψ α) (Xobs l m)) =
      2 * ((L : ℝ)⁻¹ * (M : ℝ)⁻¹ *
        ∑ l : Fin L, ∑ m : Fin M,
          systemInner (XdotObs l m) (firstOrderRhs (linearCombKernel ψ α) (Xobs l m))) := by
    simp only [Finset.mul_sum]
    congr 1
    ext (l : Fin L)
    congr 1
    ext (m : Fin M)
    ring
  rw [htwo]
  ring

/-- Variational equivalence (Section 3.1, lines 303--311): $\vec{\alpha}^*$ minimizes
$\mathcal{E}_{L, M}(\varphi_{\vec{\alpha}})$ over $\mathbb{R}^n$ if and only if
$A\vec{\alpha}^* = \vec{b}$. -/
theorem isMinimizer_linearComb_iff_normalEq {N d L M n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (Xobs XdotObs : Fin L → Fin M → SystemState N d) (αStar : Fin n → ℝ) :
    IsMinOn (fun α ↦ empiricalLoss Xobs XdotObs (linearCombKernel ψ α)) Set.univ αStar ↔
      ∀ i : Fin n, ∑ j : Fin n, normalGramMatrix ψ Xobs i j * αStar j =
        normalRhsVector ψ Xobs XdotObs i := by
  set A := normalGramMatrix ψ Xobs
  set b := normalRhsVector ψ Xobs XdotObs
  have hsymm : ∀ i j, A i j = A j i := fun i j ↦ by
    simpa [A] using congrFun (congrFun (normalGramMatrix_isSymm ψ Xobs) j) i
  have hpsd : ∀ δ : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, δ i * A i j * δ j := by
    intro δ
    rw [quadForm_normalGramMatrix_eq]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ systemNormSq_nonneg _)
  have hdiff : ∀ δ : Fin n → ℝ,
      empiricalLoss Xobs XdotObs (linearCombKernel ψ (αStar + δ)) -
        empiricalLoss Xobs XdotObs (linearCombKernel ψ αStar) =
      2 * (∑ i : Fin n, ((∑ j : Fin n, A i j * αStar j) - b i) * δ i) +
        (∑ i : Fin n, ∑ j : Fin n, δ i * A i j * δ j) := by
    intro δ
    rw [empiricalLoss_linearComb_eq, empiricalLoss_linearComb_eq]
    have hquad_add :
        (∑ i : Fin n, ∑ j : Fin n, (αStar + δ) i * A i j * (αStar + δ) j) =
          (∑ i : Fin n, ∑ j : Fin n, αStar i * A i j * αStar j) +
            2 * (∑ i : Fin n, (∑ j : Fin n, A i j * αStar j) * δ i) +
            (∑ i : Fin n, ∑ j : Fin n, δ i * A i j * δ j) := by
      have hcross_symm :
          (∑ i : Fin n, ∑ j : Fin n, αStar i * A i j * δ j) =
            ∑ i : Fin n, (∑ j : Fin n, A i j * αStar j) * δ i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsymm j i]
        ring
      have hcross_symm2 :
          (∑ i : Fin n, ∑ j : Fin n, δ i * A i j * αStar j) =
            ∑ i : Fin n, (∑ j : Fin n, A i j * αStar j) * δ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hsum_split :
          (∑ i : Fin n, ∑ j : Fin n, (αStar + δ) i * A i j * (αStar + δ) j) =
            (∑ i : Fin n, ∑ j : Fin n, αStar i * A i j * αStar j) +
            (∑ i : Fin n, ∑ j : Fin n, αStar i * A i j * δ j) +
            (∑ i : Fin n, ∑ j : Fin n, δ i * A i j * αStar j) +
            (∑ i : Fin n, ∑ j : Fin n, δ i * A i j * δ j) := by
        simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        ring
      rw [hsum_split, hcross_symm, hcross_symm2]
      ring
    rw [hquad_add]
    have hlin_sub :
        (∑ i : Fin n, ((∑ j : Fin n, A i j * αStar j) - b i) * δ i) =
          (∑ i : Fin n, (∑ j : Fin n, A i j * αStar j) * δ i) - (∑ i : Fin n, b i * δ i) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hlin_sub]
    have hb_comm : (∑ i : Fin n, (αStar + δ) i * b i) =
        (∑ i : Fin n, αStar i * b i) + (∑ i : Fin n, b i * δ i) := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    dsimp only [A, b] at *
    rw [hb_comm]
    ring
  constructor
  · intro hmin
    by_contra hne
    push Not at hne
    rcases hne with ⟨i₀, hi₀⟩
    set r : Fin n → ℝ := fun i ↦ (∑ j : Fin n, A i j * αStar j) - b i
    have hr_ne : r i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    have hnorm_pos : 0 < ∑ i : Fin n, r i ^ 2 := by
      refine Finset.sum_pos' (fun i _ ↦ sq_nonneg (r i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact sq_pos_of_ne_zero hr_ne
    set q : ℝ := ∑ i : Fin n, ∑ j : Fin n, r i * A i j * r j
    have hq_nonneg : 0 ≤ q := hpsd r
    set t : ℝ := (∑ i : Fin n, r i ^ 2) / (q + 1)
    have ht_pos : 0 < t := div_pos hnorm_pos (by linarith)
    have hval : empiricalLoss Xobs XdotObs (linearCombKernel ψ αStar) ≤
        empiricalLoss Xobs XdotObs (linearCombKernel ψ (αStar + (-t) • r)) :=
      hmin (Set.mem_univ _)
    have hstep := hdiff ((-t) • r)
    have hlin : (∑ i : Fin n, r i * ((-t) • r) i) = -t * ∑ i : Fin n, r i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hquad_r :
        (∑ i : Fin n, ∑ j : Fin n, ((-t) • r) i * A i j * ((-t) • r) j) = t ^ 2 * q := by
      simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hlin, hquad_r] at hstep
    have hlt_zero : 2 * (-t * ∑ i : Fin n, r i ^ 2) + t ^ 2 * q < 0 := by
      have h1 : t * q < ∑ i : Fin n, r i ^ 2 := by
        have hmul : t * (q + 1) = ∑ i : Fin n, r i ^ 2 :=
          div_mul_cancel₀ _ (by linarith)
        nlinarith
      nlinarith
    linarith
  · intro heq α _
    have hstep := hdiff (α - αStar)
    have hα : αStar + (α - αStar) = α := add_sub_cancel αStar α
    rw [hα] at hstep
    have hzero : (∑ i : Fin n, ((∑ j : Fin n, A i j * αStar j) - b i) * (α - αStar) i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [heq i, sub_self, zero_mul]
    rw [hzero, mul_zero, zero_add] at hstep
    exact sub_nonneg.mp (by rw [hstep]; exact hpsd (α - αStar))

/-! ### 4. Intended-domain non-vacuity witness and Section 3.1 erratum counterexample -/

/-- Non-degenerate two-agent witness in $\mathbb{R}^2$ ($N = 2, d = 2, L = 1$) at unit pairwise
distance: satisfies `SatisfiesFirstOrderCoercivity` with constant $C = 1/4 > 0$ on all of
$\mathbb{R} \to \mathbb{R}$ with respect to $\rho = \delta_1$, and uniquely recovers $\alpha = 2$
for basis $\psi_0(r) = 1$ from observations generated by $\phi_0(r) = 2$. -/
theorem exists_nontrivial_firstOrder_coercivity_witness :
    ∃ (X : Fin 1 → Unit → SystemState 2 2),
      SatisfiesFirstOrderCoercivity (Measure.dirac ()) X (Measure.dirac 1) Set.univ (1 / 4) ∧
      (∀ αStar : ℝ,
        IsMinOn
          (fun α : Fin 1 → ℝ ↦
            empiricalLoss (fun l (_ : Fin 1) ↦ X l ())
              (fun l (_ : Fin 1) ↦ firstOrderRhs (fun _ ↦ 2) (X l ()))
              (linearCombKernel (fun _ _ ↦ 1) α))
          Set.univ (fun _ ↦ αStar) ↔ αStar = 2) := by
  let x₀ : AgentState 2 := !₂[0, 0]
  let x₁ : AgentState 2 := !₂[1, 0]
  let X₀ : SystemState 2 2 := ![x₀, x₁]
  let X : Fin 1 → Unit → SystemState 2 2 := fun _ _ ↦ X₀
  have hdist01 : ‖X₀ 1 - X₀ 0‖ = 1 := by
    have hdiff : X₀ 1 - X₀ 0 = !₂[1, 0] := by
      ext j
      fin_cases j <;> simp [X₀, x₀, x₁]
    rw [hdiff, EuclideanSpace.norm_eq]
    simp
  have hdist10 : ‖X₀ 0 - X₀ 1‖ = 1 := by
    rw [norm_sub_rev, hdist01]
  have hnorm_rhs : ∀ φ : ℝ → ℝ, systemNormSq (firstOrderRhs φ X₀) = (1 / 4) * (φ 1) ^ 2 := by
    intro φ
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    have hr0 : ‖firstOrderRhs φ X₀ 0‖ ^ 2 = (1 / 4) * (φ 1) ^ 2 := by
      rw [firstOrderRhs_apply, he0, Finset.sum_singleton, hdist01, norm_smul, norm_smul,
        hdist01, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      ring_nf
      rw [sq_abs]
    have hr1 : ‖firstOrderRhs φ X₀ 1‖ ^ 2 = (1 / 4) * (φ 1) ^ 2 := by
      rw [firstOrderRhs_apply, he1, Finset.sum_singleton, hdist10, norm_smul, norm_smul,
        hdist10, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      ring_nf
      rw [sq_abs]
    simp only [systemNormSq_def, Nat.cast_ofNat, Fin.sum_univ_two, hr0, hr1]
    ring
  refine ⟨X, ⟨by norm_num, fun φ _ ↦ ?_⟩, fun αStar ↦ ?_⟩
  · have hwl2 : weightedL2NormSq (Measure.dirac 1) φ 0 = (φ 1) ^ 2 := by
      simp [weightedL2NormSq_def]
    simp only [hwl2, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
      integral_dirac, X, hnorm_rhs]
    exact le_rfl
  · rw [isMinimizer_linearComb_iff_normalEq]
    have hinner_11 : systemInner (firstOrderRhs (fun _ ↦ 1) X₀) (firstOrderRhs (fun _ ↦ 1) X₀) =
        1 / 4 := by
      rw [← systemNormSq_eq_systemInner, hnorm_rhs]
      norm_num
    have hinner_12 : systemInner (firstOrderRhs (fun _ ↦ 1) X₀) (firstOrderRhs (fun _ ↦ 2) X₀) =
        1 / 2 := by
      have hfn : (fun _ : ℝ ↦ (2 : ℝ)) = (2 : ℝ) • (fun _ : ℝ ↦ (1 : ℝ)) := by
        ext
        simp only [Pi.smul_apply, smul_eq_mul]
        norm_num
      rw [hfn, firstOrderRhs_smul, systemInner_smul_right, hinner_11]
      norm_num
    simp only [Fin.forall_fin_one, Fin.sum_univ_one, normalGramMatrix, normalRhsVector,
      Matrix.of_apply, Fin.sum_univ_one, Nat.cast_one, mul_one, inv_one, one_mul, X,
      hinner_11, hinner_12]
    constructor
    · intro h
      linarith
    · intro h
      rw [h]
      norm_num

/-- Compiling counterexample for Section 3.1 (`\label{eq:l2norm}`, line 281 of
`arXiv:2311.00875v1`): if the weighted $L^2(\rho)$ norm squared is defined without squaring
$|\varphi(r)| r$, i.e. as $\int |\varphi(r)| r \, d\rho(r)$, then for any $C > 0$ on the two-agent
system at unit distance with $\rho = \delta_1$, the coercivity inequality
$C \int |\varphi(r)| r \, d\rho(r) \le
  \mathbb{E}[\|\mathbf{f}_\varphi(\mathbf{X})\|_{\mathcal{S}}^2]$
fails for the constant kernel $\varphi(r) \equiv 8 / C$ (taking $C = 2$ and $\varphi \equiv 4$
gives LHS $= 8 > 4 =$ RHS). -/
theorem errata_l2norm_scaling_counterexample :
    ∃ (X : Fin 1 → Unit → SystemState 2 2) (φ : ℝ → ℝ),
      let unsquaredNormSq : ℝ := ∫ r, |φ r| * r ∂(Measure.dirac 1)
      let rhs : ℝ := ((1 : ℝ)⁻¹) * ∑ l : Fin 1,
        ∫ ω, systemNormSq (firstOrderRhs φ (X l ω)) ∂(Measure.dirac ())
      rhs < (2 : ℝ) * unsquaredNormSq := by
  let x₀ : AgentState 2 := !₂[0, 0]
  let x₁ : AgentState 2 := !₂[1, 0]
  let X₀ : SystemState 2 2 := ![x₀, x₁]
  let X : Fin 1 → Unit → SystemState 2 2 := fun _ _ ↦ X₀
  let φ : ℝ → ℝ := fun _ ↦ 4
  have hdist01 : ‖X₀ 1 - X₀ 0‖ = 1 := by
    have hdiff : X₀ 1 - X₀ 0 = !₂[1, 0] := by
      ext j
      fin_cases j <;> simp [X₀, x₀, x₁]
    rw [hdiff, EuclideanSpace.norm_eq]
    simp
  have hdist10 : ‖X₀ 0 - X₀ 1‖ = 1 := by
    rw [norm_sub_rev, hdist01]
  have hrhs : systemNormSq (firstOrderRhs φ X₀) = 4 := by
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    have hr0 : ‖firstOrderRhs φ X₀ 0‖ ^ 2 = 4 := by
      rw [firstOrderRhs_apply, he0, Finset.sum_singleton, hdist01, norm_smul, norm_smul,
        hdist01, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by norm_num [φ])]
      norm_num [φ]
    have hr1 : ‖firstOrderRhs φ X₀ 1‖ ^ 2 = 4 := by
      rw [firstOrderRhs_apply, he1, Finset.sum_singleton, hdist10, norm_smul, norm_smul,
        hdist10, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by norm_num [φ])]
      norm_num [φ]
    simp only [systemNormSq_def, Nat.cast_ofNat, Fin.sum_univ_two, hr0, hr1]
    norm_num
  refine ⟨X, φ, ?_⟩
  dsimp only
  rw [integral_dirac]
  simp only [Fin.sum_univ_one, inv_one, one_mul, integral_dirac, X, hrhs]
  norm_num [φ]

end Papers.arxiv_2311_00875
