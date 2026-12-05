module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer L. Gordon, Manav Kant, Eric Ma,
   Leonard J. Schulman, Andrei Staicu, "Identifiability of Product of Experts Models",
   arXiv:2310.09397 (v1), https://arxiv.org/abs/2310.09397. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Product of Experts Model, Moments, Hankel Matrices, and Symmetries

This module formalizes the binary Product of Experts (PoE) model with independent binary latent
variables, its finite probability mass function representation, its joint observable moment
factorization, the Hadamard-product representation and rank-2 bound for its single-latent Hankel
matrices, and its discrete hyperoctahedral and continuous gauge symmetries.

## Main declarations

* `condProb`, `latentPriorProb`: conditional likelihood
  $\Pr(X = 1 \mid U = u) = \prod_{j=1}^\ell \alpha_{j, u_j}$ and latent prior probability
  $\Pr(U = u)$.
* `poeLatentPMF`, `poeCondObsPMF`, `poeJointPMF`, and `poeJointPMF_eq_bind`: probability mass
  functions for the latent prior and for $t$ conditionally i.i.d. binary observables
  $X_1, \dots, X_t \sim \mathrm{Bernoulli}(\Pr(X = 1 \mid U = u))$.
* `generalMomentSum` and `generalMoment`: $t$-th observable moment $\Pr(X_1 = \dots = X_t = 1)$
  as a sum over $2^\ell$ latent configurations and as an $\ell$-fold product.
* `generalMomentSum_eq_prod`, `uniformMomentSum_eq_prod`, `poeJointPMF_all_true_eq_generalMoment`,
  and `poeJointPMF_all_true_eq_uniformMoment`: factorization of the latent sum and equality with
  the joint-PMF event $\Pr(X_1 = \dots = X_t = 1)$.
* `singleHankel`, `momentHankel`, `hadamard_prod_singleHankel`, and `singleHankel_rank_le_two`:
  Hadamard product of rank-$\le 2$ single-latent Hankel matrices.
* `hyperoctahedralActAlpha`, `hyperoctahedralActPrior`, and `gaugeScale`: discrete and
  continuous model symmetries and their moment-invariance theorems.
* `exists_uniform_gauge_normalization` and `exists_general_gauge_normalization`: existence of
  positive gauge rescalings normalizing each latent factor to
  $\gamma = \boldsymbol{\mu}_1^{1/\ell}$ (respectively $\gamma = q_1^{1/\ell}$).

## Source correspondence

* Section 1, Equation `prod:struct`: `condProb`, `poeLatentPMF`, `poeCondObsPMF`, `poeJointPMF`.
* Section 2.1, Equations `mun1`, `munj`, `gauge`, `gamma-known`, and Hankel decomposition:
  `uniformMomentSum`, `uniformMoment`, `hadamard_prod_singleHankel`, `singleHankel_rank_le_two`,
  `gaugeScale`, `exists_uniform_gauge_normalization`, `poeJointPMF_all_true_eq_uniformMoment`.
* Section 3.1, Equation `qrfactor` and general-prior symmetries: `generalMomentSum`,
  `generalMomentSum_eq_prod`, `poeJointPMF_all_true_eq_generalMoment`,
  `exists_general_gauge_normalization`.
-/

noncomputable section

public section

namespace Papers.arxiv_2310_09397

open scoped BigOperators Matrix

/-- Conditional probability $\Pr(X = 1 \mid U = u) = \prod_{j=1}^\ell \alpha_{j, u_j}$
in a binary Product of Experts model with $\ell$ latent variables. -/
def condProb {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (u : Fin ℓ → Bool) : ℝ :=
  ∏ j : Fin ℓ, α j (u j)

/-- Unapplied formula for `condProb`. -/
theorem condProb_def {ℓ : ℕ} :
    (condProb (ℓ := ℓ)) = fun α u ↦ ∏ j : Fin ℓ, α j (u j) := by
  rfl

/-- Evaluation of `condProb` at likelihood parameters `α` and latent configuration `u`. -/
@[simp]
theorem condProb_apply {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (u : Fin ℓ → Bool) :
    condProb α u = ∏ j : Fin ℓ, α j (u j) := by
  rfl

/-- Prior probability $\Pr(U = u) = \prod_{j=1}^\ell \pi_j(u_j)$ of a binary latent configuration
$u \in \{0, 1\}^\ell$, where $\pi_j(1) = \pi_j$ and $\pi_j(0) = 1 - \pi_j$. -/
def latentPriorProb {ℓ : ℕ} (π : Fin ℓ → ℝ) (u : Fin ℓ → Bool) : ℝ :=
  ∏ j : Fin ℓ, if u j then π j else 1 - π j

/-- Unapplied formula for `latentPriorProb`. -/
theorem latentPriorProb_def {ℓ : ℕ} :
    (latentPriorProb (ℓ := ℓ)) = fun π u ↦ ∏ j : Fin ℓ, if u j then π j else 1 - π j := by
  rfl

/-- Evaluation of `latentPriorProb` at prior parameters `π` and latent configuration `u`. -/
@[simp]
theorem latentPriorProb_apply {ℓ : ℕ} (π : Fin ℓ → ℝ) (u : Fin ℓ → Bool) :
    latentPriorProb π u = ∏ j : Fin ℓ, if u j then π j else 1 - π j := by
  rfl

/-- Observable $t$-th joint moment $\Pr(X_1 = \dots = X_t = 1)$ obtained by marginalizing
over all $2^\ell$ independent binary latent configurations $u \in \{0, 1\}^\ell$. -/
def generalMomentSum {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ) (t : ℕ) : ℝ :=
  ∑ u : Fin ℓ → Bool, latentPriorProb π u * (condProb α u) ^ t

/-- Expansion of `generalMomentSum` as a sum over all $2^\ell$ latent configurations. -/
theorem generalMomentSum_def {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ) (t : ℕ) :
    generalMomentSum α π t = ∑ u : Fin ℓ → Bool, latentPriorProb π u * (condProb α u) ^ t := by
  rfl

/-- Single-latent $t$-th moment contribution
$r_t(\alpha_0, \alpha_1, \pi) = (1 - \pi)\alpha_0^t + \pi \alpha_1^t$. -/
def singleGeneralMoment (α₀ α₁ π : ℝ) (t : ℕ) : ℝ :=
  (1 - π) * α₀ ^ t + π * α₁ ^ t

/-- Unapplied formula for `singleGeneralMoment`. -/
theorem singleGeneralMoment_def :
    singleGeneralMoment = fun α₀ α₁ π t ↦ (1 - π) * α₀ ^ t + π * α₁ ^ t := by
  rfl

/-- Evaluation of the single-latent $t$-th moment contribution `singleGeneralMoment`. -/
@[simp]
theorem singleGeneralMoment_eq (α₀ α₁ π : ℝ) (t : ℕ) :
    singleGeneralMoment α₀ α₁ π t = (1 - π) * α₀ ^ t + π * α₁ ^ t := by
  rfl

/-- Factored form $\prod_{j=1}^\ell ((1 - \pi_j)\alpha_{j,0}^t + \pi_j\alpha_{j,1}^t)$ of the
observable $t$-th joint moment under independent binary latents. -/
def generalMoment {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ) (t : ℕ) : ℝ :=
  ∏ j : Fin ℓ, singleGeneralMoment (α j false) (α j true) (π j) t

/-- Expansion of `generalMoment` as an $\ell$-fold product of single-latent moments. -/
theorem generalMoment_def {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ) (t : ℕ) :
    generalMoment α π t = ∏ j : Fin ℓ, singleGeneralMoment (α j false) (α j true) (π j) t := by
  rfl

/-- Observable $t$-th joint moment under uniform latent priors $\pi_j = 1/2$, computed as a sum
over $\{0, 1\}^\ell$. -/
def uniformMomentSum {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (t : ℕ) : ℝ :=
  generalMomentSum α (fun _ ↦ (1 / 2 : ℝ)) t

/-- Expansion of `uniformMomentSum` as `generalMomentSum` with uniform priors $\pi_j = 1/2$. -/
theorem uniformMomentSum_def {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (t : ℕ) :
    uniformMomentSum α t = generalMomentSum α (fun _ ↦ (1 / 2 : ℝ)) t := by
  rfl

/-- Factored form $\prod_{j=1}^\ell (\alpha_{j,0}^t + \alpha_{j,1}^t)/2$ of the observable $t$-th
joint moment under uniform latent priors. -/
def uniformMoment {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (t : ℕ) : ℝ :=
  ∏ j : Fin ℓ, ((α j false) ^ t + (α j true) ^ t) / 2

/-- Expansion of `uniformMoment` as $\prod_{j=1}^\ell (\alpha_{j,0}^t + \alpha_{j,1}^t)/2$. -/
theorem uniformMoment_def {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (t : ℕ) :
    uniformMoment α t = ∏ j : Fin ℓ, ((α j false) ^ t + (α j true) ^ t) / 2 := by
  rfl

/-- Marginalizing over $\{0, 1\}^\ell$ factors the $t$-th observable moment into an $\ell$-fold
product over individual latent variables. -/
theorem generalMomentSum_eq_prod {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ) (t : ℕ) :
    generalMomentSum α π t = generalMoment α π t := by
  rw [generalMomentSum_def, generalMoment_def]
  simp_rw [singleGeneralMoment_eq, latentPriorProb_apply, condProb_apply]
  have hterm : ∀ u : Fin ℓ → Bool,
      (∏ j : Fin ℓ, if u j then π j else 1 - π j) * (∏ j : Fin ℓ, α j (u j)) ^ t =
        ∏ j : Fin ℓ, (if u j then π j else 1 - π j) * (α j (u j)) ^ t := by
    intro u
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  symm
  have hrow : ∀ j : Fin ℓ,
      (1 - π j) * (α j false) ^ t + π j * (α j true) ^ t =
        ∑ b : Bool, (if b then π j else 1 - π j) * (α j b) ^ t := by
    intro j
    rw [Fintype.sum_bool]
    simp [add_comm]
  simp_rw [hrow]
  exact Fintype.prod_sum
    (fun (j : Fin ℓ) (b : Bool) ↦ (if b then π j else 1 - π j) * (α j b) ^ t)

/-- Under uniform priors $\pi_j = 1/2$, the $t$-th moment sum equals
$\prod_{j=1}^\ell (\alpha_{j,0}^t + \alpha_{j,1}^t)/2$. -/
theorem uniformMomentSum_eq_prod {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (t : ℕ) :
    uniformMomentSum α t = uniformMoment α t := by
  rw [uniformMomentSum_def, generalMomentSum_eq_prod, generalMoment_def, uniformMoment_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [singleGeneralMoment_eq]
  ring

/-- The $(n+1) \times (n+1)$ Hankel matrix $\mathrm{Han}(n, j)$ associated with latent variable
$j$ under uniform priors, having $(a, b)$ entry $(\alpha_{j,0}^{a+b} + \alpha_{j,1}^{a+b})/2$. -/
def singleHankel {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (n : ℕ) (j : Fin ℓ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b ↦ ((α j false) ^ (a.1 + b.1) + (α j true) ^ (a.1 + b.1)) / 2

/-- Entrywise evaluation of `singleHankel`. -/
@[simp]
theorem singleHankel_apply {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (n : ℕ) (j : Fin ℓ)
    (a b : Fin (n + 1)) :
    singleHankel α n j a b = ((α j false) ^ (a.1 + b.1) + (α j true) ^ (a.1 + b.1)) / 2 := by
  rfl

/-- The $(n+1) \times (n+1)$ moment Hankel matrix $H(n)$ with $(a, b)$ entry
$\boldsymbol{\mu}_{a+b}$. -/
def momentHankel {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b ↦ uniformMoment α (a.1 + b.1)

/-- Entrywise evaluation of `momentHankel`. -/
@[simp]
theorem momentHankel_apply {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (n : ℕ) (a b : Fin (n + 1)) :
    momentHankel α n a b = uniformMoment α (a.1 + b.1) := by
  rfl

/-- The moment Hankel matrix $H(n)$ is the entrywise (Hadamard) product of the single-latent
rank-2 Hankel matrices $\mathrm{Han}(n, 1), \dots, \mathrm{Han}(n, \ell)$. -/
theorem hadamard_prod_singleHankel {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (n : ℕ)
    (a b : Fin (n + 1)) :
    (∏ j : Fin ℓ, ((singleHankel α n j) a b)) = (momentHankel α n) a b := by
  simp [uniformMoment_def]

/-- Binary-fold Hadamard product identity between two single-latent Hankel matrices. -/
theorem singleHankel_hadamard_two (α : Fin 2 → Bool → ℝ) (n : ℕ) :
    singleHankel α n 0 ⊙ singleHankel α n 1 = momentHankel α n := by
  ext a b
  simp [uniformMoment_def, Fin.prod_univ_two]
  ring

/-- Each single-latent Hankel matrix $\mathrm{Han}(n, j)$ is a sum of two rank-$1$ outer
products and therefore has matrix rank at most $2$. -/
theorem singleHankel_rank_le_two {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (n : ℕ) (j : Fin ℓ) :
    (singleHankel α n j).rank ≤ 2 := by
  let w₀ : Fin (n + 1) → ℝ := fun a ↦ (α j false) ^ a.1
  let v₀ : Fin (n + 1) → ℝ := fun b ↦ (α j false) ^ b.1 / 2
  let w₁ : Fin (n + 1) → ℝ := fun a ↦ (α j true) ^ a.1
  let v₁ : Fin (n + 1) → ℝ := fun b ↦ (α j true) ^ b.1 / 2
  have hsplit : singleHankel α n j = Matrix.vecMulVec w₀ v₀ + Matrix.vecMulVec w₁ v₁ := by
    ext a b
    simp only [singleHankel_apply, Matrix.add_apply, Matrix.vecMulVec_apply, w₀, v₀, w₁, v₁,
      pow_add]
    ring
  rw [hsplit]
  calc
    (Matrix.vecMulVec w₀ v₀ + Matrix.vecMulVec w₁ v₁).rank
        ≤ (Matrix.vecMulVec w₀ v₀).rank + (Matrix.vecMulVec w₁ v₁).rank :=
          Matrix.rank_add_le _ _
    _ ≤ 1 + 1 := add_le_add (Matrix.rank_vecMulVec_le w₀ v₀) (Matrix.rank_vecMulVec_le w₁ v₁)
    _ = 2 := by norm_num

/-- Action of the hyperoctahedral group $(\text{Fin } \ell \to \text{Bool}) \times S_\ell$ on
likelihood parameters $\alpha$, flipping $(\alpha_{j,0}, \alpha_{j,1})$ when
$\tau_j = \text{true}$ and permuting latent indices via $\sigma$. -/
def hyperoctahedralActAlpha {ℓ : ℕ} (τ : Fin ℓ → Bool) (σ : Equiv.Perm (Fin ℓ))
    (α : Fin ℓ → Bool → ℝ) : Fin ℓ → Bool → ℝ :=
  fun j b ↦ α (σ j) (Bool.xor (τ (σ j)) b)

/-- Entrywise evaluation of `hyperoctahedralActAlpha`. -/
@[simp]
theorem hyperoctahedralActAlpha_apply {ℓ : ℕ} (τ : Fin ℓ → Bool) (σ : Equiv.Perm (Fin ℓ))
    (α : Fin ℓ → Bool → ℝ) (j : Fin ℓ) (b : Bool) :
    hyperoctahedralActAlpha τ σ α j b = α (σ j) (Bool.xor (τ (σ j)) b) := by
  rfl

/-- Action of the hyperoctahedral group on prior parameters $\pi$, replacing $\pi_j$ with
$1 - \pi_j$ when $\tau_j = \text{true}$ and permuting latent indices via $\sigma$. -/
def hyperoctahedralActPrior {ℓ : ℕ} (τ : Fin ℓ → Bool) (σ : Equiv.Perm (Fin ℓ))
    (π : Fin ℓ → ℝ) : Fin ℓ → ℝ :=
  fun j ↦ if τ (σ j) then 1 - π (σ j) else π (σ j)

/-- Entrywise evaluation of `hyperoctahedralActPrior`. -/
@[simp]
theorem hyperoctahedralActPrior_apply {ℓ : ℕ} (τ : Fin ℓ → Bool) (σ : Equiv.Perm (Fin ℓ))
    (π : Fin ℓ → ℝ) (j : Fin ℓ) :
    hyperoctahedralActPrior τ σ π j = if τ (σ j) then 1 - π (σ j) else π (σ j) := by
  rfl

/-- Observable moments under general priors are invariant under the hyperoctahedral symmetry
group $S_2 \wr S_\ell$. -/
theorem generalMoment_hyperoctahedral_invariant {ℓ : ℕ} (τ : Fin ℓ → Bool)
    (σ : Equiv.Perm (Fin ℓ)) (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ) (t : ℕ) :
    generalMoment (hyperoctahedralActAlpha τ σ α) (hyperoctahedralActPrior τ σ π) t =
      generalMoment α π t := by
  rw [generalMoment_def, generalMoment_def]
  simp_rw [singleGeneralMoment_eq, hyperoctahedralActAlpha_apply, hyperoctahedralActPrior_apply]
  have hterm : ∀ j : Fin ℓ,
      (1 - if τ (σ j) then 1 - π (σ j) else π (σ j)) *
        (α (σ j) (Bool.xor (τ (σ j)) false)) ^ t +
      (if τ (σ j) then 1 - π (σ j) else π (σ j)) *
        (α (σ j) (Bool.xor (τ (σ j)) true)) ^ t =
      (1 - π (σ j)) * (α (σ j) false) ^ t + π (σ j) * (α (σ j) true) ^ t := by
    intro j
    cases τ (σ j) <;> simp [add_comm]
  simp_rw [hterm]
  exact Equiv.prod_comp σ (fun j ↦ (1 - π j) * (α j false) ^ t + π j * (α j true) ^ t)

/-- Observable moments under uniform priors are invariant under the hyperoctahedral symmetry
group $S_2 \wr S_\ell$. -/
theorem uniformMoment_hyperoctahedral_invariant {ℓ : ℕ} (τ : Fin ℓ → Bool)
    (σ : Equiv.Perm (Fin ℓ)) (α : Fin ℓ → Bool → ℝ) (t : ℕ) :
    uniformMoment (hyperoctahedralActAlpha τ σ α) t = uniformMoment α t := by
  rw [uniformMoment_def, uniformMoment_def]
  simp_rw [hyperoctahedralActAlpha_apply]
  have hterm : ∀ j : Fin ℓ,
      ((α (σ j) (Bool.xor (τ (σ j)) false)) ^ t +
        (α (σ j) (Bool.xor (τ (σ j)) true)) ^ t) / 2 =
      ((α (σ j) false) ^ t + (α (σ j) true) ^ t) / 2 := by
    intro j
    cases τ (σ j) <;> simp [add_comm]
  simp_rw [hterm]
  exact Equiv.prod_comp σ (fun j ↦ ((α j false) ^ t + (α j true) ^ t) / 2)

/-- Continuous gauge scaling of likelihood parameters
$\alpha_{j, b} \mapsto \lambda_j \alpha_{j, b}$ for a scaling vector
$\lambda : \text{Fin } \ell \to \mathbb{R}$. -/
def gaugeScale {ℓ : ℕ} (lam : Fin ℓ → ℝ) (α : Fin ℓ → Bool → ℝ) : Fin ℓ → Bool → ℝ :=
  fun j b ↦ lam j * α j b

/-- Entrywise evaluation of `gaugeScale`. -/
@[simp]
theorem gaugeScale_apply {ℓ : ℕ} (lam : Fin ℓ → ℝ) (α : Fin ℓ → Bool → ℝ) (j : Fin ℓ)
    (b : Bool) :
    gaugeScale lam α j b = lam j * α j b := by
  rfl

/-- Gauge transformations with $\prod_{j=1}^\ell \lambda_j = 1$ leave every observable moment
$q_t$ invariant. -/
theorem generalMoment_gaugeScale_invariant {ℓ : ℕ} {lam : Fin ℓ → ℝ} (hlam : ∏ j, lam j = 1)
    (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ) (t : ℕ) :
    generalMoment (gaugeScale lam α) π t = generalMoment α π t := by
  rw [generalMoment_def, generalMoment_def]
  simp_rw [singleGeneralMoment_eq, gaugeScale_apply]
  have hterm : ∀ j : Fin ℓ,
      (1 - π j) * (lam j * α j false) ^ t + π j * (lam j * α j true) ^ t =
        (lam j) ^ t * ((1 - π j) * (α j false) ^ t + π j * (α j true) ^ t) := by
    intro j
    ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, hlam, one_pow, one_mul]

/-- Gauge transformations with $\prod_{j=1}^\ell \lambda_j = 1$ leave every uniform-prior moment
$\boldsymbol{\mu}_t$ invariant. -/
theorem uniformMoment_gaugeScale_invariant {ℓ : ℕ} {lam : Fin ℓ → ℝ} (hlam : ∏ j, lam j = 1)
    (α : Fin ℓ → Bool → ℝ) (t : ℕ) :
    uniformMoment (gaugeScale lam α) t = uniformMoment α t := by
  rw [uniformMoment_def, uniformMoment_def]
  simp_rw [gaugeScale_apply]
  have hterm : ∀ j : Fin ℓ,
      ((lam j * α j false) ^ t + (lam j * α j true) ^ t) / 2 =
        (lam j) ^ t * (((α j false) ^ t + (α j true) ^ t) / 2) := by
    intro j
    ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, hlam, one_pow, one_mul]

/-- Existence of a positive gauge normalization for uniform-prior models with
$\boldsymbol{\mu}_1 > 0$: there exist $\lambda_j > 0$ with $\prod_j \lambda_j = 1$ such that
$\alpha'_{j,0} + \alpha'_{j,1} = \gamma := 2 \boldsymbol{\mu}_1^{1/\ell}$ for all $j$. -/
theorem exists_uniform_gauge_normalization {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : Fin ℓ → Bool → ℝ} (hα : ∀ j b, 0 ≤ α j b) (hμ : 0 < uniformMoment α 1) :
    ∃ lam : Fin ℓ → ℝ, (∀ j, 0 < lam j) ∧ (∏ j, lam j = 1) ∧
      ∀ j, gaugeScale lam α j false + gaugeScale lam α j true =
        2 * (uniformMoment α 1) ^ ((1 : ℝ) / ℓ) := by
  have hfactor_pos : ∀ j : Fin ℓ, 0 < α j false + α j true := by
    intro j
    by_contra hle
    push Not at hle
    have h0 : α j false + α j true = 0 :=
      le_antisymm hle (add_nonneg (hα j false) (hα j true))
    have hμ0 : uniformMoment α 1 = 0 := by
      rw [uniformMoment_def]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [h0]
    linarith
  set γ : ℝ := 2 * (uniformMoment α 1) ^ ((1 : ℝ) / ℓ)
  have hγ : 0 < γ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hμ _)
  refine ⟨fun j ↦ γ / (α j false + α j true), ?_, ?_, ?_⟩
  · intro j
    exact div_pos hγ (hfactor_pos j)
  · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_eq : ∏ j : Fin ℓ, (α j false + α j true) = (2 : ℝ) ^ ℓ * uniformMoment α 1 := by
      rw [uniformMoment_def]
      have hdiv : ∀ j : Fin ℓ,
          α j false + α j true = 2 * (((α j false) ^ 1 + (α j true) ^ 1) / 2) := by
        intro j
        ring
      simp_rw [hdiv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    have hγ_pow : γ ^ ℓ = (2 : ℝ) ^ ℓ * uniformMoment α 1 := by
      dsimp [γ]
      rw [mul_pow, ← Real.rpow_natCast (uniformMoment α 1 ^ ((1 : ℝ) / ℓ)) ℓ,
        ← Real.rpow_mul (le_of_lt hμ)]
      have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓ)
      rw [one_div_mul_cancel hℓne, Real.rpow_one]
    rw [hγ_pow]
    exact div_self (ne_of_gt (mul_pos (pow_pos (by norm_num) ℓ) hμ))
  · intro j
    rw [gaugeScale_apply, gaugeScale_apply]
    have hne : α j false + α j true ≠ 0 := ne_of_gt (hfactor_pos j)
    calc
      γ / (α j false + α j true) * α j false + γ / (α j false + α j true) * α j true
          = γ * ((α j false + α j true) / (α j false + α j true)) := by ring
      _ = γ := by rw [div_self hne, mul_one]

/-- Existence of a positive gauge normalization for general-prior models with $q_1 > 0$:
there exist $\lambda_j > 0$ with $\prod_j \lambda_j = 1$ such that each single-latent first
moment equals $\gamma := q_1^{1/\ell}$. -/
theorem exists_general_gauge_normalization {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : Fin ℓ → Bool → ℝ} {π : Fin ℓ → ℝ}
    (hα : ∀ j b, 0 ≤ α j b) (hπ : ∀ j, π j ∈ Set.Icc (0 : ℝ) 1)
    (hq : 0 < generalMoment α π 1) :
    ∃ lam : Fin ℓ → ℝ, (∀ j, 0 < lam j) ∧ (∏ j, lam j = 1) ∧
      ∀ j, singleGeneralMoment (gaugeScale lam α j false) (gaugeScale lam α j true) (π j) 1 =
        (generalMoment α π 1) ^ ((1 : ℝ) / ℓ) := by
  have hfactor_nonneg : ∀ j : Fin ℓ, 0 ≤ singleGeneralMoment (α j false) (α j true) (π j) 1 := by
    intro j
    rw [singleGeneralMoment_eq]
    rcases hπ j with ⟨h0, h1⟩
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg (hα j false) 1))
      (mul_nonneg h0 (pow_nonneg (hα j true) 1))
  have hfactor_pos : ∀ j : Fin ℓ, 0 < singleGeneralMoment (α j false) (α j true) (π j) 1 := by
    intro j
    by_contra hle
    push Not at hle
    have h0 : singleGeneralMoment (α j false) (α j true) (π j) 1 = 0 :=
      le_antisymm hle (hfactor_nonneg j)
    have hq0 : generalMoment α π 1 = 0 := by
      rw [generalMoment_def]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    linarith
  set γ : ℝ := (generalMoment α π 1) ^ ((1 : ℝ) / ℓ)
  have hγ : 0 < γ := Real.rpow_pos_of_pos hq _
  refine ⟨fun j ↦ γ / singleGeneralMoment (α j false) (α j true) (π j) 1, ?_, ?_, ?_⟩
  · intro j
    exact div_pos hγ (hfactor_pos j)
  · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hγ_pow : γ ^ ℓ = generalMoment α π 1 := by
      dsimp [γ]
      rw [← Real.rpow_natCast (generalMoment α π 1 ^ ((1 : ℝ) / ℓ)) ℓ,
        ← Real.rpow_mul (le_of_lt hq)]
      have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓ)
      rw [one_div_mul_cancel hℓne, Real.rpow_one]
    rw [hγ_pow]
    exact div_self (ne_of_gt hq)
  · intro j
    rw [singleGeneralMoment_eq, gaugeScale_apply, gaugeScale_apply]
    have hne : singleGeneralMoment (α j false) (α j true) (π j) 1 ≠ 0 := ne_of_gt (hfactor_pos j)
    calc
      (1 - π j) * (γ / singleGeneralMoment (α j false) (α j true) (π j) 1 * α j false) ^ 1 +
          π j * (γ / singleGeneralMoment (α j false) (α j true) (π j) 1 * α j true) ^ 1
          = γ * (singleGeneralMoment (α j false) (α j true) (π j) 1 /
              singleGeneralMoment (α j false) (α j true) (π j) 1) := by
            rw [singleGeneralMoment_eq]
            ring
      _ = γ := by rw [div_self hne, mul_one]

private lemma latentPriorProb_nonneg {ℓ : ℕ} {π : Fin ℓ → ℝ}
    (hπ : ∀ j, π j ∈ Set.Icc (0 : ℝ) 1) (u : Fin ℓ → Bool) :
    0 ≤ latentPriorProb π u := by
  rw [latentPriorProb_apply]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  rcases hπ j with ⟨h0, h1⟩
  cases u j
  · simp [sub_nonneg.mpr h1]
  · simp [h0]

private lemma sum_latentPriorProb_eq_one {ℓ : ℕ} (π : Fin ℓ → ℝ) :
    ∑ u : Fin ℓ → Bool, latentPriorProb π u = 1 := by
  simp_rw [latentPriorProb_apply]
  rw [← Fintype.prod_sum (fun (j : Fin ℓ) (b : Bool) ↦ if b then π j else 1 - π j)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

private lemma condProb_mem_Icc {ℓ : ℕ} {α : Fin ℓ → Bool → ℝ}
    (hα : ∀ j b, α j b ∈ Set.Icc (0 : ℝ) 1) (u : Fin ℓ → Bool) :
    condProb α u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [condProb_apply]
  exact ⟨Finset.prod_nonneg fun j _ ↦ (hα j (u j)).1,
    Finset.prod_le_one₀ (fun j _ ↦ (hα j (u j)).1) (fun j _ ↦ (hα j (u j)).2)⟩

private lemma condObsProb_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {t : ℕ}
    (x : Fin t → Bool) :
    0 ≤ ∏ i : Fin t, if x i then p else 1 - p := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases x i
  · simp [sub_nonneg.mpr hp.2]
  · simp [hp.1]

private lemma sum_condObsProb_eq_one (p : ℝ) (t : ℕ) :
    ∑ x : Fin t → Bool, (∏ i : Fin t, if x i then p else 1 - p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin t) (b : Bool) ↦ if b then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

/-- Latent prior probability mass function $\Pr(U = u) = \prod_{j=1}^\ell \pi_j(u_j)$ on
$\{0, 1\}^\ell$. -/
def poeLatentPMF {ℓ : ℕ} (π : Fin ℓ → ℝ) (hπ : ∀ j, π j ∈ Set.Icc (0 : ℝ) 1) :
    PMF (Fin ℓ → Bool) :=
  PMF.ofFintype (fun u ↦ ENNReal.ofReal (latentPriorProb π u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ latentPriorProb_nonneg hπ u),
      sum_latentPriorProb_eq_one, ENNReal.ofReal_one])

/-- Probability mass evaluation of `poeLatentPMF`. -/
@[simp]
theorem poeLatentPMF_apply {ℓ : ℕ} (π : Fin ℓ → ℝ) (hπ : ∀ j, π j ∈ Set.Icc (0 : ℝ) 1)
    (u : Fin ℓ → Bool) :
    poeLatentPMF π hπ u = ENNReal.ofReal (latentPriorProb π u) := by
  exact PMF.ofFintype_apply _ u

/-- Conditional probability mass function of $t$ conditionally i.i.d. binary observables
$X_1, \dots, X_t \sim \mathrm{Bernoulli}(\Pr(X = 1 \mid U = u))$ given $u \in \{0, 1\}^\ell$. -/
def poeCondObsPMF {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (hα : ∀ j b, α j b ∈ Set.Icc (0 : ℝ) 1)
    (u : Fin ℓ → Bool) (t : ℕ) : PMF (Fin t → Bool) :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (∏ i : Fin t, if x i then condProb α u else 1 - condProb α u))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun x _ ↦ condObsProb_nonneg (condProb_mem_Icc hα u) x),
        sum_condObsProb_eq_one, ENNReal.ofReal_one])

/-- Probability mass evaluation of `poeCondObsPMF`. -/
@[simp]
theorem poeCondObsPMF_apply {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ)
    (hα : ∀ j b, α j b ∈ Set.Icc (0 : ℝ) 1) (u : Fin ℓ → Bool) (t : ℕ) (x : Fin t → Bool) :
    poeCondObsPMF α hα u t x =
      ENNReal.ofReal (∏ i : Fin t, if x i then condProb α u else 1 - condProb α u) := by
  exact PMF.ofFintype_apply _ x

/-- Joint probability mass function over latent configurations $u \in \{0, 1\}^\ell$ and
$t$ conditionally i.i.d. binary observables
$X_1, \dots, X_t \sim \mathrm{Bernoulli}(\Pr(X = 1 \mid U = u))$. -/
def poeJointPMF {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ)
    (hα : ∀ j b, α j b ∈ Set.Icc (0 : ℝ) 1) (hπ : ∀ j, π j ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    PMF ((Fin ℓ → Bool) × (Fin t → Bool)) :=
  PMF.ofFintype
    (fun p ↦ ENNReal.ofReal
      (latentPriorProb π p.1 *
        ∏ i : Fin t, if p.2 i then condProb α p.1 else 1 - condProb α p.1))
    (by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ u : Fin ℓ → Bool,
          ∑ x : Fin t → Bool, ENNReal.ofReal
              (latentPriorProb π u *
                ∏ i : Fin t, if x i then condProb α u else 1 - condProb α u) =
            ENNReal.ofReal (latentPriorProb π u) := by
        intro u
        have hnonneg : ∀ x : Fin t → Bool,
            0 ≤ latentPriorProb π u *
              ∏ i : Fin t, if x i then condProb α u else 1 - condProb α u :=
          fun x ↦ mul_nonneg (latentPriorProb_nonneg hπ u)
            (condObsProb_nonneg (condProb_mem_Icc hα u) x)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x), ← Finset.mul_sum,
          sum_condObsProb_eq_one, mul_one]
      simp_rw [hinner]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ latentPriorProb_nonneg hπ u),
        sum_latentPriorProb_eq_one, ENNReal.ofReal_one])

/-- Probability mass evaluation of `poeJointPMF`. -/
@[simp]
theorem poeJointPMF_apply {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ)
    (hα : ∀ j b, α j b ∈ Set.Icc (0 : ℝ) 1) (hπ : ∀ j, π j ∈ Set.Icc (0 : ℝ) 1) (t : ℕ)
    (p : (Fin ℓ → Bool) × (Fin t → Bool)) :
    poeJointPMF α π hα hπ t p =
      ENNReal.ofReal
        (latentPriorProb π p.1 *
          ∏ i : Fin t, if p.2 i then condProb α p.1 else 1 - condProb α p.1) := by
  exact PMF.ofFintype_apply _ p

/-- The joint PoE distribution `poeJointPMF` is the semidirect product obtained by sampling
$U \sim \mathrm{poeLatentPMF}$ and then $X \mid U \sim \mathrm{poeCondObsPMF}$. -/
theorem poeJointPMF_eq_bind {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ)
    (hα : ∀ j b, α j b ∈ Set.Icc (0 : ℝ) 1) (hπ : ∀ j, π j ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    poeJointPMF α π hα hπ t =
      (poeLatentPMF π hπ).bind fun u ↦ (poeCondObsPMF α hα u t).map fun x ↦ (u, x) := by
  ext ⟨u₀, x₀⟩
  rw [PMF.bind_apply, poeJointPMF_apply]
  have hmap : ∀ u : Fin ℓ → Bool,
      ((poeCondObsPMF α hα u t).map fun x ↦ (u, x)) (u₀, x₀) =
        if u = u₀ then poeCondObsPMF α hα u t x₀ else 0 := by
    intro u
    rw [PMF.map_apply]
    refine (tsum_eq_single x₀ fun x hne ↦ ?_).trans ?_
    · simp [hne.symm]
    · by_cases hu : u = u₀
      · simp [hu]
      · simp [hu, Ne.symm hu]
  simp_rw [hmap]
  symm
  refine (tsum_eq_single u₀ fun u hne ↦ ?_).trans ?_
  · simp [hne]
  · simp only [↓reduceIte, poeLatentPMF_apply, poeCondObsPMF_apply]
    rw [ENNReal.ofReal_mul (latentPriorProb_nonneg hπ u₀)]

/-- Under the joint PoE probability model, the probability of observing $X_1 = \dots = X_t = 1$
equals `ENNReal.ofReal (generalMoment α π t)`. -/
theorem poeJointPMF_all_true_eq_generalMoment {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ)
    (hα : ∀ j b, α j b ∈ Set.Icc (0 : ℝ) 1) (hπ : ∀ j, π j ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    (poeJointPMF α π hα hπ t).toOuterMeasure {p | ∀ i, p.2 i = true} =
      ENNReal.ofReal (generalMoment α π t) := by
  rw [PMF.toOuterMeasure_apply_fintype, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin ℓ → Bool,
      ∑ x : Fin t → Bool,
          ({p : (Fin ℓ → Bool) × (Fin t → Bool) | ∀ i, p.2 i = true}.indicator
            (poeJointPMF α π hα hπ t)) (u, x) =
        ENNReal.ofReal (latentPriorProb π u * (condProb α u) ^ t) := by
    intro u
    have hind : ∀ x : Fin t → Bool,
        ({p : (Fin ℓ → Bool) × (Fin t → Bool) | ∀ i, p.2 i = true}.indicator
          (poeJointPMF α π hα hπ t)) (u, x) =
          if x = fun _ ↦ true then poeJointPMF α π hα hπ t (u, x) else 0 := by
      intro x
      by_cases hx : x = fun _ ↦ true
      · subst hx
        simp [Set.indicator_of_mem]
      · have hnot : (u, x) ∉ {p : (Fin ℓ → Bool) × (Fin t → Bool) | ∀ i, p.2 i = true} := by
          simpa [funext_iff] using hx
        simp [Set.indicator_of_notMem hnot, hx]
    simp_rw [hind]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_univ, poeJointPMF_apply, Finset.prod_const]
  simp_rw [hinner]
  have hnonneg : ∀ u : Fin ℓ → Bool, 0 ≤ latentPriorProb π u * (condProb α u) ^ t := by
    intro u
    exact mul_nonneg (latentPriorProb_nonneg hπ u) (pow_nonneg (condProb_mem_Icc hα u).1 t)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hnonneg u), ← generalMomentSum_def,
    generalMomentSum_eq_prod]

/-- Under uniform latent priors $\pi_j = 1/2$, the probability of observing
$X_1 = \dots = X_t = 1$ equals `ENNReal.ofReal (uniformMoment α t)`. -/
theorem poeJointPMF_all_true_eq_uniformMoment {ℓ : ℕ} (α : Fin ℓ → Bool → ℝ)
    (hα : ∀ j b, α j b ∈ Set.Icc (0 : ℝ) 1) (t : ℕ)
    (hπ : ∀ j : Fin ℓ, (fun _ : Fin ℓ ↦ (1 / 2 : ℝ)) j ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ ↦ Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) :
    (poeJointPMF α (fun _ ↦ (1 / 2 : ℝ)) hα hπ t).toOuterMeasure {p | ∀ i, p.2 i = true} =
      ENNReal.ofReal (uniformMoment α t) := by
  have h := poeJointPMF_all_true_eq_generalMoment α (fun _ ↦ (1 / 2 : ℝ)) hα hπ t
  rw [h, ← generalMomentSum_eq_prod, ← uniformMomentSum_def, uniformMomentSum_eq_prod]

end Papers.arxiv_2310_09397
