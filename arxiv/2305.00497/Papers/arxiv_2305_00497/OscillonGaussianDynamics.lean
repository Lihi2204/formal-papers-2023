module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2305_00497.OscillonGaussian

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian Oscillon Coupled Dynamics and Normal-Mode Diagonalization

This module formalizes the coupled finite-mode effective Lagrangian `(6.19)` and normal-mode
diagonalization `(6.20)` in Section 6 (`\label{oscillon}`, lines 570–583) of S. Navarro-Obregón,
L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- Coupled effective Lagrangian `(6.19)` (`gaussianCoupledLagrangian`) and concrete `ϕ^4`
  cubic–quartic interaction potential (`gaussianNonlinearPotential`).
- Exact spatial reduction of `phi4LagrangianDensity` on `gaussianRadAnsatz`
  (`integral_phi4LagrangianDensity_gaussianRadAnsatz`).
- Normal-mode Lagrangian `(6.20)` (`gaussianNormalLagrangian`), simultaneous diagonalization
  `(6.19) → (6.20)` (`gaussianCoupledLagrangian_diagonalize`), variational Euler–Lagrange
  equations, and energy conservation.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t := by
  simpa [derivWithin_univ] using (hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Coupled finite-mode effective Lagrangian `(6.19)`. -/
noncomputable def gaussianCoupledLagrangian {n : ℕ}
    (M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (V : (Fin (n + 1) → ℝ) → ℝ)
    (ξ ξDot : Fin (n + 1) → ℝ) : ℝ :=
  ξDot ⬝ᵥ (M *ᵥ ξDot) - ξ ⬝ᵥ (K *ᵥ ξ) - V ξ

theorem gaussianCoupledLagrangian_def {n : ℕ}
    (M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) :
    gaussianCoupledLagrangian M K V = fun ξ ξDot ↦ ξDot ⬝ᵥ (M *ᵥ ξDot) - ξ ⬝ᵥ (K *ᵥ ξ) - V ξ :=
  by rfl

@[simp] theorem gaussianCoupledLagrangian_apply {n : ℕ}
    (M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (V : (Fin (n + 1) → ℝ) → ℝ)
    (ξ ξDot : Fin (n + 1) → ℝ) :
    gaussianCoupledLagrangian M K V ξ ξDot = ξDot ⬝ᵥ (M *ᵥ ξDot) - ξ ⬝ᵥ (K *ᵥ ξ) - V ξ := by rfl

/-- Concrete cubic + quartic `ϕ^4` interaction potential `V(ξ)` for the multi-mode Gaussian
ansatz `(6.17)–(6.19)`:
`V(ξ) = ∫ (1/2 Δ(x)^4 - 2 Δ(x)^3) dx` where `Δ(x) = ∑ k, ξ_k ψ_k(x)`. -/
noncomputable def gaussianNonlinearPotential (n : ℕ) (R r : ℝ) (ξ : Fin (n + 1) → ℝ) : ℝ :=
  ∫ x : ℝ, (1 / 2 * (∑ k : Fin (n + 1), ξ k * gaussianBasisMode R r k.1 x) ^ 4 -
    2 * (∑ k : Fin (n + 1), ξ k * gaussianBasisMode R r k.1 x) ^ 3)

theorem gaussianNonlinearPotential_def (n : ℕ) (R r : ℝ) :
    gaussianNonlinearPotential n R r = fun ξ : Fin (n + 1) → ℝ ↦
      ∫ x : ℝ, (1 / 2 * (∑ k : Fin (n + 1), ξ k * gaussianBasisMode R r k.1 x) ^ 4 -
        2 * (∑ k : Fin (n + 1), ξ k * gaussianBasisMode R r k.1 x) ^ 3) := by rfl

@[simp] theorem gaussianNonlinearPotential_apply (n : ℕ) (R r : ℝ) (ξ : Fin (n + 1) → ℝ) :
    gaussianNonlinearPotential n R r ξ =
      ∫ x : ℝ, (1 / 2 * (∑ k : Fin (n + 1), ξ k * gaussianBasisMode R r k.1 x) ^ 4 -
        2 * (∑ k : Fin (n + 1), ξ k * gaussianBasisMode R r k.1 x) ^ 3) := by rfl

private lemma integrable_gaussianBasisMode_pow3 {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0)
    (k₁ k₂ k₃ : ℕ) :
    Integrable (fun x : ℝ ↦
      gaussianBasisMode R r k₁ x * gaussianBasisMode R r k₂ x * gaussianBasisMode R r k₃ x) := by
  obtain ⟨C₁, b₁, _, hb₁, hd₁⟩ := gaussianBasisMode_decay hR hr k₁
  obtain ⟨C₂, b₂, _, hb₂, hd₂⟩ := gaussianBasisMode_decay hR hr k₂
  obtain ⟨C₃, b₃, _, hb₃, hd₃⟩ := gaussianBasisMode_decay hR hr k₃
  have hc₁ := (contDiff_gaussianBasisMode (R := R) hr k₁ (n := 0)).continuous
  have hc₂ := (contDiff_gaussianBasisMode (R := R) hr k₂ (n := 0)).continuous
  have hc₃ := (contDiff_gaussianBasisMode (R := R) hr k₃ (n := 0)).continuous
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b₁ + b₂ + b₃)).const_mul
    (C₁ * C₂ * C₃)).mono' ((hc₁.mul hc₂).mul hc₃).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |gaussianBasisMode R r k₁ x| * |gaussianBasisMode R r k₂ x| * |gaussianBasisMode R r k₃ x|
      ≤ (C₁ * Real.exp (-b₁ * x ^ 2)) * (C₂ * Real.exp (-b₂ * x ^ 2)) *
          (C₃ * Real.exp (-b₃ * x ^ 2)) :=
        mul_le_mul (mul_le_mul (hd₁ x) (hd₂ x) (abs_nonneg _) (by positivity))
          (hd₃ x) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * C₃ * Real.exp (-(b₁ + b₂ + b₃) * x ^ 2) := by
        rw [show -(b₁ + b₂ + b₃) * x ^ 2 = (-b₁ * x ^ 2 + -b₂ * x ^ 2) + -b₃ * x ^ 2 by ring,
          Real.exp_add, Real.exp_add]; ring

private lemma integrable_gaussianBasisMode_pow4 {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0)
    (k₁ k₂ k₃ k₄ : ℕ) :
    Integrable (fun x : ℝ ↦
      gaussianBasisMode R r k₁ x * gaussianBasisMode R r k₂ x *
        gaussianBasisMode R r k₃ x * gaussianBasisMode R r k₄ x) := by
  obtain ⟨C₁, b₁, _, hb₁, hd₁⟩ := gaussianBasisMode_decay hR hr k₁
  obtain ⟨C₂, b₂, _, hb₂, hd₂⟩ := gaussianBasisMode_decay hR hr k₂
  obtain ⟨C₃, b₃, _, hb₃, hd₃⟩ := gaussianBasisMode_decay hR hr k₃
  obtain ⟨C₄, b₄, _, hb₄, hd₄⟩ := gaussianBasisMode_decay hR hr k₄
  have hc₁ := (contDiff_gaussianBasisMode (R := R) hr k₁ (n := 0)).continuous
  have hc₂ := (contDiff_gaussianBasisMode (R := R) hr k₂ (n := 0)).continuous
  have hc₃ := (contDiff_gaussianBasisMode (R := R) hr k₃ (n := 0)).continuous
  have hc₄ := (contDiff_gaussianBasisMode (R := R) hr k₄ (n := 0)).continuous
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b₁ + b₂ + b₃ + b₄)).const_mul
    (C₁ * C₂ * C₃ * C₄)).mono' (((hc₁.mul hc₂).mul hc₃).mul hc₄).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  calc |gaussianBasisMode R r k₁ x| * |gaussianBasisMode R r k₂ x| *
          |gaussianBasisMode R r k₃ x| * |gaussianBasisMode R r k₄ x|
      ≤ (C₁ * Real.exp (-b₁ * x ^ 2)) * (C₂ * Real.exp (-b₂ * x ^ 2)) *
          (C₃ * Real.exp (-b₃ * x ^ 2)) * (C₄ * Real.exp (-b₄ * x ^ 2)) :=
        mul_le_mul (mul_le_mul (mul_le_mul (hd₁ x) (hd₂ x) (abs_nonneg _) (by positivity))
          (hd₃ x) (abs_nonneg _) (by positivity)) (hd₄ x) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * C₃ * C₄ * Real.exp (-(b₁ + b₂ + b₃ + b₄) * x ^ 2) := by
        rw [show -(b₁ + b₂ + b₃ + b₄) * x ^ 2 =
          ((-b₁ * x ^ 2 + -b₂ * x ^ 2) + -b₃ * x ^ 2) + -b₄ * x ^ 2 by ring,
          Real.exp_add, Real.exp_add, Real.exp_add]; ring

/-- Integrability of the cubic and quartic `ϕ^4` potential integrand for
`gaussianNonlinearPotential`. -/
theorem integrable_gaussianNonlinearPotentialIntegrand (n : ℕ) {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0)
    (ξ : Fin (n + 1) → ℝ) :
    Integrable (fun x : ℝ ↦
      1 / 2 * (∑ k : Fin (n + 1), ξ k * gaussianBasisMode R r k.1 x) ^ 4 -
        2 * (∑ k : Fin (n + 1), ξ k * gaussianBasisMode R r k.1 x) ^ 3) := by
  let ψ := gaussianBasisMode R r
  have h3 : Integrable (fun x : ℝ ↦
      2 * (∑ k : Fin (n + 1), ξ k * ψ k.1 x) ^ 3) := by
    rw [show (fun x : ℝ ↦ 2 * (∑ k : Fin (n + 1), ξ k * ψ k.1 x) ^ 3) =
        fun x : ℝ ↦ ∑ k₁ : Fin (n + 1), ∑ k₂ : Fin (n + 1), ∑ k₃ : Fin (n + 1),
          (2 * ξ k₁ * ξ k₂ * ξ k₃) * (ψ k₁.1 x * ψ k₂.1 x * ψ k₃.1 x) from funext fun x ↦ by
      rw [show (∑ k : Fin (n + 1), ξ k * ψ k.1 x) ^ 3 =
          (∑ k : Fin (n + 1), ξ k * ψ k.1 x) * (∑ k : Fin (n + 1), ξ k * ψ k.1 x) *
            (∑ k : Fin (n + 1), ξ k * ψ k.1 x) by ring]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
        Finset.sum_congr rfl fun k₃ _ ↦ by ring]
    exact integrable_finset_sum_fun Finset.univ fun k₁ _ ↦
      integrable_finset_sum_fun Finset.univ fun k₂ _ ↦
        integrable_finset_sum_fun Finset.univ fun k₃ _ ↦
          (integrable_gaussianBasisMode_pow3 hR hr k₁.1 k₂.1 k₃.1).const_mul _
  have h4 : Integrable (fun x : ℝ ↦
      1 / 2 * (∑ k : Fin (n + 1), ξ k * ψ k.1 x) ^ 4) := by
    rw [show (fun x : ℝ ↦ 1 / 2 * (∑ k : Fin (n + 1), ξ k * ψ k.1 x) ^ 4) =
        fun x : ℝ ↦ ∑ k₁ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
          ∑ k₃ : Fin (n + 1), ∑ k₄ : Fin (n + 1),
            (1 / 2 * ξ k₁ * ξ k₂ * ξ k₃ * ξ k₄) *
              (ψ k₁.1 x * ψ k₂.1 x * ψ k₃.1 x * ψ k₄.1 x) from funext fun x ↦ by
      rw [show (∑ k : Fin (n + 1), ξ k * ψ k.1 x) ^ 4 =
          ((∑ k : Fin (n + 1), ξ k * ψ k.1 x) * (∑ k : Fin (n + 1), ξ k * ψ k.1 x)) *
            ((∑ k : Fin (n + 1), ξ k * ψ k.1 x) * (∑ k : Fin (n + 1), ξ k * ψ k.1 x)) by ring]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
        Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun k₄ _ ↦ by ring]
    exact integrable_finset_sum_fun Finset.univ fun k₁ _ ↦
      integrable_finset_sum_fun Finset.univ fun k₂ _ ↦
        integrable_finset_sum_fun Finset.univ fun k₃ _ ↦
          integrable_finset_sum_fun Finset.univ fun k₄ _ ↦
            (integrable_gaussianBasisMode_pow4 hR hr k₁.1 k₂.1 k₃.1 k₄.1).const_mul _
  exact h4.sub h3

/-- Exact field-theory spatial reduction `(6.19)`: integrating `phi4LagrangianDensity` on the
multi-mode Gaussian ansatz `gaussianRadAnsatz R r a δ` over `x ∈ ℝ` yields
`gaussianCoupledLagrangian (gaussianMassMatrix n R r) (gaussianStiffnessMatrix n R r)
  (gaussianNonlinearPotential n R r) ξ ξDot`. -/
theorem integral_phi4LagrangianDensity_gaussianRadAnsatz {n : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) {a : ℝ → ℝ} {δ : Fin n → ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hδ : ∀ j : Fin n, DifferentiableAt ℝ (δ j) t) :
    ∫ x : ℝ, phi4LagrangianDensity (fun y s ↦ gaussianRadAnsatz R r a δ y s) x t =
      gaussianCoupledLagrangian (gaussianMassMatrix n R r) (gaussianStiffnessMatrix n R r)
        (gaussianNonlinearPotential n R r)
        (Fin.cases (a t) (fun j ↦ δ j t))
        (Fin.cases (deriv a t) (fun j ↦ deriv (δ j) t)) := by
  let ξ : Fin (n + 1) → ℝ := Fin.cases (a t) (fun j ↦ δ j t)
  let ξDot : Fin (n + 1) → ℝ := Fin.cases (deriv a t) (fun j ↦ deriv (δ j) t)
  let ψ := gaussianBasisMode R r
  have hdt : ∀ x : ℝ, deriv (fun s ↦ gaussianRadAnsatz R r a δ x s) t =
      ∑ k : Fin (n + 1), ξDot k * ψ k.1 x := fun x ↦ by
    rw [show (fun s ↦ gaussianRadAnsatz R r a δ x s) = fun s ↦
        -1 + ∑ k : Fin (n + 1), Fin.cases (a s) (fun j ↦ δ j s) k * ψ k.1 x from
      funext fun s ↦ gaussianRadAnsatz_eq_sum R r a δ x s]
    have hd_coord : ∀ k : Fin (n + 1),
        HasDerivAt (fun s ↦ Fin.cases (a s) (fun j ↦ δ j s) k * ψ k.1 x) (ξDot k * ψ k.1 x) t :=
      fun k ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simpa [ξDot] using ha.hasDerivAt.mul_const (ψ 0 x)
        · simpa [ξDot] using (hδ j).hasDerivAt.mul_const (ψ (j.1 + 1) x)
    exact ((HasDerivAt.fun_sum fun k _ ↦ hd_coord k).const_add (-1)).deriv
  have hdx : ∀ x : ℝ, deriv (fun y ↦ gaussianRadAnsatz R r a δ y t) x =
      ∑ k : Fin (n + 1), ξ k * deriv (ψ k.1) x := fun x ↦ by
    rw [show (fun y ↦ gaussianRadAnsatz R r a δ y t) = fun y ↦
        -1 + ∑ k : Fin (n + 1), ξ k * ψ k.1 y from
      funext fun y ↦ gaussianRadAnsatz_eq_sum R r a δ y t]
    have hd_mode : ∀ k : Fin (n + 1),
        HasDerivAt (fun y ↦ ξ k * ψ k.1 y) (ξ k * deriv (ψ k.1) x) x := fun k ↦
      ((contDiff_gaussianBasisMode hr.ne' k.1 (n := 1)).differentiable
        one_ne_zero x).hasDerivAt.const_mul (ξ k)
    exact ((HasDerivAt.fun_sum fun k _ ↦ hd_mode k).const_add (-1)).deriv
  let Tkin : ℝ → ℝ := fun x ↦
    ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), (ξDot k * ξDot l) * (1 / 2 * (ψ k.1 x * ψ l.1 x))
  let Tstiff : ℝ → ℝ := fun x ↦
    ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      (ξ k * ξ l) * (1 / 2 * deriv (ψ k.1) x * deriv (ψ l.1) x + 2 * ψ k.1 x * ψ l.1 x)
  let Tnl : ℝ → ℝ := fun x ↦
    1 / 2 * (∑ k : Fin (n + 1), ξ k * ψ k.1 x) ^ 4 -
      2 * (∑ k : Fin (n + 1), ξ k * ψ k.1 x) ^ 3
  have hpt : (fun x : ℝ ↦ phi4LagrangianDensity (fun y s ↦ gaussianRadAnsatz R r a δ y s) x t) =
      fun x : ℝ ↦ Tkin x - Tstiff x - Tnl x := funext fun x ↦ by
    rw [phi4LagrangianDensity_apply, hdt x, hdx x, gaussianRadAnsatz_eq_sum]
    set Δ : ℝ := ∑ k : Fin (n + 1), ξ k * ψ k.1 x
    have hpot_alg : 1 / 2 * ((-1 + Δ) ^ 2 - 1) ^ 2 =
        2 * Δ ^ 2 + (1 / 2 * Δ ^ 4 - 2 * Δ ^ 3) := by ring
    have hkin_alg : 1 / 2 * (∑ k : Fin (n + 1), ξDot k * ψ k.1 x) ^ 2 = Tkin x := by
      dsimp only [Tkin]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hgrad_alg : 1 / 2 * (∑ k : Fin (n + 1), ξ k * deriv (ψ k.1) x) ^ 2 =
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          (ξ k * ξ l) * (1 / 2 * deriv (ψ k.1) x * deriv (ψ l.1) x) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hmass_alg : 2 * Δ ^ 2 =
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), (ξ k * ξ l) * (2 * ψ k.1 x * ψ l.1 x) := by
      dsimp only [Δ]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hstiff_alg :
        1 / 2 * (∑ k : Fin (n + 1), ξ k * deriv (ψ k.1) x) ^ 2 + 2 * Δ ^ 2 = Tstiff x := by
      rw [hgrad_alg, hmass_alg]; dsimp only [Tstiff]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    dsimp only [Tnl]
    linarith [hpot_alg, hkin_alg, hstiff_alg]
  have hik_kl : ∀ k l : Fin (n + 1), Integrable (fun x : ℝ ↦
      (ξDot k * ξDot l) * (1 / 2 * (ψ k.1 x * ψ l.1 x))) := fun k l ↦
    ((integrable_gaussianBasisMode_mul hR.ne' hr.ne' k.1 l.1).const_mul (1 / 2)).const_mul _
  have hik_k : ∀ k : Fin (n + 1), Integrable (fun x : ℝ ↦ ∑ l : Fin (n + 1),
      (ξDot k * ξDot l) * (1 / 2 * (ψ k.1 x * ψ l.1 x))) := fun k ↦
    integrable_finset_sum_fun Finset.univ fun l _ ↦ hik_kl k l
  have hi_kin : Integrable Tkin :=
    integrable_finset_sum_fun Finset.univ fun k _ ↦ hik_k k
  have his_kl : ∀ k l : Fin (n + 1), Integrable (fun x : ℝ ↦
      (ξ k * ξ l) * (1 / 2 * deriv (ψ k.1) x * deriv (ψ l.1) x + 2 * ψ k.1 x * ψ l.1 x)) :=
    fun k l ↦ (integrable_gaussianStiffnessIntegrand hR.ne' hr.ne' k.1 l.1).const_mul _
  have his_k : ∀ k : Fin (n + 1), Integrable (fun x : ℝ ↦ ∑ l : Fin (n + 1),
      (ξ k * ξ l) * (1 / 2 * deriv (ψ k.1) x * deriv (ψ l.1) x + 2 * ψ k.1 x * ψ l.1 x)) :=
    fun k ↦ integrable_finset_sum_fun Finset.univ fun l _ ↦ his_kl k l
  have hi_stiff : Integrable Tstiff :=
    integrable_finset_sum_fun Finset.univ fun k _ ↦ his_k k
  have hi_nl : Integrable Tnl :=
    integrable_gaussianNonlinearPotentialIntegrand n hR.ne' hr.ne' ξ
  have hI_kin : ∫ x : ℝ, Tkin x = ξDot ⬝ᵥ (gaussianMassMatrix n R r *ᵥ ξDot) := by
    dsimp only [Tkin]
    rw [integral_finset_sum_fun Finset.univ fun k _ ↦ hik_k k]
    simp_rw [integral_finset_sum_fun Finset.univ fun l _ ↦ hik_kl _ l]
    simp only [dotProduct, Matrix.mulVec, gaussianMassMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_const_mul, integral_const_mul]; ring
  have hI_stiff : ∫ x : ℝ, Tstiff x = ξ ⬝ᵥ (gaussianStiffnessMatrix n R r *ᵥ ξ) := by
    dsimp only [Tstiff]
    rw [integral_finset_sum_fun Finset.univ fun k _ ↦ his_k k]
    simp_rw [integral_finset_sum_fun Finset.univ fun l _ ↦ his_kl _ l]
    simp only [dotProduct, Matrix.mulVec, gaussianStiffnessMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_const_mul]; ring
  have hI_nl : ∫ x : ℝ, Tnl x = gaussianNonlinearPotential n R r ξ := rfl
  have hsub1 : Integrable (fun x : ℝ ↦ Tkin x - Tstiff x) := hi_kin.sub hi_stiff
  rw [hpt, integral_sub hsub1 hi_nl, integral_sub hi_kin hi_stiff,
    hI_kin, hI_stiff, hI_nl, gaussianCoupledLagrangian_apply]

/-- Normal-coordinate diagonalized effective Lagrangian `(6.20)`. -/
noncomputable def gaussianNormalLagrangian {n : ℕ} (m ωSq : Fin (n + 1) → ℝ)
    (V : (Fin (n + 1) → ℝ) → ℝ) (η ηDot : Fin (n + 1) → ℝ) : ℝ :=
  (∑ k : Fin (n + 1), m k * ηDot k ^ 2) - (∑ k : Fin (n + 1), ωSq k * η k ^ 2) - V η

theorem gaussianNormalLagrangian_def {n : ℕ} (m ωSq : Fin (n + 1) → ℝ)
    (V : (Fin (n + 1) → ℝ) → ℝ) : gaussianNormalLagrangian m ωSq V = fun η ηDot ↦
    (∑ k : Fin (n + 1), m k * ηDot k ^ 2) - (∑ k : Fin (n + 1), ωSq k * η k ^ 2) - V η := by rfl

@[simp] theorem gaussianNormalLagrangian_apply {n : ℕ} (m ωSq : Fin (n + 1) → ℝ)
    (V : (Fin (n + 1) → ℝ) → ℝ) (η ηDot : Fin (n + 1) → ℝ) :
    gaussianNormalLagrangian m ωSq V η ηDot =
      (∑ k : Fin (n + 1), m k * ηDot k ^ 2) - (∑ k : Fin (n + 1), ωSq k * η k ^ 2) - V η := by
  rfl

/-- Total mechanical energy for the coupled Lagrangian `(6.19)`. -/
noncomputable def gaussianCoupledEnergy {n : ℕ}
    (M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (V : (Fin (n + 1) → ℝ) → ℝ)
    (ξ ξDot : Fin (n + 1) → ℝ) : ℝ :=
  ξDot ⬝ᵥ (M *ᵥ ξDot) + ξ ⬝ᵥ (K *ᵥ ξ) + V ξ

theorem gaussianCoupledEnergy_def {n : ℕ}
    (M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) :
    gaussianCoupledEnergy M K V = fun ξ ξDot ↦ ξDot ⬝ᵥ (M *ᵥ ξDot) + ξ ⬝ᵥ (K *ᵥ ξ) + V ξ :=
  by rfl

@[simp] theorem gaussianCoupledEnergy_apply {n : ℕ}
    (M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (V : (Fin (n + 1) → ℝ) → ℝ)
    (ξ ξDot : Fin (n + 1) → ℝ) :
    gaussianCoupledEnergy M K V ξ ξDot = ξDot ⬝ᵥ (M *ᵥ ξDot) + ξ ⬝ᵥ (K *ᵥ ξ) + V ξ := by rfl

/-- Total mechanical energy for the normal-mode Lagrangian `(6.20)`. -/
noncomputable def gaussianNormalEnergy {n : ℕ} (m ωSq : Fin (n + 1) → ℝ)
    (V : (Fin (n + 1) → ℝ) → ℝ) (η ηDot : Fin (n + 1) → ℝ) : ℝ :=
  (∑ k : Fin (n + 1), m k * ηDot k ^ 2) + (∑ k : Fin (n + 1), ωSq k * η k ^ 2) + V η

theorem gaussianNormalEnergy_def {n : ℕ} (m ωSq : Fin (n + 1) → ℝ)
    (V : (Fin (n + 1) → ℝ) → ℝ) : gaussianNormalEnergy m ωSq V = fun η ηDot ↦
    (∑ k : Fin (n + 1), m k * ηDot k ^ 2) + (∑ k : Fin (n + 1), ωSq k * η k ^ 2) + V η := by rfl

@[simp] theorem gaussianNormalEnergy_apply {n : ℕ} (m ωSq : Fin (n + 1) → ℝ)
    (V : (Fin (n + 1) → ℝ) → ℝ) (η ηDot : Fin (n + 1) → ℝ) :
    gaussianNormalEnergy m ωSq V η ηDot =
      (∑ k : Fin (n + 1), m k * ηDot k ^ 2) + (∑ k : Fin (n + 1), ωSq k * η k ^ 2) + V η := by rfl

private lemma dotProduct_mulVec_left {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    (P *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Pᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Simultaneous diagonalization `(6.19) → (6.20)`: any positive-definite mass matrix `M` and
symmetric stiffness matrix `K` admit an invertible change of coordinates `ξ = P *ᵥ η` reducing
`gaussianCoupledLagrangian M K V` to `gaussianNormalLagrangian (fun _ ↦ 1) ωSq`. -/
theorem gaussianCoupledLagrangian_diagonalize {n : ℕ}
    {M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosDef) (hK : K.IsSymm) :
    ∃ (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ωSq : Fin (n + 1) → ℝ),
      IsUnit P ∧ Pᵀ * M * P = 1 ∧ Pᵀ * K * P = Matrix.diagonal ωSq ∧
      (∀ (V : (Fin (n + 1) → ℝ) → ℝ) (η ηDot : Fin (n + 1) → ℝ),
        gaussianCoupledLagrangian M K V (P *ᵥ η) (P *ᵥ ηDot) =
          gaussianNormalLagrangian (fun _ ↦ 1) ωSq (fun u ↦ V (P *ᵥ u)) η ηDot) := by
  let S := hM.invSqrt
  have hS_symm : Sᵀ = S := hM.isSymm_invSqrt.eq
  let Kt := S * K * S
  have hKt_herm : Kt.IsHermitian := hM.isSymm_invSqrt_mul_mul_invSqrt hK
  let Uu := hKt_herm.eigenvectorUnitary
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (Uu : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self Uu
  have hU_mul' : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self Uu
  let P := S * U; let ωSq := hKt_herm.eigenvalues
  have hPM : Pᵀ * M * P = 1 := by
    calc Pᵀ * M * P = Uᵀ * (S * M * S) * U := by
          simp [P, Matrix.transpose_mul, Matrix.mul_assoc, hS_symm]
      _ = 1 := by rw [hM.invSqrt_mul_self_mul_invSqrt, Matrix.mul_one, hU_mul]
  have hPK : Pᵀ * K * P = Matrix.diagonal ωSq := by
    have hspec := hKt_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hspec
    calc Pᵀ * K * P = Uᵀ * Kt * U := by
          simp [P, Kt, Matrix.transpose_mul, Matrix.mul_assoc, hS_symm]
      _ = Matrix.diagonal ωSq := by
          simpa [U, Uu, ωSq, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec
  refine ⟨P, ωSq, hM.isUnit_invSqrt.mul ⟨⟨U, Uᵀ, hU_mul', hU_mul⟩, rfl⟩, hPM, hPK,
    fun V η ηDot ↦ ?_⟩
  have hM_eq : (P *ᵥ ηDot) ⬝ᵥ (M *ᵥ (P *ᵥ ηDot)) = ∑ k : Fin (n + 1), 1 * ηDot k ^ 2 := by
    rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPM, Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hK_eq : (P *ᵥ η) ⬝ᵥ (K *ᵥ (P *ᵥ η)) = ∑ k : Fin (n + 1), ωSq k * η k ^ 2 := by
    rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPK, dotProduct]
    simp_rw [Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [gaussianCoupledLagrangian_apply, gaussianNormalLagrangian_apply, hM_eq, hK_eq]

private lemma fderiv_eq_sum_single {n : ℕ} {V : (Fin (n + 1) → ℝ) → ℝ} (u w : Fin (n + 1) → ℝ) :
    fderiv ℝ V u w = ∑ k : Fin (n + 1), w k * fderiv ℝ V u (Pi.single k 1) := by
  have hw : w = ∑ k : Fin (n + 1), w k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul]

private lemma hasDerivAt_quadForm_update {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm)
    (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Function.update u k w ⬝ᵥ (A *ᵥ Function.update u k w))
      (2 * (A *ᵥ Function.update u k v) k) v := by
  let u₀ := Function.update u k 0; let e : Fin (n + 1) → ℝ := Pi.single k 1
  have hu : ∀ w : ℝ, Function.update u k w = u₀ + w • e := fun w ↦ by
    ext j; by_cases hj : j = k <;> simp [u₀, e, hj]
  have hsym : u₀ ⬝ᵥ (A *ᵥ e) = e ⬝ᵥ (A *ᵥ u₀) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  rw [show (fun w : ℝ ↦ Function.update u k w ⬝ᵥ (A *ᵥ Function.update u k w)) =
      fun w : ℝ ↦ (e ⬝ᵥ (A *ᵥ e)) * w ^ 2 + (2 * (e ⬝ᵥ (A *ᵥ u₀))) * w + u₀ ⬝ᵥ (A *ᵥ u₀) from
    funext fun w ↦ by rw [hu w]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]; ring]
  refine ((((hasDerivAt_pow 2 v).const_mul (e ⬝ᵥ (A *ᵥ e))).add
    ((hasDerivAt_id v).const_mul (2 * (e ⬝ᵥ (A *ᵥ u₀))))).add_const _).congr_deriv ?_
  have hdot_e : ∀ x : Fin (n + 1) → ℝ, e ⬝ᵥ x = x k := fun x ↦ by simp [e]
  rw [hu v, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hdot_e, hdot_e]; ring

private lemma hasDerivAt_comp_update {n : ℕ} {V : (Fin (n + 1) → ℝ) → ℝ}
    (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (v : ℝ)
    (hV : DifferentiableAt ℝ V (Function.update u k v)) :
    HasDerivAt (fun w : ℝ ↦ V (Function.update u k w))
      (fderiv ℝ V (Function.update u k v) (Pi.single k 1)) v := by
  let g : ℝ → Fin (n + 1) → ℝ := fun w ↦ Function.update u k w
  have hg : HasDerivAt g (Pi.single k 1) v := by
    rw [hasDerivAt_pi]; intro j
    by_cases hj : j = k
    · subst hj
      rw [show (fun w : ℝ ↦ g w j) = id from funext fun w ↦ by simp [g], Pi.single_eq_same]
      exact hasDerivAt_id v
    · simpa [g, hj] using hasDerivAt_const v (u j)
  exact hV.hasFDerivAt.comp_hasDerivAt (f := g) v hg

/-- Variational Euler–Lagrange equation for the normal-mode Lagrangian `(6.20)`. -/
theorem eulerLagrange1D_gaussianNormalLagrangian {n : ℕ} (m ωSq : Fin (n + 1) → ℝ)
    {V : (Fin (n + 1) → ℝ) → ℝ} {η : ℝ → Fin (n + 1) → ℝ} {t : ℝ}
    (hη : ∀ j, ContDiffAt ℝ 2 (fun s ↦ η s j) t)
    (hV : DifferentiableAt ℝ V (η t)) (k : Fin (n + 1)) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ gaussianNormalLagrangian m ωSq V
          (Function.update (η s) k q)
          (Function.update (fun j ↦ deriv (fun u ↦ η u j) s) k v))
        (fun s ↦ η s k) t =
      2 * m k * deriv (deriv (fun s ↦ η s k)) t + 2 * ωSq k * η t k +
        fderiv ℝ V (η t) (Pi.single k 1) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun (v, q, s) ↦ gaussianNormalLagrangian m ωSq V
    (Function.update (η s) k q) (Function.update (fun j ↦ deriv (fun u ↦ η u j) s) k v)
  have hvel : ∀ s : ℝ, TauCeti.lagrangianVelDeriv L (deriv (fun u ↦ η u k) s) (η s k) s =
      2 * m k * deriv (fun u ↦ η u k) s := fun s ↦ by
    rw [TauCeti.lagrangianVelDeriv_def, show (fun w : ℝ ↦ L (w, η s k, s)) = fun w : ℝ ↦
        m k * w ^ 2 + (∑ j ∈ Finset.univ.erase k, m j * deriv (fun u ↦ η u j) s ^ 2 -
          ∑ j : Fin (n + 1), ωSq j * η s j ^ 2 - V (η s)) from funext fun w ↦ by
      simp only [L, gaussianNormalLagrangian_apply, Function.update_eq_self]
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ m j * Function.update (fun j ↦ deriv (fun u ↦ η u j) s) k w j ^ 2)
        (Finset.mem_univ k), Function.update_self, Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      ring]
    exact (((hasDerivAt_pow 2 _).const_mul (m k)).add_const _).congr_deriv (by ring) |>.deriv
  have hmom : HasDerivAt (TauCeti.lagrangianMomentum L (fun s ↦ η s k))
      (2 * m k * deriv (deriv (fun s ↦ η s k)) t) t := by
    rw [show TauCeti.lagrangianMomentum L (fun s ↦ η s k) =
        fun s ↦ 2 * m k * deriv (fun u ↦ η u k) s from
      funext fun s ↦ by rw [TauCeti.lagrangianMomentum_def, hvel s]]
    exact (differentiableAt_deriv_of_contDiffAt (hη k)).hasDerivAt.const_mul (2 * m k)
  have hpos : TauCeti.lagrangianPosDeriv L (deriv (fun u ↦ η u k) t) (η t k) t =
      -2 * ωSq k * η t k - fderiv ℝ V (η t) (Pi.single k 1) := by
    let C : ℝ := (∑ j : Fin (n + 1), m j * deriv (fun u ↦ η u j) t ^ 2) -
      ∑ j ∈ Finset.univ.erase k, ωSq j * η t j ^ 2
    have hsum : ∀ q : ℝ, ∑ j : Fin (n + 1), ωSq j * Function.update (η t) k q j ^ 2 =
        ωSq k * q ^ 2 + ∑ j ∈ Finset.univ.erase k, ωSq j * η t j ^ 2 := fun q ↦ by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ ωSq j * Function.update (η t) k q j ^ 2) (Finset.mem_univ k),
        Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [TauCeti.lagrangianPosDeriv_def, show (fun q : ℝ ↦ L (deriv (fun u ↦ η u k) t, q, t)) =
        fun q : ℝ ↦ -(ωSq k * q ^ 2) - V (Function.update (η t) k q) + C from funext fun q ↦ by
      simp only [L, C, gaussianNormalLagrangian_apply, Function.update_eq_self, hsum q]; ring]
    have hVq := hasDerivAt_comp_update (η t) k (η t k) (by simpa [Function.update_eq_self] using hV)
    have hq1 := (((hasDerivAt_pow 2 (η t k)).const_mul (ωSq k)).neg.sub hVq).add_const C
    rw [Function.update_eq_self] at hq1
    exact (hq1.congr_deriv (by ring)).deriv
  rw [TauCeti.eulerLagrange1D_def, hmom.deriv, hpos]; ring

/-- Energy conservation along solutions of the normal-mode Euler–Lagrange equations `(6.20)`. -/
theorem hasDerivAt_gaussianNormalEnergy_zero {n : ℕ} (m ωSq : Fin (n + 1) → ℝ)
    {V : (Fin (n + 1) → ℝ) → ℝ} {η : ℝ → Fin (n + 1) → ℝ} {t : ℝ}
    (hη : ∀ j, ContDiffAt ℝ 2 (fun s ↦ η s j) t) (hV : DifferentiableAt ℝ V (η t))
    (heom : ∀ k, 2 * m k * deriv (deriv (fun s ↦ η s k)) t + 2 * ωSq k * η t k +
      fderiv ℝ V (η t) (Pi.single k 1) = 0) :
    HasDerivAt (fun s ↦ gaussianNormalEnergy m ωSq V (η s) (fun j ↦ deriv (fun u ↦ η u j) s))
      0 t := by
  have hd_η : HasDerivAt η (fun j ↦ deriv (fun u ↦ η u j) t) t :=
    hasDerivAt_pi.mpr fun j ↦ ((hη j).differentiableAt (by decide)).hasDerivAt
  have hd_kin : HasDerivAt (fun s ↦ ∑ k : Fin (n + 1), m k * deriv (fun u ↦ η u k) s ^ 2)
      (∑ k : Fin (n + 1), deriv (fun u ↦ η u k) t * (2 * m k * deriv (deriv (fun s ↦ η s k)) t))
      t :=
    HasDerivAt.fun_sum fun k _ ↦ by
      convert (((differentiableAt_deriv_of_contDiffAt (hη k)).hasDerivAt.pow 2).const_mul
        (m k)) using 1; ring
  have hd_pot : HasDerivAt (fun s ↦ ∑ k : Fin (n + 1), ωSq k * η s k ^ 2)
      (∑ k : Fin (n + 1), deriv (fun u ↦ η u k) t * (2 * ωSq k * η t k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ by
      convert (((hη k).differentiableAt (by decide)).hasDerivAt.pow 2).const_mul (ωSq k) using 1
      ring
  refine ((hd_kin.add hd_pot).add (hV.hasFDerivAt.comp_hasDerivAt t hd_η)).congr_deriv ?_
  rw [fderiv_eq_sum_single (η t), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [← mul_add, ← mul_add, heom k, mul_zero]

/-- Variational Euler–Lagrange equation for the coupled Lagrangian `(6.19)`. -/
theorem eulerLagrange1D_gaussianCoupledLagrangian {n : ℕ}
    {M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    {V : (Fin (n + 1) → ℝ) → ℝ} {ξ : ℝ → Fin (n + 1) → ℝ} {t : ℝ}
    (hξ : ∀ j, ContDiffAt ℝ 2 (fun s ↦ ξ s j) t)
    (hV : DifferentiableAt ℝ V (ξ t)) (k : Fin (n + 1)) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ gaussianCoupledLagrangian M K V
          (Function.update (ξ s) k q)
          (Function.update (fun j ↦ deriv (fun u ↦ ξ u j) s) k v))
        (fun s ↦ ξ s k) t =
      2 * (M *ᵥ fun j ↦ deriv (deriv (fun s ↦ ξ s j)) t) k + 2 * (K *ᵥ ξ t) k +
        fderiv ℝ V (ξ t) (Pi.single k 1) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun (v, q, s) ↦ gaussianCoupledLagrangian M K V
    (Function.update (ξ s) k q) (Function.update (fun j ↦ deriv (fun u ↦ ξ u j) s) k v)
  have hvel : ∀ s : ℝ, TauCeti.lagrangianVelDeriv L (deriv (fun u ↦ ξ u k) s) (ξ s k) s =
      2 * (M *ᵥ fun j ↦ deriv (fun u ↦ ξ u j) s) k := fun s ↦ by
    rw [TauCeti.lagrangianVelDeriv_def]
    have hd := (hasDerivAt_quadForm_update hM (fun j ↦ deriv (fun u ↦ ξ u j) s) k
      (deriv (fun u ↦ ξ u k) s)).sub_const (ξ s ⬝ᵥ (K *ᵥ ξ s) + V (ξ s))
    rw [show (fun w : ℝ ↦ L (w, ξ s k, s)) = fun w : ℝ ↦
        Function.update (fun j ↦ deriv (fun u ↦ ξ u j) s) k w ⬝ᵥ
          (M *ᵥ Function.update (fun j ↦ deriv (fun u ↦ ξ u j) s) k w) -
        (ξ s ⬝ᵥ (K *ᵥ ξ s) + V (ξ s)) from funext fun w ↦ by
      simp only [L, gaussianCoupledLagrangian_apply, Function.update_eq_self]; ring,
      hd.deriv, Function.update_eq_self]
  have hmom : HasDerivAt (TauCeti.lagrangianMomentum L (fun s ↦ ξ s k))
      (2 * (M *ᵥ fun j ↦ deriv (deriv (fun s ↦ ξ s j)) t) k) t := by
    rw [show TauCeti.lagrangianMomentum L (fun s ↦ ξ s k) =
        fun s ↦ 2 * ∑ j : Fin (n + 1), M k j * deriv (fun u ↦ ξ u j) s from
      funext fun s ↦ by
        rw [TauCeti.lagrangianMomentum_def, hvel s]
        simp [Matrix.mulVec, dotProduct]]
    simpa [Matrix.mulVec, dotProduct] using (HasDerivAt.fun_sum fun j _ ↦
      (differentiableAt_deriv_of_contDiffAt (hξ j)).hasDerivAt.const_mul (M k j)).const_mul 2
  have hpos : TauCeti.lagrangianPosDeriv L (deriv (fun u ↦ ξ u k) t) (ξ t k) t =
      -(2 * (K *ᵥ ξ t) k) - fderiv ℝ V (ξ t) (Pi.single k 1) := by
    rw [TauCeti.lagrangianPosDeriv_def]
    have hKq := hasDerivAt_quadForm_update hK (ξ t) k (ξ t k)
    have hVq := hasDerivAt_comp_update (ξ t) k (ξ t k) (by simpa [Function.update_eq_self] using hV)
    rw [Function.update_eq_self] at hKq hVq
    exact (((hasDerivAt_const (ξ t k) _).sub hKq).sub hVq).congr_deriv (by ring) |>.deriv
  rw [TauCeti.eulerLagrange1D_def, hmom.deriv, hpos]; ring

/-- Energy conservation along solutions of the coupled Euler–Lagrange equations `(6.19)`. -/
theorem hasDerivAt_gaussianCoupledEnergy_zero {n : ℕ}
    {M K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    {V : (Fin (n + 1) → ℝ) → ℝ} {ξ : ℝ → Fin (n + 1) → ℝ} {t : ℝ}
    (hξ : ∀ j, ContDiffAt ℝ 2 (fun s ↦ ξ s j) t) (hV : DifferentiableAt ℝ V (ξ t))
    (heom : ∀ k, 2 * (M *ᵥ fun j ↦ deriv (deriv (fun s ↦ ξ s j)) t) k + 2 * (K *ᵥ ξ t) k +
      fderiv ℝ V (ξ t) (Pi.single k 1) = 0) :
    HasDerivAt (fun s ↦ gaussianCoupledEnergy M K V (ξ s) (fun j ↦ deriv (fun u ↦ ξ u j) s))
      0 t := by
  let ξ' : Fin (n + 1) → ℝ := fun j ↦ deriv (fun u ↦ ξ u j) t
  let ξ'' : Fin (n + 1) → ℝ := fun j ↦ deriv (deriv (fun s ↦ ξ s j)) t
  have hd_ξ : HasDerivAt ξ ξ' t :=
    hasDerivAt_pi.mpr fun j ↦ ((hξ j).differentiableAt (by decide)).hasDerivAt
  have hd_quad : ∀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm)
      {u : ℝ → Fin (n + 1) → ℝ} {u' : Fin (n + 1) → ℝ},
      (∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t) →
      HasDerivAt (fun s ↦ u s ⬝ᵥ (A *ᵥ u s)) (2 * (u' ⬝ᵥ (A *ᵥ u t))) t := by
    intro A hA u u' hdu
    rw [show (fun s ↦ u s ⬝ᵥ (A *ᵥ u s)) = fun s ↦
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j * (u s i * u s j) from funext fun s ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    have hd : HasDerivAt (fun s ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          A i j * (u s i * u s j))
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          A i j * (u' i * u t j + u t i * u' j)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hdu i).mul (hdu j)).const_mul (A i j)
    refine hd.congr_deriv ?_
    have hsym : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j * (u t i * u' j) =
        u' ⬝ᵥ (A *ᵥ u t) := by
      rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [show A i j = A j i by simpa using congrArg (fun M ↦ M i j) hA.eq.symm]; ring
    have h1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j * (u' i * u t j) =
        u' ⬝ᵥ (A *ᵥ u t) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [mul_add, Finset.sum_add_distrib]; rw [h1, hsym]; ring
  have hd_M := hd_quad hM fun j ↦ (differentiableAt_deriv_of_contDiffAt (hξ j)).hasDerivAt
  have hd_K := hd_quad hK fun j ↦ ((hξ j).differentiableAt (by decide)).hasDerivAt
  refine ((hd_M.add hd_K).add (hV.hasFDerivAt.comp_hasDerivAt t hd_ξ)).congr_deriv ?_
  have hMsym : ξ'' ⬝ᵥ (M *ᵥ ξ') = ξ' ⬝ᵥ (M *ᵥ ξ'') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [fderiv_eq_sum_single (ξ t), hMsym]
  change 2 * (ξ' ⬝ᵥ (M *ᵥ ξ'')) + 2 * (ξ' ⬝ᵥ (K *ᵥ ξ t)) +
      ∑ k : Fin (n + 1), ξ' k * fderiv ℝ V (ξ t) (Pi.single k 1) = 0
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ ↦ by linear_combination ξ' k * heom k

end Papers.arxiv_2305_00497
