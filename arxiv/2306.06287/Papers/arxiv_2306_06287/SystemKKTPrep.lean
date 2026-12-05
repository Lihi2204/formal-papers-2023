module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.SystemMFC
public import Papers.arxiv_2306_06287.ScalarKKT

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Species MFC KKT Lagrangian, `(SBPI)` Definitions, and Directional Calculus (§2.3)

Saddle-point Lagrangian `systemKKTLagrangian`, Gauss–Green integration by parts
(`systemKKTLagrangian_ibp`), forward-backward reaction-diffusion Hamilton–Jacobi system
(`IsSystemMFCSBPI`), directional Gâteaux stationarity (`IsSystemKKTCriticalPoint`), and
directional derivative identities for `arXiv:2306.06287v1`, under standard Lean axioms.

## Source correspondence

* `arXiv:2306.06287v1`, Section 2.3 (`vmfcKKT`, `(SBPI)`) and Appendix
  (`Proof of Proposition vmfcKKT`).
* Main declarations: `systemKKTLagrangian`, `systemKKTLagrangian_ibp`, `IsSystemMFCSBPI`,
  `IsSystemKKTCriticalPoint`, `hasDerivAt_sys_lagrangian_m`, `hasDerivAt_sys_lagrangian_s`,
  `hasDerivAt_sys_lagrangian_phi`, and `hasDerivAt_sys_lagrangian_eta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Multi-Species KKT Lagrangian, Integration by Parts, and `(SBPI)` Definitions -/

section LagrangianAndIBP

section
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (Γ : Matrix (Fin M) (Fin R) ℝ)
  (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (T β : ℝ) (ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρT φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

omit φ in
/-- Saddle-point Lagrangian for the multi-species reaction-diffusion MFC optimization problem. -/
def systemKKTLagrangian (ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    ((1 / 2 : ℝ) * ∑ i : Fin M, ‖m i t x‖ ^ 2 / V₁ i (ρ i t x) +
      (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun k ↦ ρ k t x) +
      ∑ i : Fin M, φ i t x * (deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
        ∑ p : Fin R, Γ i p * s p t x))) +
  (∫ t in (0 : ℝ)..T,
    ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ i t)
      (fun i ↦ gradient (varE i (ρ i t))) (fun i ↦ varE i (ρ i t)) -
      F_pot (fun i ↦ ρ i t))) +
  G_term ρT + β * ∑ i : Fin M, (E_ener i (ρT i) - E_ener i (ρ₀ i))

omit φ in
/-- Definitional unfolding of `systemKKTLagrangian`. -/
theorem systemKKTLagrangian_def (ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ρT φ =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((1 / 2 : ℝ) * ∑ i : Fin M, ‖m i t x‖ ^ 2 / V₁ i (ρ i t x) +
          (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun k ↦ ρ k t x) +
          ∑ i : Fin M, φ i t x * (deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
            ∑ p : Fin R, Γ i p * s p t x))) +
      (∫ t in (0 : ℝ)..T,
        ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ i t)
          (fun i ↦ gradient (varE i (ρ i t))) (fun i ↦ varE i (ρ i t)) -
          F_pot (fun i ↦ ρ i t))) +
      G_term ρT + β * ∑ i : Fin M, (E_ener i (ρT i) - E_ener i (ρ₀ i)) := by rfl

omit φ in
/-- Evaluation formula for `systemKKTLagrangian`. -/
@[simp, grind =] theorem systemKKTLagrangian_apply (ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ρT φ =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((1 / 2 : ℝ) * ∑ i : Fin M, ‖m i t x‖ ^ 2 / V₁ i (ρ i t x) +
          (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun k ↦ ρ k t x) +
          ∑ i : Fin M, φ i t x * (deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
            ∑ p : Fin R, Γ i p * s p t x))) +
      (∫ t in (0 : ℝ)..T,
        ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ i t)
          (fun i ↦ gradient (varE i (ρ i t))) (fun i ↦ varE i (ρ i t)) -
          F_pot (fun i ↦ ρ i t))) +
      G_term ρT + β * ∑ i : Fin M, (E_ener i (ρT i) - E_ener i (ρ₀ i)) := by rfl
end

/-- Multi-species integration-by-parts identity for the constraint multiplier pairing in
`systemKKTLagrangian` under homogeneous Neumann boundary conditions and initial/terminal values. -/
theorem systemKKTLagrangian_ibp {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {Γ : Matrix (Fin M) (Fin R) ℝ} {T : ℝ} (hT : 0 < T)
    {ρ₀ ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ p : Fin R, ContDiff ℝ 1 (Function.uncurry (s p)))
    (hφ : ∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hbc : ∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0)
    (hinit : ∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x)
    (hterm : ∀ i : Fin M, ∀ x ∈ Ω, ρ i T x = ρT i x) :
    (∑ i : Fin M, ∫ t in (0 : ℝ)..T, ∫ x in Ω,
      φ i t x * (deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
        ∑ p : Fin R, Γ i p * s p t x)) =
      ∑ i : Fin M, ((∫ x in Ω, (φ i T x * ρT i x - φ i 0 x * ρ₀ i x)) -
        ∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (deriv (fun u ↦ φ i u x) t * ρ i t x + ⟪m i t x, gradient (φ i t) x⟫_ℝ +
            (∑ p : Fin R, Γ i p * s p t x) * φ i t x)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let s_eff : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ ∑ p : Fin R, Γ i p * s p t x
  have hs_eff : ContDiff ℝ 1 (Function.uncurry s_eff) :=
    ContDiff.sum fun p _ ↦ contDiff_const.mul (hs p)
  exact scalarKKTLagrangian_ibp hΩm hΩb hD hT (hρ i) (hm i) hs_eff (hφ i)
    (hbc i) (hinit i) (hterm i)

section SBPIDefs
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (Γ : Matrix (Fin M) (Fin R) ℝ) (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (T β : ℝ) (ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (varG varFI : Fin M → (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Forward-backward coupled reaction-diffusion Hamilton–Jacobi system `(SBPI)` for the
multi-species reaction-diffusion mean field control problem. -/
def IsSystemMFCSBPI : Prop :=
  (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m i t x = V₁ i (ρ i t x) • gradient (φ i t) x) ∧
  (∀ p : Fin R, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
    s p t x = V₂ p (fun k ↦ ρ k t x) * ∑ j : Fin M, Γ j p * φ j t x) ∧
  (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
    ⟪V₁ i (ρ i t x) • gradient (φ i t) x, D.outwardNormal x⟫_ℝ = 0) ∧
  (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
    deriv (fun u ↦ ρ i u x) t +
      fderivDivergence (fun y ↦ V₁ i (ρ i t y) • gradient (φ i t) y) x -
      ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin M, Γ j p * φ j t x = 0) ∧
  (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
    deriv (fun u ↦ φ i u x) t +
      (1 / 2 : ℝ) * ‖gradient (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) +
      (1 / 2 : ℝ) * (∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
        fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1)) +
      varFI i (fun k ↦ ρ k t) x = 0) ∧
  (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x) ∧
  (∀ i : Fin M, ∀ x ∈ Ω, φ i T x = - (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x))

/-- Definitional unfolding of `IsSystemMFCSBPI`. -/
theorem isSystemMFCSBPI_def :
    IsSystemMFCSBPI Ω D Γ V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s =
      ((∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m i t x = V₁ i (ρ i t x) • gradient (φ i t) x) ∧
      (∀ p : Fin R, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        s p t x = V₂ p (fun k ↦ ρ k t x) * ∑ j : Fin M, Γ j p * φ j t x) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
        ⟪V₁ i (ρ i t x) • gradient (φ i t) x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ ρ i u x) t +
          fderivDivergence (fun y ↦ V₁ i (ρ i t y) • gradient (φ i t) y) x -
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin M, Γ j p * φ j t x = 0) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ φ i u x) t +
          (1 / 2 : ℝ) * ‖gradient (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) +
          (1 / 2 : ℝ) * (∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
            fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1)) +
          varFI i (fun k ↦ ρ k t) x = 0) ∧
      (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x) ∧
      (∀ i : Fin M, ∀ x ∈ Ω,
        φ i T x = - (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x))) := by rfl

/-- Characterization of `IsSystemMFCSBPI`. -/
@[simp, grind =] theorem isSystemMFCSBPI_iff :
    IsSystemMFCSBPI Ω D Γ V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s ↔
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m i t x = V₁ i (ρ i t x) • gradient (φ i t) x) ∧
      (∀ p : Fin R, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        s p t x = V₂ p (fun k ↦ ρ k t x) * ∑ j : Fin M, Γ j p * φ j t x) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
        ⟪V₁ i (ρ i t x) • gradient (φ i t) x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ ρ i u x) t +
          fderivDivergence (fun y ↦ V₁ i (ρ i t y) • gradient (φ i t) y) x -
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin M, Γ j p * φ j t x = 0) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ φ i u x) t +
          (1 / 2 : ℝ) * ‖gradient (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) +
          (1 / 2 : ℝ) * (∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
            fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1)) +
          varFI i (fun k ↦ ρ k t) x = 0) ∧
      (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x) ∧
      (∀ i : Fin M, ∀ x ∈ Ω,
        φ i T x = - (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x)) := by rfl
end SBPIDefs

section CriticalPointDefs
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (Γ : Matrix (Fin M) (Fin R) ℝ) (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (T β : ℝ) (ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Directional Gâteaux critical-point stationarity of `systemKKTLagrangian` at
`(ρ, m, s, ρT, φ)` across all smooth admissible perturbations `(δm, δs, δρ, δφ, δρT)`. -/
def IsSystemKKTCriticalPoint : Prop :=
  (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x) ∧
  (∀ i : Fin M, ∀ x ∈ Ω, ρ i T x = ρT i x) ∧
  (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
  (∀ i : Fin M, ∀ δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    ContDiff ℝ ∞ (Function.uncurry δm) →
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0) →
    HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
      (Function.update m i (fun t x ↦ m i t x + ε • δm t x)) s ρT φ) 0 0) ∧
  (∀ p : Fin R, ∀ δs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ (Function.uncurry δs) →
    HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
      m (Function.update s p (fun t x ↦ s p t x + ε * δs t x)) ρT φ) 0 0) ∧
  (∀ i : Fin M, ∀ δρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ (Function.uncurry δρ) →
    (∃ K_t : Set ℝ, IsCompact K_t ∧ K_t ⊆ Ioo 0 T ∧ ∀ t x, t ∉ K_t → δρ t x = 0) →
    (∃ K_x : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K_x ∧ K_x ⊆ Ω ∧ ∀ t x, x ∉ K_x → δρ t x = 0) →
    HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
      (Function.update ρ i (fun t x ↦ ρ i t x + ε * δρ t x)) m s ρT φ) 0 0) ∧
  (∀ i : Fin M, ∀ δφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ (Function.uncurry δφ) →
    HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
      m s ρT (Function.update φ i (fun t x ↦ φ i t x + ε * δφ t x))) 0 0) ∧
  (∀ i : Fin M, ∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
    HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
      (Function.update ρ i (fun t x ↦ ρ i t x + (ε * (t / T)) * δρT x)) m s
      (Function.update ρT i (fun x ↦ ρT i x + ε * δρT x)) φ) 0 0)

/-- Definitional unfolding of `IsSystemKKTCriticalPoint`. -/
theorem isSystemKKTCriticalPoint_def :
    IsSystemKKTCriticalPoint Ω D Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ρT φ =
      ((∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x) ∧
      (∀ i : Fin M, ∀ x ∈ Ω, ρ i T x = ρT i x) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ i : Fin M, ∀ δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ ∞ (Function.uncurry δm) →
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0) →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
          (Function.update m i (fun t x ↦ m i t x + ε • δm t x)) s ρT φ) 0 0) ∧
      (∀ p : Fin R, ∀ δs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δs) →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
          m (Function.update s p (fun t x ↦ s p t x + ε * δs t x)) ρT φ) 0 0) ∧
      (∀ i : Fin M, ∀ δρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δρ) →
        (∃ K_t : Set ℝ, IsCompact K_t ∧ K_t ⊆ Ioo 0 T ∧ ∀ t x, t ∉ K_t → δρ t x = 0) →
        (∃ K_x : Set (EuclideanSpace ℝ (Fin d)),
          IsCompact K_x ∧ K_x ⊆ Ω ∧ ∀ t x, x ∉ K_x → δρ t x = 0) →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
          (Function.update ρ i (fun t x ↦ ρ i t x + ε * δρ t x)) m s ρT φ) 0 0) ∧
      (∀ i : Fin M, ∀ δφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δφ) →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
          m s ρT (Function.update φ i (fun t x ↦ φ i t x + ε * δφ t x))) 0 0) ∧
      (∀ i : Fin M, ∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
          (Function.update ρ i (fun t x ↦ ρ i t x + (ε * (t / T)) * δρT x)) m s
          (Function.update ρT i (fun x ↦ ρT i x + ε * δρT x)) φ) 0 0)) := by rfl

/-- Characterization of `IsSystemKKTCriticalPoint`. -/
@[simp, grind =] theorem isSystemKKTCriticalPoint_iff :
    IsSystemKKTCriticalPoint Ω D Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ρT φ ↔
      (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x) ∧
      (∀ i : Fin M, ∀ x ∈ Ω, ρ i T x = ρT i x) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ i : Fin M, ∀ δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ ∞ (Function.uncurry δm) →
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0) →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
          (Function.update m i (fun t x ↦ m i t x + ε • δm t x)) s ρT φ) 0 0) ∧
      (∀ p : Fin R, ∀ δs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δs) →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
          m (Function.update s p (fun t x ↦ s p t x + ε * δs t x)) ρT φ) 0 0) ∧
      (∀ i : Fin M, ∀ δρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δρ) →
        (∃ K_t : Set ℝ, IsCompact K_t ∧ K_t ⊆ Ioo 0 T ∧ ∀ t x, t ∉ K_t → δρ t x = 0) →
        (∃ K_x : Set (EuclideanSpace ℝ (Fin d)),
          IsCompact K_x ∧ K_x ⊆ Ω ∧ ∀ t x, x ∉ K_x → δρ t x = 0) →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
          (Function.update ρ i (fun t x ↦ ρ i t x + ε * δρ t x)) m s ρT φ) 0 0) ∧
      (∀ i : Fin M, ∀ δφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δφ) →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
          m s ρT (Function.update φ i (fun t x ↦ φ i t x + ε * δφ t x))) 0 0) ∧
      (∀ i : Fin M, ∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
        HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
          (Function.update ρ i (fun t x ↦ ρ i t x + (ε * (t / T)) * δρT x)) m s
          (Function.update ρT i (fun x ↦ ρT i x + ε * δρT x)) φ) 0 0) := by rfl
end CriticalPointDefs

end LagrangianAndIBP

/-! ### 2. Multi-Species Directional Gâteaux Calculus -/

section SystemKKTVariational

theorem intervalIntegral_sum_syskkt {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  suffices IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hkt ih =>
    obtain ⟨hti, hteq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfk := hf k (Finset.mem_insert_self k t)
    refine ⟨(hfk.add hti).congr (fun _ _ ↦ by simp [Finset.sum_insert hkt]), ?_⟩
    simp only [Finset.sum_insert hkt]; rw [intervalIntegral.integral_add hfk hti, hteq]

private lemma pi_update_eq_add_smul {M : ℕ} (v : Fin M → ℝ) (i : Fin M) (δ : ℝ) :
    Function.update v i (v i + δ) = v + δ • Pi.single i 1 := by
  ext k; by_cases hk : k = i <;> simp [hk]

private lemma pos_radius_V2_one {d M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 < T)
    {ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ k : Fin M, Continuous (Function.uncurry (ρ k)))
    (hη : Continuous (Function.uncurry η))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, ∀ k : Fin M, 0 < ρ k t x)
    {V : (Fin M → ℝ) → ℝ} (hV : ContinuousOn V (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    (hVpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < V (fun k ↦ ρ k t x)) (i : Fin M) :
    ∃ r > 0, ∀ ε ∈ Icc (-r) r, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k : Fin M, 0 < Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x) k) ∧
      0 < V (Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x)) := by
  classical
  rcases (closure Ω).eq_empty_or_nonempty with hcl_empty | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ hx ↦ False.elim (by simp [hcl_empty] at hx)⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hKc : IsCompact K := isCompact_Icc.prod hΩb.isCompact_closure
  have hKne : K.Nonempty := ⟨(0, x₀), left_mem_Icc.mpr hT.le, hx₀⟩
  have hmin_ex : ∀ k : Fin M, ∃ p₀ ∈ K, IsMinOn (Function.uncurry (ρ k)) K p₀ := fun k ↦
    hKc.exists_isMinOn hKne (hρ k).continuousOn
  have hmax_ex : ∀ k : Fin M, ∃ p₁ ∈ K, IsMaxOn (Function.uncurry (ρ k)) K p₁ := fun k ↦
    hKc.exists_isMaxOn hKne (hρ k).continuousOn
  let a : Fin M → ℝ := fun k ↦
    let p₀ := Classical.choose (hmin_ex k)
    ρ k p₀.1 p₀.2 / 2
  let b : Fin M → ℝ := fun k ↦
    let p₁ := Classical.choose (hmax_ex k)
    ρ k p₁.1 p₁.2 + a k
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by
    obtain ⟨hp₀, _⟩ := Classical.choose_spec (hmin_ex k)
    exact half_pos (hpos _ hp₀.1 _ hp₀.2 k)
  have hlo : ∀ k t x, t ∈ Icc 0 T → x ∈ closure Ω → 2 * a k ≤ ρ k t x := fun k t x ht hx ↦ by
    obtain ⟨_, hm⟩ := Classical.choose_spec (hmin_ex k)
    have hle := hm (show (t, x) ∈ K from ⟨ht, hx⟩)
    change ρ k _ _ ≤ ρ k t x at hle; dsimp only [a]; linarith
  have hhi : ∀ k t x, t ∈ Icc 0 T → x ∈ closure Ω → ρ k t x ≤ b k - a k := fun k t x ht hx ↦ by
    obtain ⟨_, hM⟩ := Classical.choose_spec (hmax_ex k)
    have hle := hM (show (t, x) ∈ K from ⟨ht, hx⟩)
    change ρ k t x ≤ ρ k _ _ at hle; dsimp only [b]; linarith
  let B : Set (Fin M → ℝ) := Set.pi univ fun k ↦ Icc (a k) (b k)
  have hBc : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBU : B ⊆ Set.pi univ fun _ : Fin M ↦ Ioi 0 := fun u hu k _ ↦
    lt_of_lt_of_le (ha_pos k) (Set.mem_pi.mp hu k (mem_univ _)).1
  have hVunif := hBc.uniformContinuousOn_of_continuous (hV.mono hBU)
  have hVK : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V (fun k ↦ ρ k p.1 p.2)) K :=
    hV.comp (continuous_pi hρ).continuousOn fun ⟨t, x⟩ ⟨ht, hx⟩ k _ ↦ hpos t ht x hx k
  obtain ⟨p₂, hp₂, hVmin⟩ := hKc.exists_isMinOn hKne hVK
  have hmV_pos : 0 < V (fun k ↦ ρ k p₂.1 p₂.2) := hVpos p₂.1 hp₂.1 p₂.2 hp₂.2
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp hVunif (V (fun k ↦ ρ k p₂.1 p₂.2) / 2) (half_pos hmV_pos)
  obtain ⟨Mη, hMη⟩ := hKc.exists_bound_of_continuousOn hη.continuousOn
  have hMη_nn : 0 ≤ Mη := (abs_nonneg _).trans (hMη (0, x₀) ⟨left_mem_Icc.mpr hT.le, hx₀⟩)
  have hai : 0 < a i := ha_pos i
  let r : ℝ := min (a i / (Mη + 1)) (δ / (2 * (Mη + 1)))
  refine ⟨r, lt_min (div_pos hai (by linarith)) (div_pos hδ_pos (by linarith)),
    fun ε hε t ht x hx ↦ ?_⟩
  have hpert1 : |ε * η t x| ≤ a i := by
    rw [abs_mul]
    calc |ε| * |η t x| ≤ (a i / (Mη + 1)) * Mη :=
          mul_le_mul ((abs_le.mpr hε).trans (min_le_left _ _)) (hMη (t, x) ⟨ht, hx⟩)
            (abs_nonneg _) (div_pos hai (by linarith)).le
      _ ≤ a i := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [hai, hMη_nn]
  have hpert2 : |ε * η t x| < δ := by
    rw [abs_mul]
    calc |ε| * |η t x| ≤ (δ / (2 * (Mη + 1))) * Mη :=
          mul_le_mul ((abs_le.mpr hε).trans (min_le_right _ _)) (hMη (t, x) ⟨ht, hx⟩)
            (abs_nonneg _) (div_pos hδ_pos (by linarith)).le
      _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith [hδ_pos, hMη_nn]
  have hB1 : (fun k ↦ ρ k t x) ∈ B := Set.mem_pi.mpr fun k _ ↦
    ⟨by linarith [hlo k t x ht hx, ha_pos k], by linarith [hhi k t x ht hx, ha_pos k]⟩
  have hB2 : Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x) ∈ B := by
    refine Set.mem_pi.mpr fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]
      exact ⟨by linarith [(abs_le.mp hpert1).1, hlo k t x ht hx],
        by linarith [(abs_le.mp hpert1).2, hhi k t x ht hx]⟩
    · simp only [Function.update_of_ne hk]; exact Set.mem_pi.mp hB1 k (mem_univ _)
  have hdist : dist (Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x))
      (fun k ↦ ρ k t x) < δ := by
    rw [dist_pi_lt_iff hδ_pos]; intro k
    by_cases hk : k = i
    · subst hk; simpa [Real.dist_eq] using hpert2
    · simpa [hk, dist_self] using hδ_pos
  have hVd := hδ _ hB2 _ hB1 hdist
  rw [Real.dist_eq, abs_lt] at hVd
  have hVm : V (fun k ↦ ρ k p₂.1 p₂.2) ≤ V (fun k ↦ ρ k t x) :=
    hVmin (show (t, x) ∈ K from ⟨ht, hx⟩)
  exact ⟨fun k ↦ hBU hB2 k (mem_univ _), by linarith⟩

private lemma contDiffOn_pos_radius_sys {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 < T)
    {ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ k : Fin M, Continuous (Function.uncurry (ρ k)))
    (hη : Continuous (Function.uncurry η))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, ∀ k : Fin M, 0 < ρ k t x)
    {V₁ : Fin M → ℝ → ℝ} (hV₁ : ∀ k : Fin M, ContinuousOn (V₁ k) (Ioi 0))
    {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (hV₂ : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    (hVpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k : Fin M, 0 < V₁ k (ρ k t x)) ∧ ∀ p : Fin R, 0 < V₂ p (fun k ↦ ρ k t x))
    (i : Fin M) :
    ∃ r > 0, ∀ ε ∈ Icc (-r) r, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k : Fin M, 0 < Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x) k) ∧
      0 < V₁ i (ρ i t x + ε * η t x) ∧
      ∀ p : Fin R, 0 < V₂ p (Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x)) := by
  obtain ⟨r₁, hr₁, h1⟩ := contDiffOn_pos_radius_kkt hΩb (hρ i) hη
    (fun t ht x hx ↦ hpos t ht x hx i) (hV₁ i) fun t ht x hx ↦ (hVpos t ht x hx).1 i
  have hS : ∀ s : Finset (Fin R), ∃ r > 0, ∀ ε ∈ Icc (-r) r, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      ∀ p ∈ s, 0 < V₂ p (Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x)) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ p hp ↦ (Finset.notMem_empty p hp).elim⟩
    | @insert q t hqt ih =>
      obtain ⟨rq, hrq, hq⟩ := pos_radius_V2_one hΩb hT hρ hη hpos (hV₂ q)
        (fun t ht x hx ↦ (hVpos t ht x hx).2 q) i
      obtain ⟨rt, hrt, ht_ih⟩ := ih
      refine ⟨min rq rt, lt_min hrq hrt, fun ε hε τ hτ x hx p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact (hq ε ⟨(neg_le_neg (min_le_left _ _)).trans hε.1, hε.2.trans (min_le_left _ _)⟩
          τ hτ x hx).2
      · exact ht_ih ε ⟨(neg_le_neg (min_le_right _ _)).trans hε.1, hε.2.trans (min_le_right _ _)⟩
          τ hτ x hx p hp'
  obtain ⟨r₂, hr₂, h2⟩ := hS Finset.univ
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ε hε t ht x hx ↦ ?_⟩
  have h1' := h1 ε ⟨(neg_le_neg (min_le_left _ _)).trans hε.1, hε.2.trans (min_le_left _ _)⟩
    t ht x hx
  have h2' := h2 ε ⟨(neg_le_neg (min_le_right _ _)).trans hε.1, hε.2.trans (min_le_right _ _)⟩
    t ht x hx
  refine ⟨fun k ↦ ?_, h1'.2, fun p ↦ h2' p (Finset.mem_univ p)⟩
  by_cases hk : k = i
  · subst hk; simpa using h1'.1
  · simp [hk, hpos t ht x hx k]

private lemma fderiv_comp_update_single {M : ℕ} {V : (Fin M → ℝ) → ℝ} {v : Fin M → ℝ}
    {i : Fin M} {ε₀ c : ℝ} (hV : DifferentiableAt ℝ V (Function.update v i (v i + ε₀ * c))) :
    HasDerivAt (fun ε : ℝ ↦ V (Function.update v i (v i + ε * c)))
      (fderiv ℝ V (Function.update v i (v i + ε₀ * c)) (Pi.single i 1) * c) ε₀ := by
  let u₀ := Function.update v i (v i + ε₀ * c)
  have hlin : HasDerivAt (fun ε : ℝ ↦ v + (ε * c) • Pi.single (M := fun _ ↦ ℝ) i 1)
      (c • Pi.single (M := fun _ ↦ ℝ) i 1) ε₀ := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ ε * c) c ε₀ := by
      simpa using (hasDerivAt_id ε₀).mul_const c
    simpa using (h1.smul_const (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ))).const_add v
  have hV' : HasFDerivAt V (fderiv ℝ V u₀) (v + (ε₀ * c) • Pi.single (M := fun _ ↦ ℝ) i 1) := by
    dsimp only [u₀]; rw [← pi_update_eq_add_smul]; exact hV.hasFDerivAt
  have hcomp : HasFDerivAt (fun ε : ℝ ↦ V (v + (ε * c) • Pi.single (M := fun _ ↦ ℝ) i 1))
      ((fderiv ℝ V u₀).comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (c • Pi.single (M := fun _ ↦ ℝ) i 1))) ε₀ :=
    hV'.comp ε₀ hlin.hasFDerivAt
  refine (hcomp.hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ by simp [pi_update_eq_add_smul])
  simp [u₀, mul_comm c]

private noncomputable def sysLagrangianA0 {d M R : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ)
    (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
  (1 / 2 : ℝ) * ∑ k : Fin M, ‖m k t x‖ ^ 2 / V₁ k (ρ k t x) +
    (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x) +
    ∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
      ∑ p : Fin R, Γ k p * s p t x)

private noncomputable def sysLagrangianTail {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Γ : Matrix (Fin M) (Fin R) ℝ) (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T β : ℝ) (ρ₀ ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun k ↦ ρ k t)
      (fun k ↦ gradient (varE k (ρ k t))) (fun k ↦ varE k (ρ k t)) -
      F_pot (fun k ↦ ρ k t))) +
  G_term ρT + β * ∑ k : Fin M, (E_ener k (ρT k) - E_ener k (ρ₀ k))

private lemma continuousOn_sys_a0 {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (Γ : Matrix (Fin M) (Fin R) ℝ) {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ k : Fin M, ContinuousOn (V₁ k) (Ioi 0))
    (hV₂ : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    {T : ℝ} {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ k, ContDiff ℝ 1 (Function.uncurry (ρ k)))
    (hm : ∀ k, ContDiff ℝ 1 (Function.uncurry (m k)))
    (hs : ∀ p, ContDiff ℝ 1 (Function.uncurry (s p)))
    (hφ : ∀ k, ContDiff ℝ 1 (Function.uncurry (φ k)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k, 0 < ρ k t x ∧ 0 < V₁ k (ρ k t x)) ∧ ∀ p, 0 < V₂ p (fun l ↦ ρ l t x)) :
    ContinuousOn (Function.uncurry (sysLagrangianA0 Γ V₁ V₂ ρ φ m s))
      (Icc 0 T ×ˢ closure Ω) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have h1 : ContinuousOn (Function.uncurry fun t x ↦
      (1 / 2 : ℝ) * ∑ k : Fin M, ‖m k t x‖ ^ 2 / V₁ k (ρ k t x)) K :=
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦
      ((hm k).continuous.norm.pow 2).continuousOn.div
        ((hV₁ k).comp (hρ k).continuous.continuousOn fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
          ((hpos t ht x hx).1 k).1)
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 k).2.ne')
  have h2 : ContinuousOn (Function.uncurry fun t x ↦
      (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x)) K :=
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun p _ ↦
      (((hs p).continuous.abs).pow 2).continuousOn.div
        ((hV₂ p).comp (continuous_pi fun k ↦ (hρ k).continuous).continuousOn
          fun ⟨t, x⟩ ⟨ht, hx⟩ k _ ↦ ((hpos t ht x hx).1 k).1)
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).2 p).ne')
  have h3 : ContinuousOn (Function.uncurry fun t x ↦
      ∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
        ∑ p : Fin R, Γ k p * s p t x)) K :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      ((hφ k).continuous.mul (((continuous_deriv_time_kkt (hρ k)).add
        (continuous_space_fderivDivergence_kkt (hm k))).sub
        (continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul (hs p).continuous))).continuousOn
  exact (h1.add h2).add h3

/-- Gâteaux directional derivative of `systemKKTLagrangian` with respect to flux `m i`. -/
theorem hasDerivAt_sys_lagrangian_m {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (Γ : Matrix (Fin M) (Fin R) ℝ)
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ k, ContinuousOn (V₁ k) (Ioi 0))
    (hV₂ : ∀ p, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    (E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {T β : ℝ} (hT : 0 < T) (ρ₀ ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ k, ContDiff ℝ 1 (Function.uncurry (ρ k)))
    (hm : ∀ k, ContDiff ℝ 1 (Function.uncurry (m k)))
    (hs : ∀ p, ContDiff ℝ 1 (Function.uncurry (s p)))
    (hφ : ∀ k, ContDiff ℝ 1 (Function.uncurry (φ k)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k, 0 < ρ k t x ∧ 0 < V₁ k (ρ k t x)) ∧ ∀ p, 0 < V₂ p (fun l ↦ ρ l t x))
    (i : Fin M) {δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hδm : ContDiff ℝ ∞ (Function.uncurry δm))
    (hδm_bc : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0) :
    HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
        (Function.update m i (fun t x ↦ m i t x + ε • δm t x)) s ρT φ)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ⟪(1 / V₁ i (ρ i t x)) • m i t x - gradient (φ i t) x, δm t x⟫_ℝ) 0 := by
  classical
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hρm : MapsTo (Function.uncurry (ρ i)) K (Ioi 0) :=
    fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 i).1
  have hV₁c := (hV₁ i).comp (hρ i).continuous.continuousOn hρm
  have δm1 : ContDiff ℝ 1 (Function.uncurry δm) := hδm.of_le (by simp)
  let a1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ⟪m i t x, δm t x⟫_ℝ / V₁ i (ρ i t x) + φ i t x * fderivDivergence (δm t) x
  let a2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (1 / 2 : ℝ) * ‖δm t x‖ ^ 2 / V₁ i (ρ i t x)
  have ha1c : ContinuousOn (Function.uncurry a1) K :=
    (((hm i).continuous.inner δm1.continuous).continuousOn.div hV₁c
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 i).2.ne').add
      ((hφ i).continuous.mul (continuous_space_fderivDivergence_kkt δm1)).continuousOn
  have ha2c : ContinuousOn (Function.uncurry a2) K :=
    (continuousOn_const.mul (δm1.continuous.norm.pow 2).continuousOn).div hV₁c
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 i).2.ne'
  have hdiff := hasDerivAt_double_integral_poly2_kkt hΩm hΩb hT
    (sysLagrangianTail Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρT ρ)
    (fun ε ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ
      (Function.update m i (fun t x ↦ m i t x + ε • δm t x)) s ρT φ)
    (sysLagrangianA0 Γ V₁ V₂ ρ φ m s) a1 a2
    (continuousOn_sys_a0 Γ hV₁ hV₂ hρ hm hs hφ hpos) ha1c ha2c fun ε ↦ by
      rw [systemKKTLagrangian_apply]; dsimp only [sysLagrangianTail]
      have hcongr : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          ((1 / 2 : ℝ) * ∑ k : Fin M,
              ‖Function.update m i (fun t x ↦ m i t x + ε • δm t x) k t x‖ ^ 2 / V₁ k (ρ k t x) +
            (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x) +
            ∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t +
              fderivDivergence (Function.update m i (fun t x ↦ m i t x + ε • δm t x) k t) x -
              ∑ p : Fin R, Γ k p * s p t x))) =
          ∫ t in (0 : ℝ)..T, ∫ x in Ω,
            (sysLagrangianA0 Γ V₁ V₂ ρ φ m s t x + ε * a1 t x + ε ^ 2 * a2 t x) := by
        refine intervalIntegral.integral_congr fun t ht ↦ setIntegral_congr_fun hΩm fun x hx ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        have hV1 := ((hpos t ht x (subset_closure hx)).1 i).2.ne'
        have hdiv : fderivDivergence (fun y ↦ m i t y + ε • δm t y) x =
            fderivDivergence (m i t) x + ε * fderivDivergence (δm t) x :=
          fderivDivergence_add_smul_kkt ((contDiff_slice_snd_kkt (hm i) t).differentiable
            one_ne_zero x) ((contDiff_slice_snd_kkt δm1 t).differentiable one_ne_zero x) ε
        have hk_kin : (∑ k : Fin M,
            ‖Function.update m i (fun t x ↦ m i t x + ε • δm t x) k t x‖ ^ 2 / V₁ k (ρ k t x)) =
            (∑ k : Fin M, ‖m k t x‖ ^ 2 / V₁ k (ρ k t x)) +
              (2 * ε * ⟪m i t x, δm t x⟫_ℝ + ε ^ 2 * ‖δm t x‖ ^ 2) / V₁ i (ρ i t x) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun k ↦ ‖m k t x‖ ^ 2 / V₁ k (ρ k t x))
              (Finset.mem_univ i)]
          have hrest : (∑ k ∈ Finset.univ.erase i,
              ‖Function.update m i (fun t x ↦ m i t x + ε • δm t x) k t x‖ ^ 2 / V₁ k (ρ k t x)) =
              ∑ k ∈ Finset.univ.erase i, ‖m k t x‖ ^ 2 / V₁ k (ρ k t x) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
          rw [hrest, Function.update_self, norm_add_sq_real, real_inner_smul_right,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          field_simp [hV1]; ring
        have hk_div : (∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t +
            fderivDivergence (Function.update m i (fun t x ↦ m i t x + ε • δm t x) k t) x -
            ∑ p : Fin R, Γ k p * s p t x)) =
            (∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
              ∑ p : Fin R, Γ k p * s p t x)) + ε * (φ i t x * fderivDivergence (δm t) x) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun k ↦ φ k t x * (deriv (fun u ↦ ρ k u x) t +
              fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x)) (Finset.mem_univ i)]
          have hrest : (∑ k ∈ Finset.univ.erase i, φ k t x * (deriv (fun u ↦ ρ k u x) t +
              fderivDivergence (Function.update m i (fun t x ↦ m i t x + ε • δm t x) k t) x -
              ∑ p : Fin R, Γ k p * s p t x)) =
              ∑ k ∈ Finset.univ.erase i, φ k t x * (deriv (fun u ↦ ρ k u x) t +
                fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
          rw [hrest, Function.update_self, hdiv]; ring
        rw [hk_kin, hk_div]; dsimp only [sysLagrangianA0, a1, a2]; ring
      rw [hcongr]; ring
  refine hdiff.congr_deriv (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [Set.uIcc_of_le hT.le] at ht
  have hφt := contDiff_slice_snd_kkt (hφ i) t
  have hδmt := contDiff_slice_snd_kkt δm1 t
  have hibp :=
    integral_mul_fderivDivergence_eq_neg_integral_inner_gradient hD hφt hδmt (hδm_bc t ht)
  have hi1 : IntegrableOn (fun x ↦ ⟪m i t x, δm t x⟫_ℝ / V₁ i (ρ i t x)) Ω volume :=
    integrableOn_closure_kkt hΩm hΩb
      (((contDiff_slice_snd_kkt (hm i) t).continuous.inner hδmt.continuous).continuousOn.div
        (continuousOn_slice_kkt (H := fun t x ↦ V₁ i (ρ i t x)) hV₁c ht)
        fun x hx ↦ ((hpos t ht x hx).1 i).2.ne')
  have hi2 : IntegrableOn (fun x ↦ φ i t x * fderivDivergence (δm t) x) Ω volume :=
    integrableOn_closure_kkt hΩm hΩb
      (hφt.continuous.mul ((continuous_space_fderivDivergence_kkt δm1).comp
        ((continuous_const (y := t)).prodMk continuous_id))).continuousOn
  have hi3 : IntegrableOn (fun x ↦ ⟪gradient (φ i t) x, δm t x⟫_ℝ) Ω volume :=
    integrableOn_closure_kkt hΩm hΩb
      (((continuous_space_gradient_kkt (hφ i)).comp
        ((continuous_const (y := t)).prodMk continuous_id)).inner hδmt.continuous).continuousOn
  dsimp only [a1]
  rw [integral_add hi1 hi2, hibp, ← sub_eq_add_neg, ← integral_sub hi1 hi3]
  refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
  rw [inner_sub_left, real_inner_smul_left]; simp only [div_eq_mul_inv]; ring

/-- Gâteaux directional derivative of `systemKKTLagrangian` wrt reaction source `s p`. -/
theorem hasDerivAt_sys_lagrangian_s {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (Γ : Matrix (Fin M) (Fin R) ℝ)
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ k, ContinuousOn (V₁ k) (Ioi 0))
    (hV₂ : ∀ q, ContinuousOn (V₂ q) (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    (E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {T β : ℝ} (hT : 0 < T) (ρ₀ ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ k, ContDiff ℝ 1 (Function.uncurry (ρ k)))
    (hm : ∀ k, ContDiff ℝ 1 (Function.uncurry (m k)))
    (hs : ∀ q, ContDiff ℝ 1 (Function.uncurry (s q)))
    (hφ : ∀ k, ContDiff ℝ 1 (Function.uncurry (φ k)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k, 0 < ρ k t x ∧ 0 < V₁ k (ρ k t x)) ∧ ∀ q, 0 < V₂ q (fun l ↦ ρ l t x))
    (p : Fin R) {δs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδs : ContDiff ℝ ∞ (Function.uncurry δs)) :
    HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m
        (Function.update s p (fun t x ↦ s p t x + ε * δs t x)) ρT φ)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (s p t x / V₂ p (fun l ↦ ρ l t x) - ∑ j : Fin M, Γ j p * φ j t x) * δs t x) 0 := by
  classical
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hρ_vec : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun l ↦ ρ l q.1 q.2) :=
    continuous_pi fun l ↦ (hρ l).continuous
  have hV₂c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      V₂ p (fun l ↦ ρ l q.1 q.2)) K :=
    (hV₂ p).comp hρ_vec.continuousOn fun ⟨t, x⟩ ⟨ht, hx⟩ l _ ↦ ((hpos t ht x hx).1 l).1
  have δs1 : ContDiff ℝ 1 (Function.uncurry δs) := hδs.of_le (by simp)
  let a1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (s p t x / V₂ p (fun l ↦ ρ l t x) - ∑ j : Fin M, Γ j p * φ j t x) * δs t x
  let a2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (1 / 2 : ℝ) * (δs t x) ^ 2 / V₂ p (fun l ↦ ρ l t x)
  have ha1c : ContinuousOn (Function.uncurry a1) K :=
    (((hs p).continuous.continuousOn.div hV₂c fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
      ((hpos t ht x hx).2 p).ne').sub
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul (hφ j).continuous.continuousOn)).mul δs1.continuous.continuousOn
  have ha2c : ContinuousOn (Function.uncurry a2) K :=
    (continuousOn_const.mul (δs1.continuous.pow 2).continuousOn).div hV₂c
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).2 p).ne'
  refine hasDerivAt_double_integral_poly2_kkt hΩm hΩb hT
    (sysLagrangianTail Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρT ρ)
    (fun ε ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m
      (Function.update s p (fun t x ↦ s p t x + ε * δs t x)) ρT φ)
    (sysLagrangianA0 Γ V₁ V₂ ρ φ m s) a1 a2
    (continuousOn_sys_a0 Γ hV₁ hV₂ hρ hm hs hφ hpos) ha1c ha2c fun ε ↦ by
    rw [systemKKTLagrangian_apply]; dsimp only [sysLagrangianTail]
    have hcongr : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((1 / 2 : ℝ) * ∑ k : Fin M, ‖m k t x‖ ^ 2 / V₁ k (ρ k t x) +
          (1 / 2 : ℝ) * ∑ q : Fin R,
            |Function.update s p (fun t x ↦ s p t x + ε * δs t x) q t x| ^ 2 /
              V₂ q (fun l ↦ ρ l t x) +
          ∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
            ∑ q : Fin R, Γ k q *
              Function.update s p (fun t x ↦ s p t x + ε * δs t x) q t x))) =
        ∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (sysLagrangianA0 Γ V₁ V₂ ρ φ m s t x + ε * a1 t x + ε ^ 2 * a2 t x) := by
      refine intervalIntegral.integral_congr fun t ht ↦ setIntegral_congr_fun hΩm fun x hx ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      have hV2 := ((hpos t ht x (subset_closure hx)).2 p).ne'
      have hreac : (∑ q : Fin R, |Function.update s p (fun t x ↦ s p t x + ε * δs t x) q t x| ^ 2 /
            V₂ q (fun l ↦ ρ l t x)) =
          (∑ q : Fin R, |s q t x| ^ 2 / V₂ q (fun l ↦ ρ l t x)) +
            (2 * ε * s p t x * δs t x + ε ^ 2 * (δs t x) ^ 2) / V₂ p (fun l ↦ ρ l t x) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase Finset.univ
            (fun q ↦ |s q t x| ^ 2 / V₂ q (fun l ↦ ρ l t x)) (Finset.mem_univ p)]
        have hrest : (∑ q ∈ Finset.univ.erase p,
            |Function.update s p (fun t x ↦ s p t x + ε * δs t x) q t x| ^ 2 /
              V₂ q (fun l ↦ ρ l t x)) =
            ∑ q ∈ Finset.univ.erase p, |s q t x| ^ 2 / V₂ q (fun l ↦ ρ l t x) :=
          Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_erase.mp hq).1]
        rw [hrest, Function.update_self, sq_abs, sq_abs]
        field_simp [hV2]; ring
      have hmult : (∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t +
            fderivDivergence (m k t) x - ∑ q : Fin R, Γ k q *
              Function.update s p (fun t x ↦ s p t x + ε * δs t x) q t x)) =
          (∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
            ∑ q : Fin R, Γ k q * s q t x)) -
            ε * ((∑ j : Fin M, Γ j p * φ j t x) * δs t x) := by
        have hinner : ∀ k : Fin M, (∑ q : Fin R, Γ k q *
              Function.update s p (fun t x ↦ s p t x + ε * δs t x) q t x) =
            (∑ q : Fin R, Γ k q * s q t x) + ε * (Γ k p * δs t x) := fun k ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase Finset.univ (fun q ↦ Γ k q * s q t x) (Finset.mem_univ p)]
          have hrest : (∑ q ∈ Finset.univ.erase p, Γ k q *
              Function.update s p (fun t x ↦ s p t x + ε * δs t x) q t x) =
              ∑ q ∈ Finset.univ.erase p, Γ k q * s q t x :=
            Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_erase.mp hq).1]
          rw [hrest, Function.update_self]; ring
        simp_rw [hinner, show ∀ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t +
            fderivDivergence (m k t) x - ((∑ q : Fin R, Γ k q * s q t x) +
              ε * (Γ k p * δs t x))) =
            φ k t x * (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
              ∑ q : Fin R, Γ k q * s q t x) - ε * (Γ k p * φ k t x * δs t x) by
          intro k; ring, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hreac, hmult]; dsimp only [sysLagrangianA0, a1, a2]; ring
    rw [hcongr]; ring

/-- Gâteaux directional derivative of `systemKKTLagrangian` with respect to multiplier `φ i`. -/
theorem hasDerivAt_sys_lagrangian_phi {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (Γ : Matrix (Fin M) (Fin R) ℝ)
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ k, ContinuousOn (V₁ k) (Ioi 0))
    (hV₂ : ∀ p, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    (E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {T β : ℝ} (hT : 0 < T) (ρ₀ ρT : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ k, ContDiff ℝ 1 (Function.uncurry (ρ k)))
    (hm : ∀ k, ContDiff ℝ 1 (Function.uncurry (m k)))
    (hs : ∀ p, ContDiff ℝ 1 (Function.uncurry (s p)))
    (hφ : ∀ k, ContDiff ℝ 1 (Function.uncurry (φ k)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k, 0 < ρ k t x ∧ 0 < V₁ k (ρ k t x)) ∧ ∀ p, 0 < V₂ p (fun l ↦ ρ l t x))
    (i : Fin M) {δφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδφ : ContDiff ℝ ∞ (Function.uncurry δφ)) :
    HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s
        ρT (Function.update φ i (fun t x ↦ φ i t x + ε * δφ t x)))
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
          ∑ p : Fin R, Γ i p * s p t x) * δφ t x) 0 := by
  classical
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have δφ1 : ContDiff ℝ 1 (Function.uncurry δφ) := hδφ.of_le (by simp)
  let a1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
      ∑ p : Fin R, Γ i p * s p t x) * δφ t x
  have ha1c : ContinuousOn (Function.uncurry a1) K :=
    ((((continuous_deriv_time_kkt (hρ i)).add (continuous_space_fderivDivergence_kkt (hm i))).sub
      (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul (hs p).continuous)).mul δφ1.continuous).continuousOn
  refine hasDerivAt_double_integral_poly2_kkt hΩm hΩb hT
    (sysLagrangianTail Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρT ρ)
    (fun ε ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ρT
      (Function.update φ i (fun t x ↦ φ i t x + ε * δφ t x)))
    (sysLagrangianA0 Γ V₁ V₂ ρ φ m s) a1 (fun _ _ ↦ 0)
    (continuousOn_sys_a0 Γ hV₁ hV₂ hρ hm hs hφ hpos) ha1c continuousOn_const fun ε ↦ by
    rw [systemKKTLagrangian_apply]; dsimp only [sysLagrangianTail]
    have hcongr : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((1 / 2 : ℝ) * ∑ k : Fin M, ‖m k t x‖ ^ 2 / V₁ k (ρ k t x) +
          (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x) +
          ∑ k : Fin M, Function.update φ i (fun t x ↦ φ i t x + ε * δφ t x) k t x *
            (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
              ∑ p : Fin R, Γ k p * s p t x))) =
        ∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (sysLagrangianA0 Γ V₁ V₂ ρ φ m s t x + ε * a1 t x + ε ^ 2 * 0) := by
      refine intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun hΩm fun x _ ↦ ?_
      have hmult : (∑ k : Fin M, Function.update φ i (fun t x ↦ φ i t x + ε * δφ t x) k t x *
            (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
              ∑ p : Fin R, Γ k p * s p t x)) =
          (∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
            ∑ p : Fin R, Γ k p * s p t x)) + ε * a1 t x := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ φ k t x * (deriv (fun u ↦ ρ k u x) t +
            fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x)) (Finset.mem_univ i)]
        have hrest : (∑ k ∈ Finset.univ.erase i,
            Function.update φ i (fun t x ↦ φ i t x + ε * δφ t x) k t x *
              (deriv (fun u ↦ ρ k u x) t + fderivDivergence (m k t) x -
                ∑ p : Fin R, Γ k p * s p t x)) =
            ∑ k ∈ Finset.univ.erase i, φ k t x * (deriv (fun u ↦ ρ k u x) t +
              fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x) :=
          Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
        rw [hrest, Function.update_self]; dsimp only [a1]; ring
      rw [hmult]; dsimp only [sysLagrangianA0]; ring
    rw [hcongr]; ring

/-- Gâteaux directional derivative of the kinetic-and-multiplier double integral in
`systemKKTLagrangian` along density perturbation `ρ i + ε • η`. -/
theorem hasDerivAt_sys_lagrangian_eta {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (Γ : Matrix (Fin M) (Fin R) ℝ)
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ k, ContDiffOn ℝ 1 (V₁ k) (Ioi 0))
    (hV₂ : ∀ p, ContDiffOn ℝ 1 (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    {T : ℝ} (hT : 0 < T) {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ k, ContDiff ℝ 1 (Function.uncurry (ρ k)))
    (hm : ∀ k, ContDiff ℝ 1 (Function.uncurry (m k)))
    (hs : ∀ p, ContDiff ℝ 1 (Function.uncurry (s p)))
    (hφ : ∀ k, ContDiff ℝ 1 (Function.uncurry (φ k)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k, 0 < ρ k t x ∧ 0 < V₁ k (ρ k t x)) ∧ ∀ p, 0 < V₂ p (fun l ↦ ρ l t x))
    (i : Fin M) {η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ContDiff ℝ 1 (Function.uncurry η)) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((1 / 2 : ℝ) * ∑ k : Fin M,
            ‖m k t x‖ ^ 2 / V₁ k (Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t x) +
          (1 / 2 : ℝ) * ∑ p : Fin R,
            |s p t x| ^ 2 /
              V₂ p (fun l ↦ Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) l t x) +
          ∑ k : Fin M, φ k t x * (deriv (fun u ↦
              Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k u x) t +
            fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x)))
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((- (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x) ^ 2)) * deriv (V₁ i) (ρ i t x) -
          (1 / 2 : ℝ) * ∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x) ^ 2) *
            fderiv ℝ (V₂ p) (fun l ↦ ρ l t x) (Pi.single i 1)) * η t x +
          φ i t x * deriv (fun u ↦ η u x) t)) 0 := by
  classical
  let U : Set (Fin M → ℝ) := Set.pi univ fun _ : Fin M ↦ Ioi 0
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  obtain ⟨r, hr, hpos_r⟩ := contDiffOn_pos_radius_sys hΩb hT
    (fun k ↦ (hρ k).continuous) hη.continuous
    (fun t ht x hx k ↦ ((hpos t ht x hx).1 k).1)
    (fun k ↦ (hV₁ k).continuousOn) (fun p ↦ (hV₂ p).continuousOn)
    (fun t ht x hx ↦ ⟨fun k ↦ ((hpos t ht x hx).1 k).2, fun p ↦ (hpos t ht x hx).2 p⟩) i
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  let S : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) := Icc (-r) r ×ˢ K
  let ρ_upd : ℝ → Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε ↦
    Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x)
  have h_vec_eq : ∀ ε t x,
      (fun l ↦ ρ_upd ε l t x) = Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x) :=
    fun ε t x ↦ funext fun l ↦ by by_cases hl : l = i <;> simp [ρ_upd, hl]
  have hmaps_U : MapsTo (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
      fun l ↦ ρ_upd q.1 l q.2.1 q.2.2) S U := by
    rintro ⟨ε, t, x⟩ ⟨hε, ht, hx⟩ l -
    change ρ_upd ε l t x ∈ Ioi 0
    rw [congr_fun (h_vec_eq ε t x) l]; exact (hpos_r ε hε t ht x hx).1 l
  have hmaps_i : MapsTo (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
      ρ i q.2.1 q.2.2 + q.1 * η q.2.1 q.2.2) S (Ioi 0) :=
    fun ⟨ε, t, x⟩ ⟨hε, ht, hx⟩ ↦ by simpa using (hpos_r ε hε t ht x hx).1 i
  have hvec_cont : Continuous (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
      fun l ↦ ρ_upd q.1 l q.2.1 q.2.2) := by
    refine continuous_pi fun l ↦ ?_
    by_cases hl : l = i
    · subst hl
      have heq : (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ ρ_upd q.1 l q.2.1 q.2.2) =
          fun q ↦ ρ l q.2.1 q.2.2 + q.1 * η q.2.1 q.2.2 := funext fun ⟨_, _, _⟩ ↦ by simp [ρ_upd]
      rw [heq]
      exact ((hρ l).continuous.comp continuous_snd).add
        (continuous_fst.mul (hη.continuous.comp continuous_snd))
    · have heq : (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ ρ_upd q.1 l q.2.1 q.2.2) =
          fun q ↦ ρ l q.2.1 q.2.2 := funext fun ⟨_, _, _⟩ ↦ by simp [ρ_upd, hl]
      rw [heq]; exact (hρ l).continuous.comp continuous_snd
  have hV₁i_q := (hV₁ i).continuousOn.comp
    (((hρ i).continuous.comp continuous_snd).add
      (continuous_fst.mul (hη.continuous.comp continuous_snd))).continuousOn hmaps_i
  have hdV₁i_q := ((hV₁ i).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp
    (((hρ i).continuous.comp continuous_snd).add
      (continuous_fst.mul (hη.continuous.comp continuous_snd))).continuousOn hmaps_i
  have hV₂_q : ∀ p : Fin R, ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
      V₂ p (fun l ↦ ρ_upd q.1 l q.2.1 q.2.2)) S := fun p ↦
    (hV₂ p).continuousOn.comp hvec_cont.continuousOn hmaps_U
  have hdV₂_q : ∀ p : Fin R, ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (V₂ p) (fun l ↦ ρ_upd q.1 l q.2.1 q.2.2) (Pi.single i 1)) S := fun p ↦
    (((hV₂ p).continuousOn_fderiv_of_isOpen hU_open le_rfl).comp
      hvec_cont.continuousOn hmaps_U).clm_apply continuousOn_const
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε t x ↦
    (1 / 2 : ℝ) * ∑ k : Fin M, ‖m k t x‖ ^ 2 / V₁ k (ρ_upd ε k t x) +
      (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd ε l t x) +
      ∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ_upd ε k u x) t + fderivDivergence (m k t) x -
        ∑ p : Fin R, Γ k p * s p t x)
  let F' : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε t x ↦
    (- (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x + ε * η t x) ^ 2)) *
        deriv (V₁ i) (ρ i t x + ε * η t x) -
      (1 / 2 : ℝ) * ∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd ε l t x) ^ 2) *
        fderiv ℝ (V₂ p) (fun l ↦ ρ_upd ε l t x) (Pi.single i 1)) * η t x +
      φ i t x * deriv (fun u ↦ η u x) t
  have hdt_add : ∀ ε t x, deriv (fun u ↦ ρ i u x + ε * η u x) t =
      deriv (fun u ↦ ρ i u x) t + ε * deriv (fun u ↦ η u x) t := fun ε t x ↦
    ((hasDerivAt_uncurry_time_kkt (hρ i) t x).add
      ((hasDerivAt_uncurry_time_kkt hη t x).const_mul ε)).deriv.trans (by
        rw [(hasDerivAt_uncurry_time_kkt (hρ i) t x).deriv,
          (hasDerivAt_uncurry_time_kkt hη t x).deriv])
  have hF_c : ∀ ε ∈ Icc (-r) r, ContinuousOn (Function.uncurry (F ε)) K := fun ε hε ↦ by
    have hV1_k : ∀ k : Fin M, ContinuousOn (Function.uncurry fun t x ↦
        ‖m k t x‖ ^ 2 / V₁ k (ρ_upd ε k t x)) K := fun k ↦ by
      by_cases hk : k = i
      · subst hk
        have hV1e : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            V₁ k (ρ k q.1 q.2 + ε * η q.1 q.2)) K :=
          hV₁i_q.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hε, hp⟩
        exact (((hm k).continuous.norm.pow 2).continuousOn.div hV1e
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos_r ε hε t ht x hx).2.1.ne').congr
          fun ⟨t, x⟩ _ ↦ by simp [ρ_upd]
      · have hVk : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₁ k (ρ k q.1 q.2)) K :=
          (hV₁ k).continuousOn.comp (hρ k).continuous.continuousOn
            fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 k).1
        exact (((hm k).continuous.norm.pow 2).continuousOn.div hVk
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 k).2.ne').congr
          fun ⟨t, x⟩ _ ↦ by simp [ρ_upd, hk]
    have hV1_c : ContinuousOn (Function.uncurry fun t x ↦
        (1 / 2 : ℝ) * ∑ k : Fin M, ‖m k t x‖ ^ 2 / V₁ k (ρ_upd ε k t x)) K :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦ hV1_k k)
    have hV2_c : ContinuousOn (Function.uncurry fun t x ↦
        (1 / 2 : ℝ) * ∑ p : Fin R, |s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd ε l t x)) K :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun p _ ↦
        (((hs p).continuous.abs).pow 2).continuousOn.div
          ((hV₂_q p).comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hε, hp⟩)
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
            dsimp only; rw [h_vec_eq]; exact ((hpos_r ε hε t ht x hx).2.2 p).ne')
    have hM_k : ∀ k : Fin M, ContinuousOn (Function.uncurry fun t x ↦
        φ k t x * (deriv (fun u ↦ ρ_upd ε k u x) t + fderivDivergence (m k t) x -
          ∑ p : Fin R, Γ k p * s p t x)) K := fun k ↦ by
      have hdiv := continuous_space_fderivDivergence_kkt (hm k)
      have hs_c : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ∑ p : Fin R, Γ k p * s p q.1 q.2) :=
        continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul (hs p).continuous
      by_cases hk : k = i
      · subst hk
        have hdt_c : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            deriv (fun u ↦ ρ k u q.2) q.1 + ε * deriv (fun u ↦ η u q.2) q.1) :=
          (continuous_deriv_time_kkt (hρ k)).add
            ((continuous_const (y := ε)).mul (continuous_deriv_time_kkt hη))
        have heq_f : (Function.uncurry fun t x ↦ φ k t x * (deriv (fun u ↦ ρ_upd ε k u x) t +
            fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x)) =
            fun q ↦ φ k q.1 q.2 * (deriv (fun u ↦ ρ k u q.2) q.1 +
              ε * deriv (fun u ↦ η u q.2) q.1 + fderivDivergence (m k q.1) q.2 -
              ∑ p : Fin R, Γ k p * s p q.1 q.2) := by
          ext ⟨t, x⟩
          have hdu : (fun u ↦ ρ_upd ε k u x) = fun u ↦ ρ k u x + ε * η u x := funext fun u ↦ by
            simp [ρ_upd]
          dsimp only [Function.uncurry]; rw [hdu, hdt_add]
        rw [heq_f]
        exact ((hφ k).continuous.mul ((hdt_c.add hdiv).sub hs_c)).continuousOn
      · have heq_f : (Function.uncurry fun t x ↦ φ k t x * (deriv (fun u ↦ ρ_upd ε k u x) t +
            fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x)) =
            fun q ↦ φ k q.1 q.2 * (deriv (fun u ↦ ρ k u q.2) q.1 +
              fderivDivergence (m k q.1) q.2 - ∑ p : Fin R, Γ k p * s p q.1 q.2) := by
          ext ⟨t, x⟩
          have hdu : (fun u ↦ ρ_upd ε k u x) = fun u ↦ ρ k u x := funext fun u ↦ by
            simp [ρ_upd, hk]
          dsimp only [Function.uncurry]; rw [hdu]
        rw [heq_f]
        exact ((hφ k).continuous.mul (((continuous_deriv_time_kkt (hρ k)).add hdiv).sub
          hs_c)).continuousOn
    have hM_c : ContinuousOn (Function.uncurry fun t x ↦
        ∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ_upd ε k u x) t + fderivDivergence (m k t) x -
          ∑ p : Fin R, Γ k p * s p t x)) K :=
      continuousOn_finsetSum Finset.univ fun k _ ↦ hM_k k
    exact (hV1_c.add hV2_c).add hM_c
  have hF'_c : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ F' q.1 q.2.1 q.2.2) S := by
    have hm_q : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖m i q.2.1 q.2.2‖ ^ 2) S :=
      ((hm i).continuous.comp continuous_snd).norm.pow 2 |>.continuousOn
    have h1 := (hm_q.div (continuousOn_const.mul (hV₁i_q.pow 2)) fun ⟨ε, t, x⟩ ⟨hε, ht, hx⟩ ↦
      (mul_pos two_pos (sq_pos_of_pos (hpos_r ε hε t ht x hx).2.1)).ne').neg.mul hdV₁i_q
    have h2 : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ∑ p : Fin R,
          (|s p q.2.1 q.2.2| ^ 2 / V₂ p (fun l ↦ ρ_upd q.1 l q.2.1 q.2.2) ^ 2) *
            fderiv ℝ (V₂ p) (fun l ↦ ρ_upd q.1 l q.2.1 q.2.2) (Pi.single i 1)) S :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun p _ ↦
        (((continuous_abs.comp ((hs p).continuous.comp continuous_snd)).pow 2).continuousOn.div
          ((hV₂_q p).pow 2) fun ⟨ε, t, x⟩ ⟨hε, ht, hx⟩ ↦ by
            change V₂ p (fun l ↦ ρ_upd ε l t x) ^ 2 ≠ 0
            rw [h_vec_eq]; exact (sq_pos_of_pos ((hpos_r ε hε t ht x hx).2.2 p)).ne').mul
          (hdV₂_q p))
    have h3 : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
        φ i q.2.1 q.2.2 * deriv (fun u ↦ η u q.2.2) q.2.1) S :=
      (((hφ i).continuous.comp continuous_snd).mul
        ((continuous_deriv_time_kkt hη).comp continuous_snd)).continuousOn
    exact ((h1.sub h2).mul (hη.continuous.comp continuous_snd).continuousOn).add h3
  have hdiff : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ∀ ε ∈ ball (0 : ℝ) r,
      HasDerivAt (F · t x) (F' ε t x) ε := fun t ht x hx ε hε ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
    have hεI : ε ∈ Icc (-r) r := ⟨hε.1.le, hε.2.le⟩
    have hpos_e := hpos_r ε hεI t ht x (subset_closure hx)
    have hlin : HasDerivAt (fun δ ↦ ρ i t x + δ * η t x) (η t x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (η t x)).const_add (ρ i t x)
    have hd1 : HasDerivAt (fun δ ↦ (1 / 2 : ℝ) * ∑ k : Fin M, ‖m k t x‖ ^ 2 / V₁ k (ρ_upd δ k t x))
        (- (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x + ε * η t x) ^ 2)) *
          deriv (V₁ i) (ρ i t x + ε * η t x) * η t x) ε := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          HasDerivAt (fun δ ↦ ‖m k t x‖ ^ 2 / V₁ k (ρ_upd δ k t x))
            (if k = i then (- (‖m i t x‖ ^ 2 / (V₁ i (ρ i t x + ε * η t x) ^ 2)) *
              deriv (V₁ i) (ρ i t x + ε * η t x) * η t x) else 0) ε := fun k _ ↦ by
        by_cases hk : k = i
        · subst hk
          have hdV1 := (((hV₁ k).differentiableOn one_ne_zero).differentiableAt
            (isOpen_Ioi.mem_nhds (by simpa using hpos_e.1 k))).hasDerivAt.comp ε hlin
          have hq := (hdV1.inv hpos_e.2.1.ne').const_mul (‖m k t x‖ ^ 2)
          refine (hq.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun δ ↦ by
            simp [ρ_upd, div_eq_mul_inv])
          simp only [↓reduceIte, Function.comp_apply]
          have hVne := hpos_e.2.1.ne'
          field_simp [hVne]
        · simp only [hk, ↓reduceIte]
          exact (hasDerivAt_const ε (‖m k t x‖ ^ 2 / V₁ k (ρ k t x))).congr_of_eventuallyEq
            (Eventually.of_forall fun δ ↦ by simp [ρ_upd, hk])
      refine ((HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      simp [Finset.sum_ite_eq', Finset.mem_univ]; ring
    have hd2 : HasDerivAt (fun δ ↦ (1 / 2 : ℝ) * ∑ p : Fin R,
            |s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd δ l t x))
        (- (1 / 2 : ℝ) * ∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd ε l t x) ^ 2) *
          fderiv ℝ (V₂ p) (fun l ↦ ρ_upd ε l t x) (Pi.single i 1) * η t x) ε := by
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin R)),
          HasDerivAt (fun δ ↦ |s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd δ l t x))
            (- (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd ε l t x) ^ 2) *
              fderiv ℝ (V₂ p) (fun l ↦ ρ_upd ε l t x) (Pi.single i 1) * η t x) ε := fun p _ ↦ by
        have hV2_diff : DifferentiableAt ℝ (V₂ p)
            (Function.update (fun l ↦ ρ l t x) i (ρ i t x + ε * η t x)) :=
          ((hV₂ p).differentiableOn one_ne_zero).differentiableAt
            (hU_open.mem_nhds fun k _ ↦ hpos_e.1 k)
        have hdV2 := fderiv_comp_update_single (c := η t x) hV2_diff
        have hinv := hdV2.inv (hpos_e.2.2 p).ne'
        refine ((hinv.const_mul (|s p t x| ^ 2)).congr_deriv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun δ ↦ by dsimp only; rw [h_vec_eq δ t x, div_eq_mul_inv]; rfl)
        rw [← h_vec_eq ε t x]
        have hVne : V₂ p (fun l ↦ ρ_upd ε l t x) ≠ 0 := by
          rw [h_vec_eq]; exact (hpos_e.2.2 p).ne'
        field_simp [hVne]
      refine ((HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hd3 : HasDerivAt (fun δ ↦ ∑ k : Fin M, φ k t x * (deriv (fun u ↦ ρ_upd δ k u x) t +
          fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x))
        (φ i t x * deriv (fun u ↦ η u x) t) ε := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          HasDerivAt (fun δ ↦ φ k t x * (deriv (fun u ↦ ρ_upd δ k u x) t +
              fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x))
            (if k = i then φ i t x * deriv (fun u ↦ η u x) t else 0) ε := fun k _ ↦ by
        by_cases hk : k = i
        · subst hk; simp only [↓reduceIte]
          have hlin3 : HasDerivAt (fun δ ↦ deriv (fun u ↦ ρ k u x) t +
              δ * deriv (fun u ↦ η u x) t + fderivDivergence (m k t) x -
              ∑ p : Fin R, Γ k p * s p t x) (deriv (fun u ↦ η u x) t) ε := by
            have h1 : HasDerivAt (fun δ ↦ deriv (fun u ↦ ρ k u x) t +
                δ * deriv (fun u ↦ η u x) t) (deriv (fun u ↦ η u x) t) ε := by
              simpa using ((hasDerivAt_id ε).mul_const (deriv (fun u ↦ η u x) t)).const_add
                (deriv (fun u ↦ ρ k u x) t)
            exact (h1.add_const (fderivDivergence (m k t) x)).sub_const _
          exact (hlin3.const_mul (φ k t x)).congr_of_eventuallyEq
            (Eventually.of_forall fun δ ↦ by simp only [ρ_upd, Function.update_self, hdt_add])
        · simp only [hk, ↓reduceIte]
          exact (hasDerivAt_const ε (φ k t x * (deriv (fun u ↦ ρ k u x) t +
            fderivDivergence (m k t) x - ∑ p : Fin R, Γ k p * s p t x))).congr_of_eventuallyEq
            (Eventually.of_forall fun δ ↦ by simp [ρ_upd, hk])
      refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
      simp [Finset.sum_ite_eq', Finset.mem_univ]
    exact ((hd1.add hd2).add hd3).congr_deriv (by
      dsimp only [F']
      have hsum : (∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd ε l t x) ^ 2) *
          fderiv ℝ (V₂ p) (fun l ↦ ρ_upd ε l t x) (Pi.single i 1) * η t x) =
          (∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ_upd ε l t x) ^ 2) *
          fderiv ℝ (V₂ p) (fun l ↦ ρ_upd ε l t x) (Pi.single i 1)) * η t x := by
        rw [Finset.sum_mul]
      rw [hsum]; ring)
  have hmain := hasDerivAt_integral_time_add_smul hΩm hΩb hT.le hr hF_c hF'_c hdiff
  refine hmain.congr_deriv (intervalIntegral.integral_congr fun t _ ↦
    setIntegral_congr_fun hΩm fun x _ ↦ ?_)
  dsimp only [F']
  have heq : (fun l ↦ ρ_upd 0 l t x) = fun l ↦ ρ l t x := funext fun l ↦ by
    by_cases hl : l = i <;> simp [ρ_upd, hl]
  rw [heq]; simp

end SystemKKTVariational

end Papers.arxiv_2306_06287

end

end
