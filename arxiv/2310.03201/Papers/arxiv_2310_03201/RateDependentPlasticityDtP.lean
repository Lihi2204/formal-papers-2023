module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v1), https://arxiv.org/abs/2310.03201v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.RateDependentPlasticity
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pointwise Dual-to-Primal Stationarity for Rate-Dependent Single-Crystal Plasticity

This module formalizes the pointwise dual-to-primal (DtP) stationarity conditions, product-rule
hardening-gradient repair, unit-ball counterexample to the omitted hardening derivative, and
zero-jet uniqueness for Section 4 of Amit Acharya, *A Hidden Convexity in Continuum Mechanics,
with application to classical, continuous-time, rate-(in)dependent plasticity*
(`arXiv:2310.03201v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.IsRateDependentDtPStationary`: exact componentwise DtP stationarity
  equations including $-\Gamma^\kappa (\partial h_{\kappa\beta}/\partial g^\alpha) r^\beta$.
- `Papers.arxiv_2310_03201.rdPrintedStationaryG`: printed fifth DtP equation (line 346 of
  `dual_cont_mech_plasticity.tex`) omitting the hardening derivative term.
- `Papers.arxiv_2310_03201.rateDependentLagrangian_stationary_iff`: exact directional
  stationarity equivalence for $\mathcal{L}_H(\cdot, \mathcal{D}, x, t)$ at $p > 2$.
- `Papers.arxiv_2310_03201.isRateDependentDtPStationary_fifth_eq_printed_of_const_hardening`:
  equivalence of the fifth stationarity equation with `rdPrintedStationaryG = 0` when
  $\partial h_{\kappa\beta}/\partial g^\alpha = 0$.
- `Papers.arxiv_2310_03201.rateDependent_line346_omitted_hardening_deriv_counterexample`:
  unit-ball counterexample showing that omitting $-\Gamma^\kappa (\partial h_{\kappa\beta}/
  \partial g^\alpha) r^\beta$ breaks DtP stationarity of $\mathcal{L}_H$.
- `Papers.arxiv_2310_03201.isRateDependentDtPStationary_zero_jet_iff`: at $\mathcal{D} = 0$,
  DtP stationarity holds if and only if $U = \bar{U}(x, t)$.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 4 (,
  lines 337–350).

## Source notes

In `arXiv:2310.03201v1`, line 346 omits $-\Gamma^\kappa (\partial h_{\kappa\beta}/
\partial g^\alpha) r^\beta$ in $\partial \mathcal{L}_H / \partial g^\alpha = 0$ when
$h_{\kappa\beta}$ depends on $g$. See `Papers/arxiv_2310_03201/README.md` (`## Formalization Notes`)
and `rateDependent_line346_omitted_hardening_deriv_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Pointwise DtP stationarity and hardening product-rule discrepancy -/

section DtPStationarity

/-- Exact componentwise DtP stationarity equations (including the full product-rule hardening
derivative term in the fifth equation for $\partial \mathcal{L}_H / \partial g^\alpha$). -/
def IsRateDependentDtPStationary {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  (∀ i : Fin 3, -𝒟.dtXi i - 𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i) = 0) ∧
    (∀ i : Fin 3, -law.rho0 x * 𝒟.dtGamma i - 𝒟.xi i + W.av * (U.v i - UBar.v x t i) = 0) ∧
    (∀ i j : Fin 3,
      (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1)) -
        (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
          fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
            law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) -
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
          fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1)) -
        𝒟.Phi i j +
        shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F * (U.F i j - UBar.F x t i j) = 0) ∧
    (∀ r s : Fin 3,
      (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) -
        𝒟.dtPi r s -
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
            law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
        (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
          law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) -
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
          fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1)) +
        shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P * (U.P r s - UBar.P x t r s) = 0) ∧
    (∀ α : Fin M,
      -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
        𝒟.dtCapGamma α -
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
          fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
            law.slipRate β U.F U.P U.g) -
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
          fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1)) +
        shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g α - UBar.g x t α) = 0)

theorem isRateDependentDtPStationary_def {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M) :
    IsRateDependentDtPStationary law W UBar = fun U 𝒟 x t ↦
      (∀ i : Fin 3, -𝒟.dtXi i - 𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i) = 0) ∧
        (∀ i : Fin 3, -law.rho0 x * 𝒟.dtGamma i - 𝒟.xi i + W.av * (U.v i - UBar.v x t i) = 0) ∧
        (∀ i j : Fin 3,
          (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1)) -
            (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
              fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
                law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) -
            (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
              fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1)) -
            𝒟.Phi i j +
            shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F * (U.F i j - UBar.F x t i j) = 0) ∧
        (∀ r s : Fin 3,
          (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) -
            𝒟.dtPi r s -
            (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
              fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
                law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
            (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
              law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) -
            (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
              fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1)) +
            shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P * (U.P r s - UBar.P x t r s) = 0) ∧
        (∀ α : Fin M,
          -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
              fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
                law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
            𝒟.dtCapGamma α -
            (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
              fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
                law.slipRate β U.F U.P U.g) -
            (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
              fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1)) +
            shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g *
              (U.g α - UBar.g x t α) = 0) := by rfl

@[grind =] theorem isRateDependentDtPStationary_iff {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (W : RateDependentWeights)
    (UBar : RateDependentPrimalField M) (U : RateDependentPrimalPoint M)
    (𝒟 : RateDependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    IsRateDependentDtPStationary law W UBar U 𝒟 x t ↔
      (∀ i : Fin 3, -𝒟.dtXi i - 𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i) = 0) ∧
        (∀ i : Fin 3, -law.rho0 x * 𝒟.dtGamma i - 𝒟.xi i + W.av * (U.v i - UBar.v x t i) = 0) ∧
        (∀ i j : Fin 3,
          (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1)) -
            (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
              fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
                law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) -
            (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
              fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1)) -
            𝒟.Phi i j +
            shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F * (U.F i j - UBar.F x t i j) = 0) ∧
        (∀ r s : Fin 3,
          (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) -
            𝒟.dtPi r s -
            (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
              fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
                law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
            (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
              law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) -
            (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
              fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1)) +
            shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P * (U.P r s - UBar.P x t r s) = 0) ∧
        (∀ α : Fin M,
          -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
              fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
                law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
            𝒟.dtCapGamma α -
            (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
              fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
                law.slipRate β U.F U.P U.g) -
            (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
              fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1)) +
            shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g *
              (U.g α - UBar.g x t α) = 0) := by rfl

/-- Exact printed fifth equation of line 346 (without the $-\Gamma^\kappa
(\partial h_{\kappa\beta}/\partial g^\alpha) r^\beta$ product-rule term). -/
def rdPrintedStationaryG {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
      fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
        law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
    𝒟.dtCapGamma α -
    (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
      fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1)) +
    shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g α - UBar.g x t α)

theorem rdPrintedStationaryG_def {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M) :
    rdPrintedStationaryG law W UBar = fun U 𝒟 x t α ↦
      -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
        𝒟.dtCapGamma α -
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
          fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1)) +
        shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g α - UBar.g x t α) := by rfl

@[simp, grind =] theorem rdPrintedStationaryG_apply {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) :
    rdPrintedStationaryG law W UBar U 𝒟 x t α =
      -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
        𝒟.dtCapGamma α -
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
          fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1)) +
        shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g α - UBar.g x t α) := by rfl

private lemma sum_swap_3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    (∑ a : ι₁, ∑ b : ι₂, ∑ c : ι₃, f a b c) = ∑ b : ι₂, ∑ c : ι₃, ∑ a : ι₁, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum2_mul_right {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (f : ι₁ → ι₂ → ℝ) (c : ℝ) :
    (∑ i ∈ s₁, ∑ j ∈ s₂, f i j * c) = (∑ i ∈ s₁, ∑ j ∈ s₂, f i j) * c := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul s₂ (f i) c).symm

private lemma sum2_combine5 {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (f₁ f₂ f₃ f₄ f₅ : ι₁ → ι₂ → ℝ) (c : ι₁ → ι₂ → ℝ) :
    (∑ i ∈ s₁, ∑ j ∈ s₂, f₁ i j * c i j) - (∑ i ∈ s₁, ∑ j ∈ s₂, f₂ i j * c i j) -
      (∑ i ∈ s₁, ∑ j ∈ s₂, f₃ i j * c i j) - (∑ i ∈ s₁, ∑ j ∈ s₂, f₄ i j * c i j) +
      (∑ i ∈ s₁, ∑ j ∈ s₂, f₅ i j * c i j) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, (f₁ i j - f₂ i j - f₃ i j - f₄ i j + f₅ i j) * c i j := by
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma fderiv_matrix_expand (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A Δ : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ f A Δ = ∑ i : Fin 3, ∑ j : Fin 3, fderiv ℝ f A (Matrix.single i j 1) * Δ i j := by
  have hΔ : Δ = ∑ i : Fin 3, ∑ j : Fin 3, Δ i j • Matrix.single i j (1 : ℝ) := by
    ext r s
    rw [Matrix.sum_apply, Finset.sum_eq_single r
      (fun a _ ha ↦ by
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun b _ ↦ by
          rw [Matrix.smul_apply, Matrix.single_apply]
          split_ifs with h
          · exact absurd h.1 ha
          · exact smul_zero _)
      (fun hr ↦ absurd (Finset.mem_univ r) hr),
      Matrix.sum_apply, Finset.sum_eq_single s
      (fun b _ hb ↦ by
        rw [Matrix.smul_apply, Matrix.single_apply]
        split_ifs with h
        · exact absurd h.2 hb
        · exact smul_zero _)
      (fun hs ↦ absurd (Finset.mem_univ s) hs),
      Matrix.smul_apply, Matrix.single_apply]
    split_ifs with h
    · rw [smul_eq_mul, mul_one]
    · exact absurd ⟨rfl, rfl⟩ h
  conv_lhs => rw [hΔ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma fderiv_euclid_expand {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (v Δ : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ f v Δ = ∑ α : Fin m, fderiv ℝ f v (EuclideanSpace.single α 1) * Δ α := by
  have hΔ : Δ = ∑ α : Fin m, Δ α • EuclideanSpace.single α (1 : ℝ) := by
    ext β; rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hs : ∀ α : Fin m, (Δ α • EuclideanSpace.single α (1 : ℝ)).ofLp β =
        if α = β then Δ β else 0 := fun α ↦ by
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have h1 : (EuclideanSpace.single α (1 : ℝ)).ofLp β = if α = β then (1 : ℝ) else 0 := by
        change Pi.single (M := fun _ : Fin m ↦ ℝ) α (1 : ℝ) β = _
        rw [Pi.single_apply]; simp [eq_comm]
      rw [h1]; split_ifs with h <;> simp [h]
    simp_rw [hs]; simp
  conv_lhs => rw [hΔ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

private lemma hasDerivAt_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} (u Δ : E) (hf : HasFDerivAt f f' u) :
    HasDerivAt (fun ε : ℝ ↦ f (u + ε • Δ)) (f' Δ) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ u + ε • Δ) Δ 0 := by
    have hsm : HasDerivAt (fun ε : ℝ ↦ ε • Δ) ((1 : ℝ) • Δ) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const Δ
    rw [one_smul] at hsm
    exact hsm.const_add u
  have hf0 : HasFDerivAt f f' (u + (0 : ℝ) • Δ) := by
    simpa only [zero_smul, add_zero] using hf
  exact hf0.comp_hasDerivAt (x := 0) h1

private lemma hasDerivAt_quad_euclid {m : ℕ} (a : ℝ) (uBar u Δ : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * a * ‖(u + ε • Δ) - uBar‖ ^ 2)
      (∑ i : Fin m, a * (u i - uBar i) * Δ i) 0 := by
  have hfn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * a * ‖z - uBar‖ ^ 2)
      (((1 / 2 : ℝ) * a) • (2 • innerSL ℝ (u - uBar))) u := by
    simpa using ((hasFDerivAt_id u).sub_const uBar).norm_sq.const_mul ((1 / 2 : ℝ) * a)
  refine (hasDerivAt_comp_line u Δ hfn).congr_deriv ?_
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [star_trivial]; ring

private lemma hasDerivAt_rateDependentLagrangian_y {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (Δy : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
        ⟨U.y + ε • Δy, U.v, U.F, U.P, U.g⟩ 𝒟 x t)
      (∑ i : Fin 3, (-𝒟.dtXi i - 𝒟.divPhi i + W.ay * (U.y i - UBar.y x t i)) * Δy i) 0 := by
  have hlin : ∀ c : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, (U.y i + ε * Δy i) * c i)
        (∑ i : Fin 3, Δy i * c i) 0 := fun c ↦ HasDerivAt.fun_sum fun i _ ↦ by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Δy i)).const_add (U.y i)).mul_const (c i)
  have hconst := hasDerivAt_const (0 : ℝ) (rateDependentLagrangian law W UBar U 𝒟 x t -
    (-(∑ i : Fin 3, U.y i * 𝒟.dtXi i) - (∑ i : Fin 3, U.y i * 𝒟.divPhi i) +
      (1 / 2 : ℝ) * W.ay * ‖U.y - UBar.y x t‖ ^ 2))
  refine (hconst.add (((hlin 𝒟.dtXi).neg.sub (hlin 𝒟.divPhi)).add
    (hasDerivAt_quad_euclid W.ay (UBar.y x t) U.y Δy))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateDependentLagrangian_apply, rateDependentJetPairing_apply,
      rateDependentPotential_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
    ring
  · rw [zero_add]; simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasDerivAt_rateDependentLagrangian_v {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (Δv : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
        ⟨U.y, U.v + ε • Δv, U.F, U.P, U.g⟩ 𝒟 x t)
      (∑ i : Fin 3, (-law.rho0 x * 𝒟.dtGamma i - 𝒟.xi i + W.av * (U.v i - UBar.v x t i)) * Δv i)
      0 := by
  have hgam : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, -law.rho0 x * (U.v i + ε * Δv i) * 𝒟.dtGamma i)
      (∑ i : Fin 3, -law.rho0 x * Δv i * 𝒟.dtGamma i) 0 := HasDerivAt.fun_sum fun i _ ↦ by
    have hd : HasDerivAt (fun ε : ℝ ↦ U.v i + ε * Δv i) (Δv i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δv i)).const_add (U.v i)
    simpa using (hd.const_mul (-law.rho0 x)).mul_const (𝒟.dtGamma i)
  have hxi : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, 𝒟.xi i * (U.v i + ε * Δv i))
      (∑ i : Fin 3, 𝒟.xi i * Δv i) 0 := HasDerivAt.fun_sum fun i _ ↦ by
    have hd : HasDerivAt (fun ε : ℝ ↦ U.v i + ε * Δv i) (Δv i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Δv i)).const_add (U.v i)
    simpa using hd.const_mul (𝒟.xi i)
  have hconst := hasDerivAt_const (0 : ℝ) (rateDependentLagrangian law W UBar U 𝒟 x t -
    ((∑ i : Fin 3, -law.rho0 x * U.v i * 𝒟.dtGamma i) - (∑ i : Fin 3, 𝒟.xi i * U.v i) +
      (1 / 2 : ℝ) * W.av * ‖U.v - UBar.v x t‖ ^ 2))
  refine (hconst.add ((hgam.sub hxi).add
    (hasDerivAt_quad_euclid W.av (UBar.v x t) U.v Δv))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateDependentLagrangian_apply, rateDependentJetPairing_apply,
      rateDependentPotential_apply, Pi.add_apply, Pi.sub_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib]
    ring
  · rw [zero_add]; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasDerivAt_rateDependentLagrangian_F {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hN : ∀ k l, DifferentiableAt ℝ (fun F' ↦ law.stressN F' U.P k l) U.F)
    (hr : ∀ α : Fin M, DifferentiableAt ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F)
    (ΔF : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
        ⟨U.y, U.v, U.F + ε • ΔF, U.P, U.g⟩ 𝒟 x t)
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1)) -
          (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
            fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) -
          (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
            fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1)) -
          𝒟.Phi i j +
          shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F * (U.F i j - UBar.F x t i j)) *
        ΔF i j) 0 := by
  have hpot := hasDerivAt_comp_line U.F ΔF
    (hasFDerivAt_shiftedPowerPotential_matrix W.aF W.bF hp (UBar.F x t) U.F)
  have hN_c : HasDerivAt (fun ε : ℝ ↦ ∑ k : Fin 3, ∑ l : Fin 3,
        law.stressN (U.F + ε • ΔF) U.P k l * 𝒟.gradGamma k l)
      (∑ k : Fin 3, ∑ l : Fin 3,
        fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F ΔF * 𝒟.gradGamma k l) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (hasDerivAt_comp_line U.F ΔF (hN k l).hasFDerivAt).mul_const (𝒟.gradGamma k l)
  have hPi_c : HasDerivAt (fun ε : ℝ ↦ ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
        law.slipRate α (U.F + ε • ΔF) U.P U.g * law.slipDir α r *
          ∑ k : Fin 3, law.slipNormal α k * U.P k s)
      (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
        fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F ΔF * law.slipDir α r *
          ∑ k : Fin 3, law.slipNormal α k * U.P k s) 0 :=
    HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun s _ ↦ (HasDerivAt.fun_sum fun α _ ↦
      ((hasDerivAt_comp_line U.F ΔF (hr α).hasFDerivAt).mul_const (law.slipDir α r)).mul_const
        (∑ k : Fin 3, law.slipNormal α k * U.P k s)).const_mul (𝒟.Pi r s)
  have hGam_c : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M, ∑ β : Fin M,
        𝒟.CapGamma α * law.hardening α β U.g * law.slipRate β (U.F + ε • ΔF) U.P U.g)
      (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
        fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F ΔF) 0 :=
    HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun β _ ↦
      (hasDerivAt_comp_line U.F ΔF (hr β).hasFDerivAt).const_mul
        (𝒟.CapGamma α * law.hardening α β U.g)
  have hPhi_c : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * (U.F + ε • ΔF) i j)
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * ΔF i j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ΔF i j)).const_add (U.F i j)).const_mul
        (𝒟.Phi i j)
  have hconst := hasDerivAt_const (0 : ℝ) (rateDependentLagrangian law W UBar U 𝒟 x t -
    ((∑ k : Fin 3, ∑ l : Fin 3, law.stressN U.F U.P k l * 𝒟.gradGamma k l) -
      (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M, law.slipRate α U.F U.P U.g *
        law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) -
      (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
        law.slipRate β U.F U.P U.g) -
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * U.F i j) +
      shiftedPowerPotential W.aF W.bF W.p (UBar.F x t) U.F))
  refine (hconst.add ((((hN_c.sub hPi_c).sub hGam_c).sub hPhi_c).add hpot)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateDependentLagrangian_apply, rateDependentJetPairing_apply,
      rateDependentPotential_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.sub_apply, mul_add, Finset.sum_add_distrib]
    ring
  · have hpot_eq : frobInnerCLM (shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F •
        (U.F - UBar.F x t)) ΔF = ∑ i : Fin 3, ∑ j : Fin 3,
        shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F * (U.F i j - UBar.F x t i j) * ΔF i j := by
      rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hN_ex : (∑ k : Fin 3, ∑ l : Fin 3,
          fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F ΔF * 𝒟.gradGamma k l) =
        ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1)) * ΔF i j := by
      have h1 : (∑ k : Fin 3, ∑ l : Fin 3,
            fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F ΔF * 𝒟.gradGamma k l) =
          ∑ k : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1) * ΔF i j :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [fderiv_matrix_expand _ U.F ΔF, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hb : ∀ k : Fin 3, (∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1) * ΔF i j) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1) * ΔF i j :=
        fun k ↦ sum_swap_3 _
      rw [h1, Finset.sum_congr rfl (fun k _ ↦ hb k), sum_swap_3]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        sum2_mul_right _ _ _ _
    have hPi_ex : (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
          fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F ΔF * law.slipDir α r *
            ∑ k : Fin 3, law.slipNormal α k * U.P k s) =
        ∑ i : Fin 3, ∑ j : Fin 3, (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
          fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
            law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) * ΔF i j := by
      have h1 : (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
            fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F ΔF * law.slipDir α r *
              ∑ k : Fin 3, law.slipNormal α k * U.P k s) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ α : Fin M, ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi r s *
            (fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) * ΔF i j :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ by
            rw [fderiv_matrix_expand _ U.F ΔF, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      have ha : ∀ r s : Fin 3, (∑ α : Fin M, ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi r s *
          (fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
            law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) * ΔF i j) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin M, 𝒟.Pi r s *
            (fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) * ΔF i j :=
        fun _ _ ↦ sum_swap_3 _
      have hb : ∀ r : Fin 3, (∑ s : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin M, 𝒟.Pi r s *
          (fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
            law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) * ΔF i j) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 3, ∑ α : Fin M, 𝒟.Pi r s *
            (fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) * ΔF i j :=
        fun _ ↦ sum_swap_3 _
      rw [h1, Finset.sum_congr rfl (fun r _ ↦ Finset.sum_congr rfl (fun s _ ↦ ha r s)),
        Finset.sum_congr rfl (fun r _ ↦ hb r), sum_swap_3]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
        (Finset.sum_mul _ _ _).symm).trans
        ((sum2_mul_right _ _ _ _).trans (congrArg (· * ΔF i j) ?_))
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        simp only [Finset.mul_sum, mul_assoc]
    have hGam_ex : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
          fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F ΔF) =
        ∑ i : Fin 3, ∑ j : Fin 3, (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
          fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1)) * ΔF i j := by
      have h1 : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
            fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F ΔF) =
          ∑ α : Fin M, ∑ β : Fin M, ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.CapGamma α *
            law.hardening α β U.g *
            fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1) * ΔF i j :=
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
          rw [fderiv_matrix_expand _ U.F ΔF, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      have ha : ∀ α : Fin M, (∑ β : Fin M, ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.CapGamma α *
          law.hardening α β U.g *
          fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1) * ΔF i j) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
            fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1) * ΔF i j :=
        fun _ ↦ sum_swap_3 _
      rw [h1, Finset.sum_congr rfl (fun α _ ↦ ha α), sum_swap_3]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        sum2_mul_right _ _ _ _
    rw [zero_add]
    have hcomb : (∑ k : Fin 3, ∑ l : Fin 3,
          fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F ΔF * 𝒟.gradGamma k l) -
        (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
          fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F ΔF * law.slipDir α r *
            ∑ k : Fin 3, law.slipNormal α k * U.P k s) -
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
          fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F ΔF) -
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * ΔF i j) +
        frobInnerCLM (shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F •
          (U.F - UBar.F x t)) ΔF =
        (∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun F' ↦ law.stressN F' U.P k l) U.F (Matrix.single i j 1)) * ΔF i j) -
          (∑ i : Fin 3, ∑ j : Fin 3, (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
            fderiv ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F (Matrix.single i j 1) *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U.P k s) * ΔF i j) -
          (∑ i : Fin 3, ∑ j : Fin 3, (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
            law.hardening α β U.g *
            fderiv ℝ (fun F' ↦ law.slipRate β F' U.P U.g) U.F (Matrix.single i j 1)) * ΔF i j) -
          (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * ΔF i j) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F *
              (U.F i j - UBar.F x t i j) * ΔF i j) := by
      exact congrArg₂ (· + ·)
        (congrArg₂ (· - ·)
          (congrArg₂ (· - ·) (congrArg₂ (· - ·) hN_ex hPi_ex) hGam_ex)
          rfl)
        hpot_eq
    exact hcomb.trans (sum2_combine5 _ _ _ _ _ _ _ _)

private lemma hasDerivAt_rateDependentLagrangian_P {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hN : ∀ k l, DifferentiableAt ℝ (fun P' ↦ law.stressN U.F P' k l) U.P)
    (hr : ∀ α : Fin M, DifferentiableAt ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P)
    (ΔP : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
        ⟨U.y, U.v, U.F, U.P + ε • ΔP, U.g⟩ 𝒟 x t)
      (∑ r : Fin 3, ∑ s : Fin 3,
        ((∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) -
          𝒟.dtPi r s -
          (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
            fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
          (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
            law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) -
          (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
            fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1)) +
          shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P * (U.P r s - UBar.P x t r s)) *
        ΔP r s) 0 := by
  have hpot := hasDerivAt_comp_line U.P ΔP
    (hasFDerivAt_shiftedPowerPotential_matrix W.aP W.bP hp (UBar.P x t) U.P)
  have hN_c : HasDerivAt (fun ε : ℝ ↦ ∑ k : Fin 3, ∑ l : Fin 3,
        law.stressN U.F (U.P + ε • ΔP) k l * 𝒟.gradGamma k l)
      (∑ k : Fin 3, ∑ l : Fin 3,
        fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P ΔP * 𝒟.gradGamma k l) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (hasDerivAt_comp_line U.P ΔP (hN k l).hasFDerivAt).mul_const (𝒟.gradGamma k l)
  have hdtPi : HasDerivAt (fun ε : ℝ ↦ ∑ r : Fin 3, ∑ s : Fin 3, (U.P + ε • ΔP) r s * 𝒟.dtPi r s)
      (∑ r : Fin 3, ∑ s : Fin 3, ΔP r s * 𝒟.dtPi r s) 0 :=
    HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun s _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ΔP r s)).const_add (U.P r s)).mul_const
        (𝒟.dtPi r s)
  have hPi_c : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
        law.slipRate α U.F (U.P + ε • ΔP) U.g * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * (U.P + ε • ΔP) k j)
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
        ((fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P ΔP * law.slipDir α i) *
            (∑ k : Fin 3, law.slipNormal α k * U.P k j) +
          (law.slipRate α U.F U.P U.g * law.slipDir α i) *
            (∑ k : Fin 3, law.slipNormal α k * ΔP k j))) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (HasDerivAt.fun_sum fun α _ ↦ by
      have ha := (hasDerivAt_comp_line U.P ΔP (hr α).hasFDerivAt).mul_const (law.slipDir α i)
      have hb : HasDerivAt (fun ε : ℝ ↦ ∑ k : Fin 3, law.slipNormal α k * (U.P + ε • ΔP) k j)
          (∑ k : Fin 3, law.slipNormal α k * ΔP k j) 0 := HasDerivAt.fun_sum fun k _ ↦ by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ΔP k j)).const_add
          (U.P k j)).const_mul (law.slipNormal α k)
      have hm := ha.mul hb
      rw [zero_smul, add_zero] at hm
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul])).const_mul (𝒟.Pi i j)
  have hGam_c : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M, ∑ β : Fin M,
        𝒟.CapGamma α * law.hardening α β U.g * law.slipRate β U.F (U.P + ε • ΔP) U.g)
      (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
        fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P ΔP) 0 :=
    HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun β _ ↦
      (hasDerivAt_comp_line U.P ΔP (hr β).hasFDerivAt).const_mul
        (𝒟.CapGamma α * law.hardening α β U.g)
  have hconst := hasDerivAt_const (0 : ℝ) (rateDependentLagrangian law W UBar U 𝒟 x t -
    ((∑ k : Fin 3, ∑ l : Fin 3, law.stressN U.F U.P k l * 𝒟.gradGamma k l) -
      (∑ r : Fin 3, ∑ s : Fin 3, U.P r s * 𝒟.dtPi r s) -
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M, law.slipRate α U.F U.P U.g *
        law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
      (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
        law.slipRate β U.F U.P U.g) +
      shiftedPowerPotential W.aP W.bP W.p (UBar.P x t) U.P))
  refine (hconst.add ((((hN_c.sub hdtPi).sub hPi_c).sub hGam_c).add hpot)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · have hsplit_eps : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          law.slipRate α U.F (U.P + ε • ΔP) U.g * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * (U.P + ε • ΔP) k j) =
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          law.slipRate α U.F (U.P + ε • ΔP) U.g * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          law.slipRate α U.F (U.P + ε • ΔP) U.g * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * (ε * ΔP k j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun α _ ↦ by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hdt_eps : (∑ r : Fin 3, ∑ s : Fin 3, (U.P + ε • ΔP) r s * 𝒟.dtPi r s) =
        (∑ r : Fin 3, ∑ s : Fin 3, U.P r s * 𝒟.dtPi r s) +
        (∑ r : Fin 3, ∑ s : Fin 3, ε * ΔP r s * 𝒟.dtPi r s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [rateDependentLagrangian_apply, rateDependentJetPairing_apply,
      rateDependentPotential_apply, Pi.add_apply, Pi.sub_apply]
    linarith [hsplit_eps, hdt_eps]
  · have hpot_eq : frobInnerCLM (shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P •
        (U.P - UBar.P x t)) ΔP = ∑ r : Fin 3, ∑ s : Fin 3,
        shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P * (U.P r s - UBar.P x t r s) * ΔP r s := by
      rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        simp [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hN_ex : (∑ k : Fin 3, ∑ l : Fin 3,
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P ΔP * 𝒟.gradGamma k l) =
        ∑ r : Fin 3, ∑ s : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) * ΔP r s := by
      have h1 : (∑ k : Fin 3, ∑ l : Fin 3,
            fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P ΔP * 𝒟.gradGamma k l) =
          ∑ k : Fin 3, ∑ l : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1) * ΔP r s :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [fderiv_matrix_expand _ U.P ΔP, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hb : ∀ k : Fin 3, (∑ l : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1) * ΔP r s) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1) * ΔP r s :=
        fun k ↦ sum_swap_3 _
      rw [h1, Finset.sum_congr rfl (fun k _ ↦ hb k), sum_swap_3]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
        sum2_mul_right _ _ _ _
    have hPi1_ex : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P ΔP * law.slipDir α i) *
            ∑ k : Fin 3, law.slipNormal α k * U.P k j) =
        ∑ r : Fin 3, ∑ s : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
            law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) * ΔP r s := by
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
            (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P ΔP * law.slipDir α i) *
              ∑ k : Fin 3, law.slipNormal α k * U.P k j) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin M, ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi i j *
            (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) * ΔP r s :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ by
            rw [fderiv_matrix_expand _ U.P ΔP, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by
              rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ by ring
      have ha : ∀ i j : Fin 3, (∑ α : Fin M, ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi i j *
          (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
            law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) * ΔP r s) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ α : Fin M, 𝒟.Pi i j *
            (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) * ΔP r s :=
        fun _ _ ↦ sum_swap_3 _
      have hb : ∀ i : Fin 3, (∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, ∑ α : Fin M, 𝒟.Pi i j *
          (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
            law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) * ΔP r s) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ j : Fin 3, ∑ α : Fin M, 𝒟.Pi i j *
            (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) * ΔP r s :=
        fun _ ↦ sum_swap_3 _
      rw [h1, Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ha i j)),
        Finset.sum_congr rfl (fun i _ ↦ hb i), sum_swap_3]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        (Finset.sum_mul _ _ _).symm).trans
        ((sum2_mul_right _ _ _ _).trans (congrArg (· * ΔP r s) ?_))
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Finset.mul_sum, mul_assoc]
    have hPi2_ex : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          (law.slipRate α U.F U.P U.g * law.slipDir α i) *
            ∑ k : Fin 3, law.slipNormal α k * ΔP k j) =
        ∑ r : Fin 3, ∑ s : Fin 3, (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
          law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) * ΔP r s := by
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
            (law.slipRate α U.F U.P U.g * law.slipDir α i) *
              ∑ k : Fin 3, law.slipNormal α k * ΔP k j) =
          ∑ j : Fin 3, ∑ i : Fin 3, ∑ α : Fin M, ∑ r : Fin 3, 𝒟.Pi i j *
            (law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) * ΔP r j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ by
            rw [← mul_assoc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
      have ha : ∀ s : Fin 3, (∑ i : Fin 3, ∑ α : Fin M, ∑ r : Fin 3, 𝒟.Pi i s *
          (law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) * ΔP r s) =
          ∑ r : Fin 3, ∑ i : Fin 3, ∑ α : Fin M, 𝒟.Pi i s *
            (law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) * ΔP r s :=
        fun _ ↦ (sum_swap_3 _).trans (sum_swap_3 _)
      rw [h1, Finset.sum_congr rfl (fun s _ ↦ ha s), Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      refine (Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm).trans
        (((Finset.sum_mul _ _ _).symm).trans (congrArg (· * ΔP r s) ?_))
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have hGam_ex : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
          fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P ΔP) =
        ∑ r : Fin 3, ∑ s : Fin 3, (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
          fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1)) * ΔP r s := by
      have h1 : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
            fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P ΔP) =
          ∑ α : Fin M, ∑ β : Fin M, ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.CapGamma α *
            law.hardening α β U.g *
            fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1) * ΔP r s :=
        Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
          rw [fderiv_matrix_expand _ U.P ΔP, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
      have ha : ∀ α : Fin M, (∑ β : Fin M, ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.CapGamma α *
          law.hardening α β U.g *
          fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1) * ΔP r s) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
            fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1) * ΔP r s :=
        fun _ ↦ sum_swap_3 _
      rw [h1, Finset.sum_congr rfl (fun α _ ↦ ha α), sum_swap_3]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
        sum2_mul_right _ _ _ _
    have hdt : (∑ r : Fin 3, ∑ s : Fin 3, ΔP r s * 𝒟.dtPi r s) =
        ∑ r : Fin 3, ∑ s : Fin 3, 𝒟.dtPi r s * ΔP r s :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hPi_split : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          ((fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P ΔP * law.slipDir α i) *
              (∑ k : Fin 3, law.slipNormal α k * U.P k j) +
            (law.slipRate α U.F U.P U.g * law.slipDir α i) *
              (∑ k : Fin 3, law.slipNormal α k * ΔP k j))) =
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P ΔP * law.slipDir α i) *
            ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          (law.slipRate α U.F U.P U.g * law.slipDir α i) *
            ∑ k : Fin 3, law.slipNormal α k * ΔP k j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_add, ← Finset.sum_add_distrib]
    rw [zero_add, hPi_split]
    have hcomb : (∑ k : Fin 3, ∑ l : Fin 3,
          fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P ΔP * 𝒟.gradGamma k l) -
        (∑ r : Fin 3, ∑ s : Fin 3, ΔP r s * 𝒟.dtPi r s) -
        ((∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          (fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P ΔP * law.slipDir α i) *
            ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          (law.slipRate α U.F U.P U.g * law.slipDir α i) *
            ∑ k : Fin 3, law.slipNormal α k * ΔP k j)) -
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g *
          fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P ΔP) +
        frobInnerCLM (shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P •
          (U.P - UBar.P x t)) ΔP =
        (∑ r : Fin 3, ∑ s : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P' ↦ law.stressN U.F P' k l) U.P (Matrix.single r s 1)) * ΔP r s) -
          (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.dtPi r s * ΔP r s) -
          ((∑ r : Fin 3, ∑ s : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
            fderiv ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P (Matrix.single r s 1) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) * ΔP r s) +
          (∑ r : Fin 3, ∑ s : Fin 3, (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin M,
            law.slipRate α U.F U.P U.g * law.slipDir α i * law.slipNormal α r) * ΔP r s)) -
          (∑ r : Fin 3, ∑ s : Fin 3, (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
            law.hardening α β U.g *
            fderiv ℝ (fun P' ↦ law.slipRate β U.F P' U.g) U.P (Matrix.single r s 1)) * ΔP r s) +
          (∑ r : Fin 3, ∑ s : Fin 3,
            shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P *
              (U.P r s - UBar.P x t r s) * ΔP r s) := by
      exact congrArg₂ (· + ·)
        (congrArg₂ (· - ·)
          (congrArg₂ (· - ·) (congrArg₂ (· - ·) hN_ex hdt) (congrArg₂ (· + ·) hPi1_ex hPi2_ex))
          hGam_ex)
        hpot_eq
    refine hcomb.trans ?_
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma hasDerivAt_rateDependentLagrangian_g {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hr : ∀ β : Fin M, DifferentiableAt ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g)
    (hh : ∀ κ β : Fin M, DifferentiableAt ℝ (fun g' ↦ law.hardening κ β g') U.g)
    (Δg : EuclideanSpace ℝ (Fin M)) :
    HasDerivAt (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
        ⟨U.y, U.v, U.F, U.P, U.g + ε • Δg⟩ 𝒟 x t)
      (∑ α : Fin M,
        (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
            fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
              law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
          𝒟.dtCapGamma α -
          (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
            fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
              law.slipRate β U.F U.P U.g) -
          (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
            fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1)) +
          shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g α - UBar.g x t α)) *
        Δg α) 0 := by
  have hpot := hasDerivAt_comp_line U.g Δg
    (hasFDerivAt_shiftedPowerPotential W.ag W.bg hp (UBar.g x t) U.g)
  have hPi_c : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
        law.slipRate κ U.F U.P (U.g + ε • Δg) * law.slipDir κ i *
          ∑ k : Fin 3, law.slipNormal κ k * U.P k j)
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
        fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g Δg * law.slipDir κ i *
          ∑ k : Fin 3, law.slipNormal κ k * U.P k j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (HasDerivAt.fun_sum fun κ _ ↦
      ((hasDerivAt_comp_line U.g Δg (hr κ).hasFDerivAt).mul_const (law.slipDir κ i)).mul_const
        (∑ k : Fin 3, law.slipNormal κ k * U.P k j)).const_mul (𝒟.Pi i j)
  have hdtG : HasDerivAt (fun ε : ℝ ↦ ∑ α : Fin M, (U.g + ε • Δg) α * 𝒟.dtCapGamma α)
      (∑ α : Fin M, Δg α * 𝒟.dtCapGamma α) 0 := HasDerivAt.fun_sum fun α _ ↦ by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Δg α)).const_add (U.g α)).mul_const
      (𝒟.dtCapGamma α)
  have hGam_c : HasDerivAt (fun ε : ℝ ↦ ∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
        law.hardening κ β (U.g + ε • Δg) * law.slipRate β U.F U.P (U.g + ε • Δg))
      (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
        (fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g Δg * law.slipRate β U.F U.P U.g +
          law.hardening κ β U.g * fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g Δg)) 0 :=
    HasDerivAt.fun_sum fun κ _ ↦ HasDerivAt.fun_sum fun β _ ↦ by
      have hm := (hasDerivAt_comp_line U.g Δg (hh κ β).hasFDerivAt).mul
        (hasDerivAt_comp_line U.g Δg (hr β).hasFDerivAt)
      simp only [zero_smul, add_zero] at hm
      exact (hm.const_mul (𝒟.CapGamma κ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ε ↦ by simp [mul_assoc])
  have hconst := hasDerivAt_const (0 : ℝ) (rateDependentLagrangian law W UBar U 𝒟 x t -
    (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M, law.slipRate κ U.F U.P U.g *
        law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
      (∑ α : Fin M, U.g α * 𝒟.dtCapGamma α) -
      (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
        law.slipRate β U.F U.P U.g) +
      shiftedPowerPotential W.ag W.bg W.p (UBar.g x t) U.g))
  refine (hconst.add (((hPi_c.neg.sub hdtG).sub hGam_c).add hpot)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateDependentLagrangian_apply, rateDependentJetPairing_apply,
      rateDependentPotential_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.neg_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  · have hpot_eq : innerSL ℝ (shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g •
        (U.g - UBar.g x t)) Δg = ∑ α : Fin M, shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g *
          (U.g α - UBar.g x t α) * Δg α := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [star_trivial]; ring
    have hPi_ex : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g Δg * law.slipDir κ i *
            ∑ k : Fin 3, law.slipNormal κ k * U.P k j) =
        ∑ α : Fin M, (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) * Δg α := by
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
            fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g Δg * law.slipDir κ i *
              ∑ k : Fin 3, law.slipNormal κ k * U.P k j) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ κ : Fin M, ∑ α : Fin M, 𝒟.Pi i j *
            (fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
              law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) * Δg α :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun κ _ ↦ by
            rw [fderiv_euclid_expand _ U.g Δg, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ ↦ by ring
      have ha : ∀ i j : Fin 3, (∑ κ : Fin M, ∑ α : Fin M, 𝒟.Pi i j *
          (fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) * Δg α) =
          ∑ α : Fin M, ∑ κ : Fin M, 𝒟.Pi i j *
            (fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
              law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) * Δg α :=
        fun _ _ ↦ Finset.sum_comm
      have hb : ∀ i : Fin 3, (∑ j : Fin 3, ∑ α : Fin M, ∑ κ : Fin M, 𝒟.Pi i j *
          (fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) * Δg α) =
          ∑ α : Fin M, ∑ j : Fin 3, ∑ κ : Fin M, 𝒟.Pi i j *
            (fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
              law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) * Δg α :=
        fun _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ha i j)),
        Finset.sum_congr rfl (fun i _ ↦ hb i), Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        (Finset.sum_mul _ _ _).symm).trans ((sum2_mul_right _ _ _ _).trans (congrArg (· * Δg α) ?_))
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        (Finset.mul_sum _ _ _).symm.trans (congrArg (𝒟.Pi i j * ·)
          (Finset.sum_congr rfl fun κ _ ↦ by ring))
    have hGam_ex : (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
          (fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g Δg * law.slipRate β U.F U.P U.g +
            law.hardening κ β U.g * fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g Δg)) =
        (∑ α : Fin M, (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
          fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
            law.slipRate β U.F U.P U.g) * Δg α) +
        (∑ α : Fin M, (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
          fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g
            (EuclideanSpace.single α 1)) * Δg α) := by
      have hsplit : (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
            (fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g Δg * law.slipRate β U.F U.P U.g +
              law.hardening κ β U.g * fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g Δg)) =
          (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
            fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g Δg * law.slipRate β U.F U.P U.g) +
          (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
            fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g Δg) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun κ _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun β _ ↦ by ring
      have h1 : (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
            fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g Δg * law.slipRate β U.F U.P U.g) =
          ∑ α : Fin M, (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
            fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
              law.slipRate β U.F U.P U.g) * Δg α := by
        have h1a : (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
              fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g Δg * law.slipRate β U.F U.P U.g) =
            ∑ κ : Fin M, ∑ β : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ *
              fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
                law.slipRate β U.F U.P U.g * Δg α :=
          Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun β _ ↦ by
            rw [fderiv_euclid_expand _ U.g Δg, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun α _ ↦ by ring
        have h1b : ∀ κ : Fin M, (∑ β : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ *
            fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
              law.slipRate β U.F U.P U.g * Δg α) =
            ∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
              fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
                law.slipRate β U.F U.P U.g * Δg α :=
          fun _ ↦ Finset.sum_comm
        rw [h1a, Finset.sum_congr rfl (fun κ _ ↦ h1b κ), Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ sum2_mul_right _ _ _ _
      have h2 : (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
            fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g Δg) =
          ∑ α : Fin M, (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
            fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g
              (EuclideanSpace.single α 1)) * Δg α := by
        have h2a : (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
              fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g Δg) =
            ∑ κ : Fin M, ∑ β : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
              fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g
                (EuclideanSpace.single α 1) * Δg α :=
          Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun β _ ↦ by
            rw [fderiv_euclid_expand _ U.g Δg, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ ↦ by ring
        have h2b : ∀ κ : Fin M, (∑ β : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
            fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1) * Δg α) =
            ∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
              fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g
                (EuclideanSpace.single α 1) * Δg α :=
          fun _ ↦ Finset.sum_comm
        rw [h2a, Finset.sum_congr rfl (fun κ _ ↦ h2b κ), Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ sum2_mul_right _ _ _ _
      rw [hsplit, h1, h2]
    have hdt : (∑ α : Fin M, Δg α * 𝒟.dtCapGamma α) = ∑ α : Fin M, 𝒟.dtCapGamma α * Δg α :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hneg_pi : -(∑ α : Fin M, (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) * Δg α) =
        ∑ α : Fin M, (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j)) * Δg α := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ (neg_mul _ _).symm
    have hneg_pi_full : -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g Δg * law.slipDir κ i *
            ∑ k : Fin 3, law.slipNormal κ k * U.P k j) =
        ∑ α : Fin M, (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j)) * Δg α :=
      (congrArg Neg.neg hPi_ex).trans hneg_pi
    rw [zero_add]
    have hcomb : -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g Δg * law.slipDir κ i *
            ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
        (∑ α : Fin M, Δg α * 𝒟.dtCapGamma α) -
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
          (fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g Δg * law.slipRate β U.F U.P U.g +
            law.hardening κ β U.g * fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g Δg)) +
        innerSL ℝ (shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g •
          (U.g - UBar.g x t)) Δg =
        (∑ α : Fin M, (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
            fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
              law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j)) * Δg α) -
          (∑ α : Fin M, 𝒟.dtCapGamma α * Δg α) -
          ((∑ α : Fin M, (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
            fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
              law.slipRate β U.F U.P U.g) * Δg α) +
          (∑ α : Fin M, (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
            fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g
              (EuclideanSpace.single α 1)) * Δg α)) +
          (∑ α : Fin M, shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g *
            (U.g α - UBar.g x t α) * Δg α) := by
      exact congrArg₂ (· + ·)
        (congrArg₂ (· - ·) (congrArg₂ (· - ·) hneg_pi_full hdt) hGam_ex)
        hpot_eq
    refine hcomb.trans ?_
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- Exact pointwise DtP stationarity theorem: for $p > 2$ and differentiable constitutive maps,
the directional derivatives of $\mathcal{L}_H(\cdot, \mathcal{D}, x, t)$ vanish at $U$ along every
variation $(\Delta y, \Delta v, \Delta F, \Delta P, \Delta g)$ if and only if
`IsRateDependentDtPStationary law W UBar U 𝒟 x t` holds. -/
theorem rateDependentLagrangian_stationary_iff {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (U : RateDependentPrimalPoint M) (𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hNF : ∀ k l, DifferentiableAt ℝ (fun F' ↦ law.stressN F' U.P k l) U.F)
    (hNP : ∀ k l, DifferentiableAt ℝ (fun P' ↦ law.stressN U.F P' k l) U.P)
    (hrF : ∀ α : Fin M, DifferentiableAt ℝ (fun F' ↦ law.slipRate α F' U.P U.g) U.F)
    (hrP : ∀ α : Fin M, DifferentiableAt ℝ (fun P' ↦ law.slipRate α U.F P' U.g) U.P)
    (hrg : ∀ β : Fin M, DifferentiableAt ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g)
    (hh : ∀ κ β : Fin M, DifferentiableAt ℝ (fun g' ↦ law.hardening κ β g') U.g) :
    ((∀ Δy : EuclideanSpace ℝ (Fin 3),
        deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
          ⟨U.y + ε • Δy, U.v, U.F, U.P, U.g⟩ 𝒟 x t) 0 = 0) ∧
      (∀ Δv : EuclideanSpace ℝ (Fin 3),
        deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
          ⟨U.y, U.v + ε • Δv, U.F, U.P, U.g⟩ 𝒟 x t) 0 = 0) ∧
      (∀ ΔF : Matrix (Fin 3) (Fin 3) ℝ,
        deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
          ⟨U.y, U.v, U.F + ε • ΔF, U.P, U.g⟩ 𝒟 x t) 0 = 0) ∧
      (∀ ΔP : Matrix (Fin 3) (Fin 3) ℝ,
        deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
          ⟨U.y, U.v, U.F, U.P + ε • ΔP, U.g⟩ 𝒟 x t) 0 = 0) ∧
      (∀ Δg : EuclideanSpace ℝ (Fin M),
        deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
          ⟨U.y, U.v, U.F, U.P, U.g + ε • Δg⟩ 𝒟 x t) 0 = 0)) ↔
      IsRateDependentDtPStationary law W UBar U 𝒟 x t := by
  have hy_eq : ∀ Δy, deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
      ⟨U.y + ε • Δy, U.v, U.F, U.P, U.g⟩ 𝒟 x t) 0 = _ := fun Δy ↦
    (hasDerivAt_rateDependentLagrangian_y law W UBar U 𝒟 x t Δy).deriv
  have hv_eq : ∀ Δv, deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
      ⟨U.y, U.v + ε • Δv, U.F, U.P, U.g⟩ 𝒟 x t) 0 = _ := fun Δv ↦
    (hasDerivAt_rateDependentLagrangian_v law W UBar U 𝒟 x t Δv).deriv
  have hF_eq : ∀ ΔF, deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
      ⟨U.y, U.v, U.F + ε • ΔF, U.P, U.g⟩ 𝒟 x t) 0 = _ := fun ΔF ↦
    (hasDerivAt_rateDependentLagrangian_F law W UBar U 𝒟 x t hp hNF hrF ΔF).deriv
  have hP_eq : ∀ ΔP, deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
      ⟨U.y, U.v, U.F, U.P + ε • ΔP, U.g⟩ 𝒟 x t) 0 = _ := fun ΔP ↦
    (hasDerivAt_rateDependentLagrangian_P law W UBar U 𝒟 x t hp hNP hrP ΔP).deriv
  have hg_eq : ∀ Δg, deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
      ⟨U.y, U.v, U.F, U.P, U.g + ε • Δg⟩ 𝒟 x t) 0 = _ := fun Δg ↦
    (hasDerivAt_rateDependentLagrangian_g law W UBar U 𝒟 x t hp hrg hh Δg).deriv
  have heuclid : ∀ {m : ℕ} (c : Fin m → ℝ),
      (∀ Δ : EuclideanSpace ℝ (Fin m), (∑ α : Fin m, c α * Δ α) = 0) ↔ ∀ α, c α = 0 := by
    intro m c; refine ⟨fun h α ↦ ?_, fun h Δ ↦ Finset.sum_eq_zero fun α _ ↦ by rw [h α, zero_mul]⟩
    simpa only [show ∀ β : Fin m, (EuclideanSpace.single α (1 : ℝ)).ofLp β =
      if β = α then 1 else 0 from fun β ↦ Pi.single_apply α (1 : ℝ) β, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h (EuclideanSpace.single α (1 : ℝ))
  have hmat : ∀ (c : Fin 3 → Fin 3 → ℝ),
      (∀ Δ : Matrix (Fin 3) (Fin 3) ℝ, (∑ i : Fin 3, ∑ j : Fin 3, c i j * Δ i j) = 0) ↔
        ∀ i j, c i j = 0 := by
    intro c; refine ⟨fun h i j ↦ ?_, fun h Δ ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h i j, zero_mul]⟩
    have hij := h (Matrix.single i j (1 : ℝ))
    simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero] at hij
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun hm ↦ absurd hm.1.symm ha) (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hij
    simpa using hij
  simp_rw [hy_eq, hv_eq, hF_eq, hP_eq, hg_eq, heuclid, hmat]; rfl

/-- When `hardening` has vanishing derivative in `g` at `U.g` (in particular for constant
hardening), the repaired fifth DtP stationarity equation reduces identically to
`rdPrintedStationaryG = 0`. -/
theorem isRateDependentDtPStationary_fifth_eq_printed_of_const_hardening {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (W : RateDependentWeights)
    (UBar : RateDependentPrimalField M) (U : RateDependentPrimalPoint M)
    (𝒟 : RateDependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hconst : ∀ κ β α : Fin M,
      fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) = 0) :
    (∀ α : Fin M,
      -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g' ↦ law.slipRate κ U.F U.P g') U.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U.P k j) -
        𝒟.dtCapGamma α -
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
          fderiv ℝ (fun g' ↦ law.hardening κ β g') U.g (EuclideanSpace.single α 1) *
            law.slipRate β U.F U.P U.g) -
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U.g *
          fderiv ℝ (fun g' ↦ law.slipRate β U.F U.P g') U.g (EuclideanSpace.single α 1)) +
        shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g α - UBar.g x t α) = 0) ↔
      ∀ α : Fin M, rdPrintedStationaryG law W UBar U 𝒟 x t α = 0 :=
  forall_congr' fun α ↦ by simp [rdPrintedStationaryG_apply, hconst _ _ α]

/-- Genuine-carrier counterexample on the 3D unit ball $B(0, 1)$ showing that the printed fifth
stationarity equation of line 346 (without $-\Gamma^\kappa (\partial h_{\kappa\beta}/\partial
g^\alpha) r^\beta$) admits a point `U_printed` solving all five printed equations while failing
to be a stationary point of $\mathcal{L}_H$ (`deriv` along $g + \varepsilon e_0$ is $-1 \neq 0$)
and violating the true DtP stationarity identity. -/
theorem rateDependent_line346_omitted_hardening_deriv_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let DΩ : GaussGreenBundle 3 := ballGaussGreenBundle3 0 1
    let law : RateDependentConstitutiveLaw 1 :=
      { rho0 := fun _ ↦ 1, stressN := fun F _ ↦ F, slipRate := fun _ _ _ _ ↦ 1,
        slipDir := fun _ ↦ EuclideanSpace.single 0 1,
        slipNormal := fun _ ↦ EuclideanSpace.single 1 1, hardening := fun _ _ g ↦ g 0 }
    let W : RateDependentWeights := ⟨1, 1, 1, 1, 1, 1, 1, 1, 4⟩
    let UBar : RateDependentPrimalField 1 := 0
    let D : RateDependentDualField 1 :=
      { xi := 0, gamma := 0, Phi := 0, Pi := 0
        CapGamma := fun _ t ↦ (1 + 2 * t - 3 * t ^ 2) • EuclideanSpace.single 0 1 }
    let 𝒟 : RateDependentDualJet 1 := rateDependentDualJetAt D 0 0
    let U_printed : RateDependentPrimalPoint 1 :=
      { y := 0, v := 0, F := 0, P := 0, g := EuclideanSpace.single 0 1 }
    IsGaussGreenBoundaryDomain Ω DΩ ∧
      (∀ x ∈ Ω, 0 < law.rho0 x) ∧ (∀ x ∈ Ω, D.CapGamma x 1 = 0) ∧
      ((∀ i : Fin 3, -𝒟.dtXi i - 𝒟.divPhi i + W.ay * (U_printed.y i - UBar.y 0 0 i) = 0) ∧
        (∀ i : Fin 3, -law.rho0 0 * 𝒟.dtGamma i - 𝒟.xi i +
          W.av * (U_printed.v i - UBar.v 0 0 i) = 0) ∧
        (∀ i j : Fin 3,
          (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun F' ↦ law.stressN F' U_printed.P k l) U_printed.F
                (Matrix.single i j 1)) -
            (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin 1,
              fderiv ℝ (fun F' ↦ law.slipRate α F' U_printed.P U_printed.g) U_printed.F
                (Matrix.single i j 1) * law.slipDir α r *
                ∑ k : Fin 3, law.slipNormal α k * U_printed.P k s) -
            (∑ α : Fin 1, ∑ β : Fin 1, 𝒟.CapGamma α * law.hardening α β U_printed.g *
              fderiv ℝ (fun F' ↦ law.slipRate β F' U_printed.P U_printed.g) U_printed.F
                (Matrix.single i j 1)) -
            𝒟.Phi i j +
            shiftedPowerScale W.aF W.bF W.p (UBar.F 0 0) U_printed.F *
              (U_printed.F i j - UBar.F 0 0 i j) = 0) ∧
        (∀ r s : Fin 3,
          (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun P' ↦ law.stressN U_printed.F P' k l) U_printed.P
                (Matrix.single r s 1)) - 𝒟.dtPi r s -
            (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin 1,
              fderiv ℝ (fun P' ↦ law.slipRate α U_printed.F P' U_printed.g) U_printed.P
                (Matrix.single r s 1) * law.slipDir α i *
                ∑ k : Fin 3, law.slipNormal α k * U_printed.P k j) -
            (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin 1,
              law.slipRate α U_printed.F U_printed.P U_printed.g *
                law.slipDir α i * law.slipNormal α r) -
            (∑ α : Fin 1, ∑ β : Fin 1, 𝒟.CapGamma α * law.hardening α β U_printed.g *
              fderiv ℝ (fun P' ↦ law.slipRate β U_printed.F P' U_printed.g) U_printed.P
                (Matrix.single r s 1)) +
            shiftedPowerScale W.aP W.bP W.p (UBar.P 0 0) U_printed.P *
              (U_printed.P r s - UBar.P 0 0 r s) = 0) ∧
        (∀ α : Fin 1, rdPrintedStationaryG law W UBar U_printed 𝒟 0 0 α = 0)) ∧
      deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
        ⟨U_printed.y, U_printed.v, U_printed.F, U_printed.P,
          U_printed.g + ε • EuclideanSpace.single 0 1⟩ 𝒟 0 0) 0 = (-1 : ℝ) ∧
      ¬ IsRateDependentDtPStationary law W UBar U_printed 𝒟 0 0 := by
  dsimp only
  let law : RateDependentConstitutiveLaw 1 :=
    { rho0 := fun _ ↦ 1, stressN := fun F _ ↦ F, slipRate := fun _ _ _ _ ↦ 1,
      slipDir := fun _ ↦ EuclideanSpace.single 0 1,
      slipNormal := fun _ ↦ EuclideanSpace.single 1 1, hardening := fun _ _ g ↦ g 0 }
  let W : RateDependentWeights := ⟨1, 1, 1, 1, 1, 1, 1, 1, 4⟩
  let UBar : RateDependentPrimalField 1 := 0
  let D : RateDependentDualField 1 :=
    { xi := 0, gamma := 0, Phi := 0, Pi := 0
      CapGamma := fun _ t ↦ (1 + 2 * t - 3 * t ^ 2) • EuclideanSpace.single 0 1 }
  let 𝒟 : RateDependentDualJet 1 := rateDependentDualJetAt D 0 0
  let U_printed : RateDependentPrimalPoint 1 :=
    { y := 0, v := 0, F := 0, P := 0, g := EuclideanSpace.single 0 1 }
  have h𝒟 : 𝒟 = rateDependentDualJetAt D 0 0 := rfl
  have hdtG : 𝒟.dtCapGamma 0 = 2 := by
    dsimp only [𝒟, D]
    rw [rateDependentDualJetAt_apply]
    change timePartial (fun _ s ↦ (((1 + 2 * s - 3 * s ^ 2) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0) 0 0 = 2
    have hfun : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ fun s : ℝ ↦ (((1 + 2 * s - 3 * s ^ 2) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0) =
        fun (_ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) ↦ 1 + 2 * s - 3 * s ^ 2 := by
      ext _ s; simp
    rw [hfun, timePartial_apply]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) (0 + 2 * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * 0 ^ 1)) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3)
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s - 3 * s ^ 2) ((0 + 2 * 1) - 3 * (2 * 0 ^ 1)) 0 :=
      (hd1.sub hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa using hd.deriv
  have hG0 : 𝒟.CapGamma 0 = 1 := by
    dsimp only [𝒟, D]
    rw [rateDependentDualJetAt_apply]
    simp
  have hnorm_g : ‖U_printed.g - UBar.g 0 0‖ = 1 := by
    have hsub : U_printed.g - UBar.g 0 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      change EuclideanSpace.single 0 1 - 0 = _; simp
    have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [hsub]; nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))]
  have hscale_g : shiftedPowerScale W.ag W.bg W.p (UBar.g 0 0) U_printed.g = 2 := by
    rw [shiftedPowerScale_apply, hnorm_g]; norm_num [W]
  have hz : 𝒟.dtXi = 0 ∧ 𝒟.divPhi = 0 ∧ 𝒟.dtGamma = 0 ∧ 𝒟.gradGamma = 0 ∧
      𝒟.xi = 0 ∧ 𝒟.Phi = 0 ∧ 𝒟.Pi = 0 ∧ 𝒟.dtPi = 0 := by
    dsimp only [𝒟, D]
    rw [rateDependentDualJetAt_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      have h0 : timePartial (fun _ _ ↦ (0 : ℝ)) 0 0 = 0 := timePartial_zero 0 0
      exact h0
    · ext i
      have h0 : (∑ j : Fin 3, spatialPartial j (fun _ ↦ (0 : ℝ)) 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ spatialPartial_zero j 0
      exact h0
    · ext i
      have h0 : timePartial (fun _ _ ↦ (0 : ℝ)) 0 0 = 0 := timePartial_zero 0 0
      exact h0
    · ext i j
      have h0 : spatialPartial j (fun _ ↦ (0 : ℝ)) 0 = 0 := spatialPartial_zero j 0
      exact h0
    · rfl
    · rfl
    · rfl
    · ext i j
      have h0 : timePartial (fun _ _ ↦ (0 : ℝ)) 0 0 = 0 := timePartial_zero 0 0
      exact h0
  obtain ⟨hdtXi, hdivPhi, hdtGam, hgradGam, hxi, hPhi, hPi, hdtPi⟩ := hz
  have hh_diff : ∀ κ β : Fin 1, DifferentiableAt ℝ (fun g' ↦ law.hardening κ β g') U_printed.g :=
    fun _ _ ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt
  have hh_deriv : fderiv ℝ (fun g' ↦ law.hardening 0 0 g') U_printed.g
      (EuclideanSpace.single 0 1) = 1 := by
    have hfun : (fun g' : EuclideanSpace ℝ (Fin 1) ↦ law.hardening 0 0 g') =
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := rfl
    rw [hfun, (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).fderiv]; simp
  have hslip : fderiv ℝ (fun g' ↦ law.slipRate 0 U_printed.F U_printed.P g') U_printed.g
      (EuclideanSpace.single 0 1) = 0 := by
    have hfun : (fun g' : EuclideanSpace ℝ (Fin 1) ↦ law.slipRate 0 U_printed.F U_printed.P g') =
        fun _ ↦ (1 : ℝ) := rfl
    rw [hfun]; simp
  have hg0 : U_printed.g 0 = 1 := by simp [U_printed]
  have hUBar0 : UBar.g 0 0 0 = 0 := rfl
  have hprinted :
      (∀ i : Fin 3, -𝒟.dtXi i - 𝒟.divPhi i + W.ay * (U_printed.y i - UBar.y 0 0 i) = 0) ∧
      (∀ i : Fin 3, -law.rho0 0 * 𝒟.dtGamma i - 𝒟.xi i +
        W.av * (U_printed.v i - UBar.v 0 0 i) = 0) ∧
      (∀ i j : Fin 3,
        (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun F' ↦ law.stressN F' U_printed.P k l) U_printed.F
              (Matrix.single i j 1)) -
          (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin 1,
            fderiv ℝ (fun F' ↦ law.slipRate α F' U_printed.P U_printed.g) U_printed.F
              (Matrix.single i j 1) * law.slipDir α r *
              ∑ k : Fin 3, law.slipNormal α k * U_printed.P k s) -
          (∑ α : Fin 1, ∑ β : Fin 1, 𝒟.CapGamma α * law.hardening α β U_printed.g *
            fderiv ℝ (fun F' ↦ law.slipRate β F' U_printed.P U_printed.g) U_printed.F
              (Matrix.single i j 1)) -
          𝒟.Phi i j +
          shiftedPowerScale W.aF W.bF W.p (UBar.F 0 0) U_printed.F *
            (U_printed.F i j - UBar.F 0 0 i j) = 0) ∧
      (∀ r s : Fin 3,
        (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P' ↦ law.stressN U_printed.F P' k l) U_printed.P
              (Matrix.single r s 1)) - 𝒟.dtPi r s -
          (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin 1,
            fderiv ℝ (fun P' ↦ law.slipRate α U_printed.F P' U_printed.g) U_printed.P
              (Matrix.single r s 1) * law.slipDir α i *
              ∑ k : Fin 3, law.slipNormal α k * U_printed.P k j) -
          (∑ i : Fin 3, 𝒟.Pi i s * ∑ α : Fin 1,
            law.slipRate α U_printed.F U_printed.P U_printed.g *
              law.slipDir α i * law.slipNormal α r) -
          (∑ α : Fin 1, ∑ β : Fin 1, 𝒟.CapGamma α * law.hardening α β U_printed.g *
            fderiv ℝ (fun P' ↦ law.slipRate β U_printed.F P' U_printed.g) U_printed.P
              (Matrix.single r s 1)) +
          shiftedPowerScale W.aP W.bP W.p (UBar.P 0 0) U_printed.P *
            (U_printed.P r s - UBar.P 0 0 r s) = 0) ∧
      (∀ α : Fin 1, rdPrintedStationaryG law W UBar U_printed 𝒟 0 0 α = 0) := by
    have hy0 : UBar.y 0 0 = 0 := rfl; have hv0 : UBar.v 0 0 = 0 := rfl
    have hF0 : UBar.F 0 0 = 0 := rfl; have hP0 : UBar.P 0 0 = 0 := rfl
    have hslipF : ∀ i j : Fin 3,
        fderiv ℝ (fun F' ↦ law.slipRate 0 F' U_printed.P U_printed.g) U_printed.F
          (Matrix.single i j 1) = 0 := fun i j ↦ by
      have hfun : (fun F' : Matrix (Fin 3) (Fin 3) ℝ ↦
          law.slipRate 0 F' U_printed.P U_printed.g) = fun _ ↦ (1 : ℝ) := rfl
      rw [hfun]; simp
    have hslipP : ∀ r s : Fin 3,
        fderiv ℝ (fun P' ↦ law.slipRate 0 U_printed.F P' U_printed.g) U_printed.P
          (Matrix.single r s 1) = 0 := fun r s ↦ by
      have hfun : (fun P' : Matrix (Fin 3) (Fin 3) ℝ ↦
          law.slipRate 0 U_printed.F P' U_printed.g) = fun _ ↦ (1 : ℝ) := rfl
      rw [hfun]; simp
    refine ⟨fun i ↦ by simp [hdtXi, hdivPhi, U_printed, hy0],
      fun i ↦ by simp [hdtGam, hxi, U_printed, hv0],
      fun i j ↦ by
        simp only [Fin.sum_univ_one, hgradGam, hPi, hPhi, hslipF, Matrix.zero_apply,
          zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, zero_add]
        have hF_up : U_printed.F i j = 0 := rfl
        have hF_ub : UBar.F 0 0 i j = 0 := rfl
        rw [hF_up, hF_ub, sub_self, mul_zero],
      fun r s ↦ by
        simp only [Fin.sum_univ_one, hgradGam, hdtPi, hPi, hslipP, Matrix.zero_apply,
          zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, zero_add]
        have hP_up : U_printed.P r s = 0 := rfl
        have hP_ub : UBar.P 0 0 r s = 0 := rfl
        rw [hP_up, hP_ub, sub_self, mul_zero],
      fun α ↦ ?_⟩
    rw [Subsingleton.elim α 0, rdPrintedStationaryG_apply]
    simp only [Fin.sum_univ_one, hPi, hdtG, hslip, hscale_g, hg0, hUBar0,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero, mul_zero]; norm_num
  have hderiv_val : deriv (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
      ⟨U_printed.y, U_printed.v, U_printed.F, U_printed.P,
        U_printed.g + ε • EuclideanSpace.single 0 1⟩ 𝒟 0 0) 0 = -1 := by
    have hd := hasDerivAt_rateDependentLagrangian_g law W UBar U_printed 𝒟 0 0
      (by norm_num : (2 : ℝ) < W.p) (fun _ ↦ differentiableAt_const 1) hh_diff
      (EuclideanSpace.single 0 1)
    rw [hd.deriv, Fin.sum_univ_one]
    have hs : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    have hslip1 : law.slipRate 0 U_printed.F U_printed.P U_printed.g = 1 := rfl
    have hPi0 : ∀ i j : Fin 3, 𝒟.Pi i j = 0 := fun i j ↦ by rw [hPi]; rfl
    simp only [Fin.sum_univ_one, hPi0, hdtG, hh_deriv, hG0, hscale_g, hg0, hUBar0, hs, hslip,
      hslip1, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero, mul_one, mul_zero]
    norm_num
  refine ⟨isGaussGreenBoundaryDomain_ball3 0 zero_lt_one, fun _ _ ↦ zero_lt_one,
    fun x _ ↦ by
      have hz0 : (1 + 2 * (1 : ℝ) - 3 * (1 : ℝ) ^ 2) = 0 := by norm_num
      rw [hz0, zero_smul],
    hprinted, hderiv_val, fun hstat ↦ ?_⟩
  have h5 : -(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin 1,
        fderiv ℝ (fun g' ↦ law.slipRate κ U_printed.F U_printed.P g') U_printed.g
          (EuclideanSpace.single 0 1) * law.slipDir κ i *
          ∑ k : Fin 3, law.slipNormal κ k * U_printed.P k j) -
      𝒟.dtCapGamma 0 -
      (∑ κ : Fin 1, ∑ β : Fin 1, 𝒟.CapGamma κ *
        fderiv ℝ (fun g' ↦ law.hardening κ β g') U_printed.g (EuclideanSpace.single 0 1) *
          law.slipRate β U_printed.F U_printed.P U_printed.g) -
      (∑ κ : Fin 1, ∑ β : Fin 1, 𝒟.CapGamma κ * law.hardening κ β U_printed.g *
        fderiv ℝ (fun g' ↦ law.slipRate β U_printed.F U_printed.P g') U_printed.g
          (EuclideanSpace.single 0 1)) +
      shiftedPowerScale W.ag W.bg W.p (UBar.g 0 0) U_printed.g *
        (U_printed.g 0 - UBar.g 0 0 0) = 0 := hstat.2.2.2.2 0
  have hslip1 : law.slipRate 0 U_printed.F U_printed.P U_printed.g = 1 := rfl
  have hPi0 : ∀ i j : Fin 3, 𝒟.Pi i j = 0 := fun i j ↦ by rw [hPi]; rfl
  simp only [Fin.sum_univ_one, hPi0, hdtG, hh_deriv, hG0, hscale_g, hg0, hUBar0, hslip,
    hslip1, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero, mul_one, mul_zero] at h5
  norm_num at h5

/-- At the zero dual jet $\mathcal{D} = 0$, if $a_y, a_v, a_F, a_P, a_g > 0$,
$b_F, b_P, b_g \ge 0$, and $p > 2$, then `IsRateDependentDtPStationary law W UBar U 0 x t`
holds if and only if $U = \bar{U}(x, t)$. -/
theorem isRateDependentDtPStationary_zero_jet_iff {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (W : RateDependentWeights)
    (UBar : RateDependentPrimalField M) (U : RateDependentPrimalPoint M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hay : 0 < W.ay) (hav : 0 < W.av) (haF : 0 < W.aF) (haP : 0 < W.aP) (hag : 0 < W.ag)
    (hbF : 0 ≤ W.bF) (hbP : 0 ≤ W.bP) (hbg : 0 ≤ W.bg) (hp : 2 < W.p) :
    IsRateDependentDtPStationary law W UBar U 0 x t ↔ U = UBar.atPoint x t := by
  rw [isRateDependentDtPStationary_iff]
  have hz_dtXi : ∀ i : Fin 3, (0 : RateDependentDualJet M).dtXi i = 0 := fun _ ↦ rfl
  have hz_divPhi : ∀ i : Fin 3, (0 : RateDependentDualJet M).divPhi i = 0 := fun _ ↦ rfl
  have hz_dtGam : ∀ i : Fin 3, (0 : RateDependentDualJet M).dtGamma i = 0 := fun _ ↦ rfl
  have hz_xi : ∀ i : Fin 3, (0 : RateDependentDualJet M).xi i = 0 := fun _ ↦ rfl
  have hz_gradGam : ∀ k l : Fin 3, (0 : RateDependentDualJet M).gradGamma k l = 0 := fun _ _ ↦ rfl
  have hz_Pi : ∀ r s : Fin 3, (0 : RateDependentDualJet M).Pi r s = 0 := fun _ _ ↦ rfl
  have hz_CapGam : ∀ α : Fin M, (0 : RateDependentDualJet M).CapGamma α = 0 := fun _ ↦ rfl
  have hz_Phi : ∀ i j : Fin 3, (0 : RateDependentDualJet M).Phi i j = 0 := fun _ _ ↦ rfl
  have hz_dtPi : ∀ r s : Fin 3, (0 : RateDependentDualJet M).dtPi r s = 0 := fun _ _ ↦ rfl
  have hz_dtCapGam : ∀ α : Fin M, (0 : RateDependentDualJet M).dtCapGamma α = 0 := fun _ ↦ rfl
  simp only [hz_dtXi, hz_divPhi, hz_dtGam, hz_xi, hz_gradGam, hz_Pi, hz_CapGam, hz_Phi,
    hz_dtPi, hz_dtCapGam, neg_zero, sub_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  have hy_iff : (∀ i : Fin 3, W.ay * (U.y i - UBar.y x t i) = 0) ↔ U.y = UBar.y x t := by
    refine ⟨fun h ↦ ?_, fun h i ↦ by rw [h, sub_self, mul_zero]⟩
    ext i; exact sub_eq_zero.mp ((mul_eq_zero.mp (h i)).resolve_left hay.ne')
  have hv_iff : (∀ i : Fin 3, W.av * (U.v i - UBar.v x t i) = 0) ↔ U.v = UBar.v x t := by
    refine ⟨fun h ↦ ?_, fun h i ↦ by rw [h, sub_self, mul_zero]⟩
    ext i; exact sub_eq_zero.mp ((mul_eq_zero.mp (h i)).resolve_left hav.ne')
  have hF_iff : (∀ i j : Fin 3,
      shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U.F * (U.F i j - UBar.F x t i j) = 0) ↔
      U.F = UBar.F x t := by
    have hpos := (shiftedPowerScale_pos haF hbF hp (UBar.F x t) U.F).ne'
    refine ⟨fun h ↦ ?_, fun h i j ↦ by rw [h, sub_self, mul_zero]⟩
    ext i j; exact sub_eq_zero.mp ((mul_eq_zero.mp (h i j)).resolve_left hpos)
  have hP_iff : (∀ r s : Fin 3,
      shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U.P * (U.P r s - UBar.P x t r s) = 0) ↔
      U.P = UBar.P x t := by
    have hpos := (shiftedPowerScale_pos haP hbP hp (UBar.P x t) U.P).ne'
    refine ⟨fun h ↦ ?_, fun h r s ↦ by rw [h, sub_self, mul_zero]⟩
    ext r s; exact sub_eq_zero.mp ((mul_eq_zero.mp (h r s)).resolve_left hpos)
  have hg_iff : (∀ α : Fin M,
      shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U.g * (U.g α - UBar.g x t α) = 0) ↔
      U.g = UBar.g x t := by
    have hpos := (shiftedPowerScale_pos hag hbg hp (UBar.g x t) U.g).ne'
    refine ⟨fun h ↦ ?_, fun h α ↦ by rw [h, sub_self, mul_zero]⟩
    ext α; exact sub_eq_zero.mp ((mul_eq_zero.mp (h α)).resolve_left hpos)
  rw [hy_iff, hv_iff, hF_iff, hP_iff, hg_iff]
  constructor
  · rintro ⟨hy, hv, hF, hP, hg⟩; ext <;> simp [hy, hv, hF, hP, hg]
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h]

end DtPStationarity

end Papers.arxiv_2310_03201
