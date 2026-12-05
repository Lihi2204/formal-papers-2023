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

public import Papers.arxiv_2310_03201.RateIndependentPlasticityDtP
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Dual Functional and Pointwise First Variation for Rate-Independent Plasticity

This module formalizes the dual action functional and pointwise first-variation chain-rule
identity for rate-independent quasi-static single-crystal plasticity from Section 5 of Amit
Acharya, *A Hidden Convexity in Continuum Mechanics, with application to classical,
continuous-time, rate-(in)dependent plasticity* (`arXiv:2310.03201v1`), under standard Lean axioms.
Space-time integration by parts and forward variational soundness continue in
`Papers.arxiv_2310_03201.RateIndependentPlasticityEulerLagrange`, and converse
Euler–Lagrange/initial/KKT recovery and dual existence at $D = 0$ continue in
`Papers.arxiv_2310_03201.RateIndependentPlasticityConverse`.

## Main declarations

- `Papers.arxiv_2310_03201.rateIndependentPrimalOfDual`,
  `Papers.arxiv_2310_03201.rateIndependentDualFunctional`,
  `Papers.arxiv_2310_03201.rateIndependentFirstVariation`: dual-to-primal field composition,
  dual action functional $S[D] = \widehat{S}[U^{(H)}, D]$, and first variation $\delta S|_{\delta
  D}$.
- `Papers.arxiv_2310_03201.RateIndependentRegularity`,
  `Papers.arxiv_2310_03201.IsRateIndependentAdmissibleVariation`: regularity and boundary/terminal
  admissibility conditions on variations $\delta D$.
- `Papers.arxiv_2310_03201.deriv_rateIndependentLagrangian_along_jet`: pointwise first-variation
  chain-rule elimination of $\partial \mathcal{L}_H / \partial U$ along DtP solutions.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 5 (,
  lines 445–457).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 6. Dual functional, first variation, and Euler–Lagrange identity -/

section DualRecovery

/-- Composite primal space-time field $U^{(H)}(\mathcal{D}(x, t), x, t)$ induced by a dual field
`D` and a pointwise DtP map `uDtP`. -/
def rateIndependentPrimalOfDual {M : ℕ}
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateIndependentPrimalPoint M)
    (D : RateIndependentDualField M) : RateIndependentPrimalField M where
  y x t := (uDtP (rateIndependentDualJetAt D x t) x t).y
  F x t := (uDtP (rateIndependentDualJetAt D x t) x t).F
  P x t := (uDtP (rateIndependentDualJetAt D x t) x t).P
  g x t := (uDtP (rateIndependentDualJetAt D x t) x t).g
  r x t := (uDtP (rateIndependentDualJetAt D x t) x t).r
  s x t := (uDtP (rateIndependentDualJetAt D x t) x t).s
  p x t := (uDtP (rateIndependentDualJetAt D x t) x t).p

theorem rateIndependentPrimalOfDual_def {M : ℕ}
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ →
      RateIndependentPrimalPoint M) :
    rateIndependentPrimalOfDual uDtP = fun D ↦
      { y := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).y
        F := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).F
        P := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).P
        g := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).g
        r := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).r
        s := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).s
        p := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).p } := by rfl

@[simp, grind =] theorem rateIndependentPrimalOfDual_apply {M : ℕ}
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateIndependentPrimalPoint M)
    (D : RateIndependentDualField M) :
    rateIndependentPrimalOfDual uDtP D =
      { y := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).y
        F := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).F
        P := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).P
        g := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).g
        r := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).r
        s := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).s
        p := fun x t ↦ (uDtP (rateIndependentDualJetAt D x t) x t).p } := by rfl

/-- Pointwise evaluation of `rateIndependentPrimalOfDual uDtP D` at `(x, t)`. -/
theorem rateIndependentPrimalOfDual_atPoint {M : ℕ}
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateIndependentPrimalPoint M)
    (D : RateIndependentDualField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (rateIndependentPrimalOfDual uDtP D).atPoint x t =
      uDtP (rateIndependentDualJetAt D x t) x t := by simp

/-- Rate-independent dual action functional
$S[D] = \widehat{S}[U^{(H)}(\mathcal{D}, \cdot, \cdot), D]$ (`line 447`). -/
def rateIndependentDualFunctional {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateIndependentPrimalPoint M)
    (D : RateIndependentDualField M) : ℝ :=
  rateIndependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar
    (rateIndependentPrimalOfDual uDtP D) D

theorem rateIndependentDualFunctional_def {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ →
      RateIndependentPrimalPoint M) :
    rateIndependentDualFunctional Ω bdryTraction bdryDisp DΩ T law bc W UBar uDtP = fun D ↦
      rateIndependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar
        (rateIndependentPrimalOfDual uDtP D) D := by rfl

@[simp, grind =] theorem rateIndependentDualFunctional_apply {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateIndependentPrimalPoint M)
    (D : RateIndependentDualField M) :
    rateIndependentDualFunctional Ω bdryTraction bdryDisp DΩ T law bc W UBar uDtP D =
      rateIndependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar
        (rateIndependentPrimalOfDual uDtP D) D := by rfl

/-- First variation $\delta S|_{\delta D}$ evaluated at a composite primal field `U` in direction
`δD`. -/
def rateIndependentFirstVariation {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (U : RateIndependentPrimalField M) (δD : RateIndependentDualField M) : ℝ :=
  (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      rateIndependentJetPairing law (U.atPoint x t) (rateIndependentDualJetAt δD x t)) -
    (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) +
    (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i) ∂DΩ.boundaryMeasure) +
    (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
        ∂DΩ.boundaryMeasure) -
    (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α)

theorem rateIndependentFirstVariation_def {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M) :
    rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc = fun U δD ↦
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          rateIndependentJetPairing law (U.atPoint x t) (rateIndependentDualJetAt δD x t)) -
        (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) +
        (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i) ∂DΩ.boundaryMeasure) +
        (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) -
        (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α) := by rfl

@[simp, grind =] theorem rateIndependentFirstVariation_apply {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (U : RateIndependentPrimalField M) (δD : RateIndependentDualField M) :
    rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          rateIndependentJetPairing law (U.atPoint x t) (rateIndependentDualJetAt δD x t)) -
        (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) +
        (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i) ∂DΩ.boundaryMeasure) +
        (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) -
        (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α) := by rfl

/-- Regularity predicate along a primal field `U`, constitutive law `law`, and side conditions
`bc` ensuring space-time integrability and Gauss–Green / temporal integration by parts. -/
def RateIndependentRegularity {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M) : Prop :=
  ContDiff ℝ 1 (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t)) ∧
    (∀ α : Fin M, Continuous (uncurry fun x t ↦ law.yieldFunc α (U.F x t) (U.P x t) (U.g x t))) ∧
    (∀ α β : Fin M, Continuous (uncurry fun x t ↦ law.hardening α β (U.g x t))) ∧
    ContDiff ℝ 1 (uncurry U.y) ∧ ContDiff ℝ 1 (uncurry U.F) ∧
    ContDiff ℝ 1 (uncurry U.P) ∧ ContDiff ℝ 1 (uncurry U.g) ∧
    Continuous (uncurry U.r) ∧ Continuous (uncurry U.s) ∧ Continuous (uncurry U.p) ∧
    Continuous (uncurry bc.tractionBar) ∧ Continuous (uncurry bc.yBdry) ∧
    Continuous bc.P0 ∧ Continuous bc.g0

theorem rateIndependentRegularity_def {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) :
    RateIndependentRegularity law bc = fun U ↦
      ContDiff ℝ 1 (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t)) ∧
        (∀ α : Fin M,
          Continuous (uncurry fun x t ↦ law.yieldFunc α (U.F x t) (U.P x t) (U.g x t))) ∧
        (∀ α β : Fin M, Continuous (uncurry fun x t ↦ law.hardening α β (U.g x t))) ∧
        ContDiff ℝ 1 (uncurry U.y) ∧ ContDiff ℝ 1 (uncurry U.F) ∧
        ContDiff ℝ 1 (uncurry U.P) ∧ ContDiff ℝ 1 (uncurry U.g) ∧
        Continuous (uncurry U.r) ∧ Continuous (uncurry U.s) ∧ Continuous (uncurry U.p) ∧
        Continuous (uncurry bc.tractionBar) ∧ Continuous (uncurry bc.yBdry) ∧
        Continuous bc.P0 ∧ Continuous bc.g0 := by rfl

@[grind =] theorem rateIndependentRegularity_iff {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (U : RateIndependentPrimalField M) :
    RateIndependentRegularity law bc U ↔
      ContDiff ℝ 1 (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t)) ∧
        (∀ α : Fin M,
          Continuous (uncurry fun x t ↦ law.yieldFunc α (U.F x t) (U.P x t) (U.g x t))) ∧
        (∀ α β : Fin M, Continuous (uncurry fun x t ↦ law.hardening α β (U.g x t))) ∧
        ContDiff ℝ 1 (uncurry U.y) ∧ ContDiff ℝ 1 (uncurry U.F) ∧
        ContDiff ℝ 1 (uncurry U.P) ∧ ContDiff ℝ 1 (uncurry U.g) ∧
        Continuous (uncurry U.r) ∧ Continuous (uncurry U.s) ∧ Continuous (uncurry U.p) ∧
        Continuous (uncurry bc.tractionBar) ∧ Continuous (uncurry bc.yBdry) ∧
        Continuous bc.P0 ∧ Continuous bc.g0 := Iff.rfl

/-- Admissible dual variation predicate (`lines 452–455`): $C^1$ regularity of differentiated
multipliers $(\delta\gamma, \delta\Phi, \delta\Pi, \delta\Gamma)$, continuity of
$(\delta\mu, \delta\rho, \delta\nu)$, and essential vanishing of $\delta\gamma$ on
$(\partial\Omega \setminus \partial\Omega_{\bar{t}}) \times [0, T]$, $\delta\Phi$ on
$(\partial\Omega \setminus \partial\Omega_y) \times [0, T]$, and $(\delta\Pi, \delta\Gamma)$ at
$t = T$ on $\Omega$. -/
def IsRateIndependentAdmissibleVariation {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (δD : RateIndependentDualField M) : Prop :=
  ContDiff ℝ 1 (uncurry δD.gamma) ∧ ContDiff ℝ 1 (uncurry δD.Phi) ∧
    ContDiff ℝ 1 (uncurry δD.Pi) ∧ ContDiff ℝ 1 (uncurry δD.CapGamma) ∧
    Continuous (uncurry δD.mu) ∧ Continuous (uncurry δD.rho) ∧ Continuous (uncurry δD.nu) ∧
    (∀ x ∈ frontier Ω, x ∉ bdryTraction → ∀ t ∈ Icc 0 T, δD.gamma x t = 0) ∧
    (∀ x ∈ frontier Ω, x ∉ bdryDisp → ∀ t ∈ Icc 0 T, δD.Phi x t = 0) ∧
    (∀ x ∈ Ω, δD.Pi x T = 0) ∧ (∀ x ∈ Ω, δD.CapGamma x T = 0)

theorem isRateIndependentAdmissibleVariation_def {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ) :
    IsRateIndependentAdmissibleVariation (M := M) Ω bdryTraction bdryDisp T = fun δD ↦
      ContDiff ℝ 1 (uncurry δD.gamma) ∧ ContDiff ℝ 1 (uncurry δD.Phi) ∧
        ContDiff ℝ 1 (uncurry δD.Pi) ∧ ContDiff ℝ 1 (uncurry δD.CapGamma) ∧
        Continuous (uncurry δD.mu) ∧ Continuous (uncurry δD.rho) ∧ Continuous (uncurry δD.nu) ∧
        (∀ x ∈ frontier Ω, x ∉ bdryTraction → ∀ t ∈ Icc 0 T, δD.gamma x t = 0) ∧
        (∀ x ∈ frontier Ω, x ∉ bdryDisp → ∀ t ∈ Icc 0 T, δD.Phi x t = 0) ∧
        (∀ x ∈ Ω, δD.Pi x T = 0) ∧ (∀ x ∈ Ω, δD.CapGamma x T = 0) := by rfl

@[grind =] theorem isRateIndependentAdmissibleVariation_iff {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (δD : RateIndependentDualField M) :
    IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD ↔
      ContDiff ℝ 1 (uncurry δD.gamma) ∧ ContDiff ℝ 1 (uncurry δD.Phi) ∧
        ContDiff ℝ 1 (uncurry δD.Pi) ∧ ContDiff ℝ 1 (uncurry δD.CapGamma) ∧
        Continuous (uncurry δD.mu) ∧ Continuous (uncurry δD.rho) ∧ Continuous (uncurry δD.nu) ∧
        (∀ x ∈ frontier Ω, x ∉ bdryTraction → ∀ t ∈ Icc 0 T, δD.gamma x t = 0) ∧
        (∀ x ∈ frontier Ω, x ∉ bdryDisp → ∀ t ∈ Icc 0 T, δD.Phi x t = 0) ∧
        (∀ x ∈ Ω, δD.Pi x T = 0) ∧ (∀ x ∈ Ω, δD.CapGamma x T = 0) := Iff.rfl

private lemma single_ofLp_apply {m : ℕ} (k j : Fin m) (c : ℝ) :
    (c • EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then c else 0 := by
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hs : (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then (1 : ℝ) else 0 :=
    Pi.single_apply k (1 : ℝ) j
  rw [hs]; split_ifs <;> ring

private lemma matElem_eq_frobInner (i j : Fin 3) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    Q i j = frobInnerCLM (Matrix.single i j (1 : ℝ)) Q := by
  rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ ha; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma contDiff_matElem (i j : Fin 3) :
    ContDiff ℝ 1 (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := funext (matElem_eq_frobInner i j)
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).contDiff

private lemma contDiff_euclidElem {m : ℕ} (k : Fin m) :
    ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin m) ↦ v k) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff

private lemma hasDerivAt_mul_of_continuousAt_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun ε : ℝ ↦ ε * f ε) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcongr : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * f (0 + t) - 0 * f 0)) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with t ht; simp [smul_eq_mul, inv_mul_cancel_left₀ ht]
  exact (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

private lemma fderiv_mat_basis_expand (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A Δ : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ f A Δ = ∑ r : Fin 3, ∑ s : Fin 3, fderiv ℝ f A (Matrix.single r s 1) * Δ r s := by
  have hΔ : Δ = ∑ i : Fin 3, ∑ j : Fin 3, Δ i j • Matrix.single i j (1 : ℝ) := by
    ext r s; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h0; exacts [absurd h0.1 ha, rfl]) (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    rw [Finset.sum_eq_single s (fun b _ hb ↦ by
      split_ifs with h0; exacts [absurd h0.2 hb, rfl]) (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    simp
  conv_lhs => rw [hΔ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

private lemma fderiv_euclid_basis_expand {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (u Δ : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ f u Δ = ∑ α : Fin m, fderiv ℝ f u (EuclideanSpace.single α 1) * Δ α := by
  have hΔ : Δ = ∑ α : Fin m, Δ α • EuclideanSpace.single α (1 : ℝ) := by
    ext β; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp_rw [single_ofLp_apply]; simp
  conv_lhs => rw [hΔ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

private lemma sum_swap3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    (∑ a : ι₁, ∑ b : ι₂, ∑ c : ι₃, f a b c) = ∑ b : ι₂, ∑ c : ι₃, ∑ a : ι₁, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_fderiv_mat_mul (G : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (A Δ W : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun X ↦ G X i j) A Δ * W i j) =
      ∑ r0 : Fin 3, ∑ s0 : Fin 3,
        (∑ i : Fin 3, ∑ j : Fin 3, W i j * fderiv ℝ (fun X ↦ G X i j) A (Matrix.single r0 s0 1)) *
          Δ r0 s0 := by
  simp_rw [fun i j ↦ fderiv_mat_basis_expand (fun X ↦ G X i j) A Δ, Finset.sum_mul]
  have hb : ∀ i : Fin 3, (∑ j : Fin 3, ∑ r0 : Fin 3, ∑ s0 : Fin 3,
      fderiv ℝ (fun X ↦ G X i j) A (Matrix.single r0 s0 1) * Δ r0 s0 * W i j) =
      ∑ r0 : Fin 3, ∑ s0 : Fin 3, ∑ j : Fin 3,
        W i j * fderiv ℝ (fun X ↦ G X i j) A (Matrix.single r0 s0 1) * Δ r0 s0 := fun i ↦ by
    rw [sum_swap3]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hb]; rw [sum_swap3]

private lemma sum_coeff_fderiv_mat {M : ℕ} (c : Fin M → ℝ)
    (G : Fin M → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (A Δ : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ α : Fin M, c α * fderiv ℝ (G α) A Δ) =
      ∑ r0 : Fin 3, ∑ s0 : Fin 3,
        (∑ α : Fin M, c α * fderiv ℝ (G α) A (Matrix.single r0 s0 1)) * Δ r0 s0 := by
  simp_rw [fun α ↦ fderiv_mat_basis_expand (G α) A Δ, Finset.mul_sum, Finset.sum_mul]
  rw [sum_swap3]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_coeff_fderiv_euclid {M : ℕ} (c : Fin M → ℝ)
    (G : Fin M → EuclideanSpace ℝ (Fin M) → ℝ) (u Δ : EuclideanSpace ℝ (Fin M)) :
    (∑ α : Fin M, c α * fderiv ℝ (G α) u Δ) =
      ∑ μ : Fin M, (∑ α : Fin M, c α * fderiv ℝ (G α) u (EuclideanSpace.single μ 1)) * Δ μ := by
  simp_rw [fun α ↦ fderiv_euclid_basis_expand (G α) u Δ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuousAt_finsetSum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_shiftedPowerPotential_comp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) {p : ℝ} (hp : 2 < p) (uBar : E) {γ : ℝ → E} {γ' : E} (hγ : HasDerivAt γ γ' 0) :
    HasDerivAt (fun ε : ℝ ↦ shiftedPowerPotential a b p uBar (γ ε))
      ⟪shiftedPowerScale a b p uBar (γ 0) • (γ 0 - uBar), γ'⟫_ℝ 0 := by
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (hasFDerivAt_shiftedPowerPotential a b hp uBar (γ 0)).comp_hasDerivAt 0 hγ

private lemma hasDerivAt_shiftedPowerPotential_matrix_comp {m n : Type*} [Fintype m] [Fintype n]
    (a b : ℝ) {p : ℝ} (hp : 2 < p) (PBar : Matrix m n ℝ) {γ : ℝ → Matrix m n ℝ}
    {γ' : Matrix m n ℝ} (hγ : HasDerivAt γ γ' 0) :
    HasDerivAt (fun ε : ℝ ↦ shiftedPowerPotential a b p PBar (γ ε))
      (∑ r : m, ∑ s : n,
        shiftedPowerScale a b p PBar (γ 0) * (γ 0 r s - PBar r s) * γ' r s) 0 := by
  have hf := (hasFDerivAt_shiftedPowerPotential_matrix a b hp PBar (γ 0)).comp_hasDerivAt 0 hγ
  refine hf.congr_deriv ?_
  erw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    simp [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]

private lemma hasDerivAt_quad_comp {m : ℕ} (a : ℝ) (uBar : EuclideanSpace ℝ (Fin m))
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} {γ' : EuclideanSpace ℝ (Fin m)}
    (hγ : HasDerivAt γ γ' 0) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * a * ‖γ ε - uBar‖ ^ 2)
      (∑ i : Fin m, a * (γ 0 i - uBar i) * γ' i) 0 := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z - uBar‖ ^ 2)
      (2 • innerSL ℝ (γ 0 - uBar)) (γ 0) := by
    simpa using ((hasFDerivAt_id (γ 0)).sub_const uBar).norm_sq
  refine ((h1.const_mul ((1 / 2 : ℝ) * a)).comp_hasDerivAt 0 hγ).congr_deriv ?_
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [star_trivial]; ring

private lemma hasDerivAt_matEntry_comp (i j : Fin 3)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F' : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : HasDerivAt F F' 0) : HasDerivAt (fun ε ↦ F ε i j) (F' i j) 0 :=
  (((frobInnerCLM (Matrix.single i j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
    hF).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦
      matElem_eq_frobInner i j (F ε))).congr_deriv (matElem_eq_frobInner i j F').symm

private lemma fderiv_matElem_apply (i j : Fin 3)
    {g : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {g' : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hg : HasFDerivAt g g' A) (V : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM (Matrix.single i j (1 : ℝ)) (g' V) = fderiv ℝ (fun X ↦ g X i j) A V := by
  have h1 : HasFDerivAt (fun X ↦ g X i j)
      ((frobInnerCLM (Matrix.single i j (1 : ℝ))).comp g') A :=
    ((frobInnerCLM (Matrix.single i j (1 : ℝ))).hasFDerivAt.comp (x := A)
      (g := frobInnerCLM (Matrix.single i j (1 : ℝ))) (f := g) hg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X ↦ matElem_eq_frobInner i j (g X))
  rw [h1.fderiv]; rfl

private lemma hasDerivAt_stressN_entry {F P : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' P' : Matrix (Fin 3) (Fin 3) ℝ} (hF : HasDerivAt F F' 0) (hP : HasDerivAt P P' 0)
    {stressN : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hN : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ stressN q.1 q.2)
      (F 0, P 0)) (i j : Fin 3) :
    HasDerivAt (fun ε ↦ stressN (F ε) (P ε) i j)
      (fderiv ℝ (fun F1 ↦ stressN F1 (P 0) i j) (F 0) F' +
        fderiv ℝ (fun P1 ↦ stressN (F 0) P1 i j) (P 0) P') 0 := by
  have hF1 : HasFDerivAt (fun F1 ↦ stressN F1 (P 0)) _ (F 0) :=
    HasFDerivAt.comp (x := F 0)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ stressN q.1 q.2)
      (f := fun F1 ↦ (F1, P 0)) hN.hasFDerivAt
      ((hasFDerivAt_id (𝕜 := ℝ) (F 0)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (P 0) (F 0)))
  have hP1 : HasFDerivAt (fun P1 ↦ stressN (F 0) P1) _ (P 0) :=
    HasFDerivAt.comp (x := P 0)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ stressN q.1 q.2)
      (f := fun P1 ↦ (F 0, P1)) hN.hasFDerivAt
      ((hasFDerivAt_const (𝕜 := ℝ) (F 0) (P 0)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (P 0)))
  have hFP : HasDerivAt (fun ε ↦ (F ε, P ε)) (F', P') 0 :=
    (hF.hasFDerivAt.prodMk hP.hasFDerivAt).hasDerivAt.congr_deriv
      (by change ((1 : ℝ) • F', (1 : ℝ) • P') = (F', P'); simp)
  have hcomp : HasDerivAt (fun ε ↦ stressN (F ε) (P ε))
      (fderiv ℝ (fun F1 ↦ stressN F1 (P 0)) (F 0) F' +
        fderiv ℝ (fun P1 ↦ stressN (F 0) P1) (P 0) P') 0 := by
    refine (hN.hasFDerivAt.comp_hasDerivAt 0 hFP).congr_deriv ?_
    rw [hF1.fderiv, hP1.fderiv]
    change fderiv ℝ (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ stressN q.1 q.2)
        (F 0, P 0) (F', P') =
      fderiv ℝ (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ stressN q.1 q.2)
        (F 0, P 0) (F', 0) +
      fderiv ℝ (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ stressN q.1 q.2)
        (F 0, P 0) (0, P')
    rw [← map_add]; simp
  refine (((frobInnerCLM (Matrix.single i j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
    hcomp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦
      matElem_eq_frobInner i j (stressN (F ε) (P ε)))).congr_deriv ?_
  erw [map_add]
  rw [hF1.fderiv, hP1.fderiv]
  exact congrArg₂ (· + ·) (fderiv_matElem_apply i j hF1 F') (fderiv_matElem_apply i j hP1 P')

private lemma hasDerivAt_yieldFunc_comp {M : ℕ} {F P : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin M)} {F' P' : Matrix (Fin 3) (Fin 3) ℝ}
    {g' : EuclideanSpace ℝ (Fin M)} (hF : HasDerivAt F F' 0) (hP : HasDerivAt P P' 0)
    (hg : HasDerivAt g g' 0)
    {Y : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin M) → ℝ}
    (hY : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        Y q.1 q.2.1 q.2.2) (F 0, P 0, g 0)) :
    HasDerivAt (fun ε ↦ Y (F ε) (P ε) (g ε))
      (fderiv ℝ (fun F1 ↦ Y F1 (P 0) (g 0)) (F 0) F' +
        fderiv ℝ (fun P1 ↦ Y (F 0) P1 (g 0)) (P 0) P' +
        fderiv ℝ (fun g1 ↦ Y (F 0) (P 0) g1) (g 0) g') 0 := by
  have hFPg : HasDerivAt (fun ε ↦ (F ε, P ε, g ε)) (F', P', g') 0 :=
    (hF.hasFDerivAt.prodMk (hP.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt.congr_deriv
      (by change ((1 : ℝ) • F', (1 : ℝ) • P', (1 : ℝ) • g') = (F', P', g'); simp)
  refine (hY.hasFDerivAt.comp_hasDerivAt 0 hFPg).congr_deriv ?_
  have hYF1 : HasFDerivAt (fun F1 ↦ Y F1 (P 0) (g 0)) _ (F 0) :=
    HasFDerivAt.comp (x := F 0)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        Y q.1 q.2.1 q.2.2)
      (f := fun F1 ↦ (F1, P 0, g 0)) hY.hasFDerivAt
      ((hasFDerivAt_id (𝕜 := ℝ) (F 0)).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) (P 0) (F 0)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (g 0) (F 0))))
  have hYP1 : HasFDerivAt (fun P1 ↦ Y (F 0) P1 (g 0)) _ (P 0) :=
    HasFDerivAt.comp (x := P 0)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        Y q.1 q.2.1 q.2.2)
      (f := fun P1 ↦ (F 0, P1, g 0)) hY.hasFDerivAt
      ((hasFDerivAt_const (𝕜 := ℝ) (F 0) (P 0)).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) (P 0)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (g 0) (P 0))))
  have hYg1 : HasFDerivAt (fun g1 ↦ Y (F 0) (P 0) g1) _ (g 0) :=
    HasFDerivAt.comp (x := g 0)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        Y q.1 q.2.1 q.2.2)
      (f := fun g1 ↦ (F 0, P 0, g1)) hY.hasFDerivAt
      ((hasFDerivAt_const (𝕜 := ℝ) (F 0) (g 0)).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) (P 0) (g 0)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (g 0))))
  rw [hYF1.fderiv, hYP1.fderiv, hYg1.fderiv]
  change fderiv ℝ (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ×
      EuclideanSpace ℝ (Fin M) ↦ Y q.1 q.2.1 q.2.2) (F 0, P 0, g 0) (F', P', g') =
    fderiv ℝ (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ×
      EuclideanSpace ℝ (Fin M) ↦ Y q.1 q.2.1 q.2.2) (F 0, P 0, g 0) (F', 0, 0) +
    fderiv ℝ (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ×
      EuclideanSpace ℝ (Fin M) ↦ Y q.1 q.2.1 q.2.2) (F 0, P 0, g 0) (0, P', 0) +
    fderiv ℝ (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ×
      EuclideanSpace ℝ (Fin M) ↦ Y q.1 q.2.1 q.2.2) (F 0, P 0, g 0) (0, 0, g')
  rw [← map_add, ← map_add]; simp

private lemma hasDerivAt_riLagrangian_curve_zero {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (𝒟 : RateIndependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} {y' : EuclideanSpace ℝ (Fin 3)} (hy : HasDerivAt y y' 0)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F' : Matrix (Fin 3) (Fin 3) ℝ} (hF : HasDerivAt F F' 0)
    {P : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {P' : Matrix (Fin 3) (Fin 3) ℝ} (hP : HasDerivAt P P' 0)
    {g : ℝ → EuclideanSpace ℝ (Fin M)} {g' : EuclideanSpace ℝ (Fin M)} (hg : HasDerivAt g g' 0)
    {r : ℝ → EuclideanSpace ℝ (Fin M)} {r' : EuclideanSpace ℝ (Fin M)} (hr : HasDerivAt r r' 0)
    {s : ℝ → EuclideanSpace ℝ (Fin M)} {s' : EuclideanSpace ℝ (Fin M)} (hs : HasDerivAt s s' 0)
    {p : ℝ → EuclideanSpace ℝ (Fin M)} {p' : EuclideanSpace ℝ (Fin M)} (hpv : HasDerivAt p p' 0)
    (hstat : IsRateIndependentDtPStationary law W UBar ⟨y 0, F 0, P 0, g 0, r 0, s 0, p 0⟩ 𝒟 x t)
    (hN : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      (F 0, P 0))
    (hY : ∀ α : Fin M, DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.yieldFunc α q.1 q.2.1 q.2.2)
      (F 0, P 0, g 0))
    (hh : ∀ α β : Fin M, DifferentiableAt ℝ (law.hardening α β) (g 0)) :
    HasDerivAt (fun ε : ℝ ↦ rateIndependentLagrangian law W UBar
        ⟨y ε, F ε, P ε, g ε, r ε, s ε, p ε⟩ 𝒟 x t) 0 0 := by
  let U0 : RateIndependentPrimalPoint M := ⟨y 0, F 0, P 0, g 0, r 0, s 0, p 0⟩
  have hy_i : ∀ i : Fin 3, HasDerivAt (fun ε ↦ y ε i) (y' i) 0 := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hy
  have hg_a : ∀ α : Fin M, HasDerivAt (fun ε ↦ g ε α) (g' α) 0 := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hg
  have hr_a : ∀ α : Fin M, HasDerivAt (fun ε ↦ r ε α) (r' α) 0 := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hr
  have hs_a : ∀ α : Fin M, HasDerivAt (fun ε ↦ s ε α) (s' α) 0 := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hs
  have hp_a : ∀ α : Fin M, HasDerivAt (fun ε ↦ p ε α) (p' α) 0 := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hpv
  have ht1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_stressN_entry hF hP hN i j).mul_const (𝒟.gradGamma i j)
  have ht2 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_matEntry_comp i j hP).mul_const (𝒟.dtPi i j)
  have ht3 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (HasDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) ↦
        ((hr_a α).mul_const (law.slipDir α i)).mul
          (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
            (hasDerivAt_matEntry_comp k j hP).const_mul (law.slipNormal α k))).const_mul
        (𝒟.Pi i j)
  have ht4 :=
    (((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hy_i i).mul_const (𝒟.divPhi i)).add
      (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          (hasDerivAt_matEntry_comp i j hF).const_mul (𝒟.Phi i j))).add
      (HasDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) ↦ (hg_a α).mul_const (𝒟.dtCapGamma α))).add
      (HasDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) ↦
        HasDerivAt.fun_sum fun β (_ : β ∈ Finset.univ) ↦ by
          simpa [mul_assoc] using
            (((hh α β).hasFDerivAt.comp_hasDerivAt 0 hg).mul (hr_a β)).const_mul (𝒟.CapGamma α))
  have ht5_α : ∀ α : Fin M, HasDerivAt (fun ε : ℝ ↦
      𝒟.rho α * law.yieldFunc α (F ε) (P ε) (g ε) + 𝒟.rho α * s ε α ^ 2 +
        r ε α * law.yieldFunc α (F ε) (P ε) (g ε) * 𝒟.mu α + r ε α * 𝒟.nu α -
        𝒟.nu α * p ε α ^ 2) _ 0 := fun α ↦ by
    have hYa := hasDerivAt_yieldFunc_comp hF hP hg (hY α)
    refine (((((hYa.const_mul (𝒟.rho α)).add (((hs_a α).pow 2).const_mul (𝒟.rho α))).add
      (((hr_a α).mul hYa).mul_const (𝒟.mu α))).add ((hr_a α).mul_const (𝒟.nu α))).sub
      (((hp_a α).pow 2).const_mul (𝒟.nu α))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  have ht5 := HasDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) ↦ ht5_α α
  have hp_all := ((((((hasDerivAt_quad_comp W.ay (UBar.y x t) hy).add
    (hasDerivAt_quad_comp W.ar (UBar.r x t) hr)).add
    (hasDerivAt_quad_comp W.as_ (UBar.s x t) hs)).add
    (hasDerivAt_quad_comp W.ap (UBar.p x t) hpv)).add
    (hasDerivAt_shiftedPowerPotential_matrix_comp W.aF W.bF hp (UBar.F x t) hF)).add
    (hasDerivAt_shiftedPowerPotential_matrix_comp W.aP W.bP hp (UBar.P x t) hP)).add
    (hasDerivAt_shiftedPowerPotential_comp W.ag W.bg hp (UBar.g x t) hg)
  refine ((((ht1.neg.sub ht2).sub ht3).sub ht4).add ht5 |>.add hp_all).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply,
      rateIndependentPotential_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; ring
  · obtain ⟨hsy, hsF, hsP, hsg, hsr, hss, hsp⟩ :=
      (isRateIndependentDtPStationary_iff law W UBar U0 𝒟 x t).mp hstat
    have hNF_sum := sum_fderiv_mat_mul (fun F1 ↦ law.stressN F1 U0.P) U0.F F' 𝒟.gradGamma
    have hNP_sum := sum_fderiv_mat_mul (fun P1 ↦ law.stressN U0.F P1) U0.P P' 𝒟.gradGamma
    have hYF_sum := sum_coeff_fderiv_mat (fun α ↦ 𝒟.rho α + U0.r α * 𝒟.mu α)
      (fun α F1 ↦ law.yieldFunc α F1 U0.P U0.g) U0.F F'
    have hYP_sum := sum_coeff_fderiv_mat (fun α ↦ 𝒟.rho α + U0.r α * 𝒟.mu α)
      (fun α P1 ↦ law.yieldFunc α U0.F P1 U0.g) U0.P P'
    have hYg_sum := sum_coeff_fderiv_euclid (fun α ↦ 𝒟.rho α + U0.r α * 𝒟.mu α)
      (fun α g1 ↦ law.yieldFunc α U0.F U0.P g1) U0.g g'
    have hPiP_sum : (∑ i : Fin 3, ∑ s0 : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
          U0.r α * law.slipDir α i * ∑ r0 : Fin 3, law.slipNormal α r0 * P' r0 s0) =
        ∑ r0 : Fin 3, ∑ s0 : Fin 3, (∑ i : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
          U0.r α * law.slipDir α i * law.slipNormal α r0) * P' r0 s0 := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      have ha : ∀ s0 : Fin 3, (∑ i : Fin 3, ∑ α : Fin M, ∑ r0 : Fin 3, 𝒟.Pi i s0 *
          (U0.r α * law.slipDir α i * (law.slipNormal α r0 * P' r0 s0))) =
          ∑ r0 : Fin 3, ∑ i : Fin 3, ∑ α : Fin M, 𝒟.Pi i s0 *
            (U0.r α * law.slipDir α i * law.slipNormal α r0) * P' r0 s0 := fun s0 ↦ by
        rw [sum_swap3, sum_swap3]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_comm]; simp_rw [ha]; rw [Finset.sum_comm]
    have hPir_sum : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          r' α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) =
        ∑ α : Fin M, (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U0.P k j) * r' α := by
      have ha : ∀ i j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
            r' α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j =
          ∑ α : Fin M, 𝒟.Pi i j * law.slipDir α i *
            (∑ k : Fin 3, law.slipNormal α k * U0.P k j) * r' α := fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [ha]; rw [sum_swap3, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    have hGamg_sum : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          fderiv ℝ (law.hardening α β) U0.g g' * U0.r β) =
        ∑ μ : Fin M, (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          fderiv ℝ (law.hardening α β) U0.g (EuclideanSpace.single μ 1) * U0.r β) * g' μ := by
      simp_rw [fun α β ↦ fderiv_euclid_basis_expand (law.hardening α β) U0.g g',
        Finset.mul_sum, Finset.sum_mul]
      have ha : ∀ α : Fin M, (∑ β : Fin M, ∑ μ : Fin M, 𝒟.CapGamma α *
          (fderiv ℝ (law.hardening α β) U0.g (EuclideanSpace.single μ 1) * g' μ) * U0.r β) =
          ∑ μ : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
            fderiv ℝ (law.hardening α β) U0.g (EuclideanSpace.single μ 1) * U0.r β * g' μ :=
        fun _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [ha]; rw [Finset.sum_comm]
    have hGamr_sum : (∑ κ : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ * law.hardening κ α U0.g * r' α) =
        ∑ α : Fin M, (∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U0.g) * r' α := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    have hpotg : ⟪shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U0.g • (U0.g - UBar.g x t), g'⟫_ℝ =
        ∑ μ : Fin M, shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U0.g *
          (U0.g μ - UBar.g x t μ) * g' μ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [star_trivial]; ring
    have hsplit : (∑ i : Fin 3, ∑ j : Fin 3,
          (fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F F' +
            fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 i j) U0.P P') * 𝒟.gradGamma i j) =
        (∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F F' * 𝒟.gradGamma i j) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 k l) U0.P P' * 𝒟.gradGamma k l) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hsplit_P : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          (r' α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j +
            r 0 α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * P' k j)) =
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          r' α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) +
        (∑ i : Fin 3, ∑ s0 : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
          U0.r α * law.slipDir α i * ∑ r0 : Fin 3, law.slipNormal α r0 * P' r0 s0) := by
      have ha : ∀ i j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
            (r' α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j +
              r 0 α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * P' k j) =
          𝒟.Pi i j * (∑ α : Fin M,
            r' α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) +
          𝒟.Pi i j * (∑ α : Fin M,
            U0.r α * law.slipDir α i * ∑ r0 : Fin 3, law.slipNormal α r0 * P' r0 j) :=
        fun _ _ ↦ by rw [Finset.sum_add_distrib, mul_add]
      simp_rw [ha, Finset.sum_add_distrib]
    have hsplit_G : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          (fderiv ℝ (law.hardening α β) U0.g g' * U0.r β +
            law.hardening α β U0.g * r' β)) =
        (∑ α : Fin M, ∑ β : Fin M,
          𝒟.CapGamma α * fderiv ℝ (law.hardening α β) U0.g g' * U0.r β) +
        (∑ κ : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ * law.hardening κ α U0.g * r' α) := by
      have ha : ∀ α β : Fin M, 𝒟.CapGamma α *
            (fderiv ℝ (law.hardening α β) U0.g g' * U0.r β + law.hardening α β U0.g * r' β) =
          𝒟.CapGamma α * fderiv ℝ (law.hardening α β) U0.g g' * U0.r β +
          𝒟.CapGamma α * law.hardening α β U0.g * r' β := fun _ _ ↦ by ring
      simp_rw [ha, Finset.sum_add_distrib]
    have hsplit_Y : (∑ α : Fin M,
          (𝒟.rho α * (fderiv ℝ (fun F1 ↦ law.yieldFunc α F1 U0.P U0.g) U0.F F' +
              fderiv ℝ (fun P1 ↦ law.yieldFunc α U0.F P1 U0.g) U0.P P' +
              fderiv ℝ (fun g1 ↦ law.yieldFunc α U0.F U0.P g1) U0.g g') +
            𝒟.rho α * ((2 : ℕ) * U0.s α ^ (2 - 1) * s' α) +
            (r' α * law.yieldFunc α U0.F U0.P U0.g +
              U0.r α * (fderiv ℝ (fun F1 ↦ law.yieldFunc α F1 U0.P U0.g) U0.F F' +
                fderiv ℝ (fun P1 ↦ law.yieldFunc α U0.F P1 U0.g) U0.P P' +
                fderiv ℝ (fun g1 ↦ law.yieldFunc α U0.F U0.P g1) U0.g g')) * 𝒟.mu α +
            r' α * 𝒟.nu α - 𝒟.nu α * ((2 : ℕ) * U0.p α ^ (2 - 1) * p' α))) =
        (∑ α : Fin M, (𝒟.rho α + U0.r α * 𝒟.mu α) *
          fderiv ℝ (fun F1 ↦ law.yieldFunc α F1 U0.P U0.g) U0.F F') +
        (∑ α : Fin M, (𝒟.rho α + U0.r α * 𝒟.mu α) *
          fderiv ℝ (fun P1 ↦ law.yieldFunc α U0.F P1 U0.g) U0.P P') +
        (∑ α : Fin M, (𝒟.rho α + U0.r α * 𝒟.mu α) *
          fderiv ℝ (fun g1 ↦ law.yieldFunc α U0.F U0.P g1) U0.g g') +
        (∑ α : Fin M, (law.yieldFunc α U0.F U0.P U0.g * 𝒟.mu α + 𝒟.nu α) * r' α) +
        (∑ α : Fin M, 2 * U0.s α * 𝒟.rho α * s' α) +
        (∑ α : Fin M, -2 * U0.p α * 𝒟.nu α * p' α) := by
      simp only [← Finset.sum_add_distrib, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomb :
        ((∑ i : Fin 3, (-𝒟.divPhi i + W.ay * (U0.y i - UBar.y x t i)) * y' i) +
          (∑ r0 : Fin 3, ∑ s0 : Fin 3,
            (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
                fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F (Matrix.single r0 s0 1)) -
              𝒟.Phi r0 s0 +
              (∑ α : Fin M, (𝒟.rho α + U0.r α * 𝒟.mu α) *
                fderiv ℝ (fun F1 ↦ law.yieldFunc α F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1)) +
              shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U0.F *
                (U0.F r0 s0 - UBar.F x t r0 s0)) * F' r0 s0) +
          (∑ r0 : Fin 3, ∑ s0 : Fin 3,
            (-(∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
                fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 k l) U0.P (Matrix.single r0 s0 1)) -
              𝒟.dtPi r0 s0 -
              (∑ i : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
                U0.r α * law.slipDir α i * law.slipNormal α r0) +
              (∑ α : Fin M, (𝒟.rho α + U0.r α * 𝒟.mu α) *
                fderiv ℝ (fun P1 ↦ law.yieldFunc α U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1)) +
              shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U0.P *
                (U0.P r0 s0 - UBar.P x t r0 s0)) * P' r0 s0) +
          (∑ μ : Fin M,
            ((∑ α : Fin M, (𝒟.rho α + U0.r α * 𝒟.mu α) *
                fderiv ℝ (fun g1 ↦ law.yieldFunc α U0.F U0.P g1) U0.g
                  (EuclideanSpace.single μ 1)) -
              𝒟.dtCapGamma μ -
              (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
                fderiv ℝ (fun g1 ↦ law.hardening α β g1) U0.g (EuclideanSpace.single μ 1) *
                  U0.r β) +
              shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U0.g * (U0.g μ - UBar.g x t μ)) *
            g' μ) +
          (∑ α : Fin M,
            (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * law.slipDir α i *
                ∑ k : Fin 3, law.slipNormal α k * U0.P k j) +
              law.yieldFunc α U0.F U0.P U0.g * 𝒟.mu α + 𝒟.nu α -
              (∑ κ : Fin M, 𝒟.CapGamma κ * law.hardening κ α U0.g) +
              W.ar * (U0.r α - UBar.r x t α)) * r' α) +
          (∑ α : Fin M, (2 * U0.s α * 𝒟.rho α + W.as_ * (U0.s α - UBar.s x t α)) * s' α) +
          (∑ α : Fin M, (-2 * U0.p α * 𝒟.nu α + W.ap * (U0.p α - UBar.p x t α)) * p' α)) = 0 := by
      simp only [hsy, hsF, hsP, hsg, hsr, hss, hsp, zero_mul, Finset.sum_const_zero, add_zero]
    dsimp only [U0] at hNF_sum hNP_sum hPiP_sum hPir_sum hYF_sum hYP_sum hYg_sum hGamg_sum
    dsimp only [U0] at hGamr_sum hpotg hsplit hsplit_P hsplit_G hsplit_Y hcomb
    refine Eq.trans ?_ hcomb
    rw [hsplit, hsplit_P, hsplit_G, hsplit_Y, hpotg,
      hNF_sum, hNP_sum, hPiP_sum, hPir_sum, hYF_sum, hYP_sum, hYg_sum, hGamg_sum, hGamr_sum]
    simp only [sub_mul, add_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    have hc1 : (∑ i : Fin 3, 𝒟.divPhi i * y' i) = ∑ i : Fin 3, y' i * 𝒟.divPhi i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hc3 : (∑ r0 : Fin 3, ∑ s0 : Fin 3, 𝒟.dtPi r0 s0 * P' r0 s0) =
        ∑ i : Fin 3, ∑ j : Fin 3, P' i j * 𝒟.dtPi i j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hc4 : (∑ μ : Fin M, 𝒟.dtCapGamma μ * g' μ) = ∑ α : Fin M, g' α * 𝒟.dtCapGamma α :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hc1, hc3, hc4]; ring

private lemma continuousAt_rateIndependentJetPairing {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (δ𝒟 : RateIndependentDualJet M)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : ContinuousAt y 0)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hF : ContinuousAt F 0)
    {P : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hP : ContinuousAt P 0)
    {g : ℝ → EuclideanSpace ℝ (Fin M)} (hg : ContinuousAt g 0)
    {r : ℝ → EuclideanSpace ℝ (Fin M)} (hr : ContinuousAt r 0)
    {s : ℝ → EuclideanSpace ℝ (Fin M)} (hs : ContinuousAt s 0)
    {p : ℝ → EuclideanSpace ℝ (Fin M)} (hp : ContinuousAt p 0)
    (hN : ContinuousAt
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      (F 0, P 0))
    (hY : ∀ α : Fin M, ContinuousAt
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.yieldFunc α q.1 q.2.1 q.2.2)
      (F 0, P 0, g 0))
    (hh : ∀ α β : Fin M, ContinuousAt (law.hardening α β) (g 0)) :
    ContinuousAt
      (fun ε : ℝ ↦ rateIndependentJetPairing law ⟨y ε, F ε, P ε, g ε, r ε, s ε, p ε⟩ δ𝒟) 0 := by
  simp_rw [rateIndependentJetPairing_apply]
  have hy_i : ∀ i : Fin 3, ContinuousAt (fun ε ↦ y ε i) 0 := fun i ↦
    (contDiff_euclidElem i).continuous.continuousAt.comp hy
  have hF_ij : ∀ i j : Fin 3, ContinuousAt (fun ε ↦ F ε i j) 0 := fun i j ↦
    (contDiff_matElem i j).continuous.continuousAt.comp hF
  have hP_ij : ∀ i j : Fin 3, ContinuousAt (fun ε ↦ P ε i j) 0 := fun i j ↦
    (contDiff_matElem i j).continuous.continuousAt.comp hP
  have hg_a : ∀ α : Fin M, ContinuousAt (fun ε ↦ g ε α) 0 := fun α ↦
    (contDiff_euclidElem α).continuous.continuousAt.comp hg
  have hr_a : ∀ α : Fin M, ContinuousAt (fun ε ↦ r ε α) 0 := fun α ↦
    (contDiff_euclidElem α).continuous.continuousAt.comp hr
  have hs_a : ∀ α : Fin M, ContinuousAt (fun ε ↦ s ε α) 0 := fun α ↦
    (contDiff_euclidElem α).continuous.continuousAt.comp hs
  have hp_a : ∀ α : Fin M, ContinuousAt (fun ε ↦ p ε α) 0 := fun α ↦
    (contDiff_euclidElem α).continuous.continuousAt.comp hp
  have hN_ij : ∀ i j : Fin 3, ContinuousAt (fun ε ↦ law.stressN (F ε) (P ε) i j) 0 := fun i j ↦
    (contDiff_matElem i j).continuous.continuousAt.comp (ContinuousAt.comp (x := 0)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      (f := fun ε ↦ (F ε, P ε)) hN (hF.prodMk hP))
  have hY_a : ∀ α : Fin M, ContinuousAt (fun ε ↦ law.yieldFunc α (F ε) (P ε) (g ε)) 0 := fun α ↦
    ContinuousAt.comp (x := 0)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.yieldFunc α q.1 q.2.1 q.2.2)
      (f := fun ε ↦ (F ε, P ε, g ε)) (hY α) (hF.prodMk (hP.prodMk hg))
  have hh_ab : ∀ α β : Fin M, ContinuousAt (fun ε ↦ law.hardening α β (g ε)) 0 := fun α β ↦
    ContinuousAt.comp (x := 0) (g := law.hardening α β) (f := g) (hh α β) hg
  have hc1 := continuousAt_finsetSum Finset.univ fun i _ ↦
    continuousAt_finsetSum Finset.univ fun j _ ↦
      (hN_ij i j).mul (continuousAt_const (y := δ𝒟.gradGamma i j))
  have hc2 := continuousAt_finsetSum Finset.univ fun i _ ↦
    continuousAt_finsetSum Finset.univ fun j _ ↦
      (hP_ij i j).mul (continuousAt_const (y := δ𝒟.dtPi i j))
  have hc3 := continuousAt_finsetSum Finset.univ fun i _ ↦
    continuousAt_finsetSum Finset.univ fun j _ ↦
      (continuousAt_const (y := δ𝒟.Pi i j)).mul
        (continuousAt_finsetSum Finset.univ fun α _ ↦
          ((hr_a α).mul (continuousAt_const (y := law.slipDir α i))).mul
            (continuousAt_finsetSum Finset.univ fun k _ ↦
              (continuousAt_const (y := law.slipNormal α k)).mul (hP_ij k j)))
  have hc4 := (((continuousAt_finsetSum Finset.univ fun i _ ↦
        (hy_i i).mul (continuousAt_const (y := δ𝒟.divPhi i))).add
      (continuousAt_finsetSum Finset.univ fun i _ ↦ continuousAt_finsetSum Finset.univ fun j _ ↦
        (continuousAt_const (y := δ𝒟.Phi i j)).mul (hF_ij i j))).add
      (continuousAt_finsetSum Finset.univ fun α _ ↦
        (hg_a α).mul (continuousAt_const (y := δ𝒟.dtCapGamma α)))).add
      (continuousAt_finsetSum Finset.univ fun α _ ↦ continuousAt_finsetSum Finset.univ fun β _ ↦
        ((continuousAt_const (y := δ𝒟.CapGamma α)).mul (hh_ab α β)).mul (hr_a β))
  have hc5 := continuousAt_finsetSum Finset.univ fun α _ ↦
    (((((continuousAt_const (y := δ𝒟.rho α)).mul (hY_a α)).add
      ((continuousAt_const (y := δ𝒟.rho α)).mul ((hs_a α).pow 2))).add
      (((hr_a α).mul (hY_a α)).mul (continuousAt_const (y := δ𝒟.mu α)))).add
      ((hr_a α).mul (continuousAt_const (y := δ𝒟.nu α)))).sub
      ((continuousAt_const (y := δ𝒟.nu α)).mul ((hp_a α).pow 2))
  exact (((hc1.neg.sub hc2).sub hc3).sub hc4).add hc5

/-- Pointwise first-variation chain-rule theorem: along any solution `uDtP` of
`IsRateIndependentDtPStationary`, differentiating
$\mathcal{L}_H(U^{(H)}(\mathcal{D} + \varepsilon \delta\mathcal{D}, x, t),
\mathcal{D} + \varepsilon \delta\mathcal{D}, x, t)$ at $\varepsilon = 0$ eliminates all
$\partial \mathcal{L}_H / \partial U$ terms and yields `rateIndependentJetPairing`. -/
theorem deriv_rateIndependentLagrangian_along_jet {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (W : RateIndependentWeights)
    (UBar : RateIndependentPrimalField M)
    (uDtP : RateIndependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateIndependentPrimalPoint M)
    (𝒟 δ𝒟 : RateIndependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    (hstat : IsRateIndependentDtPStationary law W UBar (uDtP 𝒟 x t) 𝒟 x t)
    (hN : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      ((uDtP 𝒟 x t).F, (uDtP 𝒟 x t).P))
    (hY : ∀ α : Fin M, DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.yieldFunc α q.1 q.2.1 q.2.2)
      ((uDtP 𝒟 x t).F, (uDtP 𝒟 x t).P, (uDtP 𝒟 x t).g))
    (hh : ∀ α β : Fin M, DifferentiableAt ℝ (law.hardening α β) (uDtP 𝒟 x t).g)
    (hy : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).y) 0)
    (hF : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).F) 0)
    (hP : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).P) 0)
    (hg : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).g) 0)
    (hr : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).r) 0)
    (hs : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).s) 0)
    (hpv : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).p) 0) :
    deriv (fun ε : ℝ ↦
        rateIndependentLagrangian law W UBar (uDtP (𝒟 + ε • δ𝒟) x t) (𝒟 + ε • δ𝒟) x t) 0 =
      rateIndependentJetPairing law (uDtP 𝒟 x t) δ𝒟 := by
  have h0 : 𝒟 + (0 : ℝ) • δ𝒟 = 𝒟 := by
    refine RateIndependentDualJet.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      change _ + (0 : ℝ) • _ = _ <;> simp
  set y : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).y
  set F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).F
  set P : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).P
  set g : ℝ → EuclideanSpace ℝ (Fin M) := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).g
  set r : ℝ → EuclideanSpace ℝ (Fin M) := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).r
  set s : ℝ → EuclideanSpace ℝ (Fin M) := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).s
  set p : ℝ → EuclideanSpace ℝ (Fin M) := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).p
  have hy0 : y 0 = (uDtP 𝒟 x t).y := congrArg (fun J ↦ (uDtP J x t).y) h0
  have hF0 : F 0 = (uDtP 𝒟 x t).F := congrArg (fun J ↦ (uDtP J x t).F) h0
  have hP0 : P 0 = (uDtP 𝒟 x t).P := congrArg (fun J ↦ (uDtP J x t).P) h0
  have hg0 : g 0 = (uDtP 𝒟 x t).g := congrArg (fun J ↦ (uDtP J x t).g) h0
  have hr0 : r 0 = (uDtP 𝒟 x t).r := congrArg (fun J ↦ (uDtP J x t).r) h0
  have hs0 : s 0 = (uDtP 𝒟 x t).s := congrArg (fun J ↦ (uDtP J x t).s) h0
  have hp0 : p 0 = (uDtP 𝒟 x t).p := congrArg (fun J ↦ (uDtP J x t).p) h0
  have hN0 : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      (F 0, P 0) := by rwa [hF0, hP0]
  have hY0 : ∀ α : Fin M, DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.yieldFunc α q.1 q.2.1 q.2.2)
      (F 0, P 0, g 0) := fun α ↦ by rw [hF0, hP0, hg0]; exact hY α
  have hh0 : ∀ α β : Fin M, DifferentiableAt ℝ (law.hardening α β) (g 0) := fun α β ↦ by
    rw [hg0]; exact hh α β
  have hstat0 : IsRateIndependentDtPStationary law W UBar ⟨y 0, F 0, P 0, g 0, r 0, s 0,
    p 0⟩ 𝒟 x t := by
    rwa [hy0, hF0, hP0, hg0, hr0, hs0, hp0]
  have hpart1 := hasDerivAt_riLagrangian_curve_zero law W UBar 𝒟 x t hp
    hy.hasDerivAt hF.hasDerivAt hP.hasDerivAt hg.hasDerivAt hr.hasDerivAt hs.hasDerivAt
    hpv.hasDerivAt hstat0 hN0 hY0 hh0
  have hcont_pair : ContinuousAt
      (fun ε : ℝ ↦ rateIndependentJetPairing law (uDtP (𝒟 + ε • δ𝒟) x t) δ𝒟) 0 :=
    continuousAt_rateIndependentJetPairing law δ𝒟 hy.continuousAt hF.continuousAt hP.continuousAt
      hg.continuousAt hr.continuousAt hs.continuousAt hpv.continuousAt
      hN0.continuousAt (fun α ↦ (hY0 α).continuousAt) (fun α β ↦ (hh0 α β).continuousAt)
  have hsum : HasDerivAt (fun ε : ℝ ↦
      rateIndependentLagrangian law W UBar (uDtP (𝒟 + ε • δ𝒟) x t) (𝒟 + ε • δ𝒟) x t)
      (0 + rateIndependentJetPairing law (uDtP (𝒟 + (0 : ℝ) • δ𝒟) x t) δ𝒟) 0 :=
    (hpart1.add (hasDerivAt_mul_of_continuousAt_zero hcont_pair)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦
        rateIndependentLagrangian_add_smul_jet law W UBar (uDtP (𝒟 + ε • δ𝒟) x t) 𝒟 δ𝒟 ε x t)
  rw [hsum.deriv, zero_add, h0]

end DualRecovery

end Papers.arxiv_2310_03201
