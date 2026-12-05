module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Biswas, David I. Ketcheson,
   "Multiple-Relaxation Runge Kutta Methods for Conservative Dynamical Systems",
   arXiv:2302.05235, https://arxiv.org/abs/2302.05235, DOI:
   https://doi.org/10.1007/s10915-023-02312-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05235.Defs
public import Papers.arxiv_2302_05235.Tableaus
public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Korteweg–de Vries Semi-Discretization, Discrete Invariants, and Soliton Solutions

Section 6 (`body.tex:576-720`) and Appendix B (`body.tex:904-924`) of Biswas and Ketcheson
(`arXiv:2302.05235`): periodic KdV invariants `(22)–(23)`, split-form SBP semi-discretization
`(24)–(25)`, IMEX–MRRK mass conservation, composite Simpson vs. `(26)`, and 1-, 2-, and
3-solitons (with Appendix B `(c)` refutation).

## Main declarations

- `kdvResidual`, `isKdVSolutionOn_one_six_iff`, `isKdVSolution_one_six_iff`, `kdvMass`,
  `kdvEnergy`, `kdvWhitham`, `kdvMass_eq_periodicKdVMass`, `kdvEnergy_eq_periodicKdVMomentum`,
  `kdvWhitham_eq_neg_two_mul_periodicKdVHamiltonian`, `kdvMass_eq`, `kdvEnergy_eq`, `kdvWhitham_eq`.
- `kdvSplitRHS`, `kdvLinearOp`, `kdvNonlinearRHS`, `eta0`, `eta1`, `eta0_kdvSplitRHS_eq_zero`,
  `rrkUpdate_preserves_eta0`, `mrrkUpdate_preserves_eta0`, `imexMRRKUpdate_preserves_eta0`,
  `dotProduct_kdvSplitRHS_eq_zero`, `isConservedInvariantOn_eta1`, `eta1_eq_on_uIcc`,
  `cyclicDiff3_skew_and_nontrivial`.
- `compositeSimpson`, `compositeSimpson_one_eq_mul_simpsonAvg`, `eta2Simpson`, `simpsonPrinted`,
  `eta2Printed`, `eta2Printed_fin4_const_ne_eta2Simpson`.
- `kdvSolitonPhase`, `kdvOneSoliton`, `isKdVSolution_kdvOneSoliton`, `kdvTwoSoliton`,
  `kdvTwoSolitonSmooth`, `kdvResidual_kdvTwoSoliton_eq_zero`, `kdvThreeSolitonPrinted`,
  `kdvThreeSolitonCorrected`, `kdvResidual_kdvThreeSolitonCorrected_eq_zero`,
  `not_isKdVSolution_kdvThreeSolitonPrinted`, `kdvThreeSolitonPrinted_params_refuted`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`):
  - Section 6 (`body.tex:581-624`, eq. `(22)`–`(25)`): `kdvResidual`, `kdvMass`, `kdvEnergy`,
    `kdvWhitham`, `kdvSplitRHS`, `kdvLinearOp`, `kdvNonlinearRHS`, `eta0`, `eta1`,
    `rrkUpdate_preserves_eta0`, `mrrkUpdate_preserves_eta0`, `imexMRRKUpdate_preserves_eta0`,
    `eta1_eq_on_uIcc`.
  - Section 6.2 (`body.tex:705`, eq. `(26)`): `compositeSimpson`, `eta2Simpson`, `simpsonPrinted`,
    `eta2Printed`, `eta2Printed_fin4_const_ne_eta2Simpson`.
  - Appendix B (`body.tex:904-924`, `(a)`–`(c)`): `kdvOneSoliton`, `kdvTwoSoliton`,
    `kdvTwoSolitonSmooth`, `kdvThreeSolitonCorrected`, `kdvThreeSolitonPrinted`,
    `not_isKdVSolution_kdvThreeSolitonPrinted`.

## Formalization Notes

- Section 6.2 (`body.tex:705`, eq. `(26)`): prints an unstrided Simpson loop `4 W_{j+1} + 2 W_{j+2}`
  summing consecutive nodes rather than even-index panels, failing constant integration on `N = 4`.
- Appendix B `(c)` (`body.tex:920`): prints `csch²(ξ₃)` in the numerator and `coth(ξ₁)` in the
  denominator instead of `sech²(ξ₃)` and `tanh(ξ₁)`, producing a double pole obstruction along
  `ξ₃ = 0` that fails `(22)`.
-/

public section

namespace TauCeti
/-- Compatibility alias for relocated `PaperLib.PDE.IsKdVSolutionOn`. -/
abbrev IsKdVSolutionOn := PaperLib.PDE.IsKdVSolutionOn
/-- Compatibility alias for relocated `PaperLib.PDE.IsKdVSolution`. -/
abbrev IsKdVSolution := PaperLib.PDE.IsKdVSolution
/-- Compatibility alias for relocated `PaperLib.PDE.periodicKdVMass`. -/
noncomputable abbrev periodicKdVMass := PaperLib.PDE.periodicKdVMass
/-- Compatibility alias for relocated `PaperLib.PDE.periodicKdVMomentum`. -/
noncomputable abbrev periodicKdVMomentum := PaperLib.PDE.periodicKdVMomentum
/-- Compatibility alias for relocated `PaperLib.PDE.periodicKdVHamiltonian`. -/
noncomputable abbrev periodicKdVHamiltonian := PaperLib.PDE.periodicKdVHamiltonian
/-- Compatibility alias for relocated `PaperLib.PDE.kdvSoliton`. -/
noncomputable abbrev kdvSoliton := PaperLib.PDE.kdvSoliton
end TauCeti

namespace Papers.arxiv_2302_05235
noncomputable section
open scoped Matrix ContDiff Topology
open NumericalAnalysis (EmbeddedButcherSet)

section ContinuousKdV
/-- Pointwise Korteweg–de Vries PDE residual `u_t + 6 u u_x + u_{xxx}` from equation `(22)`. -/
def kdvResidual (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t + 6 * u t x * deriv (u t) x + iteratedDeriv 3 (u t) x
/-- Equation `(22)` on `I × ℝ` coincides with `TauCeti.IsKdVSolutionOn 1 6 u I`. -/
theorem isKdVSolutionOn_one_six_iff {u : ℝ → ℝ → ℝ} {I : Set ℝ} :
    TauCeti.IsKdVSolutionOn 1 6 u I ↔ (∀ t ∈ I, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ t ∈ I, ContDiff ℝ 3 (u t)) ∧ ∀ t ∈ I, ∀ x : ℝ, kdvResidual u t x = 0 := by
  simp only [PaperLib.PDE.isKdVSolutionOn_iff, kdvResidual]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Global classical solutions of `(22)` coincide with `TauCeti.IsKdVSolution 1 6 u`. -/
theorem isKdVSolution_one_six_iff {u : ℝ → ℝ → ℝ} :
    TauCeti.IsKdVSolution 1 6 u ↔ (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧ ∀ t x : ℝ, kdvResidual u t x = 0 := by
  simpa [PaperLib.PDE.isKdVSolution_def] using
    isKdVSolutionOn_one_six_iff (u := u) (I := Set.univ)
/-- Continuous KdV mass functional `∫_{xL}^{xR} f(x) dx` from equation `(23a)`. -/
def kdvMass (xL xR : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in xL..xR, f x
/-- Continuous KdV energy functional `∫_{xL}^{xR} (1/2) f(x)^2 dx` from equation `(23b)`. -/
def kdvEnergy (xL xR : ℝ) (f : ℝ → ℝ) : ℝ := (1 / 2) * ∫ x in xL..xR, (f x) ^ 2
/-- Continuous KdV Whitham functional `∫_{xL}^{xR} (2 f(x)^3 - f'(x)^2) dx` from `(23c)`. -/
def kdvWhitham (xL xR : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in xL..xR, (2 * (f x) ^ 3 - (deriv f x) ^ 2)
/-- On `[xL, xR]` (`T = xR - xL`), `kdvMass` equals `TauCeti.periodicKdVMass T`. -/
theorem kdvMass_eq_periodicKdVMass {xL xR T : ℝ} {f : ℝ → ℝ} (hT : xR - xL = T)
    (hf : Function.Periodic f T) : kdvMass xL xR f = TauCeti.periodicKdVMass T f := by
  rw [kdvMass, show xR = xL + T by linarith, TauCeti.periodicKdVMass,
    PaperLib.PDE.periodicKdVMass_def]
  simpa using hf.intervalIntegral_add_eq xL 0
/-- On `[xL, xR]` (`T = xR - xL`), `kdvEnergy` equals `TauCeti.periodicKdVMomentum T`. -/
theorem kdvEnergy_eq_periodicKdVMomentum {xL xR T : ℝ} {f : ℝ → ℝ} (hT : xR - xL = T)
    (hf : Function.Periodic f T) : kdvEnergy xL xR f = TauCeti.periodicKdVMomentum T f := by
  rw [kdvEnergy, show xR = xL + T by linarith, TauCeti.periodicKdVMomentum,
    PaperLib.PDE.periodicKdVMomentum_def]; congr 1
  simpa using (show Function.Periodic (fun x ↦ (f x) ^ 2) T from
    fun x ↦ by simp [hf x]).intervalIntegral_add_eq xL 0
/-- On `[xL, xR]` (`T = xR - xL`), `kdvWhitham = -2 * TauCeti.periodicKdVHamiltonian T 1 6`. -/
theorem kdvWhitham_eq_neg_two_mul_periodicKdVHamiltonian {xL xR T : ℝ} {f : ℝ → ℝ}
    (hT : xR - xL = T) (hf : Function.Periodic f T) :
    kdvWhitham xL xR f = -2 * TauCeti.periodicKdVHamiltonian T 1 6 f := by
  have hs := (show Function.Periodic (fun x ↦ 2 * (f x) ^ 3 - (deriv f x) ^ 2) T from
    fun x ↦ by simp [hf x, hf.deriv x]).intervalIntegral_add_eq xL 0
  rw [kdvWhitham, show xR = xL + T by linarith, hs, zero_add, TauCeti.periodicKdVHamiltonian,
    PaperLib.PDE.periodicKdVHamiltonian_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
/-- Conservation of `kdvMass` along `C^1` `T`-periodic solutions of `(22)`. -/
theorem kdvMass_eq {xL xR T : ℝ} {u : ℝ → ℝ → ℝ} (hT : xR - xL = T)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) T)
    (hsol : TauCeti.IsKdVSolution 1 6 u) (t₁ t₂ : ℝ) :
    kdvMass xL xR (u t₁) = kdvMass xL xR (u t₂) := by
  simp [kdvMass_eq_periodicKdVMass hT (hper _),
    PaperLib.PDE.periodicKdVMass_eq hu hper hsol t₁ t₂]
/-- Conservation of `kdvEnergy` along `C^1` `T`-periodic solutions of `(22)`. -/
theorem kdvEnergy_eq {xL xR T : ℝ} {u : ℝ → ℝ → ℝ} (hT : xR - xL = T)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) T)
    (hsol : TauCeti.IsKdVSolution 1 6 u) (t₁ t₂ : ℝ) :
    kdvEnergy xL xR (u t₁) = kdvEnergy xL xR (u t₂) := by
  simp [kdvEnergy_eq_periodicKdVMomentum hT (hper _),
    PaperLib.PDE.periodicKdVMomentum_eq hu hper hsol t₁ t₂]
/-- Conservation of `kdvWhitham` along `C^4` `T`-periodic solutions of `(22)`. -/
theorem kdvWhitham_eq {xL xR T : ℝ} {u : ℝ → ℝ → ℝ} (hT : xR - xL = T)
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) T)
    (hsol : TauCeti.IsKdVSolution 1 6 u) (t₁ t₂ : ℝ) :
    kdvWhitham xL xR (u t₁) = kdvWhitham xL xR (u t₂) := by
  simp [kdvWhitham_eq_neg_two_mul_periodicKdVHamiltonian hT (hper _),
    PaperLib.PDE.periodicKdVHamiltonian_eq hu hper hsol t₁ t₂]
end ContinuousKdV
section SplitFormDiscretization
/-- Right-hand side `-2 (D₁ (U ∘ U) + U ∘ (D₁ U)) - D₃ U` of the split-form SBP ODE `(24)`. -/
def kdvSplitRHS {N : ℕ} (D₁ D₃ : Matrix (Fin N) (Fin N) ℝ) (U : Fin N → ℝ) : Fin N → ℝ :=
  -((2 : ℝ) • (D₁ *ᵥ (U * U) + U * (D₁ *ᵥ U)) + D₃ *ᵥ U)
/-- Coordinatewise evaluation of `kdvSplitRHS`. -/
@[simp, grind =] lemma kdvSplitRHS_apply {N : ℕ} (D₁ D₃ : Matrix (Fin N) (Fin N) ℝ)
    (U : Fin N → ℝ) (i : Fin N) :
    kdvSplitRHS D₁ D₃ U i = -(2 * ((D₁ *ᵥ (U * U)) i + U i * (D₁ *ᵥ U) i) + (D₃ *ᵥ U) i) := by
  simp [kdvSplitRHS]; ring
/-- Discrete KdV mass `η₀ = Δx ∑_j U_j` from equation `(25a)`. -/
def eta0 {N : ℕ} (Δx : ℝ) (U : Fin N → ℝ) : ℝ := Δx * ∑ j : Fin N, U j
private def eta0Linear {N : ℕ} (Δx : ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
  ⟨⟨eta0 Δx, fun _ _ ↦ by simp [eta0, Finset.sum_add_distrib, mul_add]⟩,
    fun _ _ ↦ by simp [eta0, ← Finset.mul_sum, mul_left_comm]⟩
/-- Discrete KdV energy `η₁ = Δx ∑_j U_j^2` (`= Δx ∑_j |U_j|^2`) from equation `(25b)`. -/
def eta1 {N : ℕ} (Δx : ℝ) (U : Fin N → ℝ) : ℝ := Δx * ∑ j : Fin N, U j ^ 2
/-- Equivalence of `eta1` with `Δx ∑_j |U_j|^2` printed in `(25b)`. -/
lemma eta1_eq_sum_abs_sq {N : ℕ} (Δx : ℝ) (U : Fin N → ℝ) :
    eta1 Δx U = Δx * ∑ j : Fin N, |U j| ^ 2 := by simp [eta1, sq_abs]
private lemma dot_mulVec_skew {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : Dᵀ = -D)
    (v w : Fin N → ℝ) : v ⬝ᵥ (D *ᵥ w) = -((D *ᵥ v) ⬝ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD, Matrix.neg_mulVec, neg_dotProduct]
private lemma dot_skew {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : Dᵀ = -D) (U : Fin N → ℝ) :
    U ⬝ᵥ (D *ᵥ U) = 0 := by
  have h := dot_mulVec_skew hD U U; rw [dotProduct_comm (D *ᵥ U) U] at h; linarith
/-- For skew-symmetric `D₁, D₃` annihilating `1`, `kdvSplitRHS` has zero discrete mass `η₀`. -/
theorem eta0_kdvSplitRHS_eq_zero {N : ℕ} {D₁ D₃ : Matrix (Fin N) (Fin N) ℝ} (hD₁ : D₁ᵀ = -D₁)
    (hD₃ : D₃ᵀ = -D₃) (h1₁ : D₁ *ᵥ 1 = 0) (h1₃ : D₃ *ᵥ 1 = 0) (Δx : ℝ) (U : Fin N → ℝ) :
    eta0 Δx (kdvSplitRHS D₁ D₃ U) = 0 := by
  rw [eta0, show (∑ j, kdvSplitRHS D₁ D₃ U j) = 1 ⬝ᵥ kdvSplitRHS D₁ D₃ U by simp [dotProduct]]
  simp only [kdvSplitRHS, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul,
    show (1 : Fin N → ℝ) ⬝ᵥ (U * (D₁ *ᵥ U)) = U ⬝ᵥ (D₁ *ᵥ U) by simp [dotProduct],
    dot_skew hD₁ U, dot_mulVec_skew hD₁, dot_mulVec_skew hD₃, h1₁, h1₃, zero_dotProduct]; ring
/-- Every single-invariant RRK update of `kdvSplitRHS` preserves discrete mass `η₀`. -/
theorem rrkUpdate_preserves_eta0 {s N : ℕ} {D₁ D₃ : Matrix (Fin N) (Fin N) ℝ} (hD₁ : D₁ᵀ = -D₁)
    (hD₃ : D₃ᵀ = -D₃) (h1₁ : D₁ *ᵥ 1 = 0) (h1₃ : D₃ *ᵥ 1 = 0) (T : ButcherTableau s)
    (Δx t₀ h : ℝ) (U₀ : Fin N → ℝ) (Y : Fin s → Fin N → ℝ) (γ : ℝ) :
    eta0 Δx (rrkUpdate T (fun _ U ↦ kdvSplitRHS D₁ D₃ U) t₀ h U₀ Y γ) = eta0 Δx U₀ :=
  rrkUpdate_preserves_linear T (eta0Linear Δx) (fun _ U ↦ kdvSplitRHS D₁ D₃ U)
    (fun _ U ↦ eta0_kdvSplitRHS_eq_zero hD₁ hD₃ h1₁ h1₃ Δx U) t₀ h U₀ Y γ
/-- Every multi-relaxation MRRK update of `kdvSplitRHS` preserves discrete mass `η₀`. -/
theorem mrrkUpdate_preserves_eta0 {s ℓ N : ℕ} [NeZero ℓ] {D₁ D₃ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : D₁ᵀ = -D₁) (hD₃ : D₃ᵀ = -D₃) (h1₁ : D₁ *ᵥ 1 = 0) (h1₃ : D₃ *ᵥ 1 = 0)
    (T : EmbeddedButcherSet s ℓ) (Δx t₀ h : ℝ) (U₀ : Fin N → ℝ) (Y : Fin s → Fin N → ℝ)
    (γ : Fin ℓ → ℝ) :
    eta0 Δx (T.mrrkUpdate (fun _ U ↦ kdvSplitRHS D₁ D₃ U) t₀ h U₀ Y γ) = eta0 Δx U₀ :=
  mrrkLinearInvariant_preserved T (eta0Linear Δx) (fun _ U ↦ kdvSplitRHS D₁ D₃ U)
    (fun _ U ↦ eta0_kdvSplitRHS_eq_zero hD₁ hD₃ h1₁ h1₃ Δx U) t₀ h U₀ Y γ
/-- Stiff linear operator `U ↦ -D₃ *ᵥ U` in the IMEX splitting of `(24)` (`body.tex:617`). -/
def kdvLinearOp {N : ℕ} (D₃ : Matrix (Fin N) (Fin N) ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  -(Matrix.mulVecLin D₃)
/-- Evaluation formula for `kdvLinearOp`. -/
@[simp, grind =] lemma kdvLinearOp_apply {N : ℕ} (D₃ : Matrix (Fin N) (Fin N) ℝ) (U : Fin N → ℝ) :
    kdvLinearOp D₃ U = -(D₃ *ᵥ U) := by rfl
/-- Nonstiff nonlinear operator `U ↦ -2 (D₁ (U ∘ U) + U ∘ (D₁ U))` in `(24)` (`body.tex:617`). -/
def kdvNonlinearRHS {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) (U : Fin N → ℝ) : Fin N → ℝ :=
  -((2 : ℝ) • (D₁ *ᵥ (U * U) + U * (D₁ *ᵥ U)))
/-- Evaluation formula for `kdvNonlinearRHS`. -/
@[simp, grind =] lemma kdvNonlinearRHS_apply {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (U : Fin N → ℝ) :
    kdvNonlinearRHS D₁ U = -((2 : ℝ) • (D₁ *ᵥ (U * U) + U * (D₁ *ᵥ U))) := by rfl
/-- The IMEX splitting `kdvLinearOp D₃ U + kdvNonlinearRHS D₁ U` recovers `kdvSplitRHS`. -/
theorem kdvLinearOp_add_kdvNonlinearRHS {N : ℕ} (D₁ D₃ : Matrix (Fin N) (Fin N) ℝ)
    (U : Fin N → ℝ) : kdvLinearOp D₃ U + kdvNonlinearRHS D₁ U = kdvSplitRHS D₁ D₃ U := by
  ext i; simp [kdvSplitRHS_apply]; ring
/-- Skew-symmetric `D₃` annihilating `1` gives `η₀(kdvLinearOp D₃ U) = 0`. -/
theorem eta0_kdvLinearOp_eq_zero {N : ℕ} {D₃ : Matrix (Fin N) (Fin N) ℝ} (hD₃ : D₃ᵀ = -D₃)
    (h1₃ : D₃ *ᵥ 1 = 0) (Δx : ℝ) (U : Fin N → ℝ) : eta0 Δx (kdvLinearOp D₃ U) = 0 := by
  rw [eta0, kdvLinearOp_apply, show (∑ j, (-(D₃ *ᵥ U)) j) = -(1 ⬝ᵥ (D₃ *ᵥ U)) by simp [dotProduct]]
  rw [dot_mulVec_skew hD₃, h1₃, zero_dotProduct]; ring
/-- Skew-symmetric `D₁` annihilating `1` gives `η₀(kdvNonlinearRHS D₁ U) = 0`. -/
theorem eta0_kdvNonlinearRHS_eq_zero {N : ℕ} {D₁ : Matrix (Fin N) (Fin N) ℝ} (hD₁ : D₁ᵀ = -D₁)
    (h1₁ : D₁ *ᵥ 1 = 0) (Δx : ℝ) (U : Fin N → ℝ) : eta0 Δx (kdvNonlinearRHS D₁ U) = 0 := by
  rw [eta0, kdvNonlinearRHS_apply, show (∑ j, (-((2 : ℝ) • (D₁ *ᵥ (U * U) + U * (D₁ *ᵥ U)))) j) =
      1 ⬝ᵥ (-((2 : ℝ) • (D₁ *ᵥ (U * U) + U * (D₁ *ᵥ U)))) by simp [dotProduct]]
  simp only [dotProduct_neg, dotProduct_smul, dotProduct_add, smul_eq_mul,
    show (1 : Fin N → ℝ) ⬝ᵥ (U * (D₁ *ᵥ U)) = U ⬝ᵥ (D₁ *ᵥ U) by simp [dotProduct],
    dot_skew hD₁ U, dot_mulVec_skew hD₁, h1₁, zero_dotProduct]; ring
/-- Every IMEX–MRRK update (`body.tex:617, 623`) of `(24)` preserves discrete mass `η₀`. -/
theorem imexMRRKUpdate_preserves_eta0 {s ℓ N : ℕ} {D₁ D₃ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : D₁ᵀ = -D₁) (hD₃ : D₃ᵀ = -D₃) (h1₁ : D₁ *ᵥ 1 = 0) (h1₃ : D₃ *ᵥ 1 = 0)
    (T : IMEXButcherTableau s) (bI bE : Fin ℓ → Fin s → ℝ) (Δx dt : ℝ) (U₀ : Fin N → ℝ)
    (X : Fin s → Fin N → ℝ) (γ : Fin ℓ → ℝ) :
    eta0 Δx (imexMRRKUpdate T bI bE (kdvLinearOp D₃) (kdvNonlinearRHS D₁) dt U₀ X γ) =
      eta0 Δx U₀ :=
  imexMRRKUpdate_preserves_linear T bI bE (eta0Linear Δx) (kdvLinearOp D₃)
    (kdvNonlinearRHS D₁) (eta0_kdvLinearOp_eq_zero hD₃ h1₃ Δx)
    (eta0_kdvNonlinearRHS_eq_zero hD₁ h1₁ Δx) dt U₀ X γ
/-- Unconditional split-form energy cancellation `U ⬝ᵥ kdvSplitRHS D₁ D₃ U = 0` (`Dᵢᵀ = -Dᵢ`). -/
theorem dotProduct_kdvSplitRHS_eq_zero {N : ℕ} {D₁ D₃ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : D₁ᵀ = -D₁) (hD₃ : D₃ᵀ = -D₃) (U : Fin N → ℝ) : U ⬝ᵥ kdvSplitRHS D₁ D₃ U = 0 := by
  simp only [kdvSplitRHS, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [dot_mulVec_skew hD₁ U (U * U), dot_skew hD₃ U, show U ⬝ᵥ (U * (D₁ *ᵥ U)) =
    (D₁ *ᵥ U) ⬝ᵥ (U * U) from Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.mul_apply]; ring]
/-- Discrete energy `η₁` is a conserved ODE invariant of `(24)` for skew-symmetric `D₁, D₃`. -/
theorem isConservedInvariantOn_eta1 {N : ℕ} {D₁ D₃ : Matrix (Fin N) (Fin N) ℝ}
    (hD₁ : D₁ᵀ = -D₁) (hD₃ : D₃ᵀ = -D₃) (Δx : ℝ) :
    IsConservedInvariantOn (eta1 Δx) (fun _ U ↦ kdvSplitRHS D₁ D₃ U) Set.univ := by
  intro ⟨_, U⟩ _; have hs := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hasFDerivAt_apply (𝕜 := ℝ) j U).mul (hasFDerivAt_apply (𝕜 := ℝ) j U)
  have heta : HasFDerivAt (eta1 Δx) _ U := (hs.const_smul Δx).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [eta1, sq])
  refine ⟨heta.differentiableAt, ?_⟩; dsimp only; rw [heta.fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [show (∑ j, (U j * kdvSplitRHS D₁ D₃ U j + U j * kdvSplitRHS D₁ D₃ U j)) =
      2 * (U ⬝ᵥ kdvSplitRHS D₁ D₃ U) by simp [dotProduct, Finset.mul_sum, two_mul],
    dotProduct_kdvSplitRHS_eq_zero hD₁ hD₃ U, mul_zero, mul_zero]
/-- Exact discrete energy `η₁` conservation along smooth solutions of `(24)`. -/
theorem eta1_eq_on_uIcc {N : ℕ} {D₁ D₃ : Matrix (Fin N) (Fin N) ℝ} (hD₁ : D₁ᵀ = -D₁)
    (hD₃ : D₃ᵀ = -D₃) (Δx : ℝ) {U : ℝ → Fin N → ℝ} {t₀ t₁ : ℝ}
    (hode : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt U (kdvSplitRHS D₁ D₃ (U t)) t) :
    eta1 Δx (U t₁) = eta1 Δx (U t₀) :=
  (isConservedInvariantOn_eta1 hD₁ hD₃ Δx).eq_on_uIcc (fun _ _ ↦ trivial) hode
/-- Concrete `3 × 3` skew-symmetric periodic central-difference matrix witness. -/
def cyclicDiff3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then (1 / 2 : ℝ) else if i = j + 1 then -(1 / 2 : ℝ) else 0
/-- `cyclicDiff3` is skew-symmetric, annihilates `1`, and produces a non-zero KdV split RHS. -/
theorem cyclicDiff3_skew_and_nontrivial : cyclicDiff3ᵀ = -cyclicDiff3 ∧ cyclicDiff3 *ᵥ 1 = 0 ∧
    kdvSplitRHS cyclicDiff3 (-cyclicDiff3) ![0, 1, 2] ≠ 0 :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num [cyclicDiff3],
   by ext i; fin_cases i <;> simp [cyclicDiff3, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
   fun h ↦ by have h0 := congr_fun h 0; norm_num [kdvSplitRHS_apply, cyclicDiff3,
     Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0⟩
end SplitFormDiscretization
section DiscreteWhitham
/-- Composite Simpson quadrature on `2M + 1` evenly-spaced nodes of spacing `Δx`. -/
def compositeSimpson {M : ℕ} (Δx : ℝ) (W : Fin (2 * M + 1) → ℝ) : ℝ := (Δx / 3) * ∑ k : Fin M,
  (W ⟨2 * k.1, by omega⟩ + 4 * W ⟨2 * k.1 + 1, by omega⟩ + W ⟨2 * k.1 + 2, by omega⟩)
/-- Single-panel (`M = 1`) agreement with `(b - a) * Quadrature.simpsonAvg f a b`. -/
theorem compositeSimpson_one_eq_mul_simpsonAvg (f : ℝ → ℝ) (a b : ℝ) :
    compositeSimpson (M := 1) ((b - a) / 2) ![f a, f ((a + b) / 2), f b] =
      (b - a) * Quadrature.simpsonAvg f a b := by
  rw [compositeSimpson, Quadrature.simpsonAvg_def, Fin.sum_univ_one]; norm_num; ring
/-- `compositeSimpson` integrates every constant profile `c` to `(2 * M * Δx) * c`. -/
theorem compositeSimpson_const (M : ℕ) (Δx c : ℝ) :
    compositeSimpson Δx (fun _ : Fin (2 * M + 1) ↦ c) = (2 * (M : ℝ) * Δx) * c := by
  rw [compositeSimpson, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
/-- True composite-Simpson discrete Whitham invariant on `2M + 1` nodes. -/
def eta2Simpson {M : ℕ} (Δx : ℝ) (U V : Fin (2 * M + 1) → ℝ) : ℝ :=
  2 * compositeSimpson Δx (fun j ↦ U j ^ 3) - compositeSimpson Δx (fun j ↦ V j ^ 2)
/-- Literal unstrided sum printed in equation `(26)` (`body.tex:705`) on `Fin (N + 1)`. -/
def simpsonPrinted {N : ℕ} (Δx : ℝ) (W : Fin (N + 1) → ℝ) : ℝ := (Δx / 3) * (W 0 +
  (∑ k : Fin (N - 2), (4 * W ⟨k.1 + 1, by omega⟩ + 2 * W ⟨k.1 + 2, by omega⟩)) + W ⟨N, by omega⟩)
/-- Literal discrete Whitham formula `η₂` as printed in equation `(26)` (`body.tex:705`). -/
def eta2Printed {N : ℕ} (Δx : ℝ) (U V : Fin (N + 1) → ℝ) : ℝ :=
  2 * simpsonPrinted Δx (fun j ↦ U j ^ 3) - simpsonPrinted Δx (fun j ↦ V j ^ 2)
/-- Concrete `N = 4` (`2M = 4`) mismatch witness between `eta2Printed` and `eta2Simpson`. -/
theorem eta2Printed_fin4_const_ne_eta2Simpson {Δx : ℝ} (hΔx : Δx ≠ 0) :
    eta2Printed (N := 4) Δx (fun _ ↦ 1) 0 = (28 / 3) * Δx ∧
      eta2Simpson (M := 2) Δx (fun _ ↦ 1) 0 = 8 * Δx ∧
      eta2Printed (N := 4) Δx (fun _ ↦ 1) 0 ≠ eta2Simpson (M := 2) Δx (fun _ ↦ 1) 0 := by
  refine ⟨by simp [eta2Printed, simpsonPrinted]; ring,
    by simp [eta2Simpson, compositeSimpson_const]; ring, fun h ↦ hΔx ?_⟩
  simp [eta2Printed, simpsonPrinted, eta2Simpson, compositeSimpson_const] at h; linarith
end DiscreteWhitham
section Solitons
/-- Traveling-wave phase `ξ(β, t, x) = √(β / 2) * (x - 2 * β * t)` in Appendix B. -/
def kdvSolitonPhase (β t x : ℝ) : ℝ := √(β / 2) * (x - 2 * β * t)
private abbrev ph := kdvSolitonPhase
private abbrev R2 := ℝ × ℝ
private abbrev F2 := ℝ → ℝ → ℝ
/-- Appendix B `(a)` 1-soliton profile `u(x, t) = β₁ sech²(ξ₁)` (`body.tex:910`). -/
def kdvOneSoliton (β₁ t x : ℝ) : ℝ := β₁ * (Real.cosh (kdvSolitonPhase β₁ t x))⁻¹ ^ 2
/-- For `0 ≤ β₁`, `kdvOneSoliton β₁` coincides with `TauCeti.kdvSoliton 1 6 √(β₁ / 2) 0`. -/
theorem kdvOneSoliton_eq_kdvSoliton {β₁ : ℝ} (hβ₁ : 0 ≤ β₁) :
    kdvOneSoliton β₁ = TauCeti.kdvSoliton 1 6 √(β₁ / 2) 0 := by
  ext t x; rw [kdvOneSoliton, kdvSolitonPhase, TauCeti.kdvSoliton, PaperLib.PDE.kdvSoliton_apply,
    Real.sq_sqrt (by positivity),
    show x - 4 * 1 * (β₁ / 2) * t - 0 = x - 2 * β₁ * t by ring]; ring
/-- For `0 ≤ β₁`, `kdvOneSoliton β₁` is a global classical solution of `(22)`. -/
theorem isKdVSolution_kdvOneSoliton {β₁ : ℝ} (hβ₁ : 0 ≤ β₁) :
    TauCeti.IsKdVSolution 1 6 (kdvOneSoliton β₁) :=
  kdvOneSoliton_eq_kdvSoliton hβ₁ ▸ PaperLib.PDE.isKdVSolution_kdvSoliton (by norm_num)
/-- At `β₁ = 1` (`body.tex:912`), `kdvOneSoliton 1` solves `(22)`. -/
theorem isKdVSolution_kdvOneSoliton_one : TauCeti.IsKdVSolution 1 6 (kdvOneSoliton 1) :=
  isKdVSolution_kdvOneSoliton zero_le_one
private lemma hd_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x :=
  (show f * f = fun y ↦ f y ^ 2 from funext fun y ↦ (sq (f y)).symm) ▸
    (hf.mul hf).congr_deriv (by ring)
private lemma ev_snd {O : Set R2} (hO : IsOpen O) {t x : ℝ} (hp : (t, x) ∈ O) :
    ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
private lemma ev_fst {O : Set R2} (hO : IsOpen O) {t x : ℝ} (hp : (t, x) ∈ O) :
    ∀ᶠ s in 𝓝 t, (s, x) ∈ O :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
private structure JetData where (w w₁ w₂ w₃ w₄ : F2)
private def JetData.bk (P : JetData) (Q Q₁ : F2) : JetData :=
  let q₂ (t x) := -P.w₂ t x - (Q t x - P.w t x) * (Q₁ t x - P.w₁ t x)
  let q₃ (t x) := -P.w₃ t x - (Q₁ t x - P.w₁ t x) ^ 2 - (Q t x - P.w t x) * (q₂ t x - P.w₂ t x)
  ⟨Q, Q₁, q₂, q₃, fun t x ↦ -P.w₄ t x - 3 * (Q₁ t x - P.w₁ t x) * (q₂ t x - P.w₂ t x) -
    (Q t x - P.w t x) * (q₃ t x - P.w₃ t x)⟩
private structure PotKdVJet (O : Set R2) (J : JetData) : Prop where
  dx0 : ∀ p ∈ O, HasDerivAt (J.w p.1) (J.w₁ p.1 p.2) p.2
  dx1 : ∀ p ∈ O, HasDerivAt (J.w₁ p.1) (J.w₂ p.1 p.2) p.2
  dx2 : ∀ p ∈ O, HasDerivAt (J.w₂ p.1) (J.w₃ p.1 p.2) p.2
  dx3 : ∀ p ∈ O, HasDerivAt (J.w₃ p.1) (J.w₄ p.1 p.2) p.2
  dt0 : ∀ p ∈ O, HasDerivAt (fun s ↦ J.w s p.2) (-3 * J.w₁ p.1 p.2 ^ 2 - J.w₃ p.1 p.2) p.1
  dt1 : ∀ p ∈ O, HasDerivAt (J.w₁ · p.2) (-6 * J.w₁ p.1 p.2 * J.w₂ p.1 p.2 - J.w₄ p.1 p.2) p.1
private def zJet : JetData := ⟨0, 0, 0, 0, 0⟩
private lemma jet_zero {O : Set R2} : PotKdVJet O zJet := ⟨by simp [zJet], by simp [zJet],
  by simp [zJet], by simp [zJet], fun _ _ ↦ by simpa [zJet] using hasDerivAt_const _ (0 : ℝ),
  fun _ _ ↦ by simpa [zJet] using hasDerivAt_const _ (0 : ℝ)⟩
private lemma PotKdVJet.kdvResidual_eq_zero {O : Set R2} {J : JetData} {u : F2} (hO : IsOpen O)
    (hJ : PotKdVJet O J) (hu : ∀ p ∈ O, u p.1 p.2 = J.w₁ p.1 p.2) {t x : ℝ} (hp : (t, x) ∈ O) :
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ kdvResidual u t x = 0 := by
  have hdt := (hJ.dt1 (t, x) hp).congr_of_eventuallyEq
    ((ev_fst hO hp).mono fun s hs ↦ hu (s, x) hs)
  have hd1 (y) (hy : (t, y) ∈ O) : deriv (u t) y = J.w₂ t y :=
    ((hJ.dx1 (t, y) hy).congr_of_eventuallyEq ((ev_snd hO hy).mono fun z hz ↦ hu (t, z) hz)).deriv
  have hd2 (y) (hy : (t, y) ∈ O) : deriv (deriv (u t)) y = J.w₃ t y :=
    ((hJ.dx2 (t, y) hy).congr_of_eventuallyEq ((ev_snd hO hy).mono fun z hz ↦ hd1 z hz)).deriv
  have hd3 := ((hJ.dx3 (t, x) hp).congr_of_eventuallyEq
    ((ev_snd hO hp).mono fun y hy ↦ hd2 y hy)).deriv
  exact ⟨hdt.differentiableAt, by rw [kdvResidual, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one, hdt.deriv, hu (t, x) hp, hd1 x hp, hd3]; ring⟩
private abbrev IsBk (O : Set R2) (P : JetData) (μ : ℝ) (Q Q₁ : F2) : Prop :=
  ∀ p ∈ O, Q₁ p.1 p.2 = -P.w₁ p.1 p.2 + μ - (1 / 2) * (Q p.1 p.2 - P.w p.1 p.2) ^ 2
private lemma hd_riccati_step {q p₁ q₀ p₀ : ℝ → ℝ} {p₁' q₀' p₀' z a : ℝ} (c : ℝ)
    (hp₁ : HasDerivAt p₁ p₁' a) (hq₀ : HasDerivAt q₀ q₀' a) (hp₀ : HasDerivAt p₀ p₀' a)
    (heq : q =ᶠ[𝓝 a] fun w ↦ -p₁ w + c - (1 / 2) * (q₀ w - p₀ w) ^ 2)
    (hval : -p₁' - (q₀ a - p₀ a) * (q₀' - p₀') = z) : HasDerivAt q z a :=
  (((hp₁.neg.add_const c).sub ((hd_sq (hq₀.sub hp₀)).const_mul (1 / 2))).congr_of_eventuallyEq
    heq).congr_deriv (by simp only [Pi.sub_apply]; linarith)
private lemma PotKdVJet.of_baecklund {O : Set R2} {P : JetData} {Q Q₁ : F2} {μ : ℝ}
    (hO : IsOpen O) (hP : PotKdVJet O P) (hdx0 : ∀ p ∈ O, HasDerivAt (Q p.1) (Q₁ p.1 p.2) p.2)
    (hB : IsBk O P μ Q Q₁) (hdt0 : ∀ p ∈ O, HasDerivAt (fun s ↦ Q s p.2)
      (-3 * Q₁ p.1 p.2 ^ 2 - (P.bk Q Q₁).w₃ p.1 p.2) p.1) : PotKdVJet O (P.bk Q Q₁) := by
  let K := P.bk Q Q₁
  have hdx1 : ∀ p ∈ O, HasDerivAt (Q₁ p.1) (K.w₂ p.1 p.2) p.2 := fun ⟨t, x⟩ hp ↦
    hd_riccati_step μ (hP.dx1 (t, x) hp) (hdx0 (t, x) hp) (hP.dx0 (t, x) hp)
      ((ev_snd hO hp).mono fun y hy ↦ hB (t, y) hy) rfl
  have hdx2 : ∀ p ∈ O, HasDerivAt (K.w₂ p.1) (K.w₃ p.1 p.2) p.2 := fun ⟨t, x⟩ hp ↦
    ((hP.dx2 (t, x) hp).neg.sub (((hdx0 (t, x) hp).sub (hP.dx0 (t, x) hp)).mul ((hdx1 (t, x)
      hp).sub (hP.dx1 (t, x) hp)))).congr_deriv (by simp [Pi.sub_apply, K, JetData.bk]; ring)
  have hdx3 : ∀ p ∈ O, HasDerivAt (K.w₃ p.1) (K.w₄ p.1 p.2) p.2 := fun ⟨t, x⟩ hp ↦
    (((hP.dx3 (t, x) hp).neg.sub (hd_sq ((hdx1 (t, x) hp).sub (hP.dx1 (t, x) hp)))).sub
      (((hdx0 (t, x) hp).sub (hP.dx0 (t, x) hp)).mul ((hdx2 (t, x) hp).sub
        (hP.dx2 (t, x) hp)))).congr_deriv (by simp [Pi.sub_apply, K, JetData.bk]; ring)
  exact ⟨hdx0, hdx1, hdx2, hdx3, hdt0, fun ⟨t, x⟩ hp ↦ hd_riccati_step μ (hP.dt1 (t, x) hp)
    (hdt0 (t, x) hp) (hP.dt0 (t, x) hp) ((ev_fst hO hp).mono fun s hs ↦ hB (s, x) hs)
    (by dsimp only [K, JetData.bk]; ring)⟩
private lemma PotKdVJet.bianchi {O : Set R2} {P : JetData} {Qa Qa₁ Qb Qb₁ : F2} {μa μb : ℝ}
    (hO : IsOpen O) (hP : PotKdVJet O P) (hQa : PotKdVJet O (P.bk Qa Qa₁))
    (hQb : PotKdVJet O (P.bk Qb Qb₁)) (hBa : IsBk O P μa Qa Qa₁) (hBb : IsBk O P μb Qb Qb₁)
    (hne : ∀ p ∈ O, Qa p.1 p.2 - Qb p.1 p.2 ≠ 0) :
    let R (t x) := P.w t x + 2 * (μa - μb) / (Qa t x - Qb t x)
    let R₁ (t x) := P.w₁ t x - 2 * (μa - μb) * (Qa₁ t x - Qb₁ t x) / (Qa t x - Qb t x) ^ 2
    IsBk O (P.bk Qa Qa₁) μb R R₁ ∧ PotKdVJet O ((P.bk Qa Qa₁).bk R R₁) := by
  intro R R₁; have hBR : IsBk O (P.bk Qa Qa₁) μb R R₁ := fun p hp ↦ by
    dsimp only [R, R₁, JetData.bk]; rw [hBa p hp, hBb p hp]; field_simp [hne p hp]; ring
  have hdx0 : ∀ p ∈ O, HasDerivAt (R p.1) (R₁ p.1 p.2) p.2 := fun ⟨t, x⟩ hp ↦
    ((hP.dx0 (t, x) hp).add ((hasDerivAt_const x (2 * (μa - μb))).div ((hQa.dx0 (t, x) hp).sub
      (hQb.dx0 (t, x) hp)) (hne (t, x) hp))).congr_deriv
      (by simp only [Pi.sub_apply]; dsimp only [R₁, JetData.bk]; ring)
  refine ⟨hBR, hQa.of_baecklund hO hdx0 hBR fun ⟨t, x⟩ hp ↦ ?_⟩
  refine ((hP.dt0 (t, x) hp).add ((hasDerivAt_const t (2 * (μa - μb))).div
    ((hQa.dt0 (t, x) hp).sub (hQb.dt0 (t, x) hp)) (hne (t, x) hp))).congr_deriv ?_
  have hr1 := hBR (t, x) hp; dsimp only [JetData.bk] at hr1 ⊢; simp only [Pi.sub_apply]
  rw [hr1]; dsimp only [R]; rw [hBa (t, x) hp, hBb (t, x) hp]; field_simp [hne (t, x) hp]; ring
private def wTanh (β t : ℝ) : ℝ → ℝ := fun x ↦ √(2 * β) * Real.tanh (ph β t x)
private def wCoth (β t : ℝ) : ℝ → ℝ := fun x ↦ √(2 * β) * Real.coth (ph β t x)
private lemma contDiff_ph (β : ℝ) : ContDiff ℝ 3 (fun p : R2 ↦ ph β p.1 p.2) :=
  contDiff_const.mul (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
private lemma contDiff_wTanh (β : ℝ) : ContDiff ℝ 3 (fun p : R2 ↦ wTanh β p.1 p.2) :=
  contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_ph β))
private lemma contDiffAt_wCoth {β : ℝ} {p : R2} (hsh : Real.sinh (ph β p.1 p.2) ≠ 0) :
    ContDiffAt ℝ 3 (fun q : R2 ↦ wCoth β q.1 q.2) p :=
  contDiffAt_const.mul ((Real.contDiff_cosh.comp (contDiff_ph β)).contDiffAt.div
    (Real.contDiff_sinh.comp (contDiff_ph β)).contDiffAt hsh)
private lemma hd_ph_x (β t x : ℝ) : HasDerivAt (ph β t) √(β / 2) x :=
  (((hasDerivAt_id' x).sub_const (2 * β * t)).const_mul √(β / 2)).congr_deriv (mul_one _)
private lemma hd_ph_t (β t x : ℝ) : HasDerivAt (fun s ↦ ph β s x) (-2 * β * √(β / 2)) t :=
  (((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul (2 * β))).const_mul
    √(β / 2)).congr_deriv (by ring)
private abbrev RiccatiJet (O : Set R2) (β : ℝ) (W W₁ : F2) : Prop :=
  PotKdVJet O (zJet.bk W W₁) ∧ IsBk O zJet β W W₁
private lemma riccati_wave {O : Set R2} {σ σ' : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) (hO : IsOpen O)
    (hd : ∀ p ∈ O, HasDerivAt σ (σ' (ph β p.1 p.2)) (ph β p.1 p.2))
    (hsq : ∀ p ∈ O, σ' (ph β p.1 p.2) = 1 - σ (ph β p.1 p.2) ^ 2) :
    RiccatiJet O β (fun t x ↦ √(2 * β) * σ (ph β t x)) (fun t x ↦ β * σ' (ph β t x)) := by
  let W (t x) := √(2 * β) * σ (ph β t x); let W₁ (t x) := β * σ' (ph β t x)
  have hs : √(2 * β) * √(β / 2) = β := by
    rw [← Real.sqrt_mul (by positivity), show (2 * β) * (β / 2) = β ^ 2 by ring, Real.sqrt_sq hβ]
  have hB : IsBk O zJet β W W₁ := fun p hp ↦ by
    simp [W, W₁, zJet, hsq p hp, mul_pow, Real.sq_sqrt hβ]; ring
  refine ⟨jet_zero.of_baecklund hO (fun ⟨t, x⟩ hp ↦ (((hd (t, x) hp).comp x
      (hd_ph_x β t x)).const_mul √(2 * β)).congr_deriv
        (by dsimp [W₁]; linear_combination σ' (ph β t x) * hs)) hB fun ⟨t, x⟩ hp ↦
      (((hd (t, x) hp).comp t (hd_ph_t β t x)).const_mul √(2 * β)).congr_deriv ?_, hB⟩
  have h2 : √(2 * β) ^ 2 = 2 * β := Real.sq_sqrt (by positivity); have hq := hsq (t, x) hp
  dsimp only [JetData.bk, zJet, Pi.zero_apply, W, W₁] at hq ⊢
  linear_combination -2 * β * σ' (ph β t x) * hs +
    β * σ' (ph β t x) * (σ (ph β t x) ^ 2 * h2 + 2 * β * hq)
private lemma jet_wTanh {O : Set R2} (hO : IsOpen O) {β : ℝ} (hβ : 0 ≤ β) :
    RiccatiJet O β (wTanh β) (kdvOneSoliton β) :=
  riccati_wave (σ := Real.tanh) (σ' := fun z ↦ (Real.cosh z)⁻¹ ^ 2) hβ hO
    (fun _ _ ↦ (Real.hasDerivAt_tanh _).congr_deriv (by simp [inv_pow]))
    (fun _ _ ↦ by simp [inv_pow, Real.one_sub_tanh_sq])
private lemma jet_wCoth {O : Set R2} (hO : IsOpen O) {β : ℝ} (hβ : 0 ≤ β)
    (hsh : ∀ p ∈ O, Real.sinh (ph β p.1 p.2) ≠ 0) :
    RiccatiJet O β (wCoth β) (fun t x ↦ β * -(Real.sinh (ph β t x))⁻¹ ^ 2) := by
  have hz : ∀ p ∈ O, ph β p.1 p.2 ≠ 0 := fun p hp h0 ↦ hsh p hp (by rw [h0, Real.sinh_zero])
  exact riccati_wave (σ := Real.coth) (σ' := fun z ↦ -(Real.sinh z)⁻¹ ^ 2) hβ hO
    (fun p hp ↦ (Real.hasDerivAt_coth (hz p hp)).congr_deriv (by simp [inv_pow]; ring)) fun p hp ↦
    by have h := Real.coth_sq_sub_one (hz p hp); simp only [one_div, inv_pow] at h ⊢; linarith
/-- Appendix B `(b)` 2-soliton formula (`body.tex:915`). -/
def kdvTwoSoliton (β₁ β₂ t x : ℝ) : ℝ := let ξ (β) := kdvSolitonPhase β t x;
  -(2 * (β₁ - β₂) * (β₂ * (Real.sinh (ξ β₂))⁻¹ ^ 2 + β₁ * (Real.cosh (ξ β₁))⁻¹ ^ 2)) /
    (√(2 * β₁) * Real.tanh (ξ β₁) - √(2 * β₂) * Real.coth (ξ β₂)) ^ 2
/-- Non-pole regularity condition for `kdvTwoSoliton` at `(t, x)`. -/
def IsTwoSolitonRegularAt (β₁ β₂ t x : ℝ) : Prop := let ξ (β) := kdvSolitonPhase β t x;
  Real.sinh (ξ β₂) ≠ 0 ∧ √(2 * β₁) * Real.tanh (ξ β₁) - √(2 * β₂) * Real.coth (ξ β₂) ≠ 0
private lemma isOpen_twoSolitonRegular (β₁ β₂ : ℝ) :
    IsOpen {p : R2 | IsTwoSolitonRegularAt β₁ β₂ p.1 p.2} :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨hsh, hden⟩ ↦ Filter.inter_mem
    ((Real.continuous_sinh.comp (contDiff_ph β₂).continuous).continuousAt.eventually_ne hsh)
    (((contDiff_wTanh β₁).continuous.continuousAt.sub
      (contDiffAt_wCoth hsh).continuousAt).eventually_ne hden)
/-- On its open non-pole locus, `kdvTwoSoliton β₁ β₂` satisfies `(22)` pointwise. -/
theorem kdvResidual_kdvTwoSoliton_eq_zero {β₁ β₂ t x : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hreg : IsTwoSolitonRegularAt β₁ β₂ t x) :
    DifferentiableAt ℝ (fun s ↦ kdvTwoSoliton β₁ β₂ s x) t ∧
      kdvResidual (kdvTwoSoliton β₁ β₂) t x = 0 := by
  have hO := isOpen_twoSolitonRegular β₁ β₂; rcases jet_wTanh hO hβ₁ with ⟨hJa, hBa⟩
  rcases jet_wCoth hO hβ₂ (fun _ h ↦ h.1) with ⟨hJb, hBb⟩
  refine (PotKdVJet.bianchi hO jet_zero hJa hJb hBa hBb
    (fun _ h ↦ h.2)).2.kdvResidual_eq_zero hO (fun _ _ ↦ ?_) hreg
  dsimp only [JetData.bk, zJet, Pi.zero_apply]
  rw [kdvTwoSoliton, kdvOneSoliton]; dsimp only [wTanh, wCoth, ph]; ring
/-- Globally smooth Hirota/cosh–sinh form of the 2-soliton clearing `ξ₂ = 0`. -/
def kdvTwoSolitonSmooth (β₁ β₂ t x : ℝ) : ℝ := let ξ (β) := kdvSolitonPhase β t x;
  -(2 * (β₁ - β₂) * (β₂ * Real.cosh (ξ β₁) ^ 2 + β₁ * Real.sinh (ξ β₂) ^ 2)) / (√(2 * β₁) *
    Real.sinh (ξ β₁) * Real.sinh (ξ β₂) - √(2 * β₂) * Real.cosh (ξ β₁) * Real.cosh (ξ β₂)) ^ 2
private lemma twoSoliton_den_neg {β₁ β₂ t x : ℝ} (hβ₁ : 0 ≤ β₁) (h₁₂ : β₁ < β₂) :
    √(2 * β₁) * Real.sinh (ph β₁ t x) * Real.sinh (ph β₂ t x) -
      √(2 * β₂) * Real.cosh (ph β₁ t x) * Real.cosh (ph β₂ t x) < 0 := by
  have hcs : Real.sinh (ph β₁ t x) * Real.sinh (ph β₂ t x) ≤
      Real.cosh (ph β₁ t x) * Real.cosh (ph β₂ t x) := by
    linarith [Real.cosh_sub (ph β₁ t x) (ph β₂ t x), Real.cosh_pos (ph β₁ t x - ph β₂ t x)]
  rw [mul_assoc, mul_assoc]; linarith [mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg (2 * β₁)),
    mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) (by linarith : 2 * β₁ < 2 * β₂))
      (mul_pos (Real.cosh_pos (ph β₁ t x)) (Real.cosh_pos (ph β₂ t x)))]
private lemma wTanh_sub_wCoth_neg {β₁ β₂ t x : ℝ} (hβ₁ : 0 ≤ β₁) (h₁₂ : β₁ < β₂)
    (hξ₂ : 0 < ph β₂ t x) : wTanh β₁ t x - wCoth β₂ t x < 0 := by
  have hsh := Real.sinh_pos_iff.mpr hξ₂; have hch := Real.cosh_pos (ph β₁ t x)
  suffices (wTanh β₁ t x - wCoth β₂ t x) * (Real.cosh (ph β₁ t x) * Real.sinh (ph β₂ t x)) < 0
    from neg_of_mul_neg_left this (mul_pos hch hsh).le
  dsimp [wTanh, wCoth]; rw [Real.tanh_eq_sinh_div_cosh, Real.coth_def]
  field_simp [hch.ne', hsh.ne']; rw [mul_comm (Real.cosh _) √(2 * β₂)]
  exact twoSoliton_den_neg hβ₁ h₁₂
/-- For `0 ≤ β₁ < β₂`, `kdvTwoSolitonSmooth` has strictly negative denominator factor on `ℝ × ℝ`
and agrees with `kdvTwoSoliton` wherever `sinh ξ₂ ≠ 0`. -/
theorem kdvTwoSoliton_eq_kdvTwoSolitonSmooth {β₁ β₂ t x : ℝ} (hβ₁ : 0 ≤ β₁) (h₁₂ : β₁ < β₂) :
    √(2 * β₁) * Real.sinh (kdvSolitonPhase β₁ t x) * Real.sinh (kdvSolitonPhase β₂ t x) -
        √(2 * β₂) * Real.cosh (kdvSolitonPhase β₁ t x) * Real.cosh (kdvSolitonPhase β₂ t x) < 0 ∧
      (Real.sinh (kdvSolitonPhase β₂ t x) ≠ 0 →
        kdvTwoSoliton β₁ β₂ t x = kdvTwoSolitonSmooth β₁ β₂ t x) := by
  refine ⟨twoSoliton_den_neg hβ₁ h₁₂, fun hsh ↦ ?_⟩; rw [kdvTwoSoliton, kdvTwoSolitonSmooth]
  dsimp only; have hch : Real.cosh (ph β₁ t x) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.coth_def,
    ← mul_div_mul_right _ _ (pow_ne_zero 2 (mul_ne_zero hch hsh))]
  congr 1 <;> [simp only [inv_pow]; skip] <;> field_simp [hsh, hch]
/-- Explicit paper parameters `(β₁, β₂) = (1/2, 1)` (`body.tex:917`) at `(t, x) = (0, 1)`. -/
theorem kdvTwoSoliton_half_one :
    IsTwoSolitonRegularAt (1 / 2) 1 0 1 ∧ kdvResidual (kdvTwoSoliton (1 / 2) 1) 0 1 = 0 := by
  have hξ₂ : 0 < ph 1 0 1 := by rw [ph, kdvSolitonPhase]; positivity
  have hreg : IsTwoSolitonRegularAt (1 / 2) 1 0 1 :=
    ⟨(Real.sinh_pos_iff.mpr hξ₂).ne', (wTanh_sub_wCoth_neg (by norm_num) (by norm_num) hξ₂).ne⟩
  exact ⟨hreg, (kdvResidual_kdvTwoSoliton_eq_zero (by norm_num) (by norm_num) hreg).2⟩
/-- Literal 3-soliton formula as printed in Appendix B `(c)` (`body.tex:920`). -/
def kdvThreeSolitonPrinted (β₁ β₂ β₃ t x : ℝ) : ℝ := let ξ (β) := kdvSolitonPhase β t x
  β₁ * (Real.cosh (ξ β₁))⁻¹ ^ 2 - 2 * (β₂ - β₃) * (2 * (β₃ - β₁) *
      (β₃ * (Real.sinh (ξ β₃))⁻¹ ^ 2 - β₁ * (Real.cosh (ξ β₁))⁻¹ ^ 2) /
      (√(2 * β₃) * Real.tanh (ξ β₃) - √(2 * β₁) * Real.tanh (ξ β₁)) ^ 2 - 2 * (β₁ - β₂) *
      (β₂ * (Real.sinh (ξ β₂))⁻¹ ^ 2 + β₁ * (Real.cosh (ξ β₁))⁻¹ ^ 2) /
      (√(2 * β₁) * Real.tanh (ξ β₁) - √(2 * β₂) * Real.coth (ξ β₂)) ^ 2) /
    (2 * (β₁ - β₂) / (√(2 * β₁) * Real.tanh (ξ β₁) - √(2 * β₂) * Real.coth (ξ β₂)) -
      2 * (β₃ - β₁) / (√(2 * β₃) * Real.tanh (ξ β₃) - √(2 * β₁) * Real.coth (ξ β₁))) ^ 2
/-- Corrected 3-soliton fixing `csch²(ξ₃) → sech²(ξ₃)` and `coth(ξ₁) → tanh(ξ₁)` in `(c)`. -/
def kdvThreeSolitonCorrected (β₁ β₂ β₃ t x : ℝ) : ℝ := let ξ (β) := kdvSolitonPhase β t x
  β₁ * (Real.cosh (ξ β₁))⁻¹ ^ 2 - 2 * (β₂ - β₃) * (2 * (β₃ - β₁) *
      (β₃ * (Real.cosh (ξ β₃))⁻¹ ^ 2 - β₁ * (Real.cosh (ξ β₁))⁻¹ ^ 2) /
      (√(2 * β₃) * Real.tanh (ξ β₃) - √(2 * β₁) * Real.tanh (ξ β₁)) ^ 2 - 2 * (β₁ - β₂) *
      (β₂ * (Real.sinh (ξ β₂))⁻¹ ^ 2 + β₁ * (Real.cosh (ξ β₁))⁻¹ ^ 2) /
      (√(2 * β₁) * Real.tanh (ξ β₁) - √(2 * β₂) * Real.coth (ξ β₂)) ^ 2) /
    (2 * (β₁ - β₂) / (√(2 * β₁) * Real.tanh (ξ β₁) - √(2 * β₂) * Real.coth (ξ β₂)) -
      2 * (β₃ - β₁) / (√(2 * β₃) * Real.tanh (ξ β₃) - √(2 * β₁) * Real.tanh (ξ β₁))) ^ 2
/-- Non-pole regularity condition for `kdvThreeSolitonCorrected` at `(t, x)`. -/
def IsThreeSolitonRegularAt (β₁ β₂ β₃ t x : ℝ) : Prop := let ξ (β) := kdvSolitonPhase β t x
  Real.sinh (ξ β₂) ≠ 0 ∧ √(2 * β₁) * Real.tanh (ξ β₁) - √(2 * β₂) * Real.coth (ξ β₂) ≠ 0 ∧
    √(2 * β₃) * Real.tanh (ξ β₃) - √(2 * β₁) * Real.tanh (ξ β₁) ≠ 0 ∧
    2 * (β₁ - β₂) / (√(2 * β₁) * Real.tanh (ξ β₁) - √(2 * β₂) * Real.coth (ξ β₂)) -
      2 * (β₃ - β₁) / (√(2 * β₃) * Real.tanh (ξ β₃) - √(2 * β₁) * Real.tanh (ξ β₁)) ≠ 0
private lemma isOpen_threeSolitonRegular (β₁ β₂ β₃ : ℝ) :
    IsOpen {p : R2 | IsThreeSolitonRegularAt β₁ β₂ β₃ p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr fun p ⟨hsh, hd12, hd31, hd123⟩ ↦ ?_
  have hc12 := (contDiff_wTanh β₁).continuous.continuousAt.sub (contDiffAt_wCoth hsh).continuousAt
  have hc31 := (contDiff_wTanh β₃).continuous.continuousAt.sub
    ((contDiff_wTanh β₁).continuous.continuousAt (x := p))
  exact Filter.inter_mem
    ((Real.continuous_sinh.comp (contDiff_ph β₂).continuous).continuousAt.eventually_ne hsh)
    (Filter.inter_mem (hc12.eventually_ne hd12) (Filter.inter_mem (hc31.eventually_ne hd31)
      ((((continuousAt_const (y := 2 * (β₁ - β₂))).div hc12 hd12).sub
        ((continuousAt_const (y := 2 * (β₃ - β₁))).div hc31 hd31)).eventually_ne hd123)))
/-- On its open regular locus, `kdvThreeSolitonCorrected β₁ β₂ β₃` satisfies `(22)` pointwise. -/
theorem kdvResidual_kdvThreeSolitonCorrected_eq_zero {β₁ β₂ β₃ t x : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hreg : IsThreeSolitonRegularAt β₁ β₂ β₃ t x) :
    DifferentiableAt ℝ (fun s ↦ kdvThreeSolitonCorrected β₁ β₂ β₃ s x) t ∧
      kdvResidual (kdvThreeSolitonCorrected β₁ β₂ β₃) t x = 0 := by
  let O := {p : R2 | IsThreeSolitonRegularAt β₁ β₂ β₃ p.1 p.2}
  have hO := isOpen_threeSolitonRegular β₁ β₂ β₃; rcases jet_wTanh hO hβ₃ with ⟨hJ3, hB3⟩
  rcases jet_wTanh hO hβ₁ with ⟨hJ1, hB1⟩; rcases jet_wCoth hO hβ₂ (fun _ h ↦ h.1) with ⟨hJ2, hB2⟩
  have hne13 : ∀ p ∈ O, wTanh β₁ p.1 p.2 - wTanh β₃ p.1 p.2 ≠ 0 := fun _ hp h0 ↦
    hp.2.2.1 (by dsimp only [wTanh] at h0; linarith)
  have hbi12 := PotKdVJet.bianchi hO jet_zero hJ1 hJ2 hB1 hB2 fun _ hp ↦ hp.2.1
  have hbi13 := PotKdVJet.bianchi hO jet_zero hJ1 hJ3 hB1 hB3 hne13
  have hsw {s y} (hp : (s, y) ∈ O) : 2 * (β₁ - β₃) / (wTanh β₁ s y - wTanh β₃ s y) =
      2 * (β₃ - β₁) / (wTanh β₃ s y - wTanh β₁ s y) := by
    have hd31 : wTanh β₃ s y - wTanh β₁ s y ≠ 0 := hp.2.2.1
    field_simp [hne13 (s, y) hp, hd31]; ring
  refine (PotKdVJet.bianchi hO hJ1 hbi12.2 hbi13.2 hbi12.1 hbi13.1 fun ⟨s, y⟩ hp ↦ by
    dsimp only [JetData.bk, zJet, Pi.zero_apply]; rw [zero_add, zero_add, hsw hp]
    exact hp.2.2.2).2.kdvResidual_eq_zero hO (fun ⟨s, y⟩ hp ↦ ?_) hreg
  have hsq : (wTanh β₁ s y - wTanh β₃ s y) ^ 2 = (wTanh β₃ s y - wTanh β₁ s y) ^ 2 := by ring
  dsimp only [JetData.bk, zJet, Pi.zero_apply]; rw [zero_add, zero_add, hsw hp, hsq,
    kdvThreeSolitonCorrected, kdvOneSoliton, kdvOneSoliton]; dsimp only [wTanh, wCoth, ph]; ring
/-- For `0 < β₁ < β₂ < β₃`, `(0, x)` is regular for `kdvThreeSolitonCorrected` near `+∞`. -/
theorem eventually_isThreeSolitonRegularAt_zero {β₁ β₂ β₃ : ℝ} (h₁ : 0 < β₁) (h₁₂ : β₁ < β₂)
    (h₂₃ : β₂ < β₃) : ∀ᶠ x : ℝ in Filter.atTop, IsThreeSolitonRegularAt β₁ β₂ β₃ 0 x := by
  have hβ₂ := lt_trans h₁ h₁₂; have hβ₃ := lt_trans hβ₂ h₂₃
  have hsqlt {a b : ℝ} (ha : 0 < a) (h : a < b) : √(2 * a) < √(2 * b) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hw {σ : ℝ → ℝ} (hσ : Filter.Tendsto σ Filter.atTop (𝓝 1)) {β : ℝ} (hβ : 0 < β) :
      Filter.Tendsto (fun x ↦ √(2 * β) * σ (ph β 0 x)) Filter.atTop (𝓝 √(2 * β)) := by
    have hp : Filter.Tendsto (ph β 0) Filter.atTop Filter.atTop :=
      (show ph β 0 = fun x ↦ √(β / 2) * x from funext fun _ ↦ by simp [ph, kdvSolitonPhase]) ▸
        Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity)) Filter.tendsto_id
    simpa only [Function.comp_def, mul_one] using (hσ.comp hp).const_mul √(2 * β)
  have hw1 := hw Real.tendsto_tanh_atTop h₁; have hw3 := hw Real.tendsto_tanh_atTop hβ₃
  have hw2 := hw Real.tendsto_coth_atTop hβ₂; have ha12 := sub_ne_zero.mpr (hsqlt h₁ h₁₂).ne
  have ha31 := sub_ne_zero.mpr (hsqlt h₁ (lt_trans h₁₂ h₂₃)).ne'
  have hs {β : ℝ} (h : 0 < β) : √(2 * β) ^ 2 = 2 * β := Real.sq_sqrt (by positivity)
  have hlim : 2 * (β₁ - β₂) / (√(2 * β₁) - √(2 * β₂)) -
      2 * (β₃ - β₁) / (√(2 * β₃) - √(2 * β₁)) ≠ 0 := by
    rw [div_eq_iff ha12 |>.mpr (by linarith [hs h₁, hs hβ₂] : _ = (√(2 * β₁) + √(2 * β₂)) * _),
      div_eq_iff ha31 |>.mpr (by linarith [hs h₁, hs hβ₃] : _ = (√(2 * β₃) + √(2 * β₁)) * _)]
    linarith [hsqlt hβ₂ h₂₃]
  exact ((Filter.eventually_gt_atTop 0).mono fun x hx ↦ Real.sinh_ne_zero.mpr (mul_ne_zero
    (Real.sqrt_pos.mpr (by positivity)).ne' (by simp [hx.ne']))).and (((hw1.sub hw2).eventually_ne
    ha12).and (((hw3.sub hw1).eventually_ne ha31).and (((tendsto_const_nhds.div (hw1.sub hw2)
    ha12).sub (tendsto_const_nhds.div (hw3.sub hw1) ha31)).eventually_ne hlim)))
/-- At `(2/5, 7/10, 1)` (`body.tex:922`), the regular locus is non-empty and satisfies `(22)`. -/
theorem exists_regular_kdvThreeSolitonCorrected_params :
    ∃ x : ℝ, IsThreeSolitonRegularAt (2 / 5) (7 / 10) 1 0 x ∧
      kdvResidual (kdvThreeSolitonCorrected (2 / 5) (7 / 10) 1) 0 x = 0 :=
  let ⟨x, hx⟩ := (eventually_isThreeSolitonRegularAt_zero (β₁ := 2 / 5) (β₂ := 7 / 10) (β₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)).exists
  ⟨x, hx, (kdvResidual_kdvThreeSolitonCorrected_eq_zero
    (by norm_num) (by norm_num) (by norm_num) hx).2⟩
private lemma hd_div_pow {g b : ℝ → ℝ} {g' b' c y : ℝ} (n : ℕ) (hc : c = n + 1)
    (hg : HasDerivAt g g' y) (hb : HasDerivAt b b' y) (hby : b y ≠ 0) :
    HasDerivAt (fun z ↦ g z / b z ^ (n + 1)) ((g' * b y - c * g y * b') / b y ^ (n + 2)) y :=
  (hg.div (hb.pow (n + 1)) (pow_ne_zero (n + 1) hby)).congr_deriv
    (by rw [hc]; simp only [Pi.pow_apply]; push_cast; field_simp [hby]; ring)
private lemma ev_deriv_div_pow {f g b : ℝ → ℝ} {c y : ℝ} (n : ℕ) (hc : c = n + 1)
    (hf : f =ᶠ[𝓝 y] fun z ↦ g z / b z ^ (n + 1)) (hg : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z)
    (hb : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ b z) (hby : b y ≠ 0) :
    deriv f =ᶠ[𝓝 y] fun z ↦ (deriv g z * b z - c * g z * deriv b z) / b z ^ (n + 2) :=
  (hf.eventually_nhds.and (hg.and (hb.and
    (hb.self_of_nhds.continuousAt.eventually_ne hby)))).mono fun _ ⟨hfz, hgz, hbz, hbz0⟩ ↦
    ((hd_div_pow n hc hgz.hasDerivAt hbz.hasDerivAt hbz0).congr_of_eventuallyEq hfz).deriv
private lemma double_pole_obstruction {u : F2} {φ ψ : R2 → ℝ} {t₀ x₀ : ℝ}
    (hφ : ContDiffAt ℝ 3 φ (t₀, x₀)) (hψ : ContDiffAt ℝ 3 ψ (t₀, x₀)) (hψ0 : ψ (t₀, x₀) = 0)
    (hψx : 0 < deriv (fun y ↦ ψ (t₀, y)) x₀) (hφ0 : 0 < φ (t₀, x₀))
    (hu : ∀ᶠ p : R2 in 𝓝 (t₀, x₀), ψ p ≠ 0 → u p.1 p.2 = φ p / ψ p ^ 2) :
    ∃ x : ℝ, kdvResidual u t₀ x ≠ 0 := by
  by_contra! hres; let b (y) := ψ (t₀, y); let g₀ (y) := φ (t₀, y)
  let step (c : ℝ) (f : ℝ → ℝ) (y : ℝ) := deriv f y * b y - c * f y * deriv b y
  let g₁ := step 2 g₀; let g₂ := step 3 g₁; let g₃ := step 4 g₂
  let F (y) := b y ^ 2 * (deriv (fun s ↦ φ (s, y)) t₀ * b y -
    2 * g₀ y * deriv (fun s ↦ ψ (s, y)) t₀) + 6 * g₀ y * g₁ y + g₃ y
  have hin : ContDiff ℝ 3 (fun y : ℝ ↦ (t₀, y)) := contDiff_const.prodMk contDiff_id
  have hg0 := hφ.comp x₀ hin.contDiffAt; have hb := hψ.comp x₀ hin.contDiffAt
  have stp {m : ℕ} {f : ℝ → ℝ} (hm : m + 1 ≤ 3) (hf : ContDiffAt ℝ (m + 1 : ℕ) f x₀) (c : ℝ) :
      ContDiffAt ℝ m (step c f) x₀ :=
    ((hf.derivWithin (by norm_cast)).mul (hb.of_le (by norm_cast; omega))).sub
      ((contDiffAt_const.mul (hf.of_le (by norm_cast; omega))).mul
        (hb.derivWithin (by norm_cast)))
  have hg1 := stp (m := 2) le_rfl hg0 2; have hg2 := stp (m := 1) (by decide) hg1 3
  have hF_c : ContinuousAt F x₀ := (((hb.continuousAt.pow 2).mul
    (((TauCeti.contDiffAt_deriv_slice_left (n := 2) hφ).continuousAt.mul hb.continuousAt).sub
      ((continuousAt_const.mul hg0.continuousAt).mul
        (TauCeti.contDiffAt_deriv_slice_left (n := 2) hψ).continuousAt))).add
    ((continuousAt_const.mul hg0.continuousAt).mul hg1.continuousAt)).add
    (stp (m := 0) (by decide) hg2 4).continuousAt
  have hF0 : F x₀ < 0 := by
    rw [show F x₀ = -12 * g₀ x₀ * deriv b x₀ * (g₀ x₀ + 2 * deriv b x₀ ^ 2) by
      simp only [F, g₃, g₂, g₁, step, b, hψ0]; ring]
    nlinarith [mul_pos hφ0 hψx, show 0 < g₀ x₀ + 2 * deriv b x₀ ^ 2 by positivity]
  have dev {m : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ m f x₀) (hm : m ≠ 0) :
      ∀ᶠ y in 𝓝 x₀, ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    ((hf.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp [hm])).eventually_nhds
  have hp_y := hin.continuous.continuousAt.eventually
    (hu.eventually_nhds.and ((hφ.eventually (by simp)).and (hψ.eventually (by simp))))
  have hz_all := (dev hg0 (by decide)).and ((dev hb (by decide)).and
    ((dev hg1 (by decide)).and (dev hg2 (by decide))))
  have hb0 : b =ᶠ[𝓝 x₀] fun _ ↦ 0 := (hp_y.and (hz_all.and (hF_c.eventually_ne hF0.ne))).mono
    fun y ⟨⟨hu_y, hφ_y, hψ_y⟩, ⟨hg0_z, hb_z, hg1_z, hg2_z⟩, hFy⟩ ↦ by
      by_contra hby
      have hu_x : u t₀ =ᶠ[𝓝 y] fun z ↦ g₀ z / b z ^ 2 :=
        ((hb_z.self_of_nhds.continuousAt.eventually_ne hby).and ((continuous_const.prodMk
          continuous_id).continuousAt.eventually hu_y)).mono fun _ ⟨hbz, huz⟩ ↦ huz hbz
      have hd1 := ev_deriv_div_pow 1 (c := 2) (by norm_num) hu_x hg0_z hb_z hby
      have hd2 := ev_deriv_div_pow 2 (c := 3) (by norm_num) hd1 hg1_z hb_z hby
      have hd3 : iteratedDeriv 3 (u t₀) y = g₃ y / b y ^ 5 := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          (ev_deriv_div_pow 3 (c := 4) (by norm_num) hd2 hg2_z hb_z hby).self_of_nhds]
      have hin_t : ContDiff ℝ 3 (fun s : ℝ ↦ (s, y)) := contDiff_id.prodMk contDiff_const
      have hψ_sy := hψ_y.comp t₀ hin_t.contDiffAt; have hφ_sy := hφ_y.comp t₀ hin_t.contDiffAt
      have heq_t : (fun s ↦ u s y) =ᶠ[𝓝 t₀] fun s ↦ φ (s, y) / ψ (s, y) ^ 2 :=
        ((hin_t.continuous.continuousAt.eventually hu_y).and
          (hψ_sy.continuousAt.eventually_ne hby)).mono fun _ ⟨hs1, hs2⟩ ↦ hs1 hs2
      have hdt_y : deriv (fun s ↦ u s y) t₀ =
          (deriv (fun s ↦ φ (s, y)) t₀ * b y - 2 * g₀ y * deriv (fun s ↦ ψ (s, y)) t₀) /
            b y ^ 3 :=
        ((hd_div_pow 1 (c := 2) (by norm_num) (hφ_sy.differentiableAt (by simp)).hasDerivAt
          (hψ_sy.differentiableAt (by simp)).hasDerivAt hby).congr_of_eventuallyEq heq_t).deriv
      have hmul : b y ^ 5 * kdvResidual u t₀ y = F y := by
        rw [kdvResidual, hdt_y, hu_x.self_of_nhds, hd1.self_of_nhds, hd3]
        dsimp only [F, g₁, g₃, step]; field_simp [hby]; ring
      rw [hres y, mul_zero] at hmul; exact hFy hmul.symm
  linarith [((hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq hb0).deriv]
/-- For `0 < β₁ < β₂ < β₃` and `0 < t`, `kdvThreeSolitonPrinted` fails `(22)`. -/
theorem exists_kdvResidual_kdvThreeSolitonPrinted_ne_zero {β₁ β₂ β₃ t : ℝ}
    (h₁ : 0 < β₁) (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) (ht : 0 < t) :
    ∃ x : ℝ, kdvResidual (kdvThreeSolitonPrinted β₁ β₂ β₃) t x ≠ 0 := by
  have hβ₂ := lt_trans h₁ h₁₂; have hβ₃ := lt_trans hβ₂ h₂₃; let x₀ := 2 * β₃ * t
  have hξ {β : ℝ} (hβ : 0 < β) (h : β < β₃) : 0 < ph β t x₀ :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (by dsimp [x₀, ph, kdvSolitonPhase]; nlinarith)
  have hξ₁ := hξ h₁ (lt_trans h₁₂ h₂₃); have hξ₂ := hξ hβ₂ h₂₃
  have hξ₃ : ph β₃ t x₀ = 0 := by simp [x₀, ph, kdvSolitonPhase]
  let s1 (p : R2) := (Real.cosh (ph β₁ p.1 p.2))⁻¹ ^ 2
  let c2 (p : R2) := (Real.sinh (ph β₂ p.1 p.2))⁻¹ ^ 2
  let d1 (p : R2) := wTanh β₃ p.1 p.2 - wTanh β₁ p.1 p.2
  let d2 (p : R2) := wTanh β₁ p.1 p.2 - wCoth β₂ p.1 p.2
  let dout (p : R2) :=
    2 * (β₁ - β₂) / d2 p - 2 * (β₃ - β₁) / (wTanh β₃ p.1 p.2 - wCoth β₁ p.1 p.2)
  let φ₀ (p : R2) := -4 * (β₂ - β₃) * (β₃ - β₁) * β₃ / (d1 p * dout p) ^ 2
  let χ (p : R2) := β₁ * s1 p - 2 * (β₂ - β₃) * (2 * (β₃ - β₁) * (-β₁ * s1 p) / d1 p ^ 2 -
    2 * (β₁ - β₂) * (β₂ * c2 p + β₁ * s1 p) / d2 p ^ 2) / dout p ^ 2
  let ψ (p : R2) := Real.sinh (ph β₃ p.1 p.2); let φ (p) := φ₀ p + χ p * ψ p ^ 2
  have hneg {v : ℝ} (hv : 0 < v) : wTanh β₃ t x₀ - √(2 * β₁) * v < 0 := by
    dsimp [wTanh]; rw [hξ₃, Real.tanh_zero, mul_zero, zero_sub, neg_lt_zero]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hv
  have hd1_0 : d1 (t, x₀) < 0 :=
    hneg ((Real.tanh_eq_sinh_div_cosh _) ▸ div_pos (Real.sinh_pos_iff.mpr hξ₁) (Real.cosh_pos _))
  have hd2_0 := wTanh_sub_wCoth_neg h₁.le h₁₂ hξ₂; have hd3_0 := hneg (Real.coth_pos_of_pos hξ₁)
  have hdout_0 : 0 < dout (t, x₀) := by
    dsimp [dout, wCoth]; linarith [div_pos_of_neg_of_neg (by linarith : 2 * (β₁ - β₂) < 0) hd2_0,
      div_neg_of_pos_of_neg (by linarith : 0 < 2 * (β₃ - β₁)) hd3_0]
  let cda (f : R2 → ℝ) := ContDiffAt ℝ 3 f (t, x₀)
  have hd1_c : cda d1 := (contDiff_wTanh β₃).contDiffAt.sub (contDiff_wTanh β₁).contDiffAt
  have hd2_c : cda d2 :=
    (contDiff_wTanh β₁).contDiffAt.sub (contDiffAt_wCoth (Real.sinh_pos_iff.mpr hξ₂).ne')
  have hdout_c : cda dout := (contDiffAt_const.div hd2_c hd2_0.ne).sub (contDiffAt_const.div
    ((contDiff_wTanh β₃).contDiffAt.sub (contDiffAt_wCoth (Real.sinh_pos_iff.mpr hξ₁).ne'))
    hd3_0.ne)
  have isq {f : R2 → ℝ} (hf : ContDiff ℝ 3 f) (hne : f (t, x₀) ≠ 0) :
      cda (fun p ↦ (f p)⁻¹ ^ 2) := ((hf.contDiffAt (x := (t, x₀))).inv hne).pow 2
  have hψ_c : cda ψ := (Real.contDiff_sinh.comp (contDiff_ph β₃)).contDiffAt
  have hs1_c := isq (Real.contDiff_cosh.comp (contDiff_ph β₁)) (Real.cosh_pos _).ne'
  have hc2_c := isq (Real.contDiff_sinh.comp (contDiff_ph β₂)) (Real.sinh_pos_iff.mpr hξ₂).ne'
  have q_c {f d} (c : ℝ) (hf : cda f) (hd : cda d) (hne : d (t, x₀) ≠ 0) :
      cda (fun p ↦ c * f p / d p ^ 2) :=
    (contDiffAt_const.mul hf).div (hd.pow 2) (pow_ne_zero 2 hne)
  have hφ0_c : cda φ₀ := q_c (-4 * (β₂ - β₃) * (β₃ - β₁)) (contDiffAt_const (c := β₃))
    (hd1_c.mul hdout_c) (mul_ne_zero hd1_0.ne hdout_0.ne')
  have hχ_c : cda χ := (contDiffAt_const.mul hs1_c).sub (q_c (2 * (β₂ - β₃))
    ((q_c (2 * (β₃ - β₁)) (contDiffAt_const.mul hs1_c) hd1_c hd1_0.ne).sub
      (q_c (2 * (β₁ - β₂)) ((contDiffAt_const.mul hc2_c).add (contDiffAt_const.mul hs1_c))
        hd2_c hd2_0.ne)) hdout_c hdout_0.ne')
  have hψ0 : ψ (t, x₀) = 0 := by dsimp [ψ]; rw [hξ₃, Real.sinh_zero]
  have hψx : 0 < deriv (Real.sinh ∘ ph β₃ t) x₀ := by
    rw [((Real.hasDerivAt_sinh _).comp x₀ (hd_ph_x β₃ t x₀)).deriv, hξ₃, Real.cosh_zero, one_mul]
    exact Real.sqrt_pos.mpr (by positivity)
  have hφ_pos : 0 < φ (t, x₀) := by
    dsimp [φ, φ₀]; rw [hψ0, zero_pow (by norm_num), mul_zero, add_zero]
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hβ₃)
      (sq_pos_of_ne_zero (mul_ne_zero hd1_0.ne hdout_0.ne'))
  refine double_pole_obstruction (hφ0_c.add (hχ_c.mul (hψ_c.pow 2))) hψ_c hψ0 hψx hφ_pos
    (((hd1_c.continuousAt.eventually_ne hd1_0.ne).and ((hd2_c.continuousAt.eventually_ne
      hd2_0.ne).and (hdout_c.continuousAt.eventually_ne hdout_0.ne'))).mono
      fun p ⟨hd1ne, hd2ne, hdoutne⟩ hψne ↦ ?_)
  change β₁ * s1 p - 2 * (β₂ - β₃) * (2 * (β₃ - β₁) * (β₃ * (ψ p)⁻¹ ^ 2 - β₁ * s1 p) / d1 p ^ 2 -
    2 * (β₁ - β₂) * (β₂ * c2 p + β₁ * s1 p) / d2 p ^ 2) / dout p ^ 2 = _
  dsimp only [φ, φ₀, χ]; rw [inv_pow]; field_simp [hψne, hd1ne, hd2ne, hdoutne]; ring
/-- On any `I` containing `t > 0`, `kdvThreeSolitonPrinted` fails `IsKdVSolutionOn 1 6`. -/
theorem not_isKdVSolutionOn_kdvThreeSolitonPrinted {β₁ β₂ β₃ : ℝ} {I : Set ℝ} (h₁ : 0 < β₁)
    (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) {t : ℝ} (htI : t ∈ I) (ht : 0 < t) :
    ¬ TauCeti.IsKdVSolutionOn 1 6 (kdvThreeSolitonPrinted β₁ β₂ β₃) I := fun hsol ↦
  let ⟨x, hx⟩ := exists_kdvResidual_kdvThreeSolitonPrinted_ne_zero h₁ h₁₂ h₂₃ ht
  hx ((isKdVSolutionOn_one_six_iff.mp hsol).2.2 t htI x)
/-- `kdvThreeSolitonPrinted` is not a global classical KdV solution for `0 < β₁ < β₂ < β₃`. -/
theorem not_isKdVSolution_kdvThreeSolitonPrinted {β₁ β₂ β₃ : ℝ} (h₁ : 0 < β₁) (h₁₂ : β₁ < β₂)
    (h₂₃ : β₂ < β₃) : ¬ TauCeti.IsKdVSolution 1 6 (kdvThreeSolitonPrinted β₁ β₂ β₃) := by
  rw [TauCeti.IsKdVSolution, PaperLib.PDE.isKdVSolution_def]
  exact not_isKdVSolutionOn_kdvThreeSolitonPrinted h₁ h₁₂ h₂₃ (Set.mem_univ 1) zero_lt_one
/-- Refutation of `kdvThreeSolitonPrinted` at `(β₁, β₂, β₃) = (2/5, 7/10, 1)` and `t = 1`. -/
theorem kdvThreeSolitonPrinted_params_refuted :
    (∃ x : ℝ, kdvResidual (kdvThreeSolitonPrinted (2 / 5) (7 / 10) 1) 1 x ≠ 0) ∧
      ¬ TauCeti.IsKdVSolution 1 6 (kdvThreeSolitonPrinted (2 / 5) (7 / 10) 1) :=
  ⟨exists_kdvResidual_kdvThreeSolitonPrinted_ne_zero (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one,
   not_isKdVSolution_kdvThreeSolitonPrinted (by norm_num) (by norm_num) (by norm_num)⟩
end Solitons
end
end Papers.arxiv_2302_05235
