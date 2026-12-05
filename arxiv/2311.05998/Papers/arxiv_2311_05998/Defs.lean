module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConservationLaw.JumpFlux
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Dispersive Topological Interface Modes

This module introduces the core mathematical definitions for 1D mirror-symmetric dispersive
photonic/wave crystals studied in Alexopoulos and Davies (`arXiv:2311.05998`), building on the
shared one-sided limit operators `ConservationLaw.leftLimit` and `ConservationLaw.rightLimit`
from `PaperLib.Analysis.ConservationLaw.JumpFlux`:

1. **Parity symmetry & quasiperiodicity**: `parityOp`, `IsSymmetricCellFn`,
   `IsAntisymmetricCellFn`, and `IsQuasiPeriodic`.
2. **Helmholtz operator & surface impedances**: `helmholtzOp`, `IsBlochEigenmode`,
   `IsFluxBlochEigenmode`, `surfaceImpedanceMinus`, `surfaceImpedancePlus`,
   `freqSurfaceImpedanceMinus`, `freqSurfaceImpedancePlus`, and `bulkIndex`.
3. **Berry connection & Zak phase**: `floquetInner`, `berryConnection`, and `zakPhase`.
4. **Transfer matrices**: `mat2`, `segmentMatrix`, `fluxSegmentMatrix`, `transferMatrix`, and
   `reflectionMatrix`.
5. **Perturbations & Drude layered cells**: `perturbedPermittivity`, `perturbedImpedanceMinus`,
   `perturbedImpedancePlus`, `drudePermittivity`, `drudePolePos`, `drudePoleNeg`, `LayeredCell`,
   `LayeredCell.IsSymmetric`, `LayeredCell.reverse`, `LayeredCell.layers`,
   `LayeredCell.cellFluxTransferMatrix`, `posPerturbedCellA`, `posPerturbedCellB`,
   `fiveParticleCellA`, and `fiveParticleCellB`.

## Main definitions

* `Papers.arxiv_2311_05998.parityOp`, `Papers.arxiv_2311_05998.IsSymmetricCellFn`,
  `Papers.arxiv_2311_05998.IsAntisymmetricCellFn`, `Papers.arxiv_2311_05998.IsQuasiPeriodic`
* `Papers.arxiv_2311_05998.helmholtzOp`, `Papers.arxiv_2311_05998.IsBlochEigenmode`,
  `Papers.arxiv_2311_05998.IsFluxBlochEigenmode`
* `Papers.arxiv_2311_05998.surfaceImpedanceMinus`,
  `Papers.arxiv_2311_05998.surfaceImpedancePlus`,
  `Papers.arxiv_2311_05998.freqSurfaceImpedanceMinus`,
  `Papers.arxiv_2311_05998.freqSurfaceImpedancePlus`, `Papers.arxiv_2311_05998.bulkIndex`
* `Papers.arxiv_2311_05998.floquetInner`, `Papers.arxiv_2311_05998.berryConnection`,
  `Papers.arxiv_2311_05998.zakPhase`
* `Papers.arxiv_2311_05998.segmentMatrix`, `Papers.arxiv_2311_05998.fluxSegmentMatrix`,
  `Papers.arxiv_2311_05998.transferMatrix`, `Papers.arxiv_2311_05998.reflectionMatrix`,
  `Papers.arxiv_2311_05998.propagateForward`, `Papers.arxiv_2311_05998.propagateBackward`
* `Papers.arxiv_2311_05998.perturbedPermittivity`,
  `Papers.arxiv_2311_05998.perturbedImpedanceMinus`,
  `Papers.arxiv_2311_05998.perturbedImpedancePlus`, `Papers.arxiv_2311_05998.drudePermittivity`,
  `Papers.arxiv_2311_05998.LayeredCell`, `Papers.arxiv_2311_05998.LayeredCell.reverse`

## References

- `main.tex`.
-/

public section

open MeasureTheory intervalIntegral

namespace Papers.arxiv_2311_05998

/-! ### Parity Symmetry and Quasiperiodicity -/

/-- Parity operator `(𝒫 f)(x) := f(1 - x)` reflecting across the unit-cell midpoint `1 / 2`. -/
def parityOp {E : Type*} (f : ℝ → E) (x : ℝ) : E :=
  f (1 - x)

/-- Definitional unfolding of `parityOp`. -/
theorem parityOp_def {E : Type*} (f : ℝ → E) :
    parityOp f = fun x ↦ f (1 - x) := by
  ext x; unfold parityOp; rfl

/-- Evaluation of `parityOp` at `x`. -/
@[simp, grind =]
theorem parityOp_apply {E : Type*} (f : ℝ → E) (x : ℝ) :
    parityOp f x = f (1 - x) := by
  unfold parityOp; rfl

/-- Involution law `𝒫 (𝒫 f) = f`. -/
@[simp]
theorem parityOp_involutive {E : Type*} (f : ℝ → E) :
    parityOp (parityOp f) = f := by
  ext x
  simp [parityOp_apply]

/-- Mirror symmetry `f = 𝒫 f` across the unit cell `[0, 1]`. -/
def IsSymmetricCellFn {E : Type*} (f : ℝ → E) : Prop :=
  parityOp f = f

/-- Definitional unfolding of `IsSymmetricCellFn`. -/
theorem isSymmetricCellFn_def {E : Type*} (f : ℝ → E) :
    IsSymmetricCellFn f = (parityOp f = f) := by
  unfold IsSymmetricCellFn; rfl

/-- Pointwise characterization of `IsSymmetricCellFn`. -/
theorem isSymmetricCellFn_iff {E : Type*} {f : ℝ → E} :
    IsSymmetricCellFn f ↔ ∀ x : ℝ, f (1 - x) = f x := by
  rw [isSymmetricCellFn_def]
  exact funext_iff

/-- Anti-symmetry `𝒫 f = -f` across the unit cell `[0, 1]`. -/
def IsAntisymmetricCellFn {E : Type*} [Neg E] (f : ℝ → E) : Prop :=
  parityOp f = -f

/-- Definitional unfolding of `IsAntisymmetricCellFn`. -/
theorem isAntisymmetricCellFn_def {E : Type*} [Neg E] (f : ℝ → E) :
    IsAntisymmetricCellFn f = (parityOp f = -f) := by
  unfold IsAntisymmetricCellFn; rfl

/-- Pointwise characterization of `IsAntisymmetricCellFn`. -/
theorem isAntisymmetricCellFn_iff {E : Type*} [Neg E] {f : ℝ → E} :
    IsAntisymmetricCellFn f ↔ ∀ x : ℝ, f (1 - x) = -f x := by
  rw [isAntisymmetricCellFn_def]
  exact funext_iff

/-- Floquet–Bloch `κ`-quasiperiodicity boundary conditions `u(x + 1) = e^{iκ} u(x)` and
`u'(x + 1) = e^{iκ} u'(x)` for a pair `(u, u')`. -/
def IsQuasiPeriodic (κ : ℝ) (u u' : ℝ → ℂ) : Prop :=
  ∀ x : ℝ,
    u (x + 1) = Complex.exp (Complex.I * κ) * u x ∧
      u' (x + 1) = Complex.exp (Complex.I * κ) * u' x

/-- Definitional unfolding of `IsQuasiPeriodic`. -/
theorem isQuasiPeriodic_def (κ : ℝ) (u u' : ℝ → ℂ) :
    IsQuasiPeriodic κ u u' =
      (∀ x : ℝ,
        u (x + 1) = Complex.exp (Complex.I * κ) * u x ∧
          u' (x + 1) = Complex.exp (Complex.I * κ) * u' x) := by
  unfold IsQuasiPeriodic; rfl

/-- Pointwise characterization of `IsQuasiPeriodic`. -/
theorem isQuasiPeriodic_iff (κ : ℝ) (u u' : ℝ → ℂ) :
    IsQuasiPeriodic κ u u' ↔
      ∀ x : ℝ,
        u (x + 1) = Complex.exp (Complex.I * κ) * u x ∧
          u' (x + 1) = Complex.exp (Complex.I * κ) * u' x := by
  rw [isQuasiPeriodic_def]

/-! ### Helmholtz Differential Operator, Surface Impedances, and Bulk Index -/

/-- One-dimensional dispersive Helmholtz operator
`ℒ u(x) := -(1 / μ₀) * d/dx ((1 / ε(x, ω)) * du/dx)` acting on `(u, u')`. -/
noncomputable def helmholtzOp (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (ω : ℝ) (u' : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / (μ₀ : ℂ)) * deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x

/-- Definitional unfolding of `helmholtzOp`. -/
theorem helmholtzOp_def (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (ω : ℝ) (u' : ℝ → ℂ) :
    helmholtzOp μ₀ ε ω u' =
      fun x ↦ -(1 / (μ₀ : ℂ)) * deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x := by
  ext x; unfold helmholtzOp; rfl

/-- Evaluation of `helmholtzOp` at `x`. -/
@[simp, grind =]
theorem helmholtzOp_apply (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (ω : ℝ) (u' : ℝ → ℂ) (x : ℝ) :
    helmholtzOp μ₀ ε ω u' x =
      -(1 / (μ₀ : ℂ)) * deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x := by
  unfold helmholtzOp; rfl

/-- A nontrivial classical `C¹`-flux Floquet–Bloch eigenmode `(u, u')` of `ℒ(κ, ω)` with
eigenvalue `lam` on `ℝ`, guarding `μ₀ ≠ 0`, `∀ x, ε x ω ≠ 0`, and differentiability of the flux
`(1 / ε y ω) * u' y` so `helmholtzOp` never evaluates via totalized `0`-division or default
`deriv = 0`. Piecewise-constant layered permittivities with flux continuity across layer
interfaces are modeled separately via `LayeredCell.cellFluxTransferMatrix` and piecewise Helmholtz
families. -/
def IsBlochEigenmode (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (κ ω : ℝ) (lam : ℂ) (u u' : ℝ → ℂ) : Prop :=
  μ₀ ≠ 0 ∧
    (∀ x : ℝ, ε x ω ≠ 0) ∧
    (∃ x : ℝ, u x ≠ 0) ∧
    (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
    (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x) ∧
    IsQuasiPeriodic κ u u' ∧
    ∀ x : ℝ, helmholtzOp μ₀ ε ω u' x = lam * u x

/-- Definitional unfolding of `IsBlochEigenmode`. -/
theorem isBlochEigenmode_def (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (κ ω : ℝ) (lam : ℂ) (u u' : ℝ → ℂ) :
    IsBlochEigenmode μ₀ ε κ ω lam u u' =
      (μ₀ ≠ 0 ∧
        (∀ x : ℝ, ε x ω ≠ 0) ∧
        (∃ x : ℝ, u x ≠ 0) ∧
        (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
        (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x) ∧
        IsQuasiPeriodic κ u u' ∧
        ∀ x : ℝ, helmholtzOp μ₀ ε ω u' x = lam * u x) := by
  unfold IsBlochEigenmode; rfl

/-- Pointwise characterization of `IsBlochEigenmode`. -/
theorem isBlochEigenmode_iff (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (κ ω : ℝ) (lam : ℂ) (u u' : ℝ → ℂ) :
    IsBlochEigenmode μ₀ ε κ ω lam u u' ↔
      (μ₀ ≠ 0 ∧
        (∀ x : ℝ, ε x ω ≠ 0) ∧
        (∃ x : ℝ, u x ≠ 0) ∧
        (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
        (∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x) ∧
        IsQuasiPeriodic κ u u' ∧
        ∀ x : ℝ, helmholtzOp μ₀ ε ω u' x = lam * u x) := by
  rw [isBlochEigenmode_def]

/-- A nontrivial flux-continuous piecewise-`C¹` Floquet–Bloch eigenmode `(u, v)` of `ℒ(κ, ω)`
with flux `v = (1 / ε) u'` and eigenvalue `lam` on `ℝ` outside a set `S` of layer interfaces
(covering both smooth permittivities when `S = ∅` and piecewise-constant layered crystals when
`S` is the discrete interface set). -/
def IsFluxBlochEigenmode (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (S : Set ℝ) (κ ω : ℝ) (lam : ℂ)
    (u v : ℝ → ℂ) : Prop :=
  μ₀ ≠ 0 ∧
    (∀ x : ℝ, x ∉ S → ε x ω ≠ 0) ∧
    (∃ x : ℝ, u x ≠ 0) ∧
    Continuous u ∧
    Continuous v ∧
    (∀ x : ℝ, x ∉ S → HasDerivAt u ((ε x ω : ℂ) * v x) x) ∧
    (∀ x : ℝ, x ∉ S → HasDerivAt v (-(μ₀ : ℂ) * lam * u x) x) ∧
    IsQuasiPeriodic κ u v

/-- Definitional unfolding of `IsFluxBlochEigenmode`. -/
theorem isFluxBlochEigenmode_def (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (S : Set ℝ) (κ ω : ℝ) (lam : ℂ)
    (u v : ℝ → ℂ) :
    IsFluxBlochEigenmode μ₀ ε S κ ω lam u v =
      (μ₀ ≠ 0 ∧
        (∀ x : ℝ, x ∉ S → ε x ω ≠ 0) ∧
        (∃ x : ℝ, u x ≠ 0) ∧
        Continuous u ∧
        Continuous v ∧
        (∀ x : ℝ, x ∉ S → HasDerivAt u ((ε x ω : ℂ) * v x) x) ∧
        (∀ x : ℝ, x ∉ S → HasDerivAt v (-(μ₀ : ℂ) * lam * u x) x) ∧
        IsQuasiPeriodic κ u v) := by
  unfold IsFluxBlochEigenmode; rfl

/-- Pointwise characterization of `IsFluxBlochEigenmode`. -/
theorem isFluxBlochEigenmode_iff (μ₀ : ℝ) (ε : ℝ → ℝ → ℝ) (S : Set ℝ) (κ ω : ℝ) (lam : ℂ)
    (u v : ℝ → ℂ) :
    IsFluxBlochEigenmode μ₀ ε S κ ω lam u v ↔
      (μ₀ ≠ 0 ∧
        (∀ x : ℝ, x ∉ S → ε x ω ≠ 0) ∧
        (∃ x : ℝ, u x ≠ 0) ∧
        Continuous u ∧
        Continuous v ∧
        (∀ x : ℝ, x ∉ S → HasDerivAt u ((ε x ω : ℂ) * v x) x) ∧
        (∀ x : ℝ, x ∉ S → HasDerivAt v (-(μ₀ : ℂ) * lam * u x) x) ∧
        IsQuasiPeriodic κ u v) := by
  rw [isFluxBlochEigenmode_def]

/-- Left surface impedance at `x₀`: `Z⁻(ω) := -u(x₀⁻) / ((1 / ε₁(ω)) * u'(x₀⁻))`. -/
noncomputable def surfaceImpedanceMinus (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ) (x₀ ω : ℝ) : ℝ :=
  -(ConservationLaw.leftLimit u x₀ / ((1 / ε₁ ω) * ConservationLaw.leftLimit u' x₀))

/-- Definitional unfolding of `surfaceImpedanceMinus`. -/
theorem surfaceImpedanceMinus_def (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ) (x₀ ω : ℝ) :
    surfaceImpedanceMinus ε₁ u u' x₀ ω =
      -(ConservationLaw.leftLimit u x₀ / ((1 / ε₁ ω) * ConservationLaw.leftLimit u' x₀)) := by
  unfold surfaceImpedanceMinus; rfl

/-- Right surface impedance at `x₀`: `Z⁺(ω) := u(x₀⁺) / ((1 / ε₁(ω)) * u'(x₀⁺))`. -/
noncomputable def surfaceImpedancePlus (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ) (x₀ ω : ℝ) : ℝ :=
  ConservationLaw.rightLimit u x₀ / ((1 / ε₁ ω) * ConservationLaw.rightLimit u' x₀)

/-- Definitional unfolding of `surfaceImpedancePlus`. -/
theorem surfaceImpedancePlus_def (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ) (x₀ ω : ℝ) :
    surfaceImpedancePlus ε₁ u u' x₀ ω =
      ConservationLaw.rightLimit u x₀ / ((1 / ε₁ ω) * ConservationLaw.rightLimit u' x₀) := by
  unfold surfaceImpedancePlus; rfl

/-- Frequency-parameterized left surface impedance `Z⁻(ω)` for a family `u(x, ω), u'(x, ω)`. -/
noncomputable def freqSurfaceImpedanceMinus (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ)
    (x₀ ω : ℝ) : ℝ :=
  surfaceImpedanceMinus ε₁ (fun x ↦ u x ω) (fun x ↦ u' x ω) x₀ ω

/-- Definitional unfolding of `freqSurfaceImpedanceMinus`. -/
theorem freqSurfaceImpedanceMinus_def (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ) (x₀ ω : ℝ) :
    freqSurfaceImpedanceMinus ε₁ u u' x₀ ω =
      surfaceImpedanceMinus ε₁ (fun x ↦ u x ω) (fun x ↦ u' x ω) x₀ ω := by
  unfold freqSurfaceImpedanceMinus; rfl

/-- Frequency-parameterized right surface impedance `Z⁺(ω)` for a family `u(x, ω), u'(x, ω)`. -/
noncomputable def freqSurfaceImpedancePlus (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ)
    (x₀ ω : ℝ) : ℝ :=
  surfaceImpedancePlus ε₁ (fun x ↦ u x ω) (fun x ↦ u' x ω) x₀ ω

/-- Definitional unfolding of `freqSurfaceImpedancePlus`. -/
theorem freqSurfaceImpedancePlus_def (ε₁ : ℝ → ℝ) (u u' : ℝ → ℝ → ℝ) (x₀ ω : ℝ) :
    freqSurfaceImpedancePlus ε₁ u u' x₀ ω =
      surfaceImpedancePlus ε₁ (fun x ↦ u x ω) (fun x ↦ u' x ω) x₀ ω := by
  unfold freqSurfaceImpedancePlus; rfl

/-- Bulk topological index `𝒥ₙ ∈ {+1, -1}` of a band gap determined by the parity of the lower
band-edge mode `u_edge`: `+1` if `u_edge` is symmetric (`𝒫 u_edge = u_edge`) and `-1` otherwise. -/
noncomputable def bulkIndex {E : Type*} (u_edge : ℝ → E) : ℤ := by
  classical exact if parityOp u_edge = u_edge then 1 else -1

/-- Definitional unfolding of `bulkIndex`. -/
theorem bulkIndex_def {E : Type*} (u_edge : ℝ → E) :
    bulkIndex u_edge = by classical exact if parityOp u_edge = u_edge then 1 else -1 := by
  unfold bulkIndex; rfl

/-! ### Floquet Inner Product, Berry Connection, and Zak Phase -/

/-- Weighted Floquet inner product `⟨f, g⟩ := ∫₀¹ μ₀ f(x) conj(g(x)) dx`. -/
noncomputable def floquetInner (μ₀ : ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (μ₀ : ℂ) * f x * starRingEnd ℂ (g x)

/-- Definitional unfolding of `floquetInner`. -/
theorem floquetInner_def (μ₀ : ℝ) (f g : ℝ → ℂ) :
    floquetInner μ₀ f g = ∫ x in (0 : ℝ)..1, (μ₀ : ℂ) * f x * starRingEnd ℂ (g x) := by
  unfold floquetInner; rfl

/-- Berry connection `Aₙ(κ) := Re(-i ⟨∂_κ uₙ^{[κ]}, uₙ^{[κ]}⟩)` of the `n`-th Bloch band. -/
noncomputable def berryConnection (μ₀ : ℝ) (u du_dκ : ℝ → ℝ → ℂ) (κ : ℝ) : ℝ :=
  (-Complex.I * floquetInner μ₀ (du_dκ κ) (u κ)).re

/-- Definitional unfolding of `berryConnection`. -/
theorem berryConnection_def (μ₀ : ℝ) (u du_dκ : ℝ → ℝ → ℂ) (κ : ℝ) :
    berryConnection μ₀ u du_dκ κ =
      (-Complex.I * floquetInner μ₀ (du_dκ κ) (u κ)).re := by
  unfold berryConnection; rfl

/-- Zak phase `Θₙ := ∫_{-π}^{π} Aₙ(κ) dκ` across the first Brillouin zone `[-π, π]`. -/
noncomputable def zakPhase (μ₀ : ℝ) (u du_dκ : ℝ → ℝ → ℂ) : ℝ :=
  ∫ κ in (-Real.pi)..Real.pi, berryConnection μ₀ u du_dκ κ

/-- Definitional unfolding of `zakPhase`. -/
theorem zakPhase_def (μ₀ : ℝ) (u du_dκ : ℝ → ℝ → ℂ) :
    zakPhase μ₀ u du_dκ =
      ∫ κ in (-Real.pi)..Real.pi, berryConnection μ₀ u du_dκ κ := by
  unfold zakPhase; rfl

/-! ### Segment and Transfer Matrices -/

/-- Construct a `2 × 2` matrix from its four entries `(a, b; c, d)`. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

/-- Definitional unfolding of `mat2`. -/
theorem mat2_def {R : Type*} (a b c d : R) :
    mat2 a b c d =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a else b)
        else (if j = 0 then c else d) := by
  unfold mat2; rfl

/-- Entry evaluation for `mat2`. -/
@[simp, grind =]
theorem mat2_apply {R : Type*} (a b c d : R) (i j : Fin 2) :
    mat2 a b c d i j =
      if i = 0 then (if j = 0 then a else b)
      else (if j = 0 then c else d) := by
  unfold mat2; rfl

/-- Homogeneous segment transfer matrix `𝒯(l, k)` for wavenumber `k` and segment length `l`
acting on `(u, u')ᵀ`. -/
noncomputable def segmentMatrix (l k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (Real.cos (k * l)) (Real.sin (k * l) / k) (-k * Real.sin (k * l)) (Real.cos (k * l))

/-- Definitional unfolding of `segmentMatrix`. -/
theorem segmentMatrix_def (l k : ℝ) :
    segmentMatrix l k =
      mat2 (Real.cos (k * l)) (Real.sin (k * l) / k)
        (-k * Real.sin (k * l)) (Real.cos (k * l)) := by
  unfold segmentMatrix; rfl

/-- Flux-coordinate segment transfer matrix acting on `(u, (1 / ε) u')ᵀ` across an
interface-continuous piecewise-constant segment of length `l`, permittivity `ε`, and
wavenumber `k`. -/
noncomputable def fluxSegmentMatrix (l ε k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (Real.cos (k * l)) (ε * Real.sin (k * l) / k)
    (-(k / ε) * Real.sin (k * l)) (Real.cos (k * l))

/-- Definitional unfolding of `fluxSegmentMatrix`. -/
theorem fluxSegmentMatrix_def (l ε k : ℝ) :
    fluxSegmentMatrix l ε k =
      mat2 (Real.cos (k * l)) (ε * Real.sin (k * l) / k)
        (-(k / ε) * Real.sin (k * l)) (Real.cos (k * l)) := by
  unfold fluxSegmentMatrix; rfl

/-- Total transfer matrix `T_I := ∏ᵢ 𝒯(lᵢ, kᵢ)` across a list of segments `(lᵢ, kᵢ)` ordered left
to right (`seg₁` applied first to the initial data vector). -/
noncomputable def transferMatrix (segs : List (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (segs.reverse.map fun p ↦ segmentMatrix p.1 p.2).prod

/-- Definitional unfolding of `transferMatrix`. -/
theorem transferMatrix_def (segs : List (ℝ × ℝ)) :
    transferMatrix segs = (segs.reverse.map fun p ↦ segmentMatrix p.1 p.2).prod := by
  unfold transferMatrix; rfl

/-- Spatial reflection matrix `S := diag(1, -1)` relating forward and backward transfer. -/
def reflectionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 1 0 0 (-1)

/-- Definitional unfolding of `reflectionMatrix`. -/
theorem reflectionMatrix_def :
    reflectionMatrix = mat2 1 0 0 (-1) := by
  unfold reflectionMatrix; rfl

/-- Forward transfer-matrix state propagation `y(n) := M_{n-1} ⋯ M_0 y₀` across `n` steps. -/
noncomputable def propagateForward (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (y₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => y₀
  | n + 1 => Matrix.mulVec (M n) (propagateForward M y₀ n)

/-- Base step of `propagateForward`. -/
@[simp, grind =]
theorem propagateForward_zero (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Fin 2 → ℝ) :
    propagateForward M y₀ 0 = y₀ := by
  unfold propagateForward; rfl

/-- Inductive step of `propagateForward`. -/
@[simp, grind =]
theorem propagateForward_succ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Fin 2 → ℝ) (n : ℕ) :
    propagateForward M y₀ (n + 1) = Matrix.mulVec (M n) (propagateForward M y₀ n) := by
  rw [propagateForward]

/-- Backward (left-propagated) transfer-matrix state propagation
`y(-n) := (S M_{n-1} S) ⋯ (S M_0 S) y₀` across `n` steps (`\eqref{eq:inversetransfer}`). -/
noncomputable def propagateBackward (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (y₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => y₀
  | n + 1 => Matrix.mulVec (reflectionMatrix * M n * reflectionMatrix) (propagateBackward M y₀ n)

/-- Base step of `propagateBackward`. -/
@[simp, grind =]
theorem propagateBackward_zero (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Fin 2 → ℝ) :
    propagateBackward M y₀ 0 = y₀ := by
  unfold propagateBackward; rfl

/-- Inductive step of `propagateBackward`. -/
@[simp, grind =]
theorem propagateBackward_succ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Fin 2 → ℝ) (n : ℕ) :
    propagateBackward M y₀ (n + 1) =
      Matrix.mulVec (reflectionMatrix * M n * reflectionMatrix) (propagateBackward M y₀ n) := by
  rw [propagateBackward]

/-! ### Perturbations, Drude Permittivity, and Layered Unit Cells -/

/-- Perturbed permittivity `ε̃(x, ω) := ε(x, ω) + δ * f(x, ω)`. -/
def perturbedPermittivity (ε f : ℝ → ℝ → ℝ) (δ x ω : ℝ) : ℝ :=
  ε x ω + δ * f x ω

/-- Definitional unfolding of `perturbedPermittivity`. -/
theorem perturbedPermittivity_def (ε f : ℝ → ℝ → ℝ) (δ x ω : ℝ) :
    perturbedPermittivity ε f δ x ω = ε x ω + δ * f x ω := by
  unfold perturbedPermittivity; rfl

/-- Evaluation of `perturbedPermittivity`. -/
@[simp, grind =]
theorem perturbedPermittivity_apply (ε f : ℝ → ℝ → ℝ) (δ x ω : ℝ) :
    perturbedPermittivity ε f δ x ω = ε x ω + δ * f x ω := by
  unfold perturbedPermittivity; rfl

/-- Left perturbed surface impedance `Z̃⁻(ω)` with `ε̃₁(ω) = ε₁(ω) + δ * f₁(ω)`. -/
noncomputable def perturbedImpedanceMinus (ε₁ f₁ : ℝ → ℝ) (δ : ℝ) (u u' : ℝ → ℝ)
    (x₀ ω : ℝ) : ℝ :=
  surfaceImpedanceMinus (fun w ↦ ε₁ w + δ * f₁ w) u u' x₀ ω

/-- Definitional unfolding of `perturbedImpedanceMinus`. -/
theorem perturbedImpedanceMinus_def (ε₁ f₁ : ℝ → ℝ) (δ : ℝ) (u u' : ℝ → ℝ) (x₀ ω : ℝ) :
    perturbedImpedanceMinus ε₁ f₁ δ u u' x₀ ω =
      surfaceImpedanceMinus (fun w ↦ ε₁ w + δ * f₁ w) u u' x₀ ω := by
  unfold perturbedImpedanceMinus; rfl

/-- Right perturbed surface impedance `Z̃⁺(ω)` with `ε̃₁(ω) = ε₁(ω) + δ * f₁(ω)`. -/
noncomputable def perturbedImpedancePlus (ε₁ f₁ : ℝ → ℝ) (δ : ℝ) (u u' : ℝ → ℝ)
    (x₀ ω : ℝ) : ℝ :=
  surfaceImpedancePlus (fun w ↦ ε₁ w + δ * f₁ w) u u' x₀ ω

/-- Definitional unfolding of `perturbedImpedancePlus`. -/
theorem perturbedImpedancePlus_def (ε₁ f₁ : ℝ → ℝ) (δ : ℝ) (u u' : ℝ → ℝ) (x₀ ω : ℝ) :
    perturbedImpedancePlus ε₁ f₁ δ u u' x₀ ω =
      surfaceImpedancePlus (fun w ↦ ε₁ w + δ * f₁ w) u u' x₀ ω := by
  unfold perturbedImpedancePlus; rfl

/-- Undamped Drude / halide-perovskite dispersive permittivity
`εᵢ(ω) := ε₀ + αᵢ / (1 - βᵢ * ω²)`. -/
noncomputable def drudePermittivity (ε₀ α β ω : ℝ) : ℝ :=
  ε₀ + α / (1 - β * ω ^ 2)

/-- Definitional unfolding of `drudePermittivity`. -/
theorem drudePermittivity_def (ε₀ α β ω : ℝ) :
    drudePermittivity ε₀ α β ω = ε₀ + α / (1 - β * ω ^ 2) := by
  unfold drudePermittivity; rfl

/-- Evaluation of `drudePermittivity`. -/
@[simp, grind =]
theorem drudePermittivity_apply (ε₀ α β ω : ℝ) :
    drudePermittivity ε₀ α β ω = ε₀ + α / (1 - β * ω ^ 2) := by
  unfold drudePermittivity; rfl

/-- Positive resonance pole `ωₚ⁽⁺⁾ = √β / β` of `drudePermittivity`. -/
noncomputable def drudePolePos (β : ℝ) : ℝ :=
  Real.sqrt β / β

/-- Definitional unfolding of `drudePolePos`. -/
theorem drudePolePos_def (β : ℝ) :
    drudePolePos β = Real.sqrt β / β := by
  unfold drudePolePos; rfl

/-- Negative resonance pole `ωₚ⁽⁻⁾ = -√β / β` of `drudePermittivity`. -/
noncomputable def drudePoleNeg (β : ℝ) : ℝ :=
  -(Real.sqrt β / β)

/-- Definitional unfolding of `drudePoleNeg`. -/
theorem drudePoleNeg_def (β : ℝ) :
    drudePoleNeg β = -(Real.sqrt β / β) := by
  unfold drudePoleNeg; rfl

/-- A layered unit cell consisting of alternating particle thicknesses `lengths₁ : Fin (N + 1) → ℝ`
(of permittivity `ε₁`) and `lengths₂ : Fin N → ℝ` (of permittivity `ε₂`). -/
@[ext]
structure LayeredCell (N : ℕ) where
  /-- Thicknesses of the `N + 1` particles of permittivity `ε₁`. -/
  lengths₁ : Fin (N + 1) → ℝ
  /-- Thicknesses of the `N` particles of permittivity `ε₂`. -/
  lengths₂ : Fin N → ℝ

/-- Total thickness of all particles in a `LayeredCell N`. -/
def LayeredCell.totalLength {N : ℕ} (c : LayeredCell N) : ℝ :=
  (∑ i, c.lengths₁ i) + ∑ j, c.lengths₂ j

/-- Definitional unfolding of `LayeredCell.totalLength`. -/
theorem LayeredCell.totalLength_def {N : ℕ} (c : LayeredCell N) :
    c.totalLength = (∑ i, c.lengths₁ i) + ∑ j, c.lengths₂ j := by
  unfold LayeredCell.totalLength; rfl

/-- Mirror symmetry of a `LayeredCell N`: `lengths₁` and `lengths₂` are palindromic. -/
def LayeredCell.IsSymmetric {N : ℕ} (c : LayeredCell N) : Prop :=
  (∀ i : Fin (N + 1), c.lengths₁ (Fin.rev i) = c.lengths₁ i) ∧
    (∀ j : Fin N, c.lengths₂ (Fin.rev j) = c.lengths₂ j)

/-- Definitional unfolding of `LayeredCell.IsSymmetric`. -/
theorem LayeredCell.isSymmetric_def {N : ℕ} (c : LayeredCell N) :
    c.IsSymmetric =
      ((∀ i : Fin (N + 1), c.lengths₁ (Fin.rev i) = c.lengths₁ i) ∧
        (∀ j : Fin N, c.lengths₂ (Fin.rev j) = c.lengths₂ j)) := by
  unfold LayeredCell.IsSymmetric; rfl

/-- Pointwise characterization of `LayeredCell.IsSymmetric`. -/
theorem LayeredCell.isSymmetric_iff {N : ℕ} (c : LayeredCell N) :
    c.IsSymmetric ↔
      (∀ i : Fin (N + 1), c.lengths₁ (Fin.rev i) = c.lengths₁ i) ∧
        (∀ j : Fin N, c.lengths₂ (Fin.rev j) = c.lengths₂ j) := by
  rw [LayeredCell.isSymmetric_def]

/-- Spatially reversed layered unit cell obtained by reversing particle thicknesses left to
right. -/
def LayeredCell.reverse {N : ℕ} (c : LayeredCell N) : LayeredCell N where
  lengths₁ i := c.lengths₁ (Fin.rev i)
  lengths₂ j := c.lengths₂ (Fin.rev j)

/-- Evaluation of type-1 particle thicknesses in `LayeredCell.reverse`. -/
@[simp, grind =]
theorem LayeredCell.reverse_lengths₁ {N : ℕ} (c : LayeredCell N) (i : Fin (N + 1)) :
    c.reverse.lengths₁ i = c.lengths₁ (Fin.rev i) := by
  unfold LayeredCell.reverse; rfl

/-- Evaluation of type-2 particle thicknesses in `LayeredCell.reverse`. -/
@[simp, grind =]
theorem LayeredCell.reverse_lengths₂ {N : ℕ} (c : LayeredCell N) (j : Fin N) :
    c.reverse.lengths₂ j = c.lengths₂ (Fin.rev j) := by
  unfold LayeredCell.reverse; rfl

/-- Reversing a `LayeredCell` twice yields the original cell. -/
@[simp]
theorem LayeredCell.reverse_reverse {N : ℕ} (c : LayeredCell N) :
    c.reverse.reverse = c := by
  ext i <;> simp

/-- A mirror-symmetric `LayeredCell` equals its spatial reversal. -/
theorem LayeredCell.reverse_eq_self_of_isSymmetric {N : ℕ} {c : LayeredCell N}
    (hsym : c.IsSymmetric) : c.reverse = c := by
  rw [LayeredCell.isSymmetric_iff] at hsym
  ext i
  · exact hsym.1 i
  · exact hsym.2 i

/-- Alternating list of `(length, isType1)` layers in a `LayeredCell N` from left to right:
`D^{[1]}_1, D^{[2]}_1, D^{[1]}_2, ..., D^{[2]}_N, D^{[1]}_{N+1}`. -/
def LayeredCell.layers {N : ℕ} (c : LayeredCell N) : List (ℝ × Bool) :=
  (List.finRange N).flatMap (fun j ↦ [(c.lengths₁ j.castSucc, true), (c.lengths₂ j, false)]) ++
    [(c.lengths₁ (Fin.last N), true)]

/-- Definitional unfolding of `LayeredCell.layers`. -/
theorem LayeredCell.layers_def {N : ℕ} (c : LayeredCell N) :
    c.layers =
      (List.finRange N).flatMap (fun j ↦ [(c.lengths₁ j.castSucc, true), (c.lengths₂ j, false)]) ++
        [(c.lengths₁ (Fin.last N), true)] := by
  unfold LayeredCell.layers; rfl

/-- Flux-coordinate transfer matrix across a `LayeredCell N` for permittivities `(ε₁, ε₂)` and
wavenumbers `(k₁, k₂)`. -/
noncomputable def LayeredCell.cellFluxTransferMatrix {N : ℕ} (c : LayeredCell N)
    (ε₁ ε₂ k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (c.layers.reverse.map fun p ↦
    if p.2 then fluxSegmentMatrix p.1 ε₁ k₁ else fluxSegmentMatrix p.1 ε₂ k₂).prod

/-- Definitional unfolding of `LayeredCell.cellFluxTransferMatrix`. -/
theorem LayeredCell.cellFluxTransferMatrix_def {N : ℕ} (c : LayeredCell N)
    (ε₁ ε₂ k₁ k₂ : ℝ) :
    c.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂ =
      (c.layers.reverse.map fun p ↦
        if p.2 then fluxSegmentMatrix p.1 ε₁ k₁ else fluxSegmentMatrix p.1 ε₂ k₂).prod := by
  unfold LayeredCell.cellFluxTransferMatrix; rfl

/-- Position-perturbed unit cell for material `A`: increases the last type-1 particle
`D^{[1]}_{N+1}` by `σ` and decreases the middle type-1 particle `D^{[1]}_{(N+2)/2}` by `σ`. -/
def posPerturbedCellA {N : ℕ} (c : LayeredCell N) (σ : ℝ) : LayeredCell N where
  lengths₁ i :=
    if i = Fin.last N then c.lengths₁ i + σ
    else if i.val = (N + 2) / 2 - 1 then c.lengths₁ i - σ
    else c.lengths₁ i
  lengths₂ := c.lengths₂

/-- Evaluation of type-1 particle thicknesses in `posPerturbedCellA`. -/
@[simp, grind =]
theorem posPerturbedCellA_lengths₁ {N : ℕ} (c : LayeredCell N) (σ : ℝ) (i : Fin (N + 1)) :
    (posPerturbedCellA c σ).lengths₁ i =
      if i = Fin.last N then c.lengths₁ i + σ
      else if i.val = (N + 2) / 2 - 1 then c.lengths₁ i - σ
      else c.lengths₁ i := by
  unfold posPerturbedCellA; rfl

/-- Evaluation of type-2 particle thicknesses in `posPerturbedCellA`. -/
@[simp, grind =]
theorem posPerturbedCellA_lengths₂ {N : ℕ} (c : LayeredCell N) (σ : ℝ) :
    (posPerturbedCellA c σ).lengths₂ = c.lengths₂ := by
  unfold posPerturbedCellA; rfl

/-- Position-perturbed unit cell for material `B`: decreases the first type-1 particle
`D^{[1]}_1` by `σ` and increases the middle type-1 particle `D^{[1]}_{(N+2)/2}` by `σ`. -/
def posPerturbedCellB {N : ℕ} (c : LayeredCell N) (σ : ℝ) : LayeredCell N where
  lengths₁ i :=
    if i.val = 0 then c.lengths₁ i - σ
    else if i.val = (N + 2) / 2 - 1 then c.lengths₁ i + σ
    else c.lengths₁ i
  lengths₂ := c.lengths₂

/-- Evaluation of type-1 particle thicknesses in `posPerturbedCellB`. -/
@[simp, grind =]
theorem posPerturbedCellB_lengths₁ {N : ℕ} (c : LayeredCell N) (σ : ℝ) (i : Fin (N + 1)) :
    (posPerturbedCellB c σ).lengths₁ i =
      if i.val = 0 then c.lengths₁ i - σ
      else if i.val = (N + 2) / 2 - 1 then c.lengths₁ i + σ
      else c.lengths₁ i := by
  unfold posPerturbedCellB; rfl

/-- Evaluation of type-2 particle thicknesses in `posPerturbedCellB`. -/
@[simp, grind =]
theorem posPerturbedCellB_lengths₂ {N : ℕ} (c : LayeredCell N) (σ : ℝ) :
    (posPerturbedCellB c σ).lengths₂ = c.lengths₂ := by
  unfold posPerturbedCellB; rfl

/-- Five-particle symmetric unit cell for material `A` (`N = 2`):
type-1 thicknesses `(θ₁, 2θ₂, θ₁)` and type-2 thicknesses `(μ, μ)`. -/
def fiveParticleCellA (θ₁ θ₂ μ : ℝ) : LayeredCell 2 where
  lengths₁ := ![θ₁, 2 * θ₂, θ₁]
  lengths₂ := ![μ, μ]

/-- Evaluation of type-1 particle thicknesses in `fiveParticleCellA`. -/
@[simp, grind =]
theorem fiveParticleCellA_lengths₁ (θ₁ θ₂ μ : ℝ) :
    (fiveParticleCellA θ₁ θ₂ μ).lengths₁ = ![θ₁, 2 * θ₂, θ₁] := by
  unfold fiveParticleCellA; rfl

/-- Evaluation of type-2 particle thicknesses in `fiveParticleCellA`. -/
@[simp, grind =]
theorem fiveParticleCellA_lengths₂ (θ₁ θ₂ μ : ℝ) :
    (fiveParticleCellA θ₁ θ₂ μ).lengths₂ = ![μ, μ] := by
  unfold fiveParticleCellA; rfl

/-- Five-particle symmetric unit cell for material `B` (`N = 2`):
type-1 thicknesses `(θ₂, 2θ₁, θ₂)` and type-2 thicknesses `(μ, μ)`. -/
def fiveParticleCellB (θ₁ θ₂ μ : ℝ) : LayeredCell 2 where
  lengths₁ := ![θ₂, 2 * θ₁, θ₂]
  lengths₂ := ![μ, μ]

/-- Evaluation of type-1 particle thicknesses in `fiveParticleCellB`. -/
@[simp, grind =]
theorem fiveParticleCellB_lengths₁ (θ₁ θ₂ μ : ℝ) :
    (fiveParticleCellB θ₁ θ₂ μ).lengths₁ = ![θ₂, 2 * θ₁, θ₂] := by
  unfold fiveParticleCellB; rfl

/-- Evaluation of type-2 particle thicknesses in `fiveParticleCellB`. -/
@[simp, grind =]
theorem fiveParticleCellB_lengths₂ (θ₁ θ₂ μ : ℝ) :
    (fiveParticleCellB θ₁ θ₂ μ).lengths₂ = ![μ, μ] := by
  unfold fiveParticleCellB; rfl

end Papers.arxiv_2311_05998
