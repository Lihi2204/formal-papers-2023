module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Tammaro, Hunter Angle, Edmund
   Mbadu, "Considering a superposition of classical reference frames", arXiv:2312.13540 (v1),
   https://arxiv.org/abs/2312.13540v1, DOI: https://doi.org/10.1063/5.0144924. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Analysis.Normed.AffineTopology
public import PaperLib.MeasureTheory.VectorMeasure.Convolution
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Two Classical Reference Frames in Superposition

This module formalizes Sections I and II of
Elliott Tammaro, Hunter Angle, and Edmund Mbadu, *"Considering a Superposition of Classical
Reference Frames"*, `arXiv:2312.13540v1` (*Journal of Mathematical Physics* 64(12), 2023),
under standard Lean axioms.

Classical spatial coordinates in three dimensions are represented on the canonical Euclidean
space `EuclideanSpace ℝ (Fin 3)`, spacetime coordinates on `EuclideanSpace ℝ (Fin 3) × ℝ`, rigid
Euclidean frame transformations on `EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)`
equipped with the operator-norm topology and Borel structure (`AffineIsometryEquiv.OperatorNorm`),
and spatial rotations on `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.

Wavefunctionals on transformation space are modeled in both their continuous density form
`Ψ : G → ℂ` (with Born density `‖Ψ g‖ ^ 2` satisfying `star (Ψ g) * Ψ g = bornDensity Ψ g` and
set probability `∫ g in S, ‖Ψ g‖ ^ 2 ∂μ₀`) and their unified countably additive complex-measure
form `MeasureTheory.ComplexMeasure G` encompassing smooth densities (`μ₀.withDensityᵥ Ψ`) and
Dirac delta superpositions (`deltaFrame g₀`).

## Main declarations

- `Papers.arxiv_2312_13540.spacetimeLift`: canonical lifting of a time-independent spatial
  coordinate bijection `EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3)` to spacetime
  `EuclideanSpace ℝ (Fin 3) × ℝ`, preserving the time coordinate.
- `Papers.arxiv_2312_13540.twoPositionSuperposition`: two-center spatial Dirac superposition
  $\delta(\mathbf{x} - \mathbf{x}_0) + \delta(\mathbf{x} - \mathbf{x}_1)$.
- `Papers.arxiv_2312_13540.bornDensity`, `Papers.arxiv_2312_13540.bornSetProb`,
  `Papers.arxiv_2312_13540.wavefunctionalOfDensity`: Born probability density
  $\mathcal{P}[g] = \Psi^*(g)\Psi(g) = \lvert\Psi(g)\rvert^2$, subset probability functional, and
  canonical embedding of density wavefunctionals into `ComplexMeasure G`.
- `Papers.arxiv_2312_13540.deltaFrame`, `Papers.arxiv_2312_13540.atomicBornWeight`,
  `Papers.arxiv_2312_13540.discreteBornProb`: collapsed delta-functional frame state and
  normalized discrete Born rule on atomic frame superpositions.
- `Papers.arxiv_2312_13540.so3AxisAngle`, `Papers.arxiv_2312_13540.twoRotationSuperposition`:
  three-dimensional axis-angle rotation $R(\theta, \hat{\mathbf{n}}) \in SO(3)$ via Rodrigues'
  formula, sharp distinctness characterization $R(+\theta, \hat{\mathbf{n}}) =
  R(-\theta, \hat{\mathbf{n}}) \iff \sin\theta = 0$, the equal-amplitude two-rotation
  superposition, the repaired $1/2$-probability theorem for $\sin\theta \ne 0$, and the
  non-identity $\theta = \pi$ counterexample where both terms coincide and yield probability $1$.

## Source correspondence

- Source file: `SuperpositionofReferenceFrames.tex`
  (`arXiv:2312.13540v1`, Sections I–II, lines 85–125):
  - Lines 94–106 (invertible spacetime transformations and restriction to time-independent spatial
    transformations): `spacetimeLift`, `spacetimeLift_apply`, `spacetimeLift_symm_apply`,
    `spacetimeLift_time_invariant`.
  - `\label{twotermsuperposition}` (line 97): `twoPositionSuperposition`,
    `twoPositionSuperposition_singleton_of_ne`.
  - `\label{wavefunctionaldefined1}` and lines 107–114 (collapsed delta functional, Born rule
    $\mathcal{P} = \Psi^*\Psi$, and subset probability integral): `bornDensity`,
    `star_mul_self_eq_bornDensity`, `bornSetProb`, `bornSetProb_univ_of_integral_eq_one`,
    `wavefunctionalOfDensity`, `deltaFrame`, `atomicBornWeight`, `discreteBornProb`,
    `discreteBornProb_two_deltaFrame`.
  - `\label{rotationonly}` and lines 117–124 (restriction to 3D rotations, axis-angle rotations
    $R(\pm\theta, \hat{\mathbf{n}})$, and two-rotation superposition): `so3AxisAngle`,
    `so3AxisAngle_apply`, `so3AxisAngle_pos_eq_neg_iff`, `twoRotationSuperposition`,
    `twoRotationSuperposition_singleton_ne_zero_iff`,
    `discreteBornProb_twoRotationSuperposition_of_sin_ne_zero`.

## Formalization Notes

- Section II, lines 120–124: the unnormalized two-rotation state
  $\delta(R - R(+\theta, \hat{\mathbf{n}})) + \delta(R - R(-\theta, \hat{\mathbf{n}}))$ yields a
  $50\%$ / $50\%$ Born probability split between $R(+\theta, \hat{\mathbf{n}})$ and
  $R(-\theta, \hat{\mathbf{n}})$ if and only if $\sin\theta \ne 0$. At $\theta = \pi$,
  $R(+\pi, \mathbf{e}_3)$ is a non-identity $180^\circ$ rotation satisfying
  $R(+\pi, \mathbf{e}_3) = R(-\pi, \mathbf{e}_3)$, so the state collapses to
  $2\,\delta_{R(\pi, \mathbf{e}_3)}$ and assigns probability $1 \ne 1/2$ to
  $\{R(+\pi, \mathbf{e}_3)\}$ (`twoRotationSuperposition_pi_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Quaternion Real Topology
open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm
open scoped MeasureTheory.VectorMeasure

/-! ### 1. Spacetime Coordinates and Time-Independent Spatial Reference Frames -/

/-- Canonical group $E(3)$ of rigid spatial reference-frame transformations on $\mathbb{R}^3$. -/
abbrev RigidEuclidean3 :=
  EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)

/-- Lift a time-independent spatial coordinate bijection
`g : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3)` between frames $O'$ and $O$ to a
four-dimensional spacetime coordinate bijection preserving time $(x', t') \mapsto (g(x'), t')$. -/
def spacetimeLift (g : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  g.prodCongr (Equiv.refl ℝ)

theorem spacetimeLift_def (g : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3)) :
    spacetimeLift g = g.prodCongr (Equiv.refl ℝ) := by
  rfl

/-- Evaluation formula `spacetimeLift g (x', t) = (g x', t)`. -/
@[simp, grind =]
theorem spacetimeLift_apply (g : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spacetimeLift g p = (g p.1, p.2) := by
  rfl

@[simp, grind =]
theorem spacetimeLift_refl :
    spacetimeLift (Equiv.refl (EuclideanSpace ℝ (Fin 3))) =
      Equiv.refl (EuclideanSpace ℝ (Fin 3) × ℝ) := by
  ext ⟨x, t⟩ <;> rfl

@[simp, grind =]
theorem spacetimeLift_trans
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3)) :
    spacetimeLift (g₁.trans g₂) = (spacetimeLift g₁).trans (spacetimeLift g₂) := by
  ext ⟨x, t⟩ <;> rfl

@[simp, grind =]
theorem spacetimeLift_symm (g : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3)) :
    (spacetimeLift g).symm = spacetimeLift g.symm := by
  rfl

/-- Inverse evaluation formula `(spacetimeLift g).symm (x, t) = (g.symm x, t)`. -/
@[grind =]
theorem spacetimeLift_symm_apply (g : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (spacetimeLift g).symm p = (g.symm p.1, p.2) := by
  rfl

/-- Time-independence of lifted spatial transformations: the temporal coordinate of `spacetimeLift`
is invariant for all spatial positions. -/
theorem spacetimeLift_time_invariant (g : EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3))
    (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (spacetimeLift g (x', t)).2 = t := by
  rfl

/-- Unnormalized two-position Dirac superposition
$\psi = \delta(\mathbf{x} - \mathbf{x}_0) + \delta(\mathbf{x} - \mathbf{x}_1)$ in $\mathbb{R}^3$. -/
def twoPositionSuperposition (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    ComplexMeasure (EuclideanSpace ℝ (Fin 3)) :=
  VectorMeasure.dirac x₀ (1 : ℂ) + VectorMeasure.dirac x₁ (1 : ℂ)

theorem twoPositionSuperposition_def (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    twoPositionSuperposition x₀ x₁ =
      VectorMeasure.dirac x₀ (1 : ℂ) + VectorMeasure.dirac x₁ (1 : ℂ) := by
  rfl

@[simp]
theorem twoPositionSuperposition_apply (x₀ x₁ : EuclideanSpace ℝ (Fin 3))
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S) :
    twoPositionSuperposition x₀ x₁ S =
      S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℂ) x₀ +
        S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℂ) x₁ := by
  rw [twoPositionSuperposition_def, add_apply]
  congr 1
  · by_cases h0 : x₀ ∈ S
    · rw [Set.indicator_of_mem h0, Pi.one_apply, VectorMeasure.dirac_apply_of_mem hS h0]
    · rw [Set.indicator_of_notMem h0, VectorMeasure.dirac_apply_of_notMem h0]
  · by_cases h1 : x₁ ∈ S
    · rw [Set.indicator_of_mem h1, Pi.one_apply, VectorMeasure.dirac_apply_of_mem hS h1]
    · rw [Set.indicator_of_notMem h1, VectorMeasure.dirac_apply_of_notMem h1]

/-- For distinct spatial positions $\mathbf{x}_0 \ne \mathbf{x}_1$, `twoPositionSuperposition`
assigns unit amplitude $1$ to each singleton $\{\mathbf{x}_0\}$ and $\{\mathbf{x}_1\}$, and $0$ to
every other singleton. -/
theorem twoPositionSuperposition_singleton_of_ne {x₀ x₁ : EuclideanSpace ℝ (Fin 3)}
    (hne : x₀ ≠ x₁) :
    twoPositionSuperposition x₀ x₁ {x₀} = 1 ∧
      twoPositionSuperposition x₀ x₁ {x₁} = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ x₀ → x ≠ x₁ →
        twoPositionSuperposition x₀ x₁ {x} = 0 := by
  refine ⟨?_, ?_, fun x hx0 hx1 ↦ ?_⟩
  · rw [twoPositionSuperposition_apply x₀ x₁ (MeasurableSet.singleton x₀)]
    simp [hne.symm]
  · rw [twoPositionSuperposition_apply x₀ x₁ (MeasurableSet.singleton x₁)]
    simp [hne]
  · rw [twoPositionSuperposition_apply x₀ x₁ (MeasurableSet.singleton x)]
    simp [hx0.symm, hx1.symm]

/-! ### 2. Wavefunctionals, Delta-Functional Collapse, and the Born Rule -/

section BornDensity

variable {G : Type*}

/-- Born probability density $\mathcal{P}[g] = \lvert\Psi(g)\rvert^2 = \Psi^*(g)\Psi(g)$ of a
complex-valued wavefunctional $\Psi : G \to \mathbb{C}$. -/
def bornDensity (Ψ : G → ℂ) (g : G) : ℝ :=
  ‖Ψ g‖ ^ 2

theorem bornDensity_def (Ψ : G → ℂ) (g : G) : bornDensity Ψ g = ‖Ψ g‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem bornDensity_apply (Ψ : G → ℂ) (g : G) : bornDensity Ψ g = ‖Ψ g‖ ^ 2 := by
  rfl

/-- Nonnegativity of the Born probability density $\mathcal{P}[g] \ge 0$. -/
theorem bornDensity_nonneg (Ψ : G → ℂ) (g : G) : 0 ≤ bornDensity Ψ g := by
  rw [bornDensity_def]
  exact sq_nonneg ‖Ψ g‖

/-- Algebraic identity $\Psi^*(g)\Psi(g) = \mathcal{P}[g]$ in $\mathbb{C}$. -/
theorem star_mul_self_eq_bornDensity (Ψ : G → ℂ) (g : G) :
    star (Ψ g) * Ψ g = (bornDensity Ψ g : ℂ) := by
  rw [bornDensity_def, Complex.star_def, RCLike.conj_mul]
  norm_cast

end BornDensity

section BornRule

variable {G : Type*} [MeasurableSpace G]

/-- Born probability functional $\int_S \mathcal{P}[g]\,d\mu_0(g)$ for selecting a transformation
in $S \subseteq G$ with respect to a reference measure $\mu_0$ on $G$. -/
def bornSetProb (μ₀ : Measure G) (Ψ : G → ℂ) (S : Set G) : ℝ :=
  ∫ g in S, bornDensity Ψ g ∂μ₀

theorem bornSetProb_def (μ₀ : Measure G) (Ψ : G → ℂ) (S : Set G) :
    bornSetProb μ₀ Ψ S = ∫ g in S, bornDensity Ψ g ∂μ₀ := by
  rfl

@[simp]
theorem bornSetProb_empty (μ₀ : Measure G) (Ψ : G → ℂ) :
    bornSetProb μ₀ Ψ ∅ = 0 := by
  simp [bornSetProb_def]

/-- Nonnegativity of the Born subset probability $\int_S \mathcal{P}[g]\,d\mu_0(g) \ge 0$. -/
theorem bornSetProb_nonneg (μ₀ : Measure G) (Ψ : G → ℂ) (S : Set G) :
    0 ≤ bornSetProb μ₀ Ψ S := by
  rw [bornSetProb_def]
  exact integral_nonneg fun g ↦ bornDensity_nonneg Ψ g

/-- Finite additivity of `bornSetProb` over disjoint measurable subsets of transformations. -/
theorem bornSetProb_union (μ₀ : Measure G) (Ψ : G → ℂ) {S T : Set G}
    (hT : MeasurableSet T) (hdisj : Disjoint S T)
    (hS_int : IntegrableOn (bornDensity Ψ) S μ₀)
    (hT_int : IntegrableOn (bornDensity Ψ) T μ₀) :
    bornSetProb μ₀ Ψ (S ∪ T) = bornSetProb μ₀ Ψ S + bornSetProb μ₀ Ψ T := by
  rw [bornSetProb_def, bornSetProb_def, bornSetProb_def,
    setIntegral_union hdisj hT hS_int hT_int]

/-- Normalization of `bornSetProb` on `Set.univ` when $\int_G \lvert\Psi\rvert^2\,d\mu_0 = 1$. -/
theorem bornSetProb_univ_of_integral_eq_one (μ₀ : Measure G) (Ψ : G → ℂ)
    (hnorm : ∫ g, ‖Ψ g‖ ^ 2 ∂μ₀ = 1) :
    bornSetProb μ₀ Ψ Set.univ = 1 := by
  simpa [bornSetProb_def, bornDensity_def] using hnorm

/-- Canonical embedding of an $L^1(\mu_0)$ complex wavefunctional density $\Psi : G \to \mathbb{C}$
as a complex measure `μ₀.withDensityᵥ Ψ : ComplexMeasure G`. -/
def wavefunctionalOfDensity (μ₀ : Measure G) (Ψ : G → ℂ) : ComplexMeasure G :=
  μ₀.withDensityᵥ Ψ

theorem wavefunctionalOfDensity_def (μ₀ : Measure G) (Ψ : G → ℂ) :
    wavefunctionalOfDensity μ₀ Ψ = μ₀.withDensityᵥ Ψ := by
  rfl

@[simp]
theorem wavefunctionalOfDensity_apply {μ₀ : Measure G} {Ψ : G → ℂ} (hΨ : Integrable Ψ μ₀)
    {S : Set G} (hS : MeasurableSet S) :
    wavefunctionalOfDensity μ₀ Ψ S = ∫ g in S, Ψ g ∂μ₀ := by
  rw [wavefunctionalOfDensity_def]
  exact withDensityᵥ_apply hΨ hS

/-- Collapsed delta-functional wavefunctional $\delta[g - g_0]$ selecting a single deterministic
frame transformation $g_0 \in G$. -/
def deltaFrame (g₀ : G) : ComplexMeasure G :=
  VectorMeasure.dirac g₀ (1 : ℂ)

theorem deltaFrame_def (g₀ : G) : deltaFrame g₀ = VectorMeasure.dirac g₀ (1 : ℂ) := by
  rfl

@[simp]
theorem deltaFrame_apply (g₀ : G) {S : Set G} (hS : MeasurableSet S) :
    deltaFrame g₀ S = S.indicator (1 : G → ℂ) g₀ := by
  rw [deltaFrame_def]
  by_cases hg : g₀ ∈ S
  · rw [Set.indicator_of_mem hg, Pi.one_apply, VectorMeasure.dirac_apply_of_mem hS hg]
  · rw [Set.indicator_of_notMem hg, VectorMeasure.dirac_apply_of_notMem hg]

/-- Singleton evaluation of `deltaFrame g₀` via the indicator of `{g₀}`. -/
theorem deltaFrame_singleton [MeasurableSingletonClass G] (g₀ g : G) :
    deltaFrame g₀ {g} = ({g₀} : Set G).indicator (1 : G → ℂ) g := by
  rw [deltaFrame_apply g₀ (MeasurableSet.singleton g)]
  by_cases hg : g = g₀
  · subst hg; simp
  · simp [hg, Ne.symm hg]

/-- Evaluating `deltaFrame g₀` on its own singleton `{g₀}` gives `1`. -/
theorem deltaFrame_singleton_self [MeasurableSingletonClass G] (g₀ : G) :
    deltaFrame g₀ {g₀} = 1 := by
  simp

/-- Evaluating `deltaFrame g₀` on `{g}` with `g ≠ g₀` gives `0`. -/
theorem deltaFrame_singleton_of_ne [MeasurableSingletonClass G] {g₀ g : G} (h : g ≠ g₀) :
    deltaFrame g₀ {g} = 0 := by
  rw [deltaFrame_singleton, Set.indicator_of_notMem (by simpa using h)]

/-- Unnormalized atomic Born weight $\lvert\Psi(\{g\})\rvert^2$ assigned to transformation $g$ by a
complex amplitude measure $\Psi \in \mathrm{ComplexMeasure}(G)$. -/
def atomicBornWeight (Ψ : ComplexMeasure G) (g : G) : ℝ :=
  ‖Ψ {g}‖ ^ 2

theorem atomicBornWeight_def (Ψ : ComplexMeasure G) (g : G) :
    atomicBornWeight Ψ g = ‖Ψ {g}‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem atomicBornWeight_apply (Ψ : ComplexMeasure G) (g : G) :
    atomicBornWeight Ψ g = ‖Ψ {g}‖ ^ 2 := by
  rfl

/-- Nonnegativity of the atomic Born weight `atomicBornWeight Ψ g ≥ 0`. -/
theorem atomicBornWeight_nonneg (Ψ : ComplexMeasure G) (g : G) :
    0 ≤ atomicBornWeight Ψ g := by
  rw [atomicBornWeight_def]
  exact sq_nonneg ‖Ψ {g}‖

/-- Algebraic identity $\Psi(\{g\})^*\Psi(\{g\}) = \mathrm{atomicBornWeight}(\Psi, g)$. -/
theorem star_mul_singleton_eq_atomicBornWeight (Ψ : ComplexMeasure G) (g : G) :
    star (Ψ {g}) * Ψ {g} = (atomicBornWeight Ψ g : ℂ) := by
  rw [atomicBornWeight_def, Complex.star_def, RCLike.conj_mul]
  norm_cast

/-- Normalized discrete Born probability of selecting a frame transformation in $S \subseteq G$
from an atomic superposition $\Psi \in \mathrm{ComplexMeasure}(G)$. -/
def discreteBornProb (Ψ : ComplexMeasure G) (S : Set G) : ℝ :=
  (∑' g : G, S.indicator (atomicBornWeight Ψ) g) / (∑' g : G, atomicBornWeight Ψ g)

theorem discreteBornProb_def (Ψ : ComplexMeasure G) (S : Set G) :
    discreteBornProb Ψ S =
      (∑' g : G, S.indicator (atomicBornWeight Ψ) g) / (∑' g : G, atomicBornWeight Ψ g) := by
  rfl

/-- Nonnegativity of the normalized discrete Born probability `0 ≤ discreteBornProb Ψ S`. -/
theorem discreteBornProb_nonneg (Ψ : ComplexMeasure G) (S : Set G) :
    0 ≤ discreteBornProb Ψ S := by
  rw [discreteBornProb_def]
  refine div_nonneg (tsum_nonneg fun g ↦ ?_) (tsum_nonneg fun g ↦ atomicBornWeight_nonneg Ψ g)
  exact Set.indicator_nonneg (fun x _ ↦ atomicBornWeight_nonneg Ψ x) g

/-- For a collapsed single-frame state $c\,\delta_{g_0}$ with $c \ne 0$, the normalized discrete
Born probability of selecting $\{g_0\}$ is $1$, and of its complement $\{g_0\}^c$ is $0$. -/
theorem discreteBornProb_smul_deltaFrame [MeasurableSingletonClass G] {g₀ : G} {c : ℂ}
    (hc : c ≠ 0) :
    discreteBornProb (c • deltaFrame g₀) {g₀} = 1 ∧
      discreteBornProb (c • deltaFrame g₀) ({g₀}ᶜ) = 0 := by
  classical
  have hw : atomicBornWeight (c • deltaFrame g₀) = fun g ↦ if g = g₀ then ‖c‖ ^ 2 else 0 := by
    ext g
    rw [atomicBornWeight_def, smul_apply]
    by_cases hg : g = g₀
    · subst hg; simp
    · rw [deltaFrame_singleton_of_ne hg]; simp [hg]
  have htot : (∑' g : G, atomicBornWeight (c • deltaFrame g₀) g) = ‖c‖ ^ 2 := by
    rw [hw, tsum_ite_eq]
  have hpos : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  refine ⟨?_, ?_⟩
  · have hnum : (∑' g : G, ({g₀} : Set G).indicator (atomicBornWeight (c • deltaFrame g₀)) g) =
        ‖c‖ ^ 2 := by
      have hind : ({g₀} : Set G).indicator (atomicBornWeight (c • deltaFrame g₀)) =
          fun g ↦ if g = g₀ then ‖c‖ ^ 2 else 0 := by
        ext g
        by_cases hg : g = g₀ <;> simp [hw, hg]
      rw [hind, tsum_ite_eq]
    rw [discreteBornProb_def, hnum, htot, div_self hpos]
  · have hnum : (∑' g : G, ({g₀}ᶜ : Set G).indicator (atomicBornWeight (c • deltaFrame g₀)) g) =
        0 := by
      have hind : ∀ g : G, ({g₀}ᶜ : Set G).indicator (atomicBornWeight (c • deltaFrame g₀)) g =
          0 := fun g ↦ by
        by_cases hg : g = g₀ <;> simp [hw, hg]
      simp [hind]
    rw [discreteBornProb_def, hnum, zero_div]

/-- General two-state discrete Born rule: for $\Psi = c_1\,\delta_{g_1} + c_2\,\delta_{g_2}$ with
$g_1 \ne g_2$ and $(c_1, c_2) \ne (0, 0)$, the probabilities of $\{g_1\}$ and $\{g_2\}$ are
$\lvert c_1\rvert^2 / (\lvert c_1\rvert^2 + \lvert c_2\rvert^2)$ and
$\lvert c_2\rvert^2 / (\lvert c_1\rvert^2 + \lvert c_2\rvert^2)$, summing to $1$. -/
theorem discreteBornProb_two_deltaFrame [MeasurableSingletonClass G] {g₁ g₂ : G} (hne : g₁ ≠ g₂)
    {c₁ c₂ : ℂ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    discreteBornProb (c₁ • deltaFrame g₁ + c₂ • deltaFrame g₂) {g₁} =
      ‖c₁‖ ^ 2 / (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) ∧
    discreteBornProb (c₁ • deltaFrame g₁ + c₂ • deltaFrame g₂) {g₂} =
      ‖c₂‖ ^ 2 / (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) ∧
    discreteBornProb (c₁ • deltaFrame g₁ + c₂ • deltaFrame g₂) {g₁} +
      discreteBornProb (c₁ • deltaFrame g₁ + c₂ • deltaFrame g₂) {g₂} = 1 := by
  classical
  let Ψ := c₁ • deltaFrame g₁ + c₂ • deltaFrame g₂
  have hw : ∀ g : G, atomicBornWeight Ψ g =
      (if g = g₁ then ‖c₁‖ ^ 2 else 0) + (if g = g₂ then ‖c₂‖ ^ 2 else 0) := by
    intro g
    rw [atomicBornWeight_def]
    change ‖(c₁ • deltaFrame g₁ + c₂ • deltaFrame g₂) {g}‖ ^ 2 = _
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases h1 : g = g₁
    · subst h1
      rw [deltaFrame_singleton_self, deltaFrame_singleton_of_ne hne]
      simp [hne]
    · by_cases h2 : g = g₂
      · subst h2
        rw [deltaFrame_singleton_of_ne h1, deltaFrame_singleton_self]
        simp [h1]
      · rw [deltaFrame_singleton_of_ne h1, deltaFrame_singleton_of_ne h2]
        simp [h1, h2]
  have hs₁ : Summable (fun g : G ↦ if g = g₁ then ‖c₁‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {g₁}) fun g hg ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hg
  have hs₂ : Summable (fun g : G ↦ if g = g₂ then ‖c₂‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {g₂}) fun g hg ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hg
  have htot : (∑' g : G, atomicBornWeight Ψ g) = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
    simp_rw [hw]
    rw [hs₁.tsum_add hs₂, tsum_ite_eq, tsum_ite_eq]
  have hnum₁ : (∑' g : G, ({g₁} : Set G).indicator (atomicBornWeight Ψ) g) = ‖c₁‖ ^ 2 := by
    have hind : ({g₁} : Set G).indicator (atomicBornWeight Ψ) =
        fun g ↦ if g = g₁ then ‖c₁‖ ^ 2 else 0 := by
      ext g
      by_cases hg : g = g₁
      · subst hg
        rw [Set.indicator_of_mem (Set.mem_singleton _), hw]
        simp [hne]
      · rw [Set.indicator_of_notMem (by simpa using hg), ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
    rw [hind, tsum_ite_eq]
  have hnum₂ : (∑' g : G, ({g₂} : Set G).indicator (atomicBornWeight Ψ) g) = ‖c₂‖ ^ 2 := by
    have hind : ({g₂} : Set G).indicator (atomicBornWeight Ψ) =
        fun g ↦ if g = g₂ then ‖c₂‖ ^ 2 else 0 := by
      ext g
      by_cases hg : g = g₂
      · subst hg
        rw [Set.indicator_of_mem (Set.mem_singleton _), hw]
        simp [hne.symm]
      · rw [Set.indicator_of_notMem (by simpa using hg), ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
    rw [hind, tsum_ite_eq]
  have hpos : 0 < ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
    rcases hc with h1 | h2
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h1) 2) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr h2) 2)
  have hp₁ : discreteBornProb Ψ {g₁} = ‖c₁‖ ^ 2 / (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
    rw [discreteBornProb_def, hnum₁, htot]
  have hp₂ : discreteBornProb Ψ {g₂} = ‖c₂‖ ^ 2 / (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
    rw [discreteBornProb_def, hnum₂, htot]
  exact ⟨hp₁, hp₂, by rw [hp₁, hp₂, ← add_div, div_self hpos.ne']⟩

end BornRule

/-! ### 3. Three-Dimensional Axis-Angle Rotations and Two-Rotation Superposition -/

/-- For any unit vector $\hat{\mathbf{n}} \in \mathbb{S}^2$, its coordinate tuple in $\mathbb{R}^3$
has unit Euclidean dot product. -/
theorem dotProduct_ofLp_unitSphere (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dotProduct n.1.ofLp n.1.ofLp = 1 := by
  have hn : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  have hinner : ⟪(n : EuclideanSpace ℝ (Fin 3)), (n : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have heq : dotProduct n.1.ofLp n.1.ofLp =
      ⟪(n : EuclideanSpace ℝ (Fin 3)), (n : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    rw [dotProduct, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  exact heq.trans hinner

/-- Three-dimensional proper rotation $R(\theta, \hat{\mathbf{n}}) \in SO(3)$ through angle
$\theta \in \mathbb{R}$ about unit axis $\hat{\mathbf{n}} \in \mathbb{S}^2$, defined via the
canonical spinor homomorphism `Quaternion.toSO3Hom` applied to `Quaternion.axisAngle`. -/
def so3AxisAngle (θ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Quaternion.toSO3Hom ⟨Quaternion.axisAngle θ n.1.ofLp,
    Quaternion.axisAngle_mem_unitary (dotProduct_ofLp_unitSphere n) θ⟩

theorem so3AxisAngle_def (θ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    so3AxisAngle θ n = Quaternion.toSO3Hom ⟨Quaternion.axisAngle θ n.1.ofLp,
      Quaternion.axisAngle_mem_unitary (dotProduct_ofLp_unitSphere n) θ⟩ := by
  rfl

/-- Matrix coercion of `so3AxisAngle θ n` agrees with `Quaternion.rotMatrix` of the unit
axis-angle quaternion. -/
theorem coe_so3AxisAngle (θ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (so3AxisAngle θ n : Matrix (Fin 3) (Fin 3) ℝ) =
      Quaternion.rotMatrix (Quaternion.axisAngle θ n.1.ofLp) := by
  rw [so3AxisAngle_def]
  exact Quaternion.toSO3Hom_def _

@[simp, grind =]
theorem so3AxisAngle_zero (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    so3AxisAngle 0 n = 1 := by
  rw [so3AxisAngle_def]
  have h1 : (⟨Quaternion.axisAngle 0 n.1.ofLp,
      Quaternion.axisAngle_mem_unitary (dotProduct_ofLp_unitSphere n) 0⟩ : unitary ℍ[ℝ]) = 1 :=
    Subtype.ext (Quaternion.axisAngle_zero n.1.ofLp)
  rw [h1, map_one]

/-- Angle additivity around a fixed axis:
`so3AxisAngle (θ₁ + θ₂) n = so3AxisAngle θ₁ n * so3AxisAngle θ₂ n`. -/
theorem so3AxisAngle_add (θ₁ θ₂ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    so3AxisAngle (θ₁ + θ₂) n = so3AxisAngle θ₁ n * so3AxisAngle θ₂ n := by
  rw [so3AxisAngle_def, so3AxisAngle_def, so3AxisAngle_def, ← map_mul]
  congr 1
  exact Subtype.ext (Quaternion.axisAngle_mul_axisAngle (dotProduct_ofLp_unitSphere n) θ₁ θ₂).symm

@[simp, grind =]
theorem so3AxisAngle_neg (θ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    so3AxisAngle (-θ) n = (so3AxisAngle θ n)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← so3AxisAngle_add, neg_add_cancel, so3AxisAngle_zero]

@[simp, grind =]
theorem so3AxisAngle_two_pi (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    so3AxisAngle (2 * Real.pi) n = 1 := by
  rw [so3AxisAngle_def]
  refine (Quaternion.toSO3Hom_eq_one_iff _).mpr (Or.inr ?_)
  exact Subtype.ext (Quaternion.axisAngle_two_pi n.1.ofLp)

/-- Rodrigues' rotation formula for `so3AxisAngle θ n` acting on `EuclideanSpace ℝ (Fin 3)`. -/
theorem so3AxisAngle_apply (θ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (so3AxisAngle θ n) v =
      Real.cos θ • v + Real.sin θ • WithLp.toLp 2 (n.1.ofLp ⨯₃ v.ofLp) +
        ((1 - Real.cos θ) * ⟪n.1, v⟫_ℝ) • n.1 := by
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply, coe_so3AxisAngle,
    Quaternion.rotMatrix_axisAngle_mulVec (dotProduct_ofLp_unitSphere n) θ v.ofLp]
  have hdot : dotProduct n.1.ofLp v.ofLp = ⟪n.1, v⟫_ℝ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  ext i
  simp [hdot]

/-- `so3AxisAngle θ n` fixes its rotation axis $\hat{\mathbf{n}}$. -/
theorem so3AxisAngle_apply_axis (θ : ℝ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (so3AxisAngle θ n) n.1 = n.1 := by
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply, coe_so3AxisAngle,
    Quaternion.rotMatrix_axisAngle_mulVec_self (dotProduct_ofLp_unitSphere n) θ]

/-- Sharp distinctness criterion: the opposite-angle rotations $R(+\theta, \hat{\mathbf{n}})$ and
$R(-\theta, \hat{\mathbf{n}})$ in $SO(3)$ coincide if and only if $\sin\theta = 0$. -/
theorem so3AxisAngle_pos_eq_neg_iff (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    so3AxisAngle θ n = so3AxisAngle (-θ) n ↔ Real.sin θ = 0 := by
  rw [so3AxisAngle_def, so3AxisAngle_def, Quaternion.toSO3Hom_eq_iff]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.sin_two_mul (θ / 2)
  have hhalf_neg : -θ / 2 = -(θ / 2) := by ring
  constructor
  · rintro (hpos | hneg)
    · have hq : Quaternion.axisAngle θ n.1.ofLp = Quaternion.axisAngle (-θ) n.1.ofLp :=
        congrArg Subtype.val hpos
      have hs0 : Real.sin (θ / 2) = 0 := by
        by_contra hs
        have hu : ∀ i : Fin 3, n.1.ofLp i = 0 := by
          intro i
          fin_cases i
          · have hI := congrArg QuaternionAlgebra.imI hq
            simp only [Quaternion.axisAngle_imI, hhalf_neg, Real.sin_neg, mul_neg] at hI
            have h2 : n.1.ofLp 0 * (2 * Real.sin (θ / 2)) = 0 := by linarith
            exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero two_ne_zero hs)
          · have hJ := congrArg QuaternionAlgebra.imJ hq
            simp only [Quaternion.axisAngle_imJ, hhalf_neg, Real.sin_neg, mul_neg] at hJ
            have h2 : n.1.ofLp 1 * (2 * Real.sin (θ / 2)) = 0 := by linarith
            exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero two_ne_zero hs)
          · have hK := congrArg QuaternionAlgebra.imK hq
            simp only [Quaternion.axisAngle_imK, hhalf_neg, Real.sin_neg, mul_neg] at hK
            have h2 : n.1.ofLp 2 * (2 * Real.sin (θ / 2)) = 0 := by linarith
            exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero two_ne_zero hs)
        have hdot := dotProduct_ofLp_unitSphere n
        simp [dotProduct, hu] at hdot
      rw [hsin, hs0, mul_zero, zero_mul]
    · have hq : Quaternion.axisAngle θ n.1.ofLp = -Quaternion.axisAngle (-θ) n.1.ofLp :=
        congrArg Subtype.val hneg
      have hre := congrArg QuaternionAlgebra.re hq
      simp only [Quaternion.axisAngle_re, QuaternionAlgebra.re_neg, hhalf_neg, Real.cos_neg] at hre
      have hc0 : Real.cos (θ / 2) = 0 := by linarith
      rw [hsin, hc0, mul_zero]
  · intro h0
    rw [hsin, mul_eq_zero, mul_eq_zero] at h0
    rcases h0 with ((h2 | hs0) | hc0)
    · exact absurd h2 two_ne_zero
    · left
      apply Subtype.ext
      ext
      · simp [Quaternion.axisAngle_re, neg_div]
      · simp [Quaternion.axisAngle_imI, neg_div, hs0]
      · simp [Quaternion.axisAngle_imJ, neg_div, hs0]
      · simp [Quaternion.axisAngle_imK, neg_div, hs0]
    · right
      apply Subtype.ext
      change Quaternion.axisAngle θ n.1.ofLp = -Quaternion.axisAngle (-θ) n.1.ofLp
      ext
      · simp [Quaternion.axisAngle_re, neg_div, hc0]
      · simp [Quaternion.axisAngle_imI, neg_div]
      · simp [Quaternion.axisAngle_imJ, neg_div]
      · simp [Quaternion.axisAngle_imK, neg_div]

/-- Unnormalized two-rotation superposition
$\Psi_{OO'}(R) = \delta(R - R(+\theta, \hat{\mathbf{n}})) +
\delta(R - R(-\theta, \hat{\mathbf{n}}))$ on $SO(3)$. -/
def twoRotationSuperposition (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ComplexMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  deltaFrame (so3AxisAngle θ n) + deltaFrame (so3AxisAngle (-θ) n)

theorem twoRotationSuperposition_def (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    twoRotationSuperposition θ n =
      deltaFrame (so3AxisAngle θ n) + deltaFrame (so3AxisAngle (-θ) n) := by
  rfl

@[simp]
theorem twoRotationSuperposition_singleton (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    twoRotationSuperposition θ n {R} =
      ({so3AxisAngle θ n} : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).indicator 1 R +
        ({(so3AxisAngle θ n)⁻¹} : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).indicator 1 R := by
  rw [twoRotationSuperposition_def, add_apply, deltaFrame_singleton, deltaFrame_singleton,
    so3AxisAngle_neg]

/-- Support characterization: `twoRotationSuperposition θ n` assigns nonzero weight to `{R}` if and
only if $R = R(+\theta, \hat{\mathbf{n}})$ or $R = R(-\theta, \hat{\mathbf{n}})$. -/
theorem twoRotationSuperposition_singleton_ne_zero_iff (θ : ℝ)
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    twoRotationSuperposition θ n {R} ≠ 0 ↔
      R = so3AxisAngle θ n ∨ R = so3AxisAngle (-θ) n := by
  rw [twoRotationSuperposition_singleton, so3AxisAngle_neg]
  by_cases h1 : R = so3AxisAngle θ n <;> by_cases h2 : R = (so3AxisAngle θ n)⁻¹
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr h1),
      Set.indicator_of_mem (Set.mem_singleton_iff.mpr h2)]
    simp [h1]
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr h1),
      Set.indicator_of_notMem (by simpa using h2)]
    simp [h1]
  · rw [Set.indicator_of_notMem (by simpa using h1),
      Set.indicator_of_mem (Set.mem_singleton_iff.mpr h2)]
    simp [h2]
  · rw [Set.indicator_of_notMem (by simpa using h1),
      Set.indicator_of_notMem (by simpa using h2)]
    simp [h1, h2]

/-- **Repaired Born-Rule Theorem for Two Rotations in Superposition**: whenever $\sin\theta \ne 0$,
$R(+\theta, \hat{\mathbf{n}})$ and $R(-\theta, \hat{\mathbf{n}})$ are distinct rotations and
`twoRotationSuperposition θ n` selects each with normalized Born probability $1/2$. -/
theorem discreteBornProb_twoRotationSuperposition_of_sin_ne_zero {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    so3AxisAngle θ n ≠ so3AxisAngle (-θ) n ∧
      discreteBornProb (twoRotationSuperposition θ n) {so3AxisAngle θ n} = 1 / 2 ∧
      discreteBornProb (twoRotationSuperposition θ n) {so3AxisAngle (-θ) n} = 1 / 2 := by
  have hne : so3AxisAngle θ n ≠ so3AxisAngle (-θ) n :=
    mt (so3AxisAngle_pos_eq_neg_iff θ n).mp hsin
  have htwo := discreteBornProb_two_deltaFrame hne (c₁ := (1 : ℂ)) (c₂ := (1 : ℂ))
    (Or.inl one_ne_zero)
  simp only [one_smul, norm_one, one_pow] at htwo
  refine ⟨hne, ?_, ?_⟩
  · rw [twoRotationSuperposition_def, htwo.1]; norm_num
  · rw [twoRotationSuperposition_def, htwo.2.1]; norm_num

/-- **Erratum 1 Counterexample ($\theta = \pi$ about $\mathbf{e}_3$)**: $R(+\pi, \mathbf{e}_3)$ is
a genuine non-identity proper rotation, yet $R(+\pi, \mathbf{e}_3) = R(-\pi, \mathbf{e}_3)$, so the
state `twoRotationSuperposition Real.pi (northPole 3)` collapses to a single-atom measure and
assigns normalized Born probability $1 \ne 1/2$ to $\{R(+\pi, \mathbf{e}_3)\}$. -/
theorem twoRotationSuperposition_pi_counterexample :
    let n₀ := Matrix.SpecialOrthogonalGroup.northPole 3
    so3AxisAngle Real.pi n₀ ≠ 1 ∧
      so3AxisAngle Real.pi n₀ = so3AxisAngle (-Real.pi) n₀ ∧
      discreteBornProb (twoRotationSuperposition Real.pi n₀) {so3AxisAngle Real.pi n₀} = 1 ∧
      discreteBornProb (twoRotationSuperposition Real.pi n₀) {so3AxisAngle Real.pi n₀} ≠ 1 / 2 := by
  intro n₀
  have heq : so3AxisAngle Real.pi n₀ = so3AxisAngle (-Real.pi) n₀ :=
    (so3AxisAngle_pos_eq_neg_iff Real.pi n₀).mpr Real.sin_pi
  have hne1 : so3AxisAngle Real.pi n₀ ≠ 1 := by
    intro h1
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hact := congrArg (fun g ↦
      (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv g e₀).ofLp 0) h1
    have hinner0 : ⟪n₀.1, e₀⟫_ℝ = 0 := by
      rw [Matrix.SpecialOrthogonalGroup.coe_northPole]
      simp [e₀, PiLp.inner_apply]
    rw [so3AxisAngle_apply, Real.cos_pi, Real.sin_pi, hinner0, mul_zero, zero_smul, zero_smul,
      add_zero, add_zero] at hact
    simp [e₀] at hact
    norm_num at hact
  have hsum :
      twoRotationSuperposition Real.pi n₀ =
        (2 : ℂ) • deltaFrame (so3AxisAngle Real.pi n₀) := by
    rw [twoRotationSuperposition_def, ← heq, two_smul]
  have hp1 :
      discreteBornProb (twoRotationSuperposition Real.pi n₀)
        {so3AxisAngle Real.pi n₀} = 1 := by
    rw [hsum]
    exact (discreteBornProb_smul_deltaFrame (two_ne_zero : (2 : ℂ) ≠ 0)).1
  exact ⟨hne1, heq, hp1, by rw [hp1]; norm_num⟩

end Papers.arxiv_2312_13540
