module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Dudt, Alan G. Goodman, Rory
   Conlin, Dario Panici, Egemen Kolemen, "Magnetic Fields with General Omnigenity",
   arXiv:2305.08026 (v1), https://arxiv.org/abs/2305.08026, DOI:
   https://doi.org/10.1017/S0022377824000151. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Definitions and Parameterization of Magnetic Fields with General Omnigenity

This module formalizes the foundational definitions, helicity classification, magnetic well
profiles, Boozer field-line coordinates, and Chebyshev-Fourier computational coordinate
parameterization from Sections 1 and 2 of:

* Daniel W. Dudt, Alan G. Goodman, Rory Conlin, Dario Panici, and Egemen Kolemen,
  *Magnetic Fields with General Omnigenity*, Journal of Plasma Physics **90** (2024), 905900120
  (`arXiv:2305.08026v1`).

## Main definitions

* `Helicity`: integer helicity pair `(M, N)` specifying how constant-$B$ contours close after $M$
  toroidal and $N$ poloidal turns around the torus (Section 2, lines 108–109), with trichotomy into
  poloidal (`IsPoloidal`), toroidal (`IsToroidal`), and helical (`IsHelical`) regimes.
* `fieldLineLabel`: normalized Boozer field line label
  $\alpha = (\theta_B - \iotabar \zeta_B) / (N - \iotabar M)$ (Eq. 2.1).
* `bounceDistance`: Euclidean bounce distance
  $\delta = \sqrt{\Delta\theta_B^2 + \Delta\zeta_B^2}$ in Boozer coordinates $(\theta_B, \zeta_B)$
  (Section 2, line 110).
* `IsMagneticWellShape`: predicate characterizing an even single-well magnetic field strength
  profile $B(\rho, \eta)$ on $\eta \in [-\pi/2, \pi/2]$ with genuine Neumann boundary derivatives
  (`HasDerivAt`) at $\eta = 0$ and $\eta = \pm\pi/2$ (Section 2.1, Eqs. 2.2–2.3), instantiated on
  the analytical magnetic well witness `fig2MagneticWell`.
* `wellKnot`, `evenWellExtension`, `mirrorRatio`: linearly spaced knots on $[0, \pi/2]$, even
  extension via $|\eta|$ (Eq. 2.4), and mirror ratio
  $\Delta = (B_{\max} - B_{\min}) / (B_{\max} + B_{\min})$ (Eq. 3.4).
* `boozerHelicityCoord`: Boozer helicity coordinate $h(\theta_B, \zeta_B)$ parallel to the straight
  $B_{\max}$ contour (Eq. 2.6).
* `IsAxisymmetricField`, `IsQuasiSymmetricField`: functional definitions of axisymmetry and
  quasi-symmetry of helicity `(M, N)` in Boozer coordinates (Section 1, lines 50–61; Section 2.2,
  line 161).
* `chebyshevRadialBasis`, `fourierMode`, `CompResolution`, `compHelicityCoord`,
  `EvenModeBoundaryConstraint`: radial Chebyshev basis $T_l(2\rho - 1)$, angular Fourier basis
  $F_k(y)$ (Eq. 2.8), computational coordinate expansion $h(\rho, \eta, \alpha)$ (Eq. 2.7), and the
  even-mode linear boundary constraint (Eq. 2.9).
-/

namespace Papers.arxiv_2305_08026

open Real Polynomial Polynomial.Chebyshev
open scoped BigOperators Real

public section

/-! ## Section 1 & Section 2: Helicity Pairs and Contour Classes -/

/-- The helicity pair `(M, N)` of an omnigenous magnetic field, where each constant-$B$ contour
closes on itself after traversing the torus `M` times toroidally and `N` times poloidally
(Section 2, lines 108–109). -/
structure Helicity where
  /-- Number of toroidal turns $M \in \mathbb{Z}$. -/
  M : ℤ
  /-- Number of poloidal turns $N \in \mathbb{Z}$. -/
  N : ℤ
  deriving DecidableEq, Repr

/-- Predicate stating that a helicity pair `(M, N)` is non-degenerate (`M ≠ 0 ∨ N ≠ 0`). -/
def Helicity.IsNonDegenerate (h : Helicity) : Prop :=
  h.M ≠ 0 ∨ h.N ≠ 0

theorem Helicity.isNonDegenerate_iff (h : Helicity) :
    h.IsNonDegenerate ↔ h.M ≠ 0 ∨ h.N ≠ 0 := by rfl

/-- Predicate stating that a helicity pair `(M, N)` has poloidally closed contours
($M = 0$ and $N \neq 0$, Section 2, Eq. 2.12a & Section 3.1, line 424). -/
def Helicity.IsPoloidal (h : Helicity) : Prop :=
  h.M = 0 ∧ h.N ≠ 0

theorem Helicity.isPoloidal_iff (h : Helicity) :
    h.IsPoloidal ↔ h.M = 0 ∧ h.N ≠ 0 := by rfl

/-- Predicate stating that a helicity pair `(M, N)` has toroidally closed contours
($M \neq 0$ and $N = 0$, Section 2, Eq. 2.12b & Section 3.3, line 447). -/
def Helicity.IsToroidal (h : Helicity) : Prop :=
  h.M ≠ 0 ∧ h.N = 0

theorem Helicity.isToroidal_iff (h : Helicity) :
    h.IsToroidal ↔ h.M ≠ 0 ∧ h.N = 0 := by rfl

/-- Predicate stating that a helicity pair `(M, N)` has helically closed contours
($M \neq 0$ and $N \neq 0$, Section 2, Eq. 2.12c & Section 3.2, line 437). -/
def Helicity.IsHelical (h : Helicity) : Prop :=
  h.M ≠ 0 ∧ h.N ≠ 0

theorem Helicity.isHelical_iff (h : Helicity) :
    h.IsHelical ↔ h.M ≠ 0 ∧ h.N ≠ 0 := by rfl

/-- Every non-degenerate helicity `(M, N)` falls into exactly one of the three contour classes:
poloidal ($M = 0, N \neq 0$), toroidal ($M \neq 0, N = 0$), or helical ($M \neq 0, N \neq 0$). -/
theorem Helicity.trichotomy (h : Helicity) (hnd : h.IsNonDegenerate) :
    h.IsPoloidal ∨ h.IsToroidal ∨ h.IsHelical := by
  rcases eq_or_ne h.M 0 with hM | hM
  · rcases hnd with hM' | hN
    · exact absurd hM hM'
    · exact Or.inl ⟨hM, hN⟩
  · rcases eq_or_ne h.N 0 with hN | hN
    · exact Or.inr (Or.inl ⟨hM, hN⟩)
    · exact Or.inr (Or.inr ⟨hM, hN⟩)

/-- The non-resonance condition $N - M\iotabar \neq 0$ ensuring field lines are not parallel to
constant-$B$ contours (Section 2, Eq. 2.1 & Section 2.3, line 298) automatically implies that the
helicity pair `(M, N)` is non-degenerate and rules out $\iotabar = 0$ in the toroidal regime. -/
theorem Helicity.isNonDegenerate_of_nonResonant {h : Helicity} {iotabar : ℝ}
    (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0) :
    h.IsNonDegenerate ∧ (h.M = 0 → h.N ≠ 0) ∧ (h.N = 0 → h.M ≠ 0 ∧ iotabar ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hdeg
    rw [Helicity.isNonDegenerate_iff, not_or, not_ne_iff, not_ne_iff] at hdeg
    apply hdenom
    simp [hdeg.1, hdeg.2]
  · intro hM hN
    apply hdenom
    simp [hM, hN]
  · intro hN
    constructor
    · intro hM
      apply hdenom
      simp [hM, hN]
    · intro hi
      apply hdenom
      simp [hN, hi]

/-! ## Section 2: Field Line Label $\alpha$ and Bounce Distance $\delta$ -/

/-- The normalized field line label in Boozer coordinates $(\theta_B, \zeta_B)$ (Eq. 2.1):
$$\alpha = \frac{\theta_B - \iotabar \zeta_B}{N - \iotabar M}.$$ -/
noncomputable def fieldLineLabel (h : Helicity) (iotabar θB ζB : ℝ) : ℝ :=
  (θB - iotabar * ζB) / ((h.N : ℝ) - iotabar * (h.M : ℝ))

theorem fieldLineLabel_def (h : Helicity) (iotabar θB ζB : ℝ) :
    fieldLineLabel h iotabar θB ζB =
      (θB - iotabar * ζB) / ((h.N : ℝ) - iotabar * (h.M : ℝ)) := by rfl

@[simp]
theorem fieldLineLabel_poloidal (N : ℤ) (iotabar θB ζB : ℝ) :
    fieldLineLabel ⟨0, N⟩ iotabar θB ζB = (θB - iotabar * ζB) / (N : ℝ) := by
  simp [fieldLineLabel]

/-- Along any magnetic field line in Boozer coordinates ($\Delta\theta_B = \iotabar \Delta\zeta_B$,
Section 2.4, line 305), the field line label $\alpha$ is invariant whenever
$N - \iotabar M \neq 0$. -/
theorem fieldLineLabel_invariant_along_fieldLine (h : Helicity) (iotabar θB ζB ΔζB : ℝ)
    (hdenom : (h.N : ℝ) - iotabar * (h.M : ℝ) ≠ 0) :
    fieldLineLabel h iotabar (θB + iotabar * ΔζB) (ζB + ΔζB) =
      fieldLineLabel h iotabar θB ζB := by
  rw [fieldLineLabel_def, fieldLineLabel_def]
  field_simp [hdenom]
  ring

/-- As a closed constant-$B$ contour of helicity `(M, N)` is followed once around the torus
($\Delta\theta_B = 2\pi N$ and $\Delta\zeta_B = 2\pi M$), the normalized field line label $\alpha$
increases by $2\pi$ whenever $N - \iotabar M \neq 0$ (Section 2, lines 108–116). -/
theorem fieldLineLabel_shift_closed_contour (h : Helicity) (iotabar θB ζB : ℝ)
    (hdenom : (h.N : ℝ) - iotabar * (h.M : ℝ) ≠ 0) :
    fieldLineLabel h iotabar (θB + 2 * π * (h.N : ℝ)) (ζB + 2 * π * (h.M : ℝ)) =
      fieldLineLabel h iotabar θB ζB + 2 * π := by
  rw [fieldLineLabel_def, fieldLineLabel_def]
  have hnum :
      θB + 2 * π * (h.N : ℝ) - iotabar * (ζB + 2 * π * (h.M : ℝ)) =
        (θB - iotabar * ζB) + 2 * π * ((h.N : ℝ) - iotabar * (h.M : ℝ)) := by
    ring
  rw [hnum, add_div, mul_div_cancel_right₀ _ hdenom]

/-- The bounce distance $\delta = \sqrt{\Delta\theta_B^2 + \Delta\zeta_B^2}$ in Boozer coordinates
$(\theta_B, \zeta_B)$ along a field line between consecutive points with equal magnetic field
strength (Section 2, line 110). -/
noncomputable def bounceDistance (ΔθB ΔζB : ℝ) : ℝ :=
  √(ΔθB ^ 2 + ΔζB ^ 2)

theorem bounceDistance_def (ΔθB ΔζB : ℝ) :
    bounceDistance ΔθB ΔζB = √(ΔθB ^ 2 + ΔζB ^ 2) := by rfl

@[simp]
theorem bounceDistance_nonneg (ΔθB ΔζB : ℝ) : 0 ≤ bounceDistance ΔθB ΔζB :=
  Real.sqrt_nonneg _

@[simp]
theorem bounceDistance_zero : bounceDistance 0 0 = 0 := by
  simp [bounceDistance]

@[simp]
theorem bounceDistance_neg (ΔθB ΔζB : ℝ) :
    bounceDistance (-ΔθB) (-ΔζB) = bounceDistance ΔθB ΔζB := by
  simp [bounceDistance]

/-- Along a straight magnetic field line in Boozer coordinates
($\Delta\theta_B = \iotabar \Delta\zeta_B$, Section 2.4, line 305), the bounce distance simplifies
to $\delta = \sqrt{1 + \iotabar^2} |\Delta\zeta_B|$. -/
theorem bounceDistance_along_fieldLine (iotabar ΔζB : ℝ) :
    bounceDistance (iotabar * ΔζB) ΔζB = √(1 + iotabar ^ 2) * |ΔζB| := by
  rw [bounceDistance_def]
  have h1 : (iotabar * ΔζB) ^ 2 + ΔζB ^ 2 = (1 + iotabar ^ 2) * ΔζB ^ 2 := by ring
  have hpos : 0 ≤ 1 + iotabar ^ 2 := by positivity
  rw [h1, Real.sqrt_mul hpos, Real.sqrt_sq_eq_abs]

/-! ## Section 2.1: Magnetic Well Parameterization and Mirror Ratio -/

/-- A single-well magnetic field strength profile $B(\rho, \eta)$ on a flux surface $\rho$ over the
computational domain $\eta \in [-\pi/2, \pi/2]$ (Section 2.1, Eqs. 2.2–2.3, lines 120–132):
1. $B(\rho, \eta)$ is an even function of $\eta$: $B(\rho, -\eta) = B(\rho, \eta)$;
2. $B(\rho, \eta)$ is monotonically increasing on $[0, \pi/2]$ from $B_{\min} = B(\rho, 0) > 0$ to
   $B_{\max} = B(\rho, \pi/2) = B(\rho, -\pi/2)$;
3. $B(\rho, \eta)$ is differentiable with vanishing derivative (`HasDerivAt _ 0`) at $\eta = 0$
   and $\eta = \pm\pi/2$ (Eq. 2.3). -/
structure IsMagneticWellShape (B : ℝ → ℝ → ℝ) (ρ : ℝ) : Prop where
  /-- Evenness in $\eta$: $B(\rho, -\eta) = B(\rho, \eta)$ (Section 2.1, line 132). -/
  even_eta : ∀ η : ℝ, B ρ (-η) = B ρ η
  /-- Monotonicity on $[0, \pi/2]$ (Section 2.1, line 128). -/
  monotoneOn_nonneg : MonotoneOn (B ρ) (Set.Icc 0 (π / 2))
  /-- Positive minimum magnetic field strength $B(\rho, 0) > 0$. -/
  pos_min : 0 < B ρ 0
  /-- Differentiability with vanishing derivative at the well minimum $\eta = 0$ (Eq. 2.3). -/
  hasDerivAt_zero : HasDerivAt (B ρ) 0 0
  /-- Differentiability with vanishing derivative at the right maximum $\eta = \pi/2$ (Eq. 2.3). -/
  hasDerivAt_half_pi : HasDerivAt (B ρ) 0 (π / 2)

/-- Evenness and vanishing derivative at $\eta = \pi/2$ automatically imply differentiability with
vanishing derivative at the left well maximum $\eta = -\pi/2$ (Eq. 2.3). -/
theorem IsMagneticWellShape.hasDerivAt_neg_half_pi {B : ℝ → ℝ → ℝ} {ρ : ℝ}
    (hB : IsMagneticWellShape B ρ) :
    HasDerivAt (B ρ) 0 (-(π / 2)) := by
  have hcomp : HasDerivAt (fun η => B ρ (-η)) (0 * (-1)) (-(π / 2)) := by
    have h1 : HasDerivAt (B ρ) 0 (-(-(π / 2))) := by
      simpa using hB.hasDerivAt_half_pi
    exact h1.comp (-(π / 2)) (hasDerivAt_neg (-(π / 2)))
  have hfun : (fun η => B ρ (-η)) = B ρ := funext hB.even_eta
  rw [hfun, zero_mul] at hcomp
  exact hcomp

/-- For any magnetic well profile $B(\rho, \eta)$, the field strength at $\eta = -\pi/2$ equals
the maximum field strength $B(\rho, \pi/2)$ (Section 2.1, line 127). -/
theorem IsMagneticWellShape.eval_neg_half_pi {B : ℝ → ℝ → ℝ} {ρ : ℝ}
    (hB : IsMagneticWellShape B ρ) :
    B ρ (-(π / 2)) = B ρ (π / 2) :=
  hB.even_eta (π / 2)

/-- For any magnetic well profile $B(\rho, \eta)$ and any $\eta \in [-\pi/2, \pi/2]$, the field
strength is bounded between $B_{\min} = B(\rho, 0)$ and $B_{\max} = B(\rho, \pi/2)$
(Section 2.1, lines 127–128). -/
theorem IsMagneticWellShape.bounds {B : ℝ → ℝ → ℝ} {ρ η : ℝ}
    (hB : IsMagneticWellShape B ρ) (hη : η ∈ Set.Icc (-(π / 2)) (π / 2)) :
    B ρ 0 ≤ B ρ η ∧ B ρ η ≤ B ρ (π / 2) := by
  have habs_nonneg : 0 ≤ |η| := abs_nonneg η
  have habs_le : |η| ≤ π / 2 := abs_le.mpr hη
  have hpi_nonneg : 0 ≤ π / 2 := by positivity
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := ⟨le_rfl, hpi_nonneg⟩
  have habs_mem : |η| ∈ Set.Icc 0 (π / 2) := ⟨habs_nonneg, habs_le⟩
  have hpi_mem : π / 2 ∈ Set.Icc 0 (π / 2) := ⟨hpi_nonneg, le_rfl⟩
  have h_eq : B ρ |η| = B ρ η := by
    rcases le_total 0 η with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, hB.even_eta]
  rw [← h_eq]
  exact ⟨hB.monotoneOn_nonneg h0_mem habs_mem habs_nonneg,
    hB.monotoneOn_nonneg habs_mem hpi_mem habs_le⟩

/-- Conjugate bounce points $+\eta$ and $-\eta$ have identical magnetic field strength
$B(\rho, -\eta) = B(\rho, \eta)$ (Section 2.4, line 306). -/
theorem IsMagneticWellShape.bounce_points_eq {B : ℝ → ℝ → ℝ} {ρ : ℝ}
    (hB : IsMagneticWellShape B ρ) (η : ℝ) :
    B ρ (-η) = B ρ η :=
  hB.even_eta η

/-- When a magnetic well profile $B(\rho, \eta)$ is strictly increasing on $[0, \pi/2]$, the
bounce points in $[-\pi/2, \pi/2]$ at level $B(\rho, \eta_0)$ ($\eta_0 \in [0, \pi/2]$) are
uniquely $\pm\eta_0$ (Section 2.4, line 306). -/
theorem IsMagneticWellShape.unique_bounce_points {B : ℝ → ℝ → ℝ} {ρ η₀ η : ℝ}
    (hB : IsMagneticWellShape B ρ) (hstrict : StrictMonoOn (B ρ) (Set.Icc 0 (π / 2)))
    (hη₀ : η₀ ∈ Set.Icc 0 (π / 2)) (hη : η ∈ Set.Icc (-(π / 2)) (π / 2)) :
    B ρ η = B ρ η₀ ↔ η = η₀ ∨ η = -η₀ := by
  constructor
  · intro heq
    have habs_mem : |η| ∈ Set.Icc 0 (π / 2) := ⟨abs_nonneg η, abs_le.mpr hη⟩
    have h_abs_eq : B ρ |η| = B ρ η := by
      rcases le_total 0 η with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, hB.even_eta]
    have habs : |η| = η₀ := hstrict.injOn habs_mem hη₀ (h_abs_eq.trans heq)
    exact eq_or_eq_neg_of_abs_eq habs
  · rintro (rfl | rfl)
    · rfl
    · exact hB.even_eta η₀

/-- Linearly spaced knot locations $\eta_j = \frac{j}{K} \frac{\pi}{2}$ in the half-domain
$[0, \pi/2]$ used to parameterize $B_{ij} = B(\rho_i, \eta_j)$ (Section 2.1, Eq. 2.4, line 138). -/
noncomputable def wellKnot (K j : ℕ) : ℝ :=
  ((j : ℝ) / (K : ℝ)) * (π / 2)

theorem wellKnot_def (K j : ℕ) :
    wellKnot K j = ((j : ℝ) / (K : ℝ)) * (π / 2) := by rfl

@[simp]
theorem wellKnot_zero (K : ℕ) : wellKnot K 0 = 0 := by
  simp [wellKnot]

@[simp]
theorem wellKnot_self {K : ℕ} (hK : K ≠ 0) : wellKnot K K = π / 2 := by
  rw [wellKnot_def]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  rw [div_self hK', one_mul]

/-- The knot locations $\eta_j$ are monotonically increasing in $j$ (Section 2.1, line 138). -/
theorem wellKnot_monotone (K : ℕ) : Monotone (wellKnot K) := by
  intro j₁ j₂ hj
  rw [wellKnot_def, wellKnot_def]
  have hpi : 0 ≤ π / 2 := by positivity
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hj' : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hj
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj' hK) hpi

/-- For $K \ge 1$ intervals and $0 \le j \le K$, the knot $\eta_j$ lies in $[0, \pi/2]$
(Section 2.1, line 138). -/
theorem wellKnot_mem_Icc {K j : ℕ} (hK : K ≠ 0) (hj : j ≤ K) :
    wellKnot K j ∈ Set.Icc 0 (π / 2) := by
  refine ⟨?_, ?_⟩
  · rw [← wellKnot_zero K]
    exact wellKnot_monotone K (Nat.zero_le j)
  · rw [← wellKnot_self hK]
    exact wellKnot_monotone K hj

/-- Even extension $B(\eta) = f(|\eta|)$ of a monotonic spline $f : [0, \pi/2] \to \mathbb{R}$
to $[-\pi/2, \pi/2]$ (Section 2.1, line 139: "$B$ at other locations on the flux surface $\rho_i$
are evaluated by monotonic spline interpolation at $\eta = |\eta|$ to ensure it is an even
function"). -/
def evenWellExtension (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  f |η|

theorem evenWellExtension_apply (f : ℝ → ℝ) (η : ℝ) :
    evenWellExtension f η = f |η| := by rfl

theorem evenWellExtension_neg (f : ℝ → ℝ) (η : ℝ) :
    evenWellExtension f (-η) = evenWellExtension f η := by
  simp [evenWellExtension]

theorem evenWellExtension_zero (f : ℝ → ℝ) :
    evenWellExtension f 0 = f 0 := by
  simp [evenWellExtension]

theorem evenWellExtension_of_nonneg (f : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    evenWellExtension f η = f η := by
  simp [evenWellExtension, abs_of_nonneg hη]

/-- The magnetic mirror ratio $\Delta = \frac{B_{\max} - B_{\min}}{B_{\max} + B_{\min}}$
(Section 3.1, Eq. 3.4, line 428). -/
noncomputable def mirrorRatio (Bmin Bmax : ℝ) : ℝ :=
  (Bmax - Bmin) / (Bmax + Bmin)

theorem mirrorRatio_def (Bmin Bmax : ℝ) :
    mirrorRatio Bmin Bmax = (Bmax - Bmin) / (Bmax + Bmin) := by rfl

theorem mirrorRatio_self {B : ℝ} (hB : 0 < B) : mirrorRatio B B = 0 := by
  have hsum : B + B ≠ 0 := by linarith
  rw [mirrorRatio_def, div_eq_iff hsum]
  ring

/-- For physical magnetic well bounds $0 < B_{\min} \le B_{\max}$, the mirror ratio satisfies
$0 \le \Delta < 1$ (Section 3.1, Eq. 3.4). -/
theorem mirrorRatio_bounds {Bmin Bmax : ℝ} (hpos : 0 < Bmin) (hle : Bmin ≤ Bmax) :
    0 ≤ mirrorRatio Bmin Bmax ∧ mirrorRatio Bmin Bmax < 1 := by
  rw [mirrorRatio_def]
  have hsum : 0 < Bmax + Bmin := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hle) (le_of_lt hsum), ?_⟩
  rw [div_lt_iff₀ hsum]
  linarith

/-- Concrete non-degenerate analytical magnetic well witness
$B(\rho, \eta) = 1 - \frac{1}{5} \cos(2\eta)$ qualitatively modeling Figure 2 (left panel),
taking values $4/5, 9/10, 11/10, 6/5$ at `wellKnot 3 j` ($\eta = 0, \pi/6, \pi/3, \pi/2$) with
mirror ratio $\Delta = 1/5$. -/
noncomputable def fig2MagneticWell (_ρ η : ℝ) : ℝ :=
  1 - (1 / 5 : ℝ) * Real.cos (2 * η)

theorem fig2MagneticWell_def (ρ η : ℝ) :
    fig2MagneticWell ρ η = 1 - (1 / 5 : ℝ) * Real.cos (2 * η) := by rfl

/-- The analytical magnetic well witness `fig2MagneticWell` (qualitatively modeling Figure 2,
left panel) is strictly increasing on $[0, \pi/2]$, satisfies all hypotheses of
`IsMagneticWellShape` (establishing non-vacuity on a genuine non-constant profile), takes the
values $4/5, 9/10, 11/10, 6/5$ at `wellKnot 3 j` ($\eta = 0, \pi/6, \pi/3, \pi/2$), and has
mirror ratio $\Delta = 1/5$. -/
theorem fig2MagneticWell_isMagneticWellShape (ρ : ℝ) :
    IsMagneticWellShape fig2MagneticWell ρ ∧
    StrictMonoOn (fig2MagneticWell ρ) (Set.Icc 0 (π / 2)) ∧
    fig2MagneticWell ρ (wellKnot 3 0) = 4 / 5 ∧
    fig2MagneticWell ρ (wellKnot 3 1) = 9 / 10 ∧
    fig2MagneticWell ρ (wellKnot 3 2) = 11 / 10 ∧
    fig2MagneticWell ρ (wellKnot 3 3) = 6 / 5 ∧
    mirrorRatio (fig2MagneticWell ρ 0) (fig2MagneticWell ρ (π / 2)) = 1 / 5 := by
  have hstrict : StrictMonoOn (fig2MagneticWell ρ) (Set.Icc 0 (π / 2)) := by
    intro a ha b hb hab
    rw [fig2MagneticWell_def, fig2MagneticWell_def]
    have h2a : 2 * a ∈ Set.Icc 0 π := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h2b : 2 * b ∈ Set.Icc 0 π := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hcos : Real.cos (2 * b) < Real.cos (2 * a) :=
      Real.strictAntiOn_cos h2a h2b (by linarith)
    linarith
  have hderiv : ∀ η : ℝ,
      HasDerivAt (fig2MagneticWell ρ) ((2 / 5 : ℝ) * Real.sin (2 * η)) η := by
    intro η
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 η := by
      simpa using (hasDerivAt_id η).const_mul (2 : ℝ)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-Real.sin (2 * η) * 2) η :=
      (Real.hasDerivAt_cos (2 * η)).comp η h2
    have hmul : HasDerivAt (fun t : ℝ => (1 / 5 : ℝ) * Real.cos (2 * t))
        ((1 / 5 : ℝ) * (-Real.sin (2 * η) * 2)) η := hcos.const_mul (1 / 5 : ℝ)
    have hsub : HasDerivAt (fun t : ℝ => 1 - (1 / 5 : ℝ) * Real.cos (2 * t))
        (0 - (1 / 5 : ℝ) * (-Real.sin (2 * η) * 2)) η := (hasDerivAt_const η (1 : ℝ)).sub hmul
    have hval : 0 - (1 / 5 : ℝ) * (-Real.sin (2 * η) * 2) = (2 / 5 : ℝ) * Real.sin (2 * η) := by
      ring
    rw [hval] at hsub
    exact hsub
  have hwell : IsMagneticWellShape fig2MagneticWell ρ :=
    { even_eta := fun η => by
        rw [fig2MagneticWell_def, fig2MagneticWell_def, mul_neg, Real.cos_neg]
      monotoneOn_nonneg := hstrict.monotoneOn
      pos_min := by
        rw [fig2MagneticWell_def]
        norm_num
      hasDerivAt_zero := by
        simpa using hderiv 0
      hasDerivAt_half_pi := by
        have harg : 2 * (π / 2) = π := by ring
        simpa [harg] using hderiv (π / 2) }
  have hk0 : fig2MagneticWell ρ (wellKnot 3 0) = 4 / 5 := by
    rw [fig2MagneticWell_def, wellKnot_zero]
    norm_num
  have hk1 : fig2MagneticWell ρ (wellKnot 3 1) = 9 / 10 := by
    rw [fig2MagneticWell_def, wellKnot_def]
    have harg : 2 * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) * (π / 2)) = π / 3 := by push_cast; ring
    rw [harg, Real.cos_pi_div_three]
    norm_num
  have hk2 : fig2MagneticWell ρ (wellKnot 3 2) = 11 / 10 := by
    rw [fig2MagneticWell_def, wellKnot_def]
    have harg : 2 * (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) * (π / 2)) = π - π / 3 := by push_cast; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hk3 : fig2MagneticWell ρ (wellKnot 3 3) = 6 / 5 := by
    rw [fig2MagneticWell_def, wellKnot_self (by decide : (3 : ℕ) ≠ 0)]
    have harg : 2 * (π / 2) = π := by ring
    rw [harg, Real.cos_pi]
    norm_num
  have hmir : mirrorRatio (fig2MagneticWell ρ 0) (fig2MagneticWell ρ (π / 2)) = 1 / 5 := by
    rw [mirrorRatio_def, fig2MagneticWell_def, fig2MagneticWell_def]
    have harg : 2 * (π / 2) = π := by ring
    rw [harg, Real.cos_pi]
    norm_num
  exact ⟨hwell, hstrict, hk0, hk1, hk2, hk3, hmir⟩

/-! ## Section 2.2: Boozer and Computational Coordinate Transformation $h$ -/

/-- The helicity coordinate $h(\theta_B, \zeta_B)$ in Boozer coordinates (Section 2.2, Eq. 2.6,
lines 153–158):
$$h(\theta_B, \zeta_B) = \begin{cases} N \zeta_B & \text{for } M = 0 \\
-\theta_B + \frac{N}{M} \zeta_B & \text{for } M \neq 0. \end{cases}$$ -/
noncomputable def boozerHelicityCoord (h : Helicity) (θB ζB : ℝ) : ℝ :=
  if h.M = 0 then (h.N : ℝ) * ζB else -θB + ((h.N : ℝ) / (h.M : ℝ)) * ζB

theorem boozerHelicityCoord_def (h : Helicity) (θB ζB : ℝ) :
    boozerHelicityCoord h θB ζB =
      if h.M = 0 then (h.N : ℝ) * ζB else -θB + ((h.N : ℝ) / (h.M : ℝ)) * ζB := by rfl

@[simp]
theorem boozerHelicityCoord_of_M_eq_zero {h : Helicity} (hM : h.M = 0) (θB ζB : ℝ) :
    boozerHelicityCoord h θB ζB = (h.N : ℝ) * ζB := by
  simp [boozerHelicityCoord, hM]

@[simp]
theorem boozerHelicityCoord_of_M_ne_zero {h : Helicity} (hM : h.M ≠ 0) (θB ζB : ℝ) :
    boozerHelicityCoord h θB ζB = -θB + ((h.N : ℝ) / (h.M : ℝ)) * ζB := by
  simp [boozerHelicityCoord, hM]

/-- A magnetic field magnitude $B(\rho, \theta_B, \zeta_B)$ in Boozer coordinates is axisymmetric
if it is independent of the toroidal angle $\zeta_B$ (Section 1, lines 47, 60–61; Figure 1). -/
@[expose] def IsAxisymmetricField (B : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ρ θB ζ₁ ζ₂ : ℝ, B ρ θB ζ₁ = B ρ θB ζ₂

theorem isAxisymmetricField_iff (B : ℝ → ℝ → ℝ → ℝ) :
    IsAxisymmetricField B ↔ ∀ ρ θB ζ₁ ζ₂ : ℝ, B ρ θB ζ₁ = B ρ θB ζ₂ :=
  Iff.rfl

/-- A magnetic field magnitude $B(\rho, \theta_B, \zeta_B)$ in Boozer coordinates is quasi-symmetric
of helicity `(M, N)` if $B$ depends on the Boozer angles $(\theta_B, \zeta_B)$ solely through the
straight-contour helicity coordinate $h(\theta_B, \zeta_B)$ (Section 1, lines 59–61; Section 2.2,
line 161: "in the limit of quasi-symmetry $B = B(h)$"). -/
@[expose] def IsQuasiSymmetricField (h : Helicity) (B : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ Bhat : ℝ → ℝ → ℝ, ∀ ρ θB ζB : ℝ, B ρ θB ζB = Bhat ρ (boozerHelicityCoord h θB ζB)

theorem isQuasiSymmetricField_iff (h : Helicity) (B : ℝ → ℝ → ℝ → ℝ) :
    IsQuasiSymmetricField h B ↔
      ∃ Bhat : ℝ → ℝ → ℝ, ∀ ρ θB ζB : ℝ, B ρ θB ζB = Bhat ρ (boozerHelicityCoord h θB ζB) :=
  Iff.rfl

/-- Every axisymmetric magnetic field is quasi-axisymmetric (quasi-symmetric with toroidal helicity
$M \neq 0, N = 0$), establishing the inner inclusion Axisymmetry $\subset$ QA of Figure 1
(Section 1, lines 59–61). -/
theorem IsAxisymmetricField.isQuasiSymmetric_toroidal {B : ℝ → ℝ → ℝ → ℝ}
    (hax : IsAxisymmetricField B) {h : Helicity} (ht : h.IsToroidal) :
    IsQuasiSymmetricField h B := by
  rw [Helicity.isToroidal_iff] at ht
  refine ⟨fun ρ hval => B ρ (-hval) 0, fun ρ θB ζB => ?_⟩
  rw [boozerHelicityCoord_of_M_ne_zero ht.1, ht.2]
  simp only [Int.cast_zero, zero_div, zero_mul, add_zero, neg_neg]
  exact hax ρ θB ζB 0

/-- Any magnetic field strength $B_0(\rho, \theta_B)$ independent of the toroidal angle $\zeta_B$
satisfies `IsAxisymmetricField`. -/
theorem isAxisymmetricField_of_toroidal_indep (B₀ : ℝ → ℝ → ℝ) :
    IsAxisymmetricField (fun ρ θB _ => B₀ ρ θB) :=
  (isAxisymmetricField_iff _).mpr fun _ _ _ _ => rfl

/-- Unconditional non-degenerate witness for `IsAxisymmetricField` and `IsQuasiSymmetricField`:
extending `fig2MagneticWell` independently of $\zeta_B$ yields an axisymmetric field that is
quasi-axisymmetric for toroidal helicity `(1, 0)`. -/
theorem fig2MagneticWell_isAxisymmetric_and_quasiAxisymmetric :
    IsAxisymmetricField (fun ρ θB _ => fig2MagneticWell ρ θB) ∧
      IsQuasiSymmetricField ⟨1, 0⟩ (fun ρ θB _ => fig2MagneticWell ρ θB) :=
  ⟨isAxisymmetricField_of_toroidal_indep fig2MagneticWell,
    (isAxisymmetricField_of_toroidal_indep fig2MagneticWell).isQuasiSymmetric_toroidal
      ⟨by decide, rfl⟩⟩

/-- The radial basis function $T_l(2\rho - 1)$ on flux surface label $\rho \in [0, 1]$, where
$T_l$ is the Chebyshev polynomial of the first kind from `Mathlib.RingTheory.Polynomial.Chebyshev`
satisfying $T_l(\cos y) = \cos(l y)$ (Section 2.2, Eq. 2.7, lines 165–167). -/
noncomputable def chebyshevRadialBasis (l : ℕ) (ρ : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ l).eval (2 * ρ - 1)

theorem chebyshevRadialBasis_def (l : ℕ) (ρ : ℝ) :
    chebyshevRadialBasis l ρ = (Polynomial.Chebyshev.T ℝ l).eval (2 * ρ - 1) := by rfl

@[simp]
theorem chebyshevRadialBasis_zero (ρ : ℝ) : chebyshevRadialBasis 0 ρ = 1 := by
  simp [chebyshevRadialBasis]

@[simp]
theorem chebyshevRadialBasis_one (ρ : ℝ) : chebyshevRadialBasis 1 ρ = 2 * ρ - 1 := by
  simp [chebyshevRadialBasis]

/-- Trigonometric characterization $T_l(2\rho - 1) = \cos(l y)$ of the radial Chebyshev basis
when $2\rho - 1 = \cos y$, i.e., $\rho = (\cos y + 1) / 2$ (Section 2.2, line 167). -/
theorem chebyshevRadialBasis_eval_cos (l : ℕ) (y : ℝ) :
    chebyshevRadialBasis l ((Real.cos y + 1) / 2) = Real.cos ((l : ℝ) * y) := by
  rw [chebyshevRadialBasis_def]
  have harg : 2 * ((Real.cos y + 1) / 2) - 1 = Real.cos y := by ring
  rw [harg]
  simp

/-- On the physical flux-surface domain $\rho \in [0, 1]$, every radial Chebyshev basis function
satisfies $|T_l(2\rho - 1)| \le 1$. -/
theorem chebyshevRadialBasis_abs_le_one (l : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    |chebyshevRadialBasis l ρ| ≤ 1 := by
  have hy1 : -1 ≤ 2 * ρ - 1 := by linarith [hρ.1]
  have hy2 : 2 * ρ - 1 ≤ 1 := by linarith [hρ.2]
  have hcos : Real.cos (Real.arccos (2 * ρ - 1)) = 2 * ρ - 1 := Real.cos_arccos hy1 hy2
  rw [chebyshevRadialBasis_def, ← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- The Fourier basis function $F_k(y)$ (Section 2.2, Eq. 2.8, lines 168–174):
$$F_k(y) = \begin{cases} \cos(|k| y) & \text{for } k \ge 0 \\
\sin(|k| y) & \text{for } k < 0. \end{cases}$$ -/
noncomputable def fourierMode (k : ℤ) (y : ℝ) : ℝ :=
  if 0 ≤ k then Real.cos (|(k : ℝ)| * y) else Real.sin (|(k : ℝ)| * y)

theorem fourierMode_def (k : ℤ) (y : ℝ) :
    fourierMode k y =
      if 0 ≤ k then Real.cos (|(k : ℝ)| * y) else Real.sin (|(k : ℝ)| * y) := by rfl

@[simp]
theorem fourierMode_of_nonneg {k : ℤ} (hk : 0 ≤ k) (y : ℝ) :
    fourierMode k y = Real.cos ((k : ℝ) * y) := by
  rw [fourierMode_def]
  have hkR : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  simp [hk, abs_of_nonneg hkR]

theorem fourierMode_natCast (m : ℕ) (y : ℝ) :
    fourierMode (m : ℤ) y = Real.cos ((m : ℝ) * y) := by
  simp [fourierMode]

@[simp]
theorem fourierMode_of_neg {k : ℤ} (hk : k < 0) (y : ℝ) :
    fourierMode k y = Real.sin (-(k : ℝ) * y) := by
  rw [fourierMode_def]
  have hnot : ¬ (0 ≤ k) := not_le.mpr hk
  have hkR : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk
  simp [hnot, abs_of_neg hkR]

theorem fourierMode_zero (y : ℝ) : fourierMode 0 y = 1 := by
  simp [fourierMode]

/-- Every Fourier basis function satisfies $|F_k(y)| \le 1$. -/
theorem fourierMode_abs_le_one (k : ℤ) (y : ℝ) : |fourierMode k y| ≤ 1 := by
  rw [fourierMode_def]
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- For every non-negative mode index $m \ge 0$, $F_m(\eta) = \cos(m\eta)$ is an even function of
$\eta$: $F_m(-\eta) = F_m(\eta)$ (Section 2.4, line 316). -/
theorem fourierMode_natCast_neg (m : ℕ) (η : ℝ) :
    fourierMode (m : ℤ) (-η) = fourierMode (m : ℤ) η := by
  simp only [fourierMode_natCast, mul_neg, Real.cos_neg]

private theorem cos_nat_mul_pi_and_sin_nat_mul_pi (k : ℕ) :
    Real.cos ((k : ℝ) * π) = (-1 : ℝ) ^ k ∧ Real.sin ((k : ℝ) * π) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℝ) * π = (k : ℝ) * π + π := by
      push_cast
      ring
    rw [harg, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, ih.1, ih.2]
    constructor <;> ring

/-- Every Fourier mode $F_k$ is $2\pi$-periodic: $F_k(y + 2\pi) = F_k(y)$. -/
theorem fourierMode_add_two_pi (k : ℤ) (y : ℝ) :
    fourierMode k (y + 2 * π) = fourierMode k y := by
  have hper_cos : ∀ m : ℕ, Real.cos ((m : ℝ) * (y + 2 * π)) = Real.cos ((m : ℝ) * y) := by
    intro m
    have harg : (m : ℝ) * (y + 2 * π) = (m : ℝ) * y + ((2 * m : ℕ) : ℝ) * π := by
      push_cast; ring
    have hcs := cos_nat_mul_pi_and_sin_nat_mul_pi (2 * m)
    rw [harg, Real.cos_add, hcs.1, hcs.2]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow]
    ring
  have hper_sin : ∀ m : ℕ, Real.sin ((m : ℝ) * (y + 2 * π)) = Real.sin ((m : ℝ) * y) := by
    intro m
    have harg : (m : ℝ) * (y + 2 * π) = (m : ℝ) * y + ((2 * m : ℕ) : ℝ) * π := by
      push_cast; ring
    have hcs := cos_nat_mul_pi_and_sin_nat_mul_pi (2 * m)
    rw [harg, Real.sin_add, hcs.1, hcs.2]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow]
    ring
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    simpa [fourierMode_natCast] using hper_cos k
  · have hneg : 0 ≤ -k := by omega
    lift -k to ℕ using hneg with m hm
    have hk_eq : (-(k : ℝ)) = (m : ℝ) := by exact_mod_cast hm.symm
    rw [fourierMode_of_neg hk, fourierMode_of_neg hk, hk_eq]
    exact hper_sin m

/-- Value of the even Fourier mode $F_{2k}(\pm\pi/2) = \cos(k\pi) = (-1)^k$ at the boundary
$\eta = \pm\pi/2$ (Section 2.2, Eq. 2.9, lines 179–185). -/
theorem fourierMode_two_mul_half_pi (k : ℕ) :
    fourierMode ((2 * k : ℕ) : ℤ) (π / 2) = (-1 : ℝ) ^ k := by
  rw [fourierMode_natCast]
  have harg : ((2 * k : ℕ) : ℝ) * (π / 2) = (k : ℝ) * π := by
    push_cast
    ring
  rw [harg, (cos_nat_mul_pi_and_sin_nat_mul_pi k).1]

/-- Value of the odd Fourier mode $F_{2k+1}(\pm\pi/2) = \cos((2k+1)\pi/2) = 0$ at the boundary
$\eta = \pm\pi/2$ (Section 2.2, Eq. 2.9, lines 179–185). -/
theorem fourierMode_two_mul_add_one_half_pi (k : ℕ) :
    fourierMode ((2 * k + 1 : ℕ) : ℤ) (π / 2) = 0 := by
  rw [fourierMode_natCast]
  have harg : ((2 * k + 1 : ℕ) : ℝ) * (π / 2) = (k : ℝ) * π + π / 2 := by
    push_cast
    ring
  rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    (cos_nat_mul_pi_and_sin_nat_mul_pi k).2]
  ring

/-- Resolution parameters `(L_ρ, M_η, N_α, N_FP)` for the computational coordinate expansion
$h(\rho, \eta, \alpha)$ in Eq. (2.7) (Section 2.2, lines 165–167). -/
structure CompResolution where
  /-- Maximum Chebyshev radial degree $L_\rho$. -/
  Lρ : ℕ
  /-- Maximum $\eta$-Fourier degree $M_\eta$. -/
  Mη : ℕ
  /-- Maximum $\alpha$-Fourier harmonic $N_\alpha$. -/
  Nα : ℕ
  /-- Number of toroidal field periods $N_{\mathrm{FP}}$. -/
  NFP : ℕ
  deriving DecidableEq, Repr

/-- The computational coordinate transformation $h(\rho, \eta, \alpha)$ (Section 2.2, Eq. 2.7,
line 165):
$$h(\rho, \eta, \alpha) = 2\eta + \pi + \sum_{l=0}^{L_\rho} \sum_{m=0}^{M_\eta}
  \sum_{n=-N_\alpha}^{N_\alpha} x_{lmn} T_l(2\rho - 1) F_m(\eta) F_{n N_{\mathrm{FP}}}(\alpha).$$ -/
noncomputable def compHelicityCoord (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ)
    (ρ η α : ℝ) : ℝ :=
  2 * η + π +
    ∑ l ∈ Finset.Iic res.Lρ,
      ∑ m ∈ Finset.Iic res.Mη,
        ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
          x l m n * chebyshevRadialBasis l ρ * fourierMode (m : ℤ) η *
            fourierMode (n * (res.NFP : ℤ)) α

theorem compHelicityCoord_def (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    compHelicityCoord res x ρ η α =
      2 * η + π +
        ∑ l ∈ Finset.Iic res.Lρ,
          ∑ m ∈ Finset.Iic res.Mη,
            ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
              x l m n * chebyshevRadialBasis l ρ * fourierMode (m : ℤ) η *
                fourierMode (n * (res.NFP : ℤ)) α := by rfl

/-- The linear boundary constraint on even $\eta$-Fourier modes (Section 2.2, Eq. 2.9, line 183):
$$\sum_{m=0,2,4,\dots}^{M_\eta} (-1)^{m/2} x_{lmn} = 0$$
for every radial index $l \in [0, L_\rho]$ and field-line harmonic $n \in [-N_\alpha, N_\alpha]$. -/
def EvenModeBoundaryConstraint (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) : Prop :=
  ∀ l ∈ Finset.Iic res.Lρ,
    ∀ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
      ∑ m ∈ (Finset.Iic res.Mη).filter Even, (-1 : ℝ) ^ (m / 2) * x l m n = 0

theorem evenModeBoundaryConstraint_iff (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) :
    EvenModeBoundaryConstraint res x ↔
      ∀ l ∈ Finset.Iic res.Lρ,
        ∀ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
          ∑ m ∈ (Finset.Iic res.Mη).filter Even, (-1 : ℝ) ^ (m / 2) * x l m n = 0 := by rfl

end

end Papers.arxiv_2305_08026
