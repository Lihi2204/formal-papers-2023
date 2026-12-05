module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Shavit, Oliver Bühler, Jalal Shatah,
   "The role of sign indefinite invariants in shaping turbulent cascades", arXiv:2311.04183
   (v1), https://arxiv.org/abs/2311.04183, DOI: https://doi.org/10.1103/PhysRevLett.133.014001.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_04183.BoussinesqHamiltonian
public import Papers.arxiv_2311_04183.ModalInteraction
public import Papers.arxiv_2311_04183.TurbulentCascades
public import Papers.arxiv_2311_04183.WaveModeExpansion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Rotating-Stratified `f`-Plane Two-Dimensional Boussinesq System

Formalizes the rotating-stratified extension in `main.tex` (lines 450–480):
1. **`3 × 3` linear Coriolis-buoyancy dynamics & PDE energy conservation**
   (`main.tex` lines 450–467): state vector `φ = (ψ, v₂, η)`, inertia operator
   `D = diag(-Δ, 1, N²)`, linear operator
   `N² [[0, 0, 1], [0, 0, 0], [1, 0, 0]] ∂_x + f [[0, 1, 0], [1, 0, 0], [0, 0, 0]] ∂_z`,
   and exact conservation of `E = ∫ (-ψ Δψ + v₂² + N² η²)` along smooth periodic solutions.
2. **Three-branch dispersion relation & linear eigenmodes** (`main.tex` lines 469–470):
   `ω_{(σ, k)}` for `σ ∈ {0, +1, -1}` (`σ = 0` balanced/shear branch plus `σ = ±1`
   inertia-gravity branches), equivalence with `σ N cos θ_k √(1 + f² N⁻² tan² θ_k)` for all
   `k_x ≠ 0`, exact reduction to `boussinesqDispersion` at `f = 0`, oddness
   `ω_{(σ, -k)} = -ω_{(σ, k)}`, degree-`0` homogeneity (`w_ω = 0`), `3 × 3` eigenproblem
   `-i ω D_k e = L_{ik} e`, and `D`-orthonormality.
3. **Three-wave interaction vertex `V_α^{βγ}` & conservation laws** (`main.tex` lines 473–478):
   derivation from the `3 × 3` Fourier Poisson nonlinearity, triad energy conservation for all
   `(N, f)`, horizontal pseudomomentum conservation in the non-rotating limit `f = 0`, vertical
   pseudomomentum conservation in the unstratified inertial limit `N = 0`, degree-`1` vertex
   homogeneity (`w_V = 1`), invariance of the radial energy cascade exponent `w_E^F = 3`, and
   counterexample `rotatingBoussinesqVertexPrinted_pm_counterexample` to the sign/prefactor
   misprint in `main.tex` lines 473–475.

## Main declarations
- `Papers.arxiv_2311_04183.RotatingBoussinesqState`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqInertiaOp`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqLinearOp`,
  `Papers.arxiv_2311_04183.IsRotatingBoussinesqSolution`,
  `Papers.arxiv_2311_04183.rotating_boussinesq_energy_conserved`: `f`-plane `3 × 3` system.
- `Papers.arxiv_2311_04183.RotatingWaveBranch`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqDispersion`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqDispersion_eq_tan_form`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqDispersion_at_zero_f`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqDispersion_charPoly`: three-branch dispersion.
- `Papers.arxiv_2311_04183.rotatingBoussinesqEigenvector`,
  `Papers.arxiv_2311_04183.rotatingBoussinesq_linear_eigenproblem`,
  `Papers.arxiv_2311_04183.rotatingBoussinesq_eigenvector_orthonormal`: `3 × 3` eigenmodes.
- `Papers.arxiv_2311_04183.rotatingBoussinesqVertex`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqModalInteraction_eq_vertex`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqVertex_triad_energy_conserved`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqVertex_triad_horizontal_pm_at_zero_f`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqVertex_triad_vertical_pm_at_zero_N`,
  `Papers.arxiv_2311_04183.rotating_boussinesq_energy_exponent`,
  `Papers.arxiv_2311_04183.rotatingBoussinesqVertexPrinted_pm_counterexample`: vertex and erratum.

## Source correspondence
- `main.tex` (`arXiv:2311.04183v1`), lines 450–480:
  `f`-plane rotating Boussinesq linear operator, dispersion relation, and interaction vertex.

## Formalization Notes
- Lines 473–475: the printed formula for `V_α^{βγ}` writes `+ f² s_α^z (s_γ^z - s_β^z) +
  N² s_α^x (s_γ^x - s_β^x)` with prefactor `1 / (2 √8)` instead of `- f² s_α^z (s_γ^z - s_β^z)
  - N² s_α^x (s_γ^x - s_β^x)` with prefactor `1 / √8`; at `f = 0` this violates horizontal
  pseudomomentum conservation (`rotatingBoussinesqVertexPrinted_pm_counterexample`) and fails
  to reduce to `boussinesqVertex` (`rotatingBoussinesqVertex_eq_boussinesqVertex`).
-/

public section

namespace Papers.arxiv_2311_04183

open MeasureTheory Complex

/-! ### 1. `3 × 3` rotating-stratified `f`-plane Boussinesq PDE (`main.tex` lines 450–467) -/

/-- Three-component state vector `φ = (ψ, v₂, η)` for the rotating-stratified `f`-plane 2D
Boussinesq system (`main.tex` line 464). -/
structure RotatingBoussinesqState where
  /-- Stream function `ψ` in the `xz`-plane. -/
  psi : ℝ × ℝ → ℝ
  /-- Out-of-plane (`y`-direction) velocity component `v₂`. -/
  v2 : ℝ × ℝ → ℝ
  /-- Vertical buoyancy displacement `η`. -/
  eta : ℝ × ℝ → ℝ

/-- Diagonal Hermitian inertia operator `D = diag(-Δ, 1, N²)` on `φ = (ψ, v₂, η)`
(`main.tex` line 465). -/
noncomputable def rotatingBoussinesqInertiaOp (N : ℝ) (φ : RotatingBoussinesqState) :
    RotatingBoussinesqState where
  psi p := -laplacian2D φ.psi p
  v2 p := φ.v2 p
  eta p := N ^ 2 * φ.eta p

/-- Linear `3 × 3` Coriolis-buoyancy differential operator (`main.tex` lines 456–462):
`N² [[0, 0, 1], [0, 0, 0], [1, 0, 0]] ∂_x + f [[0, 1, 0], [1, 0, 0], [0, 0, 0]] ∂_z`. -/
noncomputable def rotatingBoussinesqLinearOp (N f : ℝ) (φ : RotatingBoussinesqState) :
    RotatingBoussinesqState where
  psi p := N ^ 2 * partialX φ.eta p + f * partialZ φ.v2 p
  v2 p := f * partialZ φ.psi p
  eta p := N ^ 2 * partialX φ.psi p

/-- Rotating-stratified `f`-plane 2D Boussinesq PDE (`main.tex` lines 450–467):
`Δ ψ_t + {ψ, Δ ψ} = -N² η_x - f (v₂)_z`, `(v₂)_t + {ψ, v₂} = f ψ_z`, and
`η_t + {ψ, η} = ψ_x` (so that the linear part is `∂_t (D φ) = L φ`). -/
def IsRotatingBoussinesqSolution (N f : ℝ) (ψ_t v2_t η_t : ℝ × ℝ → ℝ)
    (φ : RotatingBoussinesqState) : Prop :=
  (∀ p, laplacian2D ψ_t p + poissonBracket φ.psi (laplacian2D φ.psi) p =
    -N ^ 2 * partialX φ.eta p - f * partialZ φ.v2 p) ∧
  (∀ p, v2_t p + poissonBracket φ.psi φ.v2 p = f * partialZ φ.psi p) ∧
  (∀ p, η_t p + poissonBracket φ.psi φ.eta p = partialX φ.psi p)

/-- Rotating-stratified total energy `E = ∫_{[0, L]²} (-ψ Δψ + v₂² + N² η²)`
(`main.tex` line 467). -/
noncomputable def rotatingBoussinesqEnergy {L : ℝ} (N : ℝ) (ψ v2 η : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
    (-ψ (x, z) * laplacian2D ψ (x, z) + v2 (x, z) ^ 2 + N ^ 2 * η (x, z) ^ 2)

/-- Instantaneous conservation of total rotating-stratified energy
`E = ∫ (-ψ Δψ + v₂² + N² η²)` (`main.tex` lines 467, 478) along smooth periodic solutions:
`∫ (-ψ Δ ψ_t + v₂ (v₂)_t + N² η η_t) = 0`. -/
theorem rotating_boussinesq_energy_conserved {L : ℝ} (N f : ℝ)
    (ψ v2 η ψ_t v2_t η_t : PeriodicScalar2D L)
    (hsol : IsRotatingBoussinesqSolution N f ψ_t.val v2_t.val η_t.val ⟨ψ.val, v2.val, η.val⟩) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z) +
        v2.val (x, z) * v2_t.val (x, z) +
        N ^ 2 * η.val (x, z) * η_t.val (x, z))) = 0 := by
  unfold IsRotatingBoussinesqSolution at hsol
  rcases hsol with ⟨h1, h2, h3⟩
  have hlap_fun : ψ.laplacian.val = laplacian2D ψ.val := funext ψ.laplacian_apply
  let A := ψ.mul (ψ.bracket ψ.laplacian)
  let B1 := ψ.mul η.dx
  let B2 := η.mul ψ.dx
  let C := η.mul (ψ.bracket η)
  let F1 := ψ.mul v2.dz
  let F2 := v2.mul ψ.dz
  let G := v2.mul (ψ.bracket v2)
  let P1 : PeriodicScalar2D L :=
    ⟨fun p ↦ A.val p + N ^ 2 * (B1.val p + B2.val p) - N ^ 2 * C.val p,
      ContDiff.sub
        (ContDiff.add A.smooth (ContDiff.mul contDiff_const (ContDiff.add B1.smooth B2.smooth)))
        (ContDiff.mul contDiff_const C.smooth),
      fun x z ↦ by
        rw [A.periodicX x z, B1.periodicX x z, B2.periodicX x z, C.periodicX x z],
      fun x z ↦ by
        rw [A.periodicZ x z, B1.periodicZ x z, B2.periodicZ x z, C.periodicZ x z]⟩
  let P2 : PeriodicScalar2D L :=
    ⟨fun p ↦ f * (F1.val p + F2.val p) - G.val p,
      ContDiff.sub (ContDiff.mul contDiff_const (ContDiff.add F1.smooth F2.smooth)) G.smooth,
      fun x z ↦ by
        rw [F1.periodicX x z, F2.periodicX x z, G.periodicX x z],
      fun x z ↦ by
        rw [F1.periodicZ x z, F2.periodicZ x z, G.periodicZ x z]⟩
  let W : PeriodicScalar2D L :=
    ⟨fun p ↦ P1.val p + P2.val p,
      ContDiff.add P1.smooth P2.smooth,
      fun x z ↦ congrArg₂ (· + ·) (P1.periodicX x z) (P2.periodicX x z),
      fun x z ↦ congrArg₂ (· + ·) (P1.periodicZ x z) (P2.periodicZ x z)⟩
  have hpoint : ∀ p : ℝ × ℝ,
      -ψ.val p * laplacian2D ψ_t.val p + v2.val p * v2_t.val p + N ^ 2 * η.val p * η_t.val p =
        W.val p := by
    intro p
    have hp1 := h1 p
    have hp2 := h2 p
    have hp3 := h3 p
    dsimp only at hp1 hp2 hp3
    have hlap_eq : laplacian2D ψ_t.val p =
        -N ^ 2 * partialX η.val p - f * partialZ v2.val p -
        poissonBracket ψ.val (laplacian2D ψ.val) p := by linarith
    have hv2_eq : v2_t.val p = f * partialZ ψ.val p - poissonBracket ψ.val v2.val p := by linarith
    have heta_eq : η_t.val p = partialX ψ.val p - poissonBracket ψ.val η.val p := by linarith
    rw [hlap_eq, hv2_eq, heta_eq]
    dsimp only [W, P1, P2, A, B1, B2, C, F1, F2, G]
    simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply,
      PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply, hlap_fun]
    ring
  have hA0 : A.boxIntegral = 0 := by
    have hskew := ψ.poisson_skew_integral ψ ψ.laplacian
    have hself0 : (ψ.laplacian.mul (ψ.bracket ψ)).boxIntegral = 0 := by
      rw [PeriodicScalar2D.boxIntegral_def]
      simp [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply, poissonBracket_self]
    linarith
  have hB0 : B1.boxIntegral + B2.boxIntegral = 0 := by
    have hibp := ψ.boxIntegral_ibp_x η
    have hcomm : (ψ.dx.mul η).boxIntegral = B2.boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [B2, mul_comm]
    linarith
  have hC0 : C.boxIntegral = 0 := by
    have hskew := η.poisson_skew_integral ψ η
    linarith
  have hF0 : F1.boxIntegral + F2.boxIntegral = 0 := by
    have hibp := ψ.boxIntegral_ibp_z v2
    have hcomm : (ψ.dz.mul v2).boxIntegral = F2.boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [F2, mul_comm]
    linarith
  have hG0 : G.boxIntegral = 0 := by
    have hskew := v2.poisson_skew_integral ψ v2
    linarith
  have hP1 : P1.boxIntegral =
      A.boxIntegral + N ^ 2 * (B1.boxIntegral + B2.boxIntegral) - N ^ 2 * C.boxIntegral := by
    have smB : ContDiff ℝ ⊤ (fun p ↦ N ^ 2 * (B1.val p + B2.val p)) :=
      ContDiff.mul contDiff_const (ContDiff.add B1.smooth B2.smooth)
    have smC : ContDiff ℝ ⊤ (fun p ↦ N ^ 2 * C.val p) := ContDiff.mul contDiff_const C.smooth
    have hB : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * (B1.val (x, z) + B2.val (x, z))) =
        N ^ 2 * (B1.boxIntegral + B2.boxIntegral) := by
      rw [← B1.boxIntegral_add B2, PeriodicScalar2D.boxIntegral_def]
      simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
    have hC : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, N ^ 2 * C.val (x, z)) =
        N ^ 2 * C.boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def]
      simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
    rw [PeriodicScalar2D.boxIntegral_def]
    dsimp only [P1]
    have hin : ∀ x, (∫ z in (0 : ℝ)..L,
        (A.val (x, z) + N ^ 2 * (B1.val (x, z) + B2.val (x, z)) - N ^ 2 * C.val (x, z))) =
        (∫ z in (0 : ℝ)..L, A.val (x, z)) +
        (∫ z in (0 : ℝ)..L, N ^ 2 * (B1.val (x, z) + B2.val (x, z))) -
        (∫ z in (0 : ℝ)..L, N ^ 2 * C.val (x, z)) := by
      intro x
      have i1 : IntervalIntegrable (fun z ↦ A.val (x, z)) volume 0 L :=
        (A.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      have i2 : IntervalIntegrable (fun z ↦ N ^ 2 * (B1.val (x, z) + B2.val (x, z))) volume 0 L :=
        (smB.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      have i3 : IntervalIntegrable (fun z ↦ N ^ 2 * C.val (x, z)) volume 0 L :=
        (smC.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    simp_rw [hin]
    have o1 := continuous_box_outer_intervalIntegrable A.smooth.continuous L
    have o2 := continuous_box_outer_intervalIntegrable smB.continuous L
    have o3 := continuous_box_outer_intervalIntegrable smC.continuous L
    rw [intervalIntegral.integral_sub (o1.add o2) o3, intervalIntegral.integral_add o1 o2,
      hB, hC, ← PeriodicScalar2D.boxIntegral_def]
  have hP2 : P2.boxIntegral = f * (F1.boxIntegral + F2.boxIntegral) - G.boxIntegral := by
    have smF : ContDiff ℝ ⊤ (fun p ↦ f * (F1.val p + F2.val p)) :=
      ContDiff.mul contDiff_const (ContDiff.add F1.smooth F2.smooth)
    have hF : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, f * (F1.val (x, z) + F2.val (x, z))) =
        f * (F1.boxIntegral + F2.boxIntegral) := by
      rw [← F1.boxIntegral_add F2, PeriodicScalar2D.boxIntegral_def]
      simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
    rw [PeriodicScalar2D.boxIntegral_def]
    dsimp only [P2]
    have hin : ∀ x, (∫ z in (0 : ℝ)..L, (f * (F1.val (x, z) + F2.val (x, z)) - G.val (x, z))) =
        (∫ z in (0 : ℝ)..L, f * (F1.val (x, z) + F2.val (x, z))) -
        (∫ z in (0 : ℝ)..L, G.val (x, z)) := by
      intro x
      have i1 : IntervalIntegrable (fun z ↦ f * (F1.val (x, z) + F2.val (x, z))) volume 0 L :=
        (smF.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      have i2 : IntervalIntegrable (fun z ↦ G.val (x, z)) volume 0 L :=
        (G.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
      exact intervalIntegral.integral_sub i1 i2
    simp_rw [hin]
    have o1 := continuous_box_outer_intervalIntegrable smF.continuous L
    have o2 := continuous_box_outer_intervalIntegrable G.smooth.continuous L
    rw [intervalIntegral.integral_sub o1 o2, hF, ← PeriodicScalar2D.boxIntegral_def]
  have hW : W.boxIntegral = P1.boxIntegral + P2.boxIntegral := P1.boxIntegral_add P2
  have hint_eq : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z) +
        v2.val (x, z) * v2_t.val (x, z) +
        N ^ 2 * η.val (x, z) * η_t.val (x, z))) = W.boxIntegral := by
    rw [PeriodicScalar2D.boxIntegral_def]
    congr 1 with x; congr 1 with z; exact hpoint (x, z)
  rw [hint_eq, hW, hP1, hP2, hA0, hB0, hC0, hF0, hG0]
  ring

/-! ### 2. Three-branch dispersion relation & `3 × 3` eigenmodes (`main.tex` lines 456–470) -/

/-- Three-branch wave index `σ ∈ {0, +1, -1}` for the rotating-stratified `f`-plane Boussinesq
system, including the zero-frequency vortical/shear branch `σ = 0` (`main.tex` line 470). -/
inductive RotatingWaveBranch where
  | zero
  | plus
  | minus
  deriving DecidableEq, Repr

/-- Numerical sign `σ ∈ {0, +1, -1}` of a `RotatingWaveBranch`. -/
def RotatingWaveBranch.sign : RotatingWaveBranch → ℝ
  | .zero => 0
  | .plus => 1
  | .minus => -1

@[simp] lemma RotatingWaveBranch.sign_zero : RotatingWaveBranch.zero.sign = 0 := by
  unfold RotatingWaveBranch.sign; rfl

@[simp] lemma RotatingWaveBranch.sign_plus : RotatingWaveBranch.plus.sign = 1 := by
  unfold RotatingWaveBranch.sign; rfl

@[simp] lemma RotatingWaveBranch.sign_minus : RotatingWaveBranch.minus.sign = -1 := by
  unfold RotatingWaveBranch.sign; rfl

/-- Rotating-stratified `f`-plane Boussinesq dispersion relation (`main.tex` line 469):
`ω_{(σ, k)} = σ N cos θ_k √(1 + f² N⁻² tan² θ_k)` for `k_x ≠ 0` (with continuous pure-inertial
limit `σ |f| (k_z / K)` when `k_x = 0`) and `σ ∈ {0, +1, -1}`. -/
noncomputable def rotatingBoussinesqDispersion (N f : ℝ) (σ : RotatingWaveBranch)
    (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k 0 = 0 then
    σ.sign * |f| * (k 1 / ‖k‖)
  else
    σ.sign * N * (k 0 / ‖k‖) * Real.sqrt (1 + f ^ 2 * N⁻¹ ^ 2 * (k 1 / k 0) ^ 2)

/-- Exact agreement with the tangent form `σ N cos θ_k √(1 + f² N⁻² tan² θ_k)` (`main.tex`
line 469) for all `k_x ≠ 0` (positive and negative `k_x`). -/
theorem rotatingBoussinesqDispersion_eq_tan_form (N f : ℝ) (σ : RotatingWaveBranch)
    {k : EuclideanSpace ℝ (Fin 2)} (hkx : k 0 ≠ 0) :
    rotatingBoussinesqDispersion N f σ k =
      σ.sign * N * (k 0 / ‖k‖) * Real.sqrt (1 + f ^ 2 * N⁻¹ ^ 2 * (k 1 / k 0) ^ 2) := by
  unfold rotatingBoussinesqDispersion
  simp [hkx]

/-- Exact non-rotating limit (`f = 0`): for all `N : ℝ` and all wavevectors `k` (including
`k_x = 0`), the `σ = ±1` branches of `rotatingBoussinesqDispersion` coincide identically with
`boussinesqDispersion`. -/
theorem rotatingBoussinesqDispersion_at_zero_f (N : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    rotatingBoussinesqDispersion N 0 .plus k = boussinesqDispersion N ⟨.plus, k⟩ ∧
    rotatingBoussinesqDispersion N 0 .minus k = boussinesqDispersion N ⟨.minus, k⟩ := by
  unfold rotatingBoussinesqDispersion
  by_cases hkx : k 0 = 0
  · simp [hkx, boussinesqDispersion_def, WaveMode2D.cosAngle_def, WaveMode2D.kx_def]
  · simp [hkx, boussinesqDispersion_def, WaveMode2D.cosAngle_def,
      WaveMode2D.wavenumber_def, WaveMode2D.kx_def,
      RotatingWaveBranch.sign_plus, RotatingWaveBranch.sign_minus,
      WaveBranch.sign_plus, WaveBranch.sign_minus]

/-- Oddness of `rotatingBoussinesqDispersion` under wavevector negation `k ↦ -k` for all `k`:
`ω_{(σ, -k)} = -ω_{(σ, k)}`. -/
theorem rotatingBoussinesqDispersion_neg_wavevector (N f : ℝ) (σ : RotatingWaveBranch)
    (k : EuclideanSpace ℝ (Fin 2)) :
    rotatingBoussinesqDispersion N f σ (-k) = -rotatingBoussinesqDispersion N f σ k := by
  unfold rotatingBoussinesqDispersion
  by_cases hkx : k 0 = 0
  · simp [hkx, neg_div]
  · simp only [hkx, PiLp.neg_apply, neg_eq_zero, ↓reduceIte, norm_neg, neg_div, div_neg, neg_sq,
      mul_neg, neg_mul]

/-- Degree-`0` vector homogeneity (`w_ω = 0`, `main.tex` line 478) of the rotating-stratified
dispersion relation for every branch `σ ∈ {0, +1, -1}`. -/
theorem rotatingBoussinesqDispersion_isHomogeneousVec (N f : ℝ) (σ : RotatingWaveBranch) :
    IsHomogeneousDispersionVec (rotatingBoussinesqDispersion N f σ) 0 := by
  rw [isHomogeneousDispersionVec_def]
  intro k lam _ hlam
  unfold rotatingBoussinesqDispersion
  rw [Real.rpow_zero, one_mul]
  by_cases hkx : k 0 = 0
  · have hlkx : (lam • k) 0 = 0 := by simp [hkx]
    simp only [hkx, hlkx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hlam.le]
    have hdiv : lam * k 1 / (lam * ‖k‖) = k 1 / ‖k‖ :=
      mul_div_mul_left (k 1) ‖k‖ hlam.ne'
    rw [hdiv]
  · simp only [hkx, PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hlam.ne', false_or, ↓reduceIte,
      norm_smul, Real.norm_of_nonneg hlam.le]
    have hdiv0 : lam * k 0 / (lam * ‖k‖) = k 0 / ‖k‖ :=
      mul_div_mul_left (k 0) ‖k‖ hlam.ne'
    have hdiv1 : lam * k 1 / (lam * k 0) = k 1 / k 0 :=
      mul_div_mul_left (k 1) (k 0) hlam.ne'
    rw [hdiv0, hdiv1]

/-- Characteristic dispersion polynomial (`main.tex` lines 456–463): for `N ≠ 0` and `k ≠ 0`,
`ω = ω_{(σ, k)}` solves `ω (ω² K² - (N² k_x² + f² k_z²)) = 0`. -/
theorem rotatingBoussinesqDispersion_charPoly {N : ℝ} (hN : N ≠ 0) (f : ℝ)
    (σ : RotatingWaveBranch) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    let ω := rotatingBoussinesqDispersion N f σ k
    ω * (ω ^ 2 * ‖k‖ ^ 2 - (N ^ 2 * k 0 ^ 2 + f ^ 2 * k 1 ^ 2)) = 0 := by
  have hK : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  dsimp only
  unfold rotatingBoussinesqDispersion
  by_cases hkx : k 0 = 0
  · simp only [hkx, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add]
    cases σ with
    | zero => simp
    | plus =>
      simp only [RotatingWaveBranch.sign_plus, one_mul]
      have hsq : (|f| * (k 1 / ‖k‖)) ^ 2 * ‖k‖ ^ 2 = f ^ 2 * k 1 ^ 2 := by
        rw [mul_pow, div_pow, sq_abs]
        field_simp [hK]
      rw [hsq]
      ring
    | minus =>
      simp only [RotatingWaveBranch.sign_minus]
      have hsq : (-1 * |f| * (k 1 / ‖k‖)) ^ 2 * ‖k‖ ^ 2 = f ^ 2 * k 1 ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, sq_abs]
        field_simp [hK]
      rw [hsq]
      ring
  · simp only [hkx, ↓reduceIte]
    have hnonneg : 0 ≤ 1 + f ^ 2 * N⁻¹ ^ 2 * (k 1 / k 0) ^ 2 := by positivity
    cases σ with
    | zero => simp
    | plus =>
      simp only [RotatingWaveBranch.sign_plus, one_mul]
      have hsq :
          (N * (k 0 / ‖k‖) * Real.sqrt (1 + f ^ 2 * N⁻¹ ^ 2 * (k 1 / k 0) ^ 2)) ^ 2 *
            ‖k‖ ^ 2 = N ^ 2 * k 0 ^ 2 + f ^ 2 * k 1 ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hnonneg]
        field_simp [hN, hK, hkx]
      rw [hsq]
      ring
    | minus =>
      simp only [RotatingWaveBranch.sign_minus]
      have hsq :
          (-1 * N * (k 0 / ‖k‖) * Real.sqrt (1 + f ^ 2 * N⁻¹ ^ 2 * (k 1 / k 0) ^ 2)) ^ 2 *
            ‖k‖ ^ 2 = N ^ 2 * k 0 ^ 2 + f ^ 2 * k 1 ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hnonneg]
        field_simp [hN, hK, hkx]
      rw [hsq]
      ring

/-- `D`-normalized linear eigenvector `e = (1 / (√2 K)) (1, -f s^z, -s^x)` (`s^x = k_x / ω`,
`s^z = k_z / ω`) of the `3 × 3` rotating-stratified system (`main.tex` lines 456–467) for any
nonzero wave frequency `ω ≠ 0`. -/
noncomputable def rotatingBoussinesqEigenvector (f : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℂ × ℂ × ℂ :=
  let c : ℂ := ((1 / (Real.sqrt 2 * ‖k‖) : ℝ) : ℂ);
  let s_z : ℂ := ((k 1 / ω : ℝ) : ℂ);
  let s_x : ℂ := ((k 0 / ω : ℝ) : ℂ);
  (c, c * (-(f : ℂ) * s_z), c * (-s_x))

/-- Zero-frequency vortical/shear eigenvector `e_0 = (0, N² k_x, -f k_z)` (`σ = 0` branch,
`main.tex` line 470) in the kernel of `L_{ik}`. -/
noncomputable def rotatingBoussinesqVorticalEigenvector (N f : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℂ × ℂ × ℂ :=
  (0, ((N ^ 2 * k 0 : ℝ) : ℂ), (-(f * k 1 : ℝ) : ℂ))

/-- Verification that `rotatingBoussinesqVorticalEigenvector` solves `L_{ik} e_0 = 0` (`ω = 0`
balanced/shear mode, `main.tex` lines 456–463, 470). -/
theorem rotatingBoussinesq_vortical_eigenproblem (N f : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    let e := rotatingBoussinesqVorticalEigenvector N f k
    ((N ^ 2 : ℂ) * (I * (k 0 : ℂ)) * e.2.2 + (f : ℂ) * (I * (k 1 : ℂ)) * e.2.1 = 0) ∧
    ((f : ℂ) * (I * (k 1 : ℂ)) * e.1 = 0) ∧
    ((N ^ 2 : ℂ) * (I * (k 0 : ℂ)) * e.1 = 0) := by
  dsimp only [rotatingBoussinesqVorticalEigenvector]
  refine ⟨?_, by ring, by ring⟩
  push_cast
  ring

/-- Verification of the `3 × 3` linear eigenproblem `-i ω D_k e = L_{ik} e` (`main.tex`
lines 456–465) for `rotatingBoussinesqEigenvector` whenever `k ≠ 0`, `ω ≠ 0`, and
`ω² K² = N² k_x² + f² k_z²`. -/
theorem rotatingBoussinesq_linear_eigenproblem {N f : ℝ} {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ≠ 0) {ω : ℝ} (hω : ω ≠ 0)
    (hdisp : ω ^ 2 * ‖k‖ ^ 2 = N ^ 2 * k 0 ^ 2 + f ^ 2 * k 1 ^ 2) :
    let e := rotatingBoussinesqEigenvector f k ω
    (-I * (ω : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * e.1 =
      (N ^ 2 : ℂ) * (I * (k 0 : ℂ)) * e.2.2 + (f : ℂ) * (I * (k 1 : ℂ)) * e.2.1) ∧
    (-I * (ω : ℂ) * e.2.1 = (f : ℂ) * (I * (k 1 : ℂ)) * e.1) ∧
    (-I * (ω : ℂ) * ((N ^ 2 : ℝ) : ℂ) * e.2.2 = (N ^ 2 : ℂ) * (I * (k 0 : ℂ)) * e.1) := by
  have hKc : ((‖k‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hdisp_c : ((ω ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ) = ((N ^ 2 * k 0 ^ 2 + f ^ 2 * k 1 ^ 2 : ℝ) : ℂ) :=
    congrArg (fun r : ℝ ↦ (r : ℂ)) hdisp
  dsimp only [rotatingBoussinesqEigenvector]
  refine ⟨?_, ?_, ?_⟩
  · push_cast at hdisp_c ⊢
    field_simp [hωc, hKc]
    linear_combination -1 * hdisp_c
  · push_cast
    field_simp [hωc]
  · push_cast
    field_simp [hωc]

/-- `D`-orthonormality `e^* · D_k e = K² |e_ψ|² + |e_{v₂}|² + N² |e_η|² = 1` (`main.tex`
lines 465, 467) of `rotatingBoussinesqEigenvector` for `k ≠ 0`, `ω ≠ 0`, and
`ω² K² = N² k_x² + f² k_z²`. -/
theorem rotatingBoussinesq_eigenvector_orthonormal {N f : ℝ} {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ≠ 0) {ω : ℝ} (hω : ω ≠ 0)
    (hdisp : ω ^ 2 * ‖k‖ ^ 2 = N ^ 2 * k 0 ^ 2 + f ^ 2 * k 1 ^ 2) :
    let e := rotatingBoussinesqEigenvector f k ω
    ((‖k‖ ^ 2 : ℝ) : ℂ) * (e.1 * star e.1) +
      (e.2.1 * star e.2.1) +
      ((N ^ 2 : ℝ) : ℂ) * (e.2.2 * star e.2.2) = 1 := by
  have hK : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  dsimp only [rotatingBoussinesqEigenvector]
  simp only [star_mul', Complex.star_def, map_neg, Complex.conj_ofReal]
  have hreal :
      ‖k‖ ^ 2 * ((1 / (Real.sqrt 2 * ‖k‖)) * (1 / (Real.sqrt 2 * ‖k‖))) +
        ((1 / (Real.sqrt 2 * ‖k‖)) * (-f * (k 1 / ω))) *
          ((1 / (Real.sqrt 2 * ‖k‖)) * (-f * (k 1 / ω))) +
        N ^ 2 * (((1 / (Real.sqrt 2 * ‖k‖)) * -(k 0 / ω)) *
          ((1 / (Real.sqrt 2 * ‖k‖)) * -(k 0 / ω))) = 1 := by
    field_simp [hK, hω]
    rw [hsq2]
    linear_combination -hdisp
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  push_cast at hcast ⊢
  exact hcast

/-! ### 3. Three-wave interaction vertex `V_α^{βγ}` & conservation laws
(`main.tex` lines 473–478) -/

/-- Repaired three-wave interaction vertex `V_α^{βγ}` for the rotating-stratified `f`-plane
Boussinesq system (`main.tex` lines 473–475):
`-(k_β × k_γ) / (√8 K_α K_β K_γ) *
  ((K_β² - K_γ²) - f² s_α^z (s_γ^z - s_β^z) - N² s_α^x (s_γ^x - s_β^x))`
where `s_i^x = k_{ix} / ω_i` and `s_i^z = k_{iz} / ω_i`. -/
noncomputable def rotatingBoussinesqVertex (N f : ℝ)
    (k_a k_b k_g : EuclideanSpace ℝ (Fin 2)) (ω_a ω_b ω_g : ℝ) : ℝ :=
  let cross := wavevectorCross k_b k_g;
  let sxa := k_a 0 / ω_a;
  let sxb := k_b 0 / ω_b;
  let sxg := k_g 0 / ω_g;
  let sza := k_a 1 / ω_a;
  let szb := k_b 1 / ω_b;
  let szg := k_g 1 / ω_g;
  -(cross / (Real.sqrt 8 * ‖k_a‖ * ‖k_b‖ * ‖k_g‖)) *
    ((‖k_b‖ ^ 2 - ‖k_g‖ ^ 2) - f ^ 2 * sza * (szg - szb) - N ^ 2 * sxa * (sxg - sxb))

/-- Verbatim interaction coefficient printed on `main.tex` lines 473–475 (with `+ f² ... + N² ...`
and prefactor `1 / (2 √8)`). -/
noncomputable def rotatingBoussinesqVertexPrinted (N f : ℝ)
    (k_a k_b k_g : EuclideanSpace ℝ (Fin 2)) (ω_a ω_b ω_g : ℝ) : ℝ :=
  let cross := wavevectorCross k_b k_g;
  let sxa := k_a 0 / ω_a;
  let sxb := k_b 0 / ω_b;
  let sxg := k_g 0 / ω_g;
  let sza := k_a 1 / ω_a;
  let szb := k_b 1 / ω_b;
  let szg := k_g 1 / ω_g;
  -(cross / (2 * Real.sqrt 8 * ‖k_a‖ * ‖k_b‖ * ‖k_g‖)) *
    ((‖k_b‖ ^ 2 - ‖k_g‖ ^ 2) + f ^ 2 * sza * (szg - szb) + N ^ 2 * sxa * (sxg - sxb))

/-- Exact derivation of `rotatingBoussinesqVertex` from the `3 × 3` Fourier nonlinear advection
operator (`{ψ, Δψ}`, `{ψ, v₂}`, `{ψ, η}`) and `D`-normalized eigenvectors (`main.tex`
lines 456–475): for `L ≠ 0`, `K_i ≠ 0`, and `ω_i ≠ 0`, the symmetrized inner product
`2 L ⟨e_α^* | J_nl(e_γ^*) e_β^* + J_nl(e_β^*) e_γ^*⟩` equals `1 / L` times
`rotatingBoussinesqVertex N f k_a k_b k_g ω_a ω_b ω_g`. -/
theorem rotatingBoussinesqModalInteraction_eq_vertex {L N f : ℝ} (hL : L ≠ 0)
    {k_a k_b k_g : EuclideanSpace ℝ (Fin 2)}
    (hka : k_a ≠ 0) (hkb : k_b ≠ 0) (hkg : k_g ≠ 0)
    {ω_a ω_b ω_g : ℝ} (hωa : ω_a ≠ 0) (hωb : ω_b ≠ 0) (hωg : ω_g ≠ 0) :
    let ea := rotatingBoussinesqEigenvector f k_a ω_a
    let eb := rotatingBoussinesqEigenvector f k_b ω_b
    let eg := rotatingBoussinesqEigenvector f k_g ω_g
    let cr : ℂ := ((wavevectorCross k_b k_g : ℝ) : ℂ)
    let j1 : ℂ := cr / (((2 * L ^ 2 : ℝ) : ℂ)) *
      ((((‖k_g‖ ^ 2 - ‖k_b‖ ^ 2 : ℝ) : ℂ)) * star eg.1 * star eb.1)
    let j2 : ℂ := cr / (((2 * L ^ 2 : ℝ) : ℂ)) *
      (star eg.2.1 * star eb.1 - star eb.2.1 * star eg.1)
    let j3 : ℂ := cr / (((2 * L ^ 2 : ℝ) : ℂ)) *
      (((N ^ 2 : ℝ) : ℂ) * (star eg.2.2 * star eb.1 - star eb.2.2 * star eg.1))
    (2 : ℂ) * (L : ℂ) * (ea.1 * j1 + ea.2.1 * j2 + ea.2.2 * j3) =
      (((1 / L) * rotatingBoussinesqVertex N f k_a k_b k_g ω_a ω_b ω_g : ℝ) : ℂ) := by
  have hKa : ‖k_a‖ ≠ 0 := norm_ne_zero_iff.mpr hka
  have hKb : ‖k_b‖ ≠ 0 := norm_ne_zero_iff.mpr hkb
  have hKg : ‖k_g‖ ≠ 0 := norm_ne_zero_iff.mpr hkg
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  dsimp only [rotatingBoussinesqEigenvector, rotatingBoussinesqVertex]
  simp only [star_mul', Complex.star_def, map_neg, Complex.conj_ofReal]
  have hreal :
      2 * L *
        ((1 / (Real.sqrt 2 * ‖k_a‖)) *
          (wavevectorCross k_b k_g / (2 * L ^ 2) *
            ((‖k_g‖ ^ 2 - ‖k_b‖ ^ 2) * (1 / (Real.sqrt 2 * ‖k_g‖)) *
              (1 / (Real.sqrt 2 * ‖k_b‖)))) +
        (1 / (Real.sqrt 2 * ‖k_a‖)) * (-f * (k_a 1 / ω_a)) *
          (wavevectorCross k_b k_g / (2 * L ^ 2) *
            ((1 / (Real.sqrt 2 * ‖k_g‖)) * (-f * (k_g 1 / ω_g)) * (1 / (Real.sqrt 2 * ‖k_b‖)) -
              (1 / (Real.sqrt 2 * ‖k_b‖)) * (-f * (k_b 1 / ω_b)) * (1 / (Real.sqrt 2 * ‖k_g‖)))) +
        (1 / (Real.sqrt 2 * ‖k_a‖)) * -(k_a 0 / ω_a) *
          (wavevectorCross k_b k_g / (2 * L ^ 2) *
            (N ^ 2 * ((1 / (Real.sqrt 2 * ‖k_g‖)) * -(k_g 0 / ω_g) *
              (1 / (Real.sqrt 2 * ‖k_b‖)) -
              (1 / (Real.sqrt 2 * ‖k_b‖)) * -(k_b 0 / ω_b) * (1 / (Real.sqrt 2 * ‖k_g‖)))))) =
      1 / L *
        (-(wavevectorCross k_b k_g / (Real.sqrt 8 * ‖k_a‖ * ‖k_b‖ * ‖k_g‖)) *
          (‖k_b‖ ^ 2 - ‖k_g‖ ^ 2 - f ^ 2 * (k_a 1 / ω_a) * (k_g 1 / ω_g - k_b 1 / ω_b) -
            N ^ 2 * (k_a 0 / ω_a) * (k_g 0 / ω_g - k_b 0 / ω_b))) := by
    rw [hs8]
    field_simp [hL, hKa, hKb, hKg, hωa, hωb, hωg, hs2]
    rw [hsq2]
    ring
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  push_cast at hcast ⊢
  exact hcast

/-- Exact non-rotating limit (`f = 0`) of `rotatingBoussinesqVertex` (`main.tex` lines 298, 475):
for any three 2D Boussinesq modes `α, β, γ`, `rotatingBoussinesqVertex N 0` equals
`boussinesqVertex N α β γ`. -/
theorem rotatingBoussinesqVertex_eq_boussinesqVertex (N : ℝ) (α β γ : WaveMode2D) :
    rotatingBoussinesqVertex N 0 α.k β.k γ.k
      (boussinesqDispersion N α) (boussinesqDispersion N β) (boussinesqDispersion N γ) =
    boussinesqVertex N α β γ := by
  dsimp only [rotatingBoussinesqVertex]
  rw [boussinesqVertex_def, WaveMode2D.wavenumber_def, WaveMode2D.wavenumber_def,
    WaveMode2D.wavenumber_def, horizontalSlowness_def, horizontalSlowness_def,
    horizontalSlowness_def, WaveMode2D.kx_def, WaveMode2D.kx_def, WaveMode2D.kx_def]
  ring

/-- Upper-index symmetry `V_a^{bg} = V_a^{gb}` of the rotating-stratified interaction vertex. -/
theorem rotatingBoussinesqVertex_symm (N f : ℝ)
    (k_a k_b k_g : EuclideanSpace ℝ (Fin 2)) (ω_a ω_b ω_g : ℝ) :
    rotatingBoussinesqVertex N f k_a k_b k_g ω_a ω_b ω_g =
      rotatingBoussinesqVertex N f k_a k_g k_b ω_a ω_g ω_b := by
  dsimp only [rotatingBoussinesqVertex]
  rw [wavevectorCross_skew k_g k_b]
  have hden : Real.sqrt 8 * ‖k_a‖ * ‖k_g‖ * ‖k_b‖ = Real.sqrt 8 * ‖k_a‖ * ‖k_b‖ * ‖k_g‖ := by
    ring
  rw [hden]
  ring

private lemma triad_wavevectorCross_eq {k_a k_b k_g : EuclideanSpace ℝ (Fin 2)}
    (hres : k_a + k_b + k_g = 0) :
    wavevectorCross k_a k_g = -wavevectorCross k_b k_g ∧
    wavevectorCross k_b k_a = -wavevectorCross k_b k_g := by
  have hkx_sum : k_a 0 + k_b 0 + k_g 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hres
  have hkz_sum : k_a 1 + k_b 1 + k_g 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hres
  have h0 : k_a 0 = -(k_b 0 + k_g 0) := by linarith
  have h1 : k_a 1 = -(k_b 1 + k_g 1) := by linarith
  constructor
  · rw [wavevectorCross_def, wavevectorCross_def, h0, h1]; ring
  · rw [wavevectorCross_def, wavevectorCross_def, h0, h1]; ring

private lemma triad_vertex_aux {k_a k_b k_g : EuclideanSpace ℝ (Fin 2)}
    (hka : k_a ≠ 0) (hkb : k_b ≠ 0) (hkg : k_g ≠ 0) (hres : k_a + k_b + k_g = 0) :
    ‖k_a‖ ≠ 0 ∧ ‖k_b‖ ≠ 0 ∧ ‖k_g‖ ≠ 0 ∧ Real.sqrt 8 ≠ 0 ∧
      wavevectorCross k_a k_g = -wavevectorCross k_b k_g ∧
      wavevectorCross k_b k_a = -wavevectorCross k_b k_g :=
  ⟨norm_ne_zero_iff.mpr hka, norm_ne_zero_iff.mpr hkb, norm_ne_zero_iff.mpr hkg,
    Real.sqrt_ne_zero'.mpr (by norm_num), triad_wavevectorCross_eq hres⟩

/-- Exact triad energy conservation (`main.tex` line 478) for the rotating-stratified interaction
vertex `V_α^{βγ}` for all `(N, f)` on any triad `k_a + k_b + k_g = 0` (`k_i ≠ 0`, `ω_i ≠ 0`):
`V_a^{bg} + V_b^{ag} + V_g^{ba} = 0`. -/
theorem rotatingBoussinesqVertex_triad_energy_conserved (N f : ℝ)
    {k_a k_b k_g : EuclideanSpace ℝ (Fin 2)}
    (hka : k_a ≠ 0) (hkb : k_b ≠ 0) (hkg : k_g ≠ 0)
    {ω_a ω_b ω_g : ℝ} (hωa : ω_a ≠ 0) (hωb : ω_b ≠ 0) (hωg : ω_g ≠ 0)
    (hres : k_a + k_b + k_g = 0) :
    rotatingBoussinesqVertex N f k_a k_b k_g ω_a ω_b ω_g +
    rotatingBoussinesqVertex N f k_b k_a k_g ω_b ω_a ω_g +
    rotatingBoussinesqVertex N f k_g k_b k_a ω_g ω_b ω_a = 0 := by
  obtain ⟨hKa, hKb, hKg, hs8, hcr1, hcr2⟩ := triad_vertex_aux hka hkb hkg hres
  dsimp only [rotatingBoussinesqVertex]
  rw [hcr1, hcr2]
  field_simp [hKa, hKb, hKg, hωa, hωb, hωg, hs8]
  ring

/-- Horizontal pseudomomentum conservation in the non-rotating stratification-dominated limit
`f = 0` (`main.tex` line 479): when `f = 0`, `N ≠ 0`, and `ω_i² K_i² = N² k_{ix}²`,
`s_a^x V_a^{bg} + s_b^x V_b^{ag} + s_g^x V_g^{ba} = 0` on every triad `k_a + k_b + k_g = 0`. -/
theorem rotatingBoussinesqVertex_triad_horizontal_pm_at_zero_f (N : ℝ)
    {k_a k_b k_g : EuclideanSpace ℝ (Fin 2)}
    (hka : k_a ≠ 0) (hkb : k_b ≠ 0) (hkg : k_g ≠ 0)
    {ω_a ω_b ω_g : ℝ} (hωa : ω_a ≠ 0) (hωb : ω_b ≠ 0) (hωg : ω_g ≠ 0)
    (hda : ω_a ^ 2 * ‖k_a‖ ^ 2 = N ^ 2 * k_a 0 ^ 2)
    (hdb : ω_b ^ 2 * ‖k_b‖ ^ 2 = N ^ 2 * k_b 0 ^ 2)
    (hdg : ω_g ^ 2 * ‖k_g‖ ^ 2 = N ^ 2 * k_g 0 ^ 2)
    (hres : k_a + k_b + k_g = 0) :
    (k_a 0 / ω_a) * rotatingBoussinesqVertex N 0 k_a k_b k_g ω_a ω_b ω_g +
    (k_b 0 / ω_b) * rotatingBoussinesqVertex N 0 k_b k_a k_g ω_b ω_a ω_g +
    (k_g 0 / ω_g) * rotatingBoussinesqVertex N 0 k_g k_b k_a ω_g ω_b ω_a = 0 := by
  obtain ⟨hKa, hKb, hKg, hs8, hcr1, hcr2⟩ := triad_vertex_aux hka hkb hkg hres
  have hsa2 : N ^ 2 * (k_a 0 / ω_a) ^ 2 = ‖k_a‖ ^ 2 := by
    field_simp [hωa]; exact hda.symm
  have hsb2 : N ^ 2 * (k_b 0 / ω_b) ^ 2 = ‖k_b‖ ^ 2 := by
    field_simp [hωb]; exact hdb.symm
  have hsg2 : N ^ 2 * (k_g 0 / ω_g) ^ 2 = ‖k_g‖ ^ 2 := by
    field_simp [hωg]; exact hdg.symm
  dsimp only [rotatingBoussinesqVertex]
  rw [hcr1, hcr2, ← hsa2, ← hsb2, ← hsg2]
  field_simp [hKa, hKb, hKg, hωa, hωb, hωg, hs8]
  ring

/-- Vertical pseudomomentum conservation in the unstratified rotation-dominated inertial limit
`N = 0` (`main.tex` line 479): when `N = 0` and `ω_i² K_i² = f² k_{iz}²`,
`s_a^z V_a^{bg} + s_b^z V_b^{ag} + s_g^z V_g^{ba} = 0` on every triad `k_a + k_b + k_g = 0`. -/
theorem rotatingBoussinesqVertex_triad_vertical_pm_at_zero_N (f : ℝ)
    {k_a k_b k_g : EuclideanSpace ℝ (Fin 2)}
    (hka : k_a ≠ 0) (hkb : k_b ≠ 0) (hkg : k_g ≠ 0)
    {ω_a ω_b ω_g : ℝ} (hωa : ω_a ≠ 0) (hωb : ω_b ≠ 0) (hωg : ω_g ≠ 0)
    (hda : ω_a ^ 2 * ‖k_a‖ ^ 2 = f ^ 2 * k_a 1 ^ 2)
    (hdb : ω_b ^ 2 * ‖k_b‖ ^ 2 = f ^ 2 * k_b 1 ^ 2)
    (hdg : ω_g ^ 2 * ‖k_g‖ ^ 2 = f ^ 2 * k_g 1 ^ 2)
    (hres : k_a + k_b + k_g = 0) :
    (k_a 1 / ω_a) * rotatingBoussinesqVertex 0 f k_a k_b k_g ω_a ω_b ω_g +
    (k_b 1 / ω_b) * rotatingBoussinesqVertex 0 f k_b k_a k_g ω_b ω_a ω_g +
    (k_g 1 / ω_g) * rotatingBoussinesqVertex 0 f k_g k_b k_a ω_g ω_b ω_a = 0 := by
  obtain ⟨hKa, hKb, hKg, hs8, hcr1, hcr2⟩ := triad_vertex_aux hka hkb hkg hres
  have hsa2 : f ^ 2 * (k_a 1 / ω_a) ^ 2 = ‖k_a‖ ^ 2 := by
    field_simp [hωa]; exact hda.symm
  have hsb2 : f ^ 2 * (k_b 1 / ω_b) ^ 2 = ‖k_b‖ ^ 2 := by
    field_simp [hωb]; exact hdb.symm
  have hsg2 : f ^ 2 * (k_g 1 / ω_g) ^ 2 = ‖k_g‖ ^ 2 := by
    field_simp [hωg]; exact hdg.symm
  dsimp only [rotatingBoussinesqVertex]
  rw [hcr1, hcr2, ← hsa2, ← hsb2, ← hsg2]
  field_simp [hKa, hKb, hKg, hωa, hωb, hωg, hs8]
  ring

/-- Degree-`1` vector homogeneity (`w_V = 1`) of the rotating-stratified interaction vertex
evaluated on `rotatingBoussinesqDispersion`. -/
theorem rotatingBoussinesqVertex_isHomogeneousVec (N f : ℝ)
    (σ_a σ_b σ_g : RotatingWaveBranch) :
    IsHomogeneousVertexVec
      (fun k_a k_b k_g ↦
        rotatingBoussinesqVertex N f k_a k_b k_g
          (rotatingBoussinesqDispersion N f σ_a k_a)
          (rotatingBoussinesqDispersion N f σ_b k_b)
          (rotatingBoussinesqDispersion N f σ_g k_g)) 1 := by
  rw [isHomogeneousVertexVec_def]
  intro k_a k_b k_g lam hka hkb hkg hlam
  have hKa : ‖k_a‖ ≠ 0 := norm_ne_zero_iff.mpr hka
  have hKb : ‖k_b‖ ≠ 0 := norm_ne_zero_iff.mpr hkb
  have hKg : ‖k_g‖ ≠ 0 := norm_ne_zero_iff.mpr hkg
  have hs8 : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hhom_a : ∀ {k : EuclideanSpace ℝ (Fin 2)} {lam : ℝ}, k ≠ 0 → 0 < lam →
      rotatingBoussinesqDispersion N f σ_a (lam • k) =
        lam ^ (0 : ℝ) * rotatingBoussinesqDispersion N f σ_a k :=
    (isHomogeneousDispersionVec_def _ _).mp (rotatingBoussinesqDispersion_isHomogeneousVec N f σ_a)
  have hhom_b : ∀ {k : EuclideanSpace ℝ (Fin 2)} {lam : ℝ}, k ≠ 0 → 0 < lam →
      rotatingBoussinesqDispersion N f σ_b (lam • k) =
        lam ^ (0 : ℝ) * rotatingBoussinesqDispersion N f σ_b k :=
    (isHomogeneousDispersionVec_def _ _).mp (rotatingBoussinesqDispersion_isHomogeneousVec N f σ_b)
  have hhom_g : ∀ {k : EuclideanSpace ℝ (Fin 2)} {lam : ℝ}, k ≠ 0 → 0 < lam →
      rotatingBoussinesqDispersion N f σ_g (lam • k) =
        lam ^ (0 : ℝ) * rotatingBoussinesqDispersion N f σ_g k :=
    (isHomogeneousDispersionVec_def _ _).mp (rotatingBoussinesqDispersion_isHomogeneousVec N f σ_g)
  have hωa : rotatingBoussinesqDispersion N f σ_a (lam • k_a) =
      rotatingBoussinesqDispersion N f σ_a k_a := by
    simpa using hhom_a hka hlam
  have hωb : rotatingBoussinesqDispersion N f σ_b (lam • k_b) =
      rotatingBoussinesqDispersion N f σ_b k_b := by
    simpa using hhom_b hkb hlam
  have hωg : rotatingBoussinesqDispersion N f σ_g (lam • k_g) =
      rotatingBoussinesqDispersion N f σ_g k_g := by
    simpa using hhom_g hkg hlam
  dsimp only [rotatingBoussinesqVertex]
  rw [hωa, hωb, hωg, wavevectorCross_smul, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg hlam.le, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_pow, mul_pow, Real.rpow_one]
  field_simp [hlam.ne', hKa, hKb, hKg, hs8]

/-- Invariance of the radial energy cascade spectral exponent under rotation (`main.tex`
line 478): because rotation leaves `w_ω = 0` and `w_V = 1` unchanged in `d = 2`, the radial
energy cascade exponent remains `w_E^F = 3` (`energyFluxExponent 2 1 0 w = 0 ↔ w = 3`). -/
theorem rotating_boussinesq_energy_exponent :
    energyCascadeExponent 2 1 0 = 3 ∧
    ∀ w : ℝ, energyFluxExponent 2 1 0 w = 0 ↔ w = 3 := by
  refine ⟨boussinesq_2d_energy_exponent, fun w ↦ ?_⟩
  rw [energyFluxExponent_eq_zero_iff, boussinesq_2d_energy_exponent]

/-- Counterexample to the printed `V_α^{βγ}` formula on `main.tex` lines 473–475:
at `N = 1, f = 0` on the triad `k_a = (3, 4), k_b = (3, -4), k_g = (-6, 0)` with branches
`σ = (+1, -1, +1)` (so `k_i ≠ 0`, `ω_i ≠ 0`, `k_a + k_b + k_g = 0`), the printed expression
`rotatingBoussinesqVertexPrinted` fails to conserve horizontal pseudomomentum
(`∑ s_i^x V_printed ≠ 0`), whereas `rotatingBoussinesqVertex` satisfies `∑ s_i^x V = 0`. -/
theorem rotatingBoussinesqVertexPrinted_pm_counterexample :
    ∃ (k_a k_b k_g : EuclideanSpace ℝ (Fin 2)),
      k_a ≠ 0 ∧ k_b ≠ 0 ∧ k_g ≠ 0 ∧
      k_a + k_b + k_g = 0 ∧
      let ω_a := rotatingBoussinesqDispersion 1 0 .plus k_a
      let ω_b := rotatingBoussinesqDispersion 1 0 .minus k_b
      let ω_g := rotatingBoussinesqDispersion 1 0 .plus k_g
      ω_a ≠ 0 ∧ ω_b ≠ 0 ∧ ω_g ≠ 0 ∧
      (k_a 0 / ω_a) * rotatingBoussinesqVertexPrinted 1 0 k_a k_b k_g ω_a ω_b ω_g +
      (k_b 0 / ω_b) * rotatingBoussinesqVertexPrinted 1 0 k_b k_a k_g ω_b ω_a ω_g +
      (k_g 0 / ω_g) * rotatingBoussinesqVertexPrinted 1 0 k_g k_b k_a ω_g ω_b ω_a ≠ 0 := by
  let k_a : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
  let k_b : EuclideanSpace ℝ (Fin 2) := !₂[3, -4]
  let k_g : EuclideanSpace ℝ (Fin 2) := !₂[-6, 0]
  have hka0 : k_a 0 ≠ 0 := by simp [k_a]
  have hkb0 : k_b 0 ≠ 0 := by simp [k_b]
  have hkg0 : k_g 0 ≠ 0 := by simp [k_g]
  have hka : k_a ≠ 0 := fun h ↦ hka0 (by simp [h])
  have hkb : k_b ≠ 0 := fun h ↦ hkb0 (by simp [h])
  have hkg : k_g ≠ 0 := fun h ↦ hkg0 (by simp [h])
  have hres : k_a + k_b + k_g = 0 := by
    ext i; fin_cases i
    · simp [k_a, k_b, k_g]; norm_num
    · simp [k_a, k_b, k_g]
  have hKa : ‖k_a‖ = 5 := by
    have hsq : ‖k_a‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, k_a]; norm_num
    nlinarith [norm_nonneg k_a]
  have hKb : ‖k_b‖ = 5 := by
    have hsq : ‖k_b‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, k_b]; norm_num
    nlinarith [norm_nonneg k_b]
  have hKg : ‖k_g‖ = 6 := by
    have hsq : ‖k_g‖ ^ 2 = 36 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, k_g]; norm_num
    nlinarith [norm_nonneg k_g]
  have hωa : rotatingBoussinesqDispersion 1 0 .plus k_a = 3 / 5 := by
    unfold rotatingBoussinesqDispersion
    simp [hKa, k_a]
  have hωb : rotatingBoussinesqDispersion 1 0 .minus k_b = -(3 / 5) := by
    unfold rotatingBoussinesqDispersion
    simp [hKb, k_b]
  have hωg : rotatingBoussinesqDispersion 1 0 .plus k_g = -1 := by
    unfold rotatingBoussinesqDispersion
    simp [hKg, k_g]
  refine ⟨k_a, k_b, k_g, hka, hkb, hkg, hres, ?_⟩
  dsimp only
  rw [hωa, hωb, hωg]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hcr1 : wavevectorCross k_b k_g = -24 := by
    rw [wavevectorCross_def]; simp [k_b, k_g]; norm_num
  have hcr2 : wavevectorCross k_a k_g = 24 := by
    rw [wavevectorCross_def]; simp [k_a, k_g]; norm_num
  have hcr3 : wavevectorCross k_b k_a = 24 := by
    rw [wavevectorCross_def]; simp [k_b, k_a]; norm_num
  dsimp only [rotatingBoussinesqVertexPrinted]
  rw [hcr1, hcr2, hcr3, hKa, hKb, hKg]
  have hs8 : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  intro hzero
  simp only [k_a, k_b, k_g, Matrix.cons_val_zero] at hzero ⊢
  have hmul : (2 * Real.sqrt 8 * 5 * 5 * 6) *
      ((3 / (3 / 5)) *
        (-(-24 / (2 * Real.sqrt 8 * 5 * 5 * 6)) *
          ((5 ^ 2 - 6 ^ 2) +
            0 ^ 2 * (![3, 4] 1 / (3 / 5)) * (![-6, 0] 1 / -1 - ![3, -4] 1 / -(3 / 5)) +
            1 ^ 2 * (3 / (3 / 5)) * (-6 / -1 - 3 / -(3 / 5)))) +
      (3 / -(3 / 5)) *
        (-(24 / (2 * Real.sqrt 8 * 5 * 5 * 6)) *
          ((5 ^ 2 - 6 ^ 2) +
            0 ^ 2 * (![3, -4] 1 / -(3 / 5)) * (![-6, 0] 1 / -1 - ![3, 4] 1 / (3 / 5)) +
            1 ^ 2 * (3 / -(3 / 5)) * (-6 / -1 - 3 / (3 / 5)))) +
      (-6 / -1) *
        (-(24 / (2 * Real.sqrt 8 * 6 * 5 * 5)) *
          ((5 ^ 2 - 5 ^ 2) +
            0 ^ 2 * (![-6, 0] 1 / -1) * (![3, 4] 1 / (3 / 5) - ![3, -4] 1 / -(3 / 5)) +
            1 ^ 2 * (-6 / -1) * (3 / (3 / 5) - 3 / -(3 / 5))))) = 0 := by
    rw [hzero, mul_zero]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hmul
  field_simp [hs8] at hmul
  norm_num at hmul

end Papers.arxiv_2311_04183
