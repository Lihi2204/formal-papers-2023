module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Cloet, Louise Arno, Desmond Kabus,
   Joeri Van der Veken, Alexander V. Panfilov, Hans Dierckx, "Scroll Waves and Filaments in
   excitable Media of higher spatial Dimension", arXiv:2304.14861,
   https://arxiv.org/abs/2304.14861, DOI: https://doi.org/10.1103/PhysRevLett.131.208401.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14861.ReactionDiffusionNetwork
public import Papers.arxiv_2304_14861.SuperfilamentGeometry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Superscroll Ansatz, Linearized Reaction-Diffusion Expansion, and Equations of Motion

Formalization of the asymptotic derivation of superfilament dynamics in Cloet et al.,
*Scroll Waves and Filaments in excitable Media of higher spatial Dimension*, `arXiv:2304.14861`
(`aps_paper.tex`, lines 331–375), under standard Lean axioms:

1. **2D rotating spiral waves and superscroll ansatz (Eq. 6)**:
   planar rotation `rot2D`, `rot2DLinearIsometryEquiv`, rotational invariance of the 2D Laplacian
   `laplacian_rotatedSpiralProfile`, 2D spiral wave predicate `IsRotatingSpiralWave2D`, and the
   superscroll decomposition `superscrollAnsatz`.
2. **Moving tubular normal velocity and chain-rule Laplacian (derivation of Eq. 7)**:
   `hasDerivAt_tubularNormalCoord_at_zero` (`dρ_c/dt = -⟪N_c, ∂_t X⟫` along the filament),
   `laplacian_comp_orthonormal_submersion` (`Δ_N(g ∘ ρ) = Δ_2 g + ∑_c (Δ_N ρ_c) ∂_{ρ^c} g`), and
   the repaired linearized RDE `linearizedRDERhsRepaired` (replacing the typographical
   `+ ω ∂_φ U` in `aps_paper.tex` line 347 with `- ω̃ ∂_φ U`).
3. **Period-averaged solvability and superfilament equations of motion (Eqs. 8–9)**:
   2D Levi-Civita matrix `leviCivita2D`, period-averaged Fredholm solvability projection
   `superfilament_eom_components_of_solvability`, divergence-form velocity
   `superfilamentEOMDivRhs` (Eq. 8), mean-curvature velocity `superfilamentEOMMeanCurvatureRhs`
   (Eq. 9), equivalence `superfilamentEOMDivRhs_eq_meanCurvatureRhs` via Eq. (5), `SO(2)` frame
   invariance, stationarity characterization `H = 0`, and `N = 3` Biktashev–Holden–Zhang
   reduction.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14861

open Filter Function InnerProductSpace Laplacian MeasureTheory Module
  PaperLib.SubmanifoldVariation
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. 2D rotating spiral wave solutions and superscroll ansatz (Eq. 6) -/

section RotatingSpiralAnsatz

/-- Counterclockwise rotation by angle `φ` in `EuclideanSpace ℝ (Fin 2)`. -/
def rot2D (φ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos φ * ρ 0 - Real.sin φ * ρ 1, Real.sin φ * ρ 0 + Real.cos φ * ρ 1]

/-- Definitional formula for `rot2D`. -/
theorem rot2D_def (φ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    rot2D φ ρ = !₂[Real.cos φ * ρ 0 - Real.sin φ * ρ 1, Real.sin φ * ρ 0 + Real.cos φ * ρ 1] :=
  (rfl)

@[simp]
theorem rot2D_apply_zero (φ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    rot2D φ ρ 0 = Real.cos φ * ρ 0 - Real.sin φ * ρ 1 :=
  (rfl)

@[simp]
theorem rot2D_apply_one (φ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    rot2D φ ρ 1 = Real.sin φ * ρ 0 + Real.cos φ * ρ 1 :=
  (rfl)

@[simp]
theorem rot2D_zero (ρ : EuclideanSpace ℝ (Fin 2)) : rot2D 0 ρ = ρ := by
  ext i
  fin_cases i <;> simp

theorem rot2D_add (φ ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    rot2D (φ + ψ) ρ = rot2D φ (rot2D ψ ρ) := by
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem rot2D_two_pi (φ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    rot2D (φ + 2 * Real.pi) ρ = rot2D φ ρ := by
  ext i
  fin_cases i <;> simp

theorem rot2D_neg_rot2D (φ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    rot2D (-φ) (rot2D φ ρ) = ρ := by
  rw [← rot2D_add, neg_add_cancel, rot2D_zero]

theorem rot2D_rot2D_neg (φ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    rot2D φ (rot2D (-φ) ρ) = ρ := by
  rw [← rot2D_add, add_neg_cancel, rot2D_zero]

/-- `rot2D φ` preserves Euclidean inner products on `ℝ²`. -/
theorem inner_rot2D (φ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot2D φ x, rot2D φ y⟫ = ⟪x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rot2D_apply_zero, rot2D_apply_one]
  have hcs := Real.cos_sq_add_sin_sq φ
  calc
    (Real.cos φ * y 0 - Real.sin φ * y 1) * (Real.cos φ * x 0 - Real.sin φ * x 1) +
        (Real.sin φ * y 0 + Real.cos φ * y 1) * (Real.sin φ * x 0 + Real.cos φ * x 1)
      = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (y 0 * x 0 + y 1 * x 1) := by ring
    _ = y 0 * x 0 + y 1 * x 1 := by rw [hcs, one_mul]

/-- `rot2D φ` preserves Euclidean norms on `ℝ²`. -/
theorem norm_rot2D (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖rot2D φ x‖ = ‖x‖ := by
  have hsq : ‖rot2D φ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rot2D]
  nlinarith [norm_nonneg (rot2D φ x), norm_nonneg x]

/-- Planar rotation `rot2D φ` packaged as a `LinearIsometryEquiv` on `EuclideanSpace ℝ (Fin 2)`. -/
def rot2DLinearIsometryEquiv (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rot2D φ
  invFun := rot2D (-φ)
  left_inv := rot2D_neg_rot2D φ
  right_inv := rot2D_rot2D_neg φ
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  norm_map' := norm_rot2D φ

@[simp]
theorem coe_rot2DLinearIsometryEquiv (φ : ℝ) :
    (rot2DLinearIsometryEquiv φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      rot2D φ :=
  (rfl)

/-- Rotating a fixed 2D planar spiral profile `U₀` around the origin by angle `φ`:
`U(ρ, φ) = U₀(R_{-φ} ρ)`. -/
def rotatedSpiralProfile {S : ℕ} (U₀ : EuclideanSpace ℝ (Fin 2) → (Fin S → ℝ))
    (ρ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) : Fin S → ℝ :=
  U₀ (rot2D (-φ) ρ)

/-- Definitional formula for `rotatedSpiralProfile`. -/
theorem rotatedSpiralProfile_def {S : ℕ} (U₀ : EuclideanSpace ℝ (Fin 2) → (Fin S → ℝ))
    (ρ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    rotatedSpiralProfile U₀ ρ φ = U₀ (rot2D (-φ) ρ) :=
  (rfl)

/-- `2π`-periodicity of `rotatedSpiralProfile` in the rotation phase `φ`. -/
theorem rotatedSpiralProfile_periodic {S : ℕ} (U₀ : EuclideanSpace ℝ (Fin 2) → (Fin S → ℝ))
    (ρ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    rotatedSpiralProfile U₀ ρ (φ + 2 * Real.pi) = rotatedSpiralProfile U₀ ρ φ := by
  simp only [rotatedSpiralProfile_def]
  congr 1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rot2D_apply_zero,
      show -(φ + 2 * Real.pi) = -φ - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  · simp only [Fin.mk_one, Fin.isValue, rot2D_apply_one,
      show -(φ + 2 * Real.pi) = -φ - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-- **Rotational invariance of the 2D Laplacian** for a rotated planar spiral profile:
`Δ₂ (x ↦ U₀(R_{-φ} x)_s)(ρ) = Δ₂ (x ↦ U₀(x)_s)(R_{-φ} ρ)`. -/
theorem laplacian_rotatedSpiralProfile {S : ℕ} (U₀ : EuclideanSpace ℝ (Fin 2) → (Fin S → ℝ))
    (ρ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) (s : Fin S) :
    Δ (fun x ↦ rotatedSpiralProfile U₀ x φ s) ρ =
      Δ (fun x ↦ U₀ x s) (rot2D (-φ) ρ) := by
  have hcomp : (fun x ↦ rotatedSpiralProfile U₀ x φ s) =
      (fun x ↦ U₀ x s) ∘ rot2DLinearIsometryEquiv (-φ) := by
    funext x
    rfl
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right]
  rfl

/-- Angular phase derivative `∂_φ U(ρ, φ)` of a rotated planar spiral profile `U₀(R_{-φ} ρ)`. -/
theorem hasDerivAt_rotatedSpiralProfile_phi {S : ℕ}
    {U₀ : EuclideanSpace ℝ (Fin 2) → (Fin S → ℝ)} {ρ : EuclideanSpace ℝ (Fin 2)} {φ : ℝ}
    (hU₀ : DifferentiableAt ℝ U₀ (rot2D (-φ) ρ)) :
    HasDerivAt (fun ψ ↦ rotatedSpiralProfile U₀ ρ ψ)
      (fderiv ℝ U₀ (rot2D (-φ) ρ) !₂[(rot2D (-φ) ρ) 1, -(rot2D (-φ) ρ) 0]) φ := by
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(rot2D (-φ) ρ) 1, -(rot2D (-φ) ρ) 0]
  have hpi : HasDerivAt (fun ψ (i : Fin 2) ↦ rot2D (-ψ) ρ i) (fun i ↦ v i) φ := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have hc : HasDerivAt (fun ψ : ℝ ↦ Real.cos (-ψ) * ρ 0 - Real.sin (-ψ) * ρ 1)
          ((-Real.sin (-φ) * (-1)) * ρ 0 - (Real.cos (-φ) * (-1)) * ρ 1) φ :=
        ((hasDerivAt_neg φ).cos.mul_const (ρ 0)).sub
          ((hasDerivAt_neg φ).sin.mul_const (ρ 1))
      convert hc using 1
      · rfl
      · change Real.sin (-φ) * ρ 0 + Real.cos (-φ) * ρ 1 = _
        ring
    · have hs : HasDerivAt (fun ψ : ℝ ↦ Real.sin (-ψ) * ρ 0 + Real.cos (-ψ) * ρ 1)
          ((Real.cos (-φ) * (-1)) * ρ 0 + (-Real.sin (-φ) * (-1)) * ρ 1) φ :=
        ((hasDerivAt_neg φ).sin.mul_const (ρ 0)).add
          ((hasDerivAt_neg φ).cos.mul_const (ρ 1))
      convert hs using 1
      · rfl
      · change -(Real.cos (-φ) * ρ 0 - Real.sin (-φ) * ρ 1) = _
        ring
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have hrot_d : HasDerivAt (fun ψ ↦ rot2D (-ψ) ρ) v φ :=
    e.hasFDerivAt.comp_hasDerivAt φ hpi
  exact hU₀.hasFDerivAt.comp_hasDerivAt φ hrot_d

/-- A 2D field `U : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin S → ℝ)` is a **2D rotating spiral wave
solution** with natural frequency `omega` if at every `(ρ, φ)` each spatial component is `C²` in
`ρ`, `U(ρ, ·)` is differentiable in `φ`, and `ω ∂_φ U = P Δ₂ U + F(U)`. -/
def IsRotatingSpiralWave2D {S : ℕ} (P : Fin S → ℝ) (F : (Fin S → ℝ) → (Fin S → ℝ))
    (omega : ℝ) (U : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin S → ℝ)) : Prop :=
  ∀ (ρ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ),
    (∀ s : Fin S, ContDiffAt ℝ 2 (fun x ↦ U x φ s) ρ) ∧
    HasDerivAt (fun ψ ↦ U ρ ψ) (deriv (fun ψ ↦ U ρ ψ) φ) φ ∧
    ∀ s : Fin S, omega * deriv (fun ψ ↦ U ρ ψ s) φ =
      P s * Δ (fun x ↦ U x φ s) ρ + F (U ρ φ) s

/-- Definitional unfolding lemma for `IsRotatingSpiralWave2D`. -/
theorem IsRotatingSpiralWave2D_def {S : ℕ} (P : Fin S → ℝ) (F : (Fin S → ℝ) → (Fin S → ℝ))
    (omega : ℝ) (U : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin S → ℝ)) :
    IsRotatingSpiralWave2D P F omega U ↔
      ∀ (ρ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ),
        (∀ s : Fin S, ContDiffAt ℝ 2 (fun x ↦ U x φ s) ρ) ∧
        HasDerivAt (fun ψ ↦ U ρ ψ) (deriv (fun ψ ↦ U ρ ψ) φ) φ ∧
        ∀ s : Fin S, omega * deriv (fun ψ ↦ U ρ ψ s) φ =
          P s * Δ (fun x ↦ U x φ s) ρ + F (U ρ φ) s :=
  Iff.rfl

/-- **Superscroll gradient-expansion ansatz (Eq. 6, `aps_paper.tex:333`)**:
`u(x, t) = U(ρ(x, t), φ(x, t)) + ũ(x, t)`. -/
def superscrollAnsatz {N S : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin S → ℝ))
    (rho : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin 2))
    (phi : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (uTilde : EuclideanSpace ℝ (Fin N) → ℝ → (Fin S → ℝ))
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : Fin S → ℝ :=
  U (rho x t) (phi x t) + uTilde x t

/-- Definitional formula for `superscrollAnsatz`. -/
theorem superscrollAnsatz_def {N S : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → ℝ → (Fin S → ℝ))
    (rho : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin 2))
    (phi : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (uTilde : EuclideanSpace ℝ (Fin N) → ℝ → (Fin S → ℝ))
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    superscrollAnsatz U rho phi uTilde x t = U (rho x t) (phi x t) + uTilde x t :=
  (rfl)

/-- **Phase-frequency decomposition (Eq. 6, `aps_paper.tex:334`)**:
`∂_t φ(σ, t) = ω + ω̃(σ, t)`. -/
def HasPhaseFrequencyDecomposition {M : Type*} (omega : ℝ) (omegaTilde : M → ℝ → ℝ)
    (phi : M → ℝ → ℝ) : Prop :=
  ∀ (σ : M) (t : ℝ), HasDerivAt (fun τ ↦ phi σ τ) (omega + omegaTilde σ t) t

end RotatingSpiralAnsatz

/-! ### 2. Moving tubular normal velocity and chain-rule Laplacian (Eq. 7) -/

section MovingTubularAndLinearizedRDE

/-- **Moving tubular normal velocity on the superfilament**: if a fixed ambient point `x` has
time-dependent tubular coordinates `(σ(τ), ρ(τ))` along an evolving superfilament `X(τ, ·)`
with orthonormal normal frame `(N₁(τ, ·), N₂(τ, ·))` and passes through the superfilament at time
`t` (`ρ(t) = 0`), then `dρ_c/dt(t) = -⟪N_c(t, σ(t)), ∂_t X(t, σ(t))⟫`. -/
theorem hasDerivAt_tubularNormalCoord_at_zero {N : ℕ}
    {X N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {σ : ℝ → EuclideanSpace ℝ (Fin (N - 2))} {ρ : ℝ → (Fin 2 → ℝ)}
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hchart : ∀ τ, x = X τ (σ τ) + ρ τ 0 • N₁ τ (σ τ) + ρ τ 1 • N₂ τ (σ τ))
    (hρ0 : ρ t = 0)
    (hX_diag : HasDerivAt (fun τ ↦ X τ (σ τ))
      (deriv (fun τ ↦ X τ (σ t)) t + fderiv ℝ (X t) (σ t) (deriv σ t)) t)
    (hN₁_diff : DifferentiableAt ℝ (fun τ ↦ N₁ τ (σ τ)) t)
    (hN₂_diff : DifferentiableAt ℝ (fun τ ↦ N₂ τ (σ τ)) t)
    (hρ_diff : DifferentiableAt ℝ ρ t)
    (hN_frame : IsOrthonormalNormalPairOn (X t) (N₁ t) (N₂ t) {σ t}) (c : Fin 2) :
    HasDerivAt (fun τ ↦ ρ τ c)
      (-⟪![N₁ t, N₂ t] c (σ t), deriv (fun τ ↦ X τ (σ t)) t⟫) t := by
  have hρc_d : ∀ j : Fin 2, HasDerivAt (fun τ ↦ ρ τ j) (deriv (fun τ ↦ ρ τ j) t) t :=
    fun j ↦ ((hasDerivAt_pi.mp hρ_diff.hasDerivAt) j).differentiableAt.hasDerivAt
  have hsmul₁ : HasDerivAt (fun τ ↦ ρ τ 0 • N₁ τ (σ τ))
      ((deriv (fun τ ↦ ρ τ 0) t) • N₁ t (σ t)) t :=
    ((hρc_d 0).smul hN₁_diff.hasDerivAt).congr_deriv (by simp [hρ0])
  have hsmul₂ : HasDerivAt (fun τ ↦ ρ τ 1 • N₂ τ (σ τ))
      ((deriv (fun τ ↦ ρ τ 1) t) • N₂ t (σ t)) t :=
    ((hρc_d 1).smul hN₂_diff.hasDerivAt).congr_deriv (by simp [hρ0])
  have htot := (hX_diag.add hsmul₁).add hsmul₂
  have hconst_d : HasDerivAt
      (fun τ ↦ X τ (σ τ) + ρ τ 0 • N₁ τ (σ τ) + ρ τ 1 • N₂ τ (σ τ)) 0 t := by
    have hc : (fun τ ↦ X τ (σ τ) + ρ τ 0 • N₁ τ (σ τ) + ρ τ 1 • N₂ τ (σ τ)) =
        fun _ : ℝ ↦ x := funext fun τ ↦ (hchart τ).symm
    rw [hc]
    exact hasDerivAt_const t x
  have hsum_zero :
      deriv (fun τ ↦ X τ (σ t)) t + fderiv ℝ (X t) (σ t) (deriv σ t) +
        (deriv (fun τ ↦ ρ τ 0) t) • N₁ t (σ t) +
        (deriv (fun τ ↦ ρ τ 1) t) • N₂ t (σ t) = 0 :=
    htot.unique hconst_d
  obtain ⟨hmem₁, hmem₂, hn₁, hn₂, h12⟩ :=
    (isOrthonormalNormalPairOn_iff (X t) (N₁ t) (N₂ t) {σ t}).mp hN_frame (σ t)
      (Set.mem_singleton _)
  have htan_orth : ∀ j : Fin 2,
      ⟪![N₁ t, N₂ t] j (σ t), fderiv ℝ (X t) (σ t) (deriv σ t)⟫ = 0 := by
    intro j
    fin_cases j
    · exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hmem₁
    · exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hmem₂
  have hinner_eq := congrArg (fun w ↦ ⟪![N₁ t, N₂ t] c (σ t), w⟫) hsum_zero
  rw [inner_zero_right, inner_add_right, inner_add_right, inner_add_right, htan_orth c, add_zero,
    real_inner_smul_right, real_inner_smul_right] at hinner_eq
  have hval : deriv (fun τ ↦ ρ τ c) t =
      -⟪![N₁ t, N₂ t] c (σ t), deriv (fun τ ↦ X τ (σ t)) t⟫ := by
    fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hinner_eq ⊢
    · have h11 : ⟪N₁ t (σ t), N₁ t (σ t)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
      rw [h11, h12, mul_one, mul_zero, add_zero] at hinner_eq
      linarith
    · have h22 : ⟪N₂ t (σ t), N₂ t (σ t)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
      have h21 : ⟪N₂ t (σ t), N₁ t (σ t)⟫ = 0 := by rw [real_inner_comm]; exact h12
      rw [h21, h22, mul_zero, mul_one, add_zero] at hinner_eq
      linarith
  rw [← hval]
  exact hρc_d c

private theorem fderiv_clm_comp_apply_diag {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : E → E →L[ℝ] F} {M : E → F →L[ℝ] G} {x : E}
    (hL : DifferentiableAt ℝ L x) (hM : DifferentiableAt ℝ M x) (v : E) :
    fderiv ℝ (fun y ↦ M y (L y v)) x v =
      fderiv ℝ M x v (L x v) + M x (fderiv ℝ L x v v) := by
  have hdL : HasFDerivAt (fun y ↦ L y v) ((fderiv ℝ L x).flip v) x :=
    (hL.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp)
  have hdM := hM.hasFDerivAt.clm_apply hdL
  rw [add_comm]
  simpa using congrArg (fun T : E →L[ℝ] G ↦ T v) hdM.fderiv

/-- **Chain rule for the Euclidean Laplacian along orthonormal normal coordinates**:
if `ρ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 2)` is `C²` at `x₀` and the gradients of
its two components `ρ₀, ρ₁` are orthonormal at `x₀`, then for any `g : EuclideanSpace ℝ (Fin 2) →
ℝ` that is `C²` at `ρ x₀`,
`Δ_N (g ∘ ρ)(x₀) = Δ_2 g (ρ x₀) + ∑ c : Fin 2, Δ_N ρ_c (x₀) * ∂_{ρ^c} g (ρ x₀)`. -/
theorem laplacian_comp_orthonormal_submersion {N : ℕ}
    {ρ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 2)}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hρ : ContDiffAt ℝ 2 ρ x₀)
    (hon : Orthonormal ℝ (fun c : Fin 2 ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
        (fderiv ℝ (fun x ↦ ρ x c) x₀)))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiffAt ℝ 2 g (ρ x₀)) :
    Δ (g ∘ ρ) x₀ =
      Δ g (ρ x₀) +
        ∑ c : Fin 2, Δ (fun x ↦ ρ x c) x₀ * fderiv ℝ g (ρ x₀) (EuclideanSpace.single c 1) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hcomp_cd : ContDiffAt ℝ 2 (g ∘ ρ) x₀ := hg.comp x₀ hρ
  have hdiff_comp : DifferentiableAt ℝ (fderiv ℝ (g ∘ ρ)) x₀ :=
    (hcomp_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdiff_ρ : DifferentiableAt ℝ (fderiv ℝ ρ) x₀ :=
    (hρ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdiff_g : DifferentiableAt ℝ (fderiv ℝ g) (ρ x₀) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnhds_ρ : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ ρ y :=
    (hρ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hnhds_g : ∀ᶠ z in 𝓝 (ρ x₀), DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hnhds_gρ : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g (ρ y) :=
    (hρ.continuousAt.tendsto).eventually hnhds_g
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff_comp]
  have hterm : ∀ i : Fin N,
      fderiv ℝ (fun y ↦ fderiv ℝ (g ∘ ρ) y (b i)) x₀ (b i) =
        fderiv ℝ (fderiv ℝ g) (ρ x₀) (fderiv ℝ ρ x₀ (b i)) (fderiv ℝ ρ x₀ (b i)) +
          fderiv ℝ g (ρ x₀) (fderiv ℝ (fderiv ℝ ρ) x₀ (b i) (b i)) := by
    intro i
    have hev : (fun y ↦ fderiv ℝ (g ∘ ρ) y (b i)) =ᶠ[𝓝 x₀]
        fun y ↦ fderiv ℝ g (ρ y) (fderiv ℝ ρ y (b i)) := by
      filter_upwards [hnhds_ρ, hnhds_gρ] with y hyρ hyg
      rw [fderiv_comp y hyg hyρ, ContinuousLinearMap.comp_apply]
    rw [Filter.EventuallyEq.fderiv_eq hev]
    have hM : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g (ρ y)) x₀ :=
      hdiff_g.comp x₀ (hρ.differentiableAt (by norm_num))
    rw [fderiv_clm_comp_apply_diag hdiff_ρ hM (b i)]
    have hfM : fderiv ℝ (fun y ↦ fderiv ℝ g (ρ y)) x₀ =
        (fderiv ℝ (fderiv ℝ g) (ρ x₀)).comp (fderiv ℝ ρ x₀) :=
      fderiv_comp x₀ hdiff_g (hρ.differentiableAt (by norm_num))
    rw [hfM, ContinuousLinearMap.comp_apply]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · let n : Fin 2 → EuclideanSpace ℝ (Fin N) := fun c ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ (fun x ↦ ρ x c) x₀)
    have hcoord : ∀ (c : Fin 2) (v : EuclideanSpace ℝ (Fin N)),
        fderiv ℝ ρ x₀ v c = ⟪n c, v⟫ := by
      intro c v
      have hp : fderiv ℝ (fun x ↦ ρ x c) x₀ =
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c).comp (fderiv ℝ ρ x₀) := by
        have hproj : (fun x ↦ ρ x c) =
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c) ∘ ρ := rfl
        rw [hproj, fderiv_comp x₀
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c).differentiableAt
          (hρ.differentiableAt (by norm_num)), ContinuousLinearMap.fderiv]
      calc
        fderiv ℝ ρ x₀ v c = fderiv ℝ (fun x ↦ ρ x c) x₀ v := by
          rw [hp, ContinuousLinearMap.comp_apply]; rfl
        _ = ⟪n c, v⟫ := by
          simp [n, InnerProductSpace.toDual_symm_apply]
    have hdecomp_v : ∀ v : EuclideanSpace ℝ (Fin N),
        fderiv ℝ ρ x₀ v =
          ⟪n 0, v⟫ • EuclideanSpace.single (0 : Fin 2) 1 +
            ⟪n 1, v⟫ • EuclideanSpace.single (1 : Fin 2) 1 := by
      intro v
      ext c
      fin_cases c <;> simp [hcoord]
    let B := fderiv ℝ (fderiv ℝ g) (ρ x₀)
    have hparseval : ∀ c d : Fin 2, ∑ i : Fin N, ⟪n c, b i⟫ * ⟪n d, b i⟫ = ⟪n c, n d⟫ := by
      intro c d
      have hp := b.sum_inner_mul_inner (n c) (n d)
      simpa only [real_inner_comm] using hp
    have h00 : ∑ i : Fin N, ⟪n 0, b i⟫ * ⟪n 0, b i⟫ = 1 := by
      rw [hparseval 0 0, real_inner_self_eq_norm_sq, hon.norm_eq_one 0, one_pow]
    have h11 : ∑ i : Fin N, ⟪n 1, b i⟫ * ⟪n 1, b i⟫ = 1 := by
      rw [hparseval 1 1, real_inner_self_eq_norm_sq, hon.norm_eq_one 1, one_pow]
    have h01 : ∑ i : Fin N, ⟪n 0, b i⟫ * ⟪n 1, b i⟫ = 0 := by
      rw [hparseval 0 1]
      exact orthonormal_iff_ite.mp hon 0 1 |>.trans (by simp)
    have h10 : ∑ i : Fin N, ⟪n 1, b i⟫ * ⟪n 0, b i⟫ = 0 := by
      rw [hparseval 1 0]
      exact orthonormal_iff_ite.mp hon 1 0 |>.trans (by simp)
    let b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
    have hB_diag : ∀ v : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fun z ↦ fderiv ℝ g z v) (ρ x₀) v = B v v := by
      intro v
      have hc : (fun z ↦ fderiv ℝ g z v) =
          (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ g) := rfl
      rw [hc, fderiv_comp (ρ x₀)
        (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt hdiff_g,
        ContinuousLinearMap.fderiv]
      rfl
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b₂ hdiff_g, Fin.sum_univ_two,
      hB_diag (b₂ 0), hB_diag (b₂ 1)]
    simp only [b₂, EuclideanSpace.basisFun_apply]
    change ∑ i : Fin N, B (fderiv ℝ ρ x₀ (b i)) (fderiv ℝ ρ x₀ (b i)) =
      B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    have hexp : ∀ i : Fin N,
        B (fderiv ℝ ρ x₀ (b i)) (fderiv ℝ ρ x₀ (b i)) =
          (⟪n 0, b i⟫ * ⟪n 0, b i⟫) *
              B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
            (⟪n 0, b i⟫ * ⟪n 1, b i⟫) *
              B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
            (⟪n 1, b i⟫ * ⟪n 0, b i⟫) *
              B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
            (⟪n 1, b i⟫ * ⟪n 1, b i⟫) *
              B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
      intro i
      simp only [hdecomp_v (b i), map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, h00, h01, h10, h11]
    ring
  · have hρ_diag : ∀ i : Fin N,
        fderiv ℝ (fderiv ℝ ρ) x₀ (b i) (b i) =
          fderiv ℝ (fun y ↦ fderiv ℝ ρ y (b i)) x₀ (b i) := by
      intro i
      have hc : (fun y ↦ fderiv ℝ ρ y (b i)) =
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (b i)) ∘ (fderiv ℝ ρ) := rfl
      rw [hc, fderiv_comp x₀
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (b i)).differentiableAt hdiff_ρ,
        ContinuousLinearMap.fderiv]
      rfl
    have hsum_vec : (∑ i : Fin N, fderiv ℝ (fderiv ℝ ρ) x₀ (b i) (b i)) = Δ ρ x₀ := by
      simp_rw [hρ_diag]
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff_ρ]
    rw [← map_sum, hsum_vec]
    have hcomp_c : ∀ c : Fin 2, Δ ρ x₀ c = Δ (fun x ↦ ρ x c) x₀ := by
      intro c
      have hp : (fun x ↦ ρ x c) =
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c) ∘ ρ := rfl
      rw [hp, hρ.laplacian_CLM_comp_left
        (l := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) c)]
      rfl
    have hvec : Δ ρ x₀ =
        Δ (fun x ↦ ρ x 0) x₀ • EuclideanSpace.single (0 : Fin 2) 1 +
          Δ (fun x ↦ ρ x 1) x₀ • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext c
      fin_cases c <;> simp [hcomp_c]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Fin.sum_univ_two]

/-- **Repaired leading-order linearized RDE right-hand side (Eq. 7, `aps_paper.tex:341–348`)**:
`∑ c : Fin 2, (P • divN c + vN c • 1) * ∂_{ρ^c} U - ω̃ • ∂_φ U`.
Note the `- ω̃ ∂_φ U` phase-modulation term (replacing the typographical `+ ω ∂_φ U` in
`aps_paper.tex` line 347). -/
def linearizedRDERhsRepaired {S : ℕ} (P : Fin S → ℝ) (divN vN : Fin 2 → ℝ) (omegaTilde : ℝ)
    (dUdRho : Fin 2 → (Fin S → ℝ)) (dUdPhi : Fin S → ℝ) : Fin S → ℝ :=
  (∑ c : Fin 2, ((Matrix.diagonal P).mulVec (fun _ ↦ divN c) + fun _ ↦ vN c) * dUdRho c) -
    omegaTilde • dUdPhi

/-- Definitional formula for `linearizedRDERhsRepaired`. -/
theorem linearizedRDERhsRepaired_def {S : ℕ} (P : Fin S → ℝ) (divN vN : Fin 2 → ℝ)
    (omegaTilde : ℝ) (dUdRho : Fin 2 → (Fin S → ℝ)) (dUdPhi : Fin S → ℝ) :
    linearizedRDERhsRepaired P divN vN omegaTilde dUdRho dUdPhi =
      (∑ c : Fin 2, ((Matrix.diagonal P).mulVec (fun _ ↦ divN c) + fun _ ↦ vN c) * dUdRho c) -
        omegaTilde • dUdPhi :=
  (rfl)

/-- **Literal (unrepaired) Eq. (7) right-hand side (`aps_paper.tex:347`)** with `+ ω ∂_φ U` in place
of `- ω̃ ∂_φ U`, retained to state the exact discrepancy and counterexample in `README.md`
(`## Formalization Notes`). -/
def linearizedRDERhsLiteral {S : ℕ} (P : Fin S → ℝ) (divN vN : Fin 2 → ℝ) (omega : ℝ)
    (dUdRho : Fin 2 → (Fin S → ℝ)) (dUdPhi : Fin S → ℝ) : Fin S → ℝ :=
  (∑ c : Fin 2, ((Matrix.diagonal P).mulVec (fun _ ↦ divN c) + fun _ ↦ vN c) * dUdRho c) +
    omega • dUdPhi

/-- Definitional formula for `linearizedRDERhsLiteral`. -/
theorem linearizedRDERhsLiteral_def {S : ℕ} (P : Fin S → ℝ) (divN vN : Fin 2 → ℝ) (omega : ℝ)
    (dUdRho : Fin 2 → (Fin S → ℝ)) (dUdPhi : Fin S → ℝ) :
    linearizedRDERhsLiteral P divN vN omega dUdRho dUdPhi =
      (∑ c : Fin 2, ((Matrix.diagonal P).mulVec (fun _ ↦ divN c) + fun _ ↦ vN c) * dUdRho c) +
        omega • dUdPhi :=
  (rfl)

/-- **Exact leading-order residual identity deriving Eq. (7)**: when `U` solves the 2D rotating
spiral wave equation `ω ∂_φ U = P Δ₂ U + F(U)`, subtracting the 2D spiral balance from the
moving-tubular expansion cancels `ω ∂_φ U` against `P Δ₂ U + F(U)` and produces
`linearizedRDERhsRepaired` with `- ω̃ ∂_φ U`. -/
theorem linearizedRDE_repaired_eq {S : ℕ} (P : Fin S → ℝ) (F : (Fin S → ℝ) → (Fin S → ℝ))
    (omega omegaTilde : ℝ) (divN vN : Fin 2 → ℝ)
    (Uval lap2U dUdPhi : Fin S → ℝ) (dUdRho : Fin 2 → (Fin S → ℝ))
    (hspiral : omega • dUdPhi = (Matrix.diagonal P).mulVec lap2U + F Uval) :
    ((Matrix.diagonal P).mulVec
        (lap2U + ∑ c : Fin 2, divN c • dUdRho c) + F Uval) -
      ((-∑ c : Fin 2, vN c • dUdRho c) + (omega + omegaTilde) • dUdPhi) =
      linearizedRDERhsRepaired P divN vN omegaTilde dUdRho dUdPhi := by
  ext s
  have hs := congrFun hspiral s
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec_diagonal, smul_eq_mul] at hs
  simp only [linearizedRDERhsRepaired, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.mul_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two, smul_eq_mul]
  linarith

end MovingTubularAndLinearizedRDE

/-! ### 3. Period-averaging solvability and superfilament equations of motion (Eqs. 8–9) -/

section EquationsOfMotion

/-- The `2 × 2` Levi-Civita symbol `ε = [[0, 1], [-1, 0]]` (`aps_paper.tex`, line 353). -/
def leviCivita2D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun c d : Fin 2 ↦ if c = d then 0 else if c = 0 then 1 else -1

@[simp]
theorem leviCivita2D_zero_zero : leviCivita2D 0 0 = 0 := by simp [leviCivita2D]

@[simp]
theorem leviCivita2D_zero_one : leviCivita2D 0 1 = 1 := by simp [leviCivita2D]

@[simp]
theorem leviCivita2D_one_zero : leviCivita2D 1 0 = -1 := by simp [leviCivita2D]

@[simp]
theorem leviCivita2D_one_one : leviCivita2D 1 1 = 0 := by simp [leviCivita2D]

/-- **Period-averaged Fredholm solvability projection (`aps_paper.tex`, lines 349–351)**:
projecting the linearized RDE source against the translational response functions `W^d(φ)` and
averaging over one rotation period `φ ∈ [0, 2π]` yields the normal velocity components
`vN d = -γ₁ divN d - γ₂ ∑_c ε_{dc} divN c`. -/
theorem superfilament_eom_components_of_solvability {V : Type*}
    (innerProd : V → V → ℝ) (W : Fin 2 → ℝ → V)
    (dUdRho : Fin 2 → ℝ → V) (P_dUdRho : Fin 2 → ℝ → V) (dUdPhi : ℝ → V)
    (divN vN : Fin 2 → ℝ) (omegaTilde gamma1 gamma2 : ℝ)
    (hbiorth : ∀ d c : Fin 2,
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (dUdRho c φ) =
        if d = c then 1 else 0)
    (hrot_orth : ∀ d : Fin 2,
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (dUdPhi φ) = 0)
    (htension : ∀ d c : Fin 2,
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (P_dUdRho c φ) =
        gamma1 * (if d = c then 1 else 0) + gamma2 * leviCivita2D d c)
    (hint : ∀ d : Fin 2,
      (∀ c : Fin 2, IntervalIntegrable (fun φ ↦ innerProd (W d φ) (P_dUdRho c φ)) volume 0
        (2 * Real.pi)) ∧
      (∀ c : Fin 2, IntervalIntegrable (fun φ ↦ innerProd (W d φ) (dUdRho c φ)) volume 0
        (2 * Real.pi)) ∧
      IntervalIntegrable (fun φ ↦ innerProd (W d φ) (dUdPhi φ)) volume 0 (2 * Real.pi))
    (hsolv : ∀ d : Fin 2,
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((∑ c : Fin 2, (divN c * innerProd (W d φ) (P_dUdRho c φ) +
          vN c * innerProd (W d φ) (dUdRho c φ))) -
          omegaTilde * innerProd (W d φ) (dUdPhi φ)) = 0) (d : Fin 2) :
    vN d = -gamma1 * divN d - gamma2 * ∑ c : Fin 2, leviCivita2D d c * divN c := by
  obtain ⟨hP_int, hU_int, hPhi_int⟩ := hint d
  have hsum_int : ∀ c : Fin 2,
      IntervalIntegrable
        (fun φ ↦ divN c * innerProd (W d φ) (P_dUdRho c φ) +
          vN c * innerProd (W d φ) (dUdRho c φ))
        volume 0 (2 * Real.pi) :=
    fun c ↦ ((hP_int c).const_mul (divN c)).add ((hU_int c).const_mul (vN c))
  have h0 := hsolv d
  simp_rw [Fin.sum_univ_two] at h0
  rw [intervalIntegral.integral_sub ((hsum_int 0).add (hsum_int 1)) (hPhi_int.const_mul omegaTilde),
    intervalIntegral.integral_add (hsum_int 0) (hsum_int 1),
    intervalIntegral.integral_const_mul, mul_sub,
    show (2 * Real.pi)⁻¹ *
        (omegaTilde * ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (dUdPhi φ)) =
      omegaTilde *
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (dUdPhi φ)) by
      ring,
    hrot_orth d, mul_zero, sub_zero, mul_add] at h0
  have hterm : ∀ c : Fin 2,
      (2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (divN c * innerProd (W d φ) (P_dUdRho c φ) +
              vN c * innerProd (W d φ) (dUdRho c φ)) =
        divN c * (gamma1 * (if d = c then 1 else 0) + gamma2 * leviCivita2D d c) +
          vN c * (if d = c then 1 else 0) := by
    intro c
    rw [intervalIntegral.integral_add ((hP_int c).const_mul _) ((hU_int c).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    calc
      (2 * Real.pi)⁻¹ *
          ((divN c * ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (P_dUdRho c φ)) +
            vN c * ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (dUdRho c φ))
        = divN c * ((2 * Real.pi)⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (P_dUdRho c φ)) +
            vN c * ((2 * Real.pi)⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), innerProd (W d φ) (dUdRho c φ)) := by ring
      _ = divN c * (gamma1 * (if d = c then 1 else 0) + gamma2 * leviCivita2D d c) +
            vN c * (if d = c then 1 else 0) := by rw [htension d c, hbiorth d c]
  rw [hterm 0, hterm 1] at h0
  simp only [Fin.sum_univ_two]
  fin_cases d <;> simp at h0 ⊢ <;> linarith

/-- **Superfilament equation of motion in divergence form (Eq. 8, `aps_paper.tex:351`)**:
`∂_t X = -γ₁ ∑_c div(N_c) N_c - γ₂ ∑_{c,d} ε_{cd} div(N_d) N_c`. -/
def superfilamentEOMDivRhs {N : ℕ} (gamma1 gamma2 : ℝ)
    (N₁ N₂ : EuclideanSpace ℝ (Fin N)) (divN : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin N) :=
  -gamma1 • (∑ c : Fin 2, divN c • ![N₁, N₂] c) -
    gamma2 • (∑ c : Fin 2, ∑ d : Fin 2, (leviCivita2D c d * divN d) • ![N₁, N₂] c)

/-- Definitional formula for `superfilamentEOMDivRhs`. -/
theorem superfilamentEOMDivRhs_def {N : ℕ} (gamma1 gamma2 : ℝ)
    (N₁ N₂ : EuclideanSpace ℝ (Fin N)) (divN : Fin 2 → ℝ) :
    superfilamentEOMDivRhs gamma1 gamma2 N₁ N₂ divN =
      -gamma1 • (∑ c : Fin 2, divN c • ![N₁, N₂] c) -
        gamma2 • (∑ c : Fin 2, ∑ d : Fin 2, (leviCivita2D c d * divN d) • ![N₁, N₂] c) :=
  (rfl)

/-- **Superfilament equation of motion in mean-curvature form (Eq. 9, `aps_paper.tex:355`)**:
`∂_t X = γ₁ H + γ₂ ε̄ · H`, where `ε̄ · H = normalRot90 N₁ N₂ H = ⟪N₂, H⟫ N₁ - ⟪N₁, H⟫ N₂`. -/
def superfilamentEOMMeanCurvatureRhs {N : ℕ} (gamma1 gamma2 : ℝ)
    (N₁ N₂ H : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  gamma1 • H + gamma2 • normalRot90 N₁ N₂ H

/-- Definitional formula for `superfilamentEOMMeanCurvatureRhs`. -/
theorem superfilamentEOMMeanCurvatureRhs_def {N : ℕ} (gamma1 gamma2 : ℝ)
    (N₁ N₂ H : EuclideanSpace ℝ (Fin N)) :
    superfilamentEOMMeanCurvatureRhs gamma1 gamma2 N₁ N₂ H =
      gamma1 • H + gamma2 • normalRot90 N₁ N₂ H :=
  (rfl)

/-- **Equivalence between Eq. (8) and Eq. (9) (`aps_paper.tex:351–356`)**: when `H` lies in the
codimension-2 normal plane `span {N₁, N₂}` and `div(N_c) = -⟪N_c, H⟫` (Eq. 5), the divergence
form `superfilamentEOMDivRhs` equals the mean-curvature form `superfilamentEOMMeanCurvatureRhs`. -/
theorem superfilamentEOMDivRhs_eq_meanCurvatureRhs {N : ℕ} (gamma1 gamma2 : ℝ)
    {N₁ N₂ H : EuclideanSpace ℝ (Fin N)} (h₁ : ‖N₁‖ = 1) (h₂ : ‖N₂‖ = 1)
    (h₁₂ : ⟪N₁, N₂⟫ = 0) (hH : H ∈ Submodule.span ℝ ({N₁, N₂} : Set (EuclideanSpace ℝ (Fin N))))
    {divN : Fin 2 → ℝ} (hdiv : ∀ c : Fin 2, divN c = -⟪![N₁, N₂] c, H⟫) :
    superfilamentEOMDivRhs gamma1 gamma2 N₁ N₂ divN =
      superfilamentEOMMeanCurvatureRhs gamma1 gamma2 N₁ N₂ H := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hH
  have hn₁ : ⟪N₁, N₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have hn₂ : ⟪N₂, N₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have h21 : ⟪N₂, N₁⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
  have hd0 : divN 0 = -a := by
    rw [hdiv 0]
    simp [inner_add_right, real_inner_smul_right, h₁, h₁₂]
  have hd1 : divN 1 = -b := by
    rw [hdiv 1]
    simp [inner_add_right, real_inner_smul_right, h₂, h21]
  have hrot : normalRot90 N₁ N₂ (a • N₁ + b • N₂) = b • N₁ - a • N₂ := by
    simp only [normalRot90_apply, inner_add_right, real_inner_smul_right, hn₁, hn₂, h₁₂, h21]
    module
  rw [superfilamentEOMDivRhs_def, superfilamentEOMMeanCurvatureRhs_def, hrot]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    leviCivita2D_zero_zero, leviCivita2D_zero_one, leviCivita2D_one_zero, leviCivita2D_one_one,
    hd0, hd1]
  module

/-- **`SO(2)` frame gauge invariance of Eq. (9)**: rotating `(N₁, N₂)` by any angle `θ` leaves
`superfilamentEOMMeanCurvatureRhs` unchanged. -/
theorem superfilamentEOMMeanCurvatureRhs_so2_invariant {N : ℕ} (gamma1 gamma2 : ℝ)
    (N₁ N₂ H : EuclideanSpace ℝ (Fin N)) (θ : ℝ) :
    superfilamentEOMMeanCurvatureRhs gamma1 gamma2
        (Real.cos θ • N₁ + Real.sin θ • N₂) (-Real.sin θ • N₁ + Real.cos θ • N₂) H =
      superfilamentEOMMeanCurvatureRhs gamma1 gamma2 N₁ N₂ H := by
  simp only [superfilamentEOMMeanCurvatureRhs_def, normalRot90_so2_invariant]

/-- **Stationarity equivalence (`aps_paper.tex:374`)**: for non-degenerate filament tension
(`γ₁² + γ₂² ≠ 0`), a superfilament moving by Eq. (9) is stationary (`∂_t X = 0`) if and only if
its mean curvature vanishes (`H = 0`). -/
theorem superfilamentEOMMeanCurvatureRhs_eq_zero_iff {N : ℕ} {gamma1 gamma2 : ℝ}
    (hγ : gamma1 ^ 2 + gamma2 ^ 2 ≠ 0) {N₁ N₂ H : EuclideanSpace ℝ (Fin N)}
    (h₁ : ‖N₁‖ = 1) (h₂ : ‖N₂‖ = 1) (h₁₂ : ⟪N₁, N₂⟫ = 0)
    (hH : H ∈ Submodule.span ℝ ({N₁, N₂} : Set (EuclideanSpace ℝ (Fin N)))) :
    superfilamentEOMMeanCurvatureRhs gamma1 gamma2 N₁ N₂ H = 0 ↔ H = 0 := by
  rw [superfilamentEOMMeanCurvatureRhs_def,
    linear_comb_normalRot90_eq_zero_iff h₁ h₂ h₁₂ hH gamma1 gamma2]
  have hnot : ¬(gamma1 = 0 ∧ gamma2 = 0) := by
    rintro ⟨rfl, rfl⟩
    norm_num at hγ
  simp [hnot]

/-- **3D Biktashev–Holden–Zhang reduction (`N = 3`, `aps_paper.tex:370`)**: for a classical 3D
filament curve with curvature `k`, unit normal `Nvec`, and unit binormal `Bvec` orthogonal to
`Nvec` (oriented with `(N₁, N₂) = (Bvec, Nvec)` so `ε̄ · Nvec = +Bvec`), substituting `H = k • Nvec`
into Eq. (9) yields `∂_t X = γ₁ k Nvec + γ₂ k Bvec`. -/
theorem superfilamentEOMMeanCurvatureRhs_dim3_biktashev (gamma1 gamma2 k : ℝ)
    {Nvec Bvec : EuclideanSpace ℝ (Fin 3)} (hN : ‖Nvec‖ = 1) (hNB : ⟪Nvec, Bvec⟫ = 0) :
    superfilamentEOMMeanCurvatureRhs gamma1 gamma2 Bvec Nvec (k • Nvec) =
      (gamma1 * k) • Nvec + (gamma2 * k) • Bvec := by
  have hn1 : ⟪Nvec, Nvec⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hbn : ⟪Bvec, Nvec⟫ = 0 := by rw [real_inner_comm]; exact hNB
  rw [superfilamentEOMMeanCurvatureRhs_def]
  simp only [normalRot90_apply, real_inner_smul_right, hn1, hbn]
  module

end EquationsOfMotion

end Papers.arxiv_2304_14861

end
