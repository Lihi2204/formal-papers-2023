module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02725.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-!
# Quadratic Coupling Expansion and Higher-Order Interaction Kernels

Second-order Taylor expansion of the pairwise coupling function in isostable coordinates and
third-order unaveraged phase interaction kernels for Nicks, Allen, and Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`):

1. **Quadratic coupling expansion coefficients**: `couplingQuadK1` ($K_1$), `couplingQuadK2`
   ($K_2$), and `couplingQuadL` ($L$), their zero-Hessian specializations for linear coupling,
   and the exact degree-by-degree vector expansion identity `couplingQuad_expansion_eq` with
   explicit cubic and quartic remainder terms.
2. **Third-order unaveraged interaction kernels and inner-product expansion**: the quadratic-in-
   isostable interaction kernels `interactionH7` ($h_7$), `interactionH8` ($h_8$), and
   `interactionH9` ($h_9$), their zero-Hessian specializations, and the exact inner-product
   expansion `inner_couplingQuad_expansion` unifying the zeroth-, first-, and second-order
   coefficients `interactionH1`, `interactionH2`, `interactionH3` (from
   `Papers.«arxiv-2310.02725».Defs`) with `interactionH7`, `interactionH8`, `interactionH9`.

## Main declarations

- `Papers.«arxiv-2310.02725».couplingQuadK1`,
  `Papers.«arxiv-2310.02725».couplingQuadK2`,
  `Papers.«arxiv-2310.02725».couplingQuadL`,
  `Papers.«arxiv-2310.02725».couplingQuadK1_zero_hessian`,
  `Papers.«arxiv-2310.02725».couplingQuadK2_zero_hessian`,
  `Papers.«arxiv-2310.02725».couplingQuadL_zero_hessian`,
  `Papers.«arxiv-2310.02725».couplingQuad_expansion_eq`:
  quadratic coupling coefficients $K_1, K_2, L$, zero-Hessian specializations, and exact
  second-order Taylor expansion in $(\psi_i, \psi_j)$.
- `Papers.«arxiv-2310.02725».interactionH7`,
  `Papers.«arxiv-2310.02725».interactionH8`,
  `Papers.«arxiv-2310.02725».interactionH9`,
  `Papers.«arxiv-2310.02725».interactionH7_zero_hessian`,
  `Papers.«arxiv-2310.02725».interactionH8_zero_hessian`,
  `Papers.«arxiv-2310.02725».interactionH9_zero_hessian`:
  third-order unaveraged phase interaction kernels $h_7, h_8, h_9$ and linear-coupling
  specializations.
- `Papers.«arxiv-2310.02725».inner_couplingQuad_expansion`:
  exact inner-product expansion against $Z^{(0)} + \psi_i Z^{(1)} + \psi_i^2 Z^{(2)}$ recovering
  $h_1, h_2, h_3$ in degrees $0, 1$ and $h_7, h_8, h_9$ in degree $2$.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- Section 2.2 (`\label{sec:backgroundiso}`, `\label{eq:expG}`, `\label{eq:couplingexp}`,
  lines 171–199): `couplingQuadK1`, `couplingQuadK2`, `couplingQuadL`,
  `couplingQuadK1_zero_hessian`, `couplingQuadK2_zero_hessian`, `couplingQuadL_zero_hessian`,
  `couplingQuad_expansion_eq`.
- Appendix C (`\label{sec:AppendixC}`, lines 1051–1057): `interactionH7`, `interactionH8`,
  `interactionH9`, `interactionH7_zero_hessian`, `interactionH8_zero_hessian`,
  `interactionH9_zero_hessian`, `inner_couplingQuad_expansion`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open Dynamics Filter MeasureTheory
open scoped RealInnerProductSpace

section QuadraticCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Quadratic coupling expansion coefficients -/

/-- Quadratic self-isostable coupling coefficient
$K_1(\theta_i, \theta_j) = J_1(\theta_i, \theta_j) g^{(2)}(\theta_i)
+ \frac{1}{2} H_{11}(\theta_i, \theta_j)(g^{(1)}(\theta_i), g^{(1)}(\theta_i))$. -/
noncomputable def couplingQuadK1 (g₁ g₂ : ℝ → E) (J₁ : ℝ → ℝ → E →L[ℝ] E)
    (H₁₁ : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E) (θᵢ θⱼ : ℝ) : E :=
  J₁ θᵢ θⱼ (g₂ θᵢ) + (2 : ℝ)⁻¹ • H₁₁ θᵢ θⱼ (g₁ θᵢ) (g₁ θᵢ)

/-- Quadratic neighbor-isostable coupling coefficient
$K_2(\theta_i, \theta_j) = J_2(\theta_i, \theta_j) g^{(2)}(\theta_j)
+ \frac{1}{2} H_{22}(\theta_i, \theta_j)(g^{(1)}(\theta_j), g^{(1)}(\theta_j))$. -/
noncomputable def couplingQuadK2 (g₁ g₂ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E)
    (H₂₂ : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E) (θᵢ θⱼ : ℝ) : E :=
  J₂ θᵢ θⱼ (g₂ θⱼ) + (2 : ℝ)⁻¹ • H₂₂ θᵢ θⱼ (g₁ θⱼ) (g₁ θⱼ)

/-- Quadratic cross-isostable coupling coefficient
$L(\theta_i, \theta_j) = \frac{1}{2} (H_{12}(\theta_i, \theta_j)(g^{(1)}(\theta_i),
g^{(1)}(\theta_j)) + H_{21}(\theta_i, \theta_j)(g^{(1)}(\theta_j), g^{(1)}(\theta_i)))$. -/
noncomputable def couplingQuadL (g₁ : ℝ → E) (H₁₂ H₂₁ : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E)
    (θᵢ θⱼ : ℝ) : E :=
  (2 : ℝ)⁻¹ • (H₁₂ θᵢ θⱼ (g₁ θᵢ) (g₁ θⱼ) + H₂₁ θᵢ θⱼ (g₁ θⱼ) (g₁ θᵢ))

theorem couplingQuadK1_def (g₁ g₂ : ℝ → E) (J₁ : ℝ → ℝ → E →L[ℝ] E)
    (H₁₁ : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    couplingQuadK1 g₁ g₂ J₁ H₁₁ θᵢ θⱼ =
      J₁ θᵢ θⱼ (g₂ θᵢ) + (2 : ℝ)⁻¹ • H₁₁ θᵢ θⱼ (g₁ θᵢ) (g₁ θᵢ) :=
  rfl

theorem couplingQuadK2_def (g₁ g₂ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E)
    (H₂₂ : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    couplingQuadK2 g₁ g₂ J₂ H₂₂ θᵢ θⱼ =
      J₂ θᵢ θⱼ (g₂ θⱼ) + (2 : ℝ)⁻¹ • H₂₂ θᵢ θⱼ (g₁ θⱼ) (g₁ θⱼ) :=
  rfl

theorem couplingQuadL_def (g₁ : ℝ → E) (H₁₂ H₂₁ : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E)
    (θᵢ θⱼ : ℝ) :
    couplingQuadL g₁ H₁₂ H₂₁ θᵢ θⱼ =
      (2 : ℝ)⁻¹ • (H₁₂ θᵢ θⱼ (g₁ θᵢ) (g₁ θⱼ) + H₂₁ θᵢ θⱼ (g₁ θⱼ) (g₁ θᵢ)) :=
  rfl

/-- When the self-Hessian $H_{11}$ vanishes (e.g., linear coupling), $K_1$ reduces to
$J_1(\theta_i, \theta_j) g^{(2)}(\theta_i)$. -/
@[simp]
theorem couplingQuadK1_zero_hessian (g₁ g₂ : ℝ → E) (J₁ : ℝ → ℝ → E →L[ℝ] E)
    (θᵢ θⱼ : ℝ) :
    couplingQuadK1 g₁ g₂ J₁ 0 θᵢ θⱼ = J₁ θᵢ θⱼ (g₂ θᵢ) := by
  simp [couplingQuadK1_def]

/-- When the neighbor-Hessian $H_{22}$ vanishes (e.g., linear coupling), $K_2$ reduces to
$J_2(\theta_i, \theta_j) g^{(2)}(\theta_j)$. -/
@[simp]
theorem couplingQuadK2_zero_hessian (g₁ g₂ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E)
    (θᵢ θⱼ : ℝ) :
    couplingQuadK2 g₁ g₂ J₂ 0 θᵢ θⱼ = J₂ θᵢ θⱼ (g₂ θⱼ) := by
  simp [couplingQuadK2_def]

/-- When both mixed Hessians $H_{12}$ and $H_{21}$ vanish (e.g., linear or additive separable
coupling), the cross-isostable coefficient $L$ vanishes identically. -/
@[simp]
theorem couplingQuadL_zero_hessian (g₁ : ℝ → E) (θᵢ θⱼ : ℝ) :
    couplingQuadL g₁ 0 0 θᵢ θⱼ = 0 := by
  simp [couplingQuadL_def]

private lemma bilin_quad_expand (B : E →L[ℝ] E →L[ℝ] E) (a b : ℝ) (u v w z : E) :
    B (a • u + a ^ 2 • v) (b • w + b ^ 2 • z) =
      (a * b) • B u w + (a * b ^ 2) • B u z + (a ^ 2 * b) • B v w + (a ^ 2 * b ^ 2) • B v z := by
  simp only [map_add, add_apply, map_smul, smul_apply, smul_add, smul_smul]
  module

/-- Exact second-order Taylor expansion of the pairwise coupling function in isostable coordinates
$\Delta x_i = \psi_i g^{(1)}(\theta_i) + \psi_i^2 g^{(2)}(\theta_i)$ and
$\Delta x_j = \psi_j g^{(1)}(\theta_j) + \psi_j^2 g^{(2)}(\theta_j)$: collecting terms up to
quadratic order gives $G_0 + \psi_i J_1 g^{(1)}(\theta_i) + \psi_j J_2 g^{(1)}(\theta_j)
+ \psi_i^2 K_1(\theta_i, \theta_j) + \psi_j^2 K_2(\theta_i, \theta_j)
+ \psi_i \psi_j L(\theta_i, \theta_j)$ plus explicit cubic and quartic remainder terms. -/
theorem couplingQuad_expansion_eq
    (G₀ : E) (g₁ g₂ : ℝ → E)
    (J₁ J₂ : ℝ → ℝ → E →L[ℝ] E)
    (H₁₁ H₂₂ H₁₂ H₂₁ : ℝ → ℝ → E →L[ℝ] E →L[ℝ] E)
    (θᵢ θⱼ ψᵢ ψⱼ : ℝ) :
    let Δxᵢ := ψᵢ • g₁ θᵢ + ψᵢ ^ 2 • g₂ θᵢ
    let Δxⱼ := ψⱼ • g₁ θⱼ + ψⱼ ^ 2 • g₂ θⱼ
    G₀ + J₁ θᵢ θⱼ Δxᵢ + J₂ θᵢ θⱼ Δxⱼ +
      (2 : ℝ)⁻¹ • (H₁₁ θᵢ θⱼ Δxᵢ Δxᵢ + H₂₂ θᵢ θⱼ Δxⱼ Δxⱼ) +
      (2 : ℝ)⁻¹ • (H₁₂ θᵢ θⱼ Δxᵢ Δxⱼ + H₂₁ θᵢ θⱼ Δxⱼ Δxᵢ) =
      G₀ + ψᵢ • J₁ θᵢ θⱼ (g₁ θᵢ) + ψⱼ • J₂ θᵢ θⱼ (g₁ θⱼ) +
        ψᵢ ^ 2 • couplingQuadK1 g₁ g₂ J₁ H₁₁ θᵢ θⱼ +
        ψⱼ ^ 2 • couplingQuadK2 g₁ g₂ J₂ H₂₂ θᵢ θⱼ +
        (ψᵢ * ψⱼ) • couplingQuadL g₁ H₁₂ H₂₁ θᵢ θⱼ +
        (2 : ℝ)⁻¹ •
          ((ψᵢ ^ 3) • (H₁₁ θᵢ θⱼ (g₁ θᵢ) (g₂ θᵢ) + H₁₁ θᵢ θⱼ (g₂ θᵢ) (g₁ θᵢ)) +
           (ψᵢ ^ 4) • H₁₁ θᵢ θⱼ (g₂ θᵢ) (g₂ θᵢ) +
           (ψⱼ ^ 3) • (H₂₂ θᵢ θⱼ (g₁ θⱼ) (g₂ θⱼ) + H₂₂ θᵢ θⱼ (g₂ θⱼ) (g₁ θⱼ)) +
           (ψⱼ ^ 4) • H₂₂ θᵢ θⱼ (g₂ θⱼ) (g₂ θⱼ) +
           (ψᵢ * ψⱼ ^ 2) • (H₁₂ θᵢ θⱼ (g₁ θᵢ) (g₂ θⱼ) + H₂₁ θᵢ θⱼ (g₂ θⱼ) (g₁ θᵢ)) +
           (ψᵢ ^ 2 * ψⱼ) • (H₁₂ θᵢ θⱼ (g₂ θᵢ) (g₁ θⱼ) + H₂₁ θᵢ θⱼ (g₁ θⱼ) (g₂ θᵢ)) +
           (ψᵢ ^ 2 * ψⱼ ^ 2) • (H₁₂ θᵢ θⱼ (g₂ θᵢ) (g₂ θⱼ) + H₂₁ θᵢ θⱼ (g₂ θⱼ) (g₂ θᵢ))) := by
  dsimp only
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    bilin_quad_expand (H₁₁ θᵢ θⱼ) ψᵢ ψᵢ (g₁ θᵢ) (g₂ θᵢ) (g₁ θᵢ) (g₂ θᵢ),
    bilin_quad_expand (H₂₂ θᵢ θⱼ) ψⱼ ψⱼ (g₁ θⱼ) (g₂ θⱼ) (g₁ θⱼ) (g₂ θⱼ),
    bilin_quad_expand (H₁₂ θᵢ θⱼ) ψᵢ ψⱼ (g₁ θᵢ) (g₂ θᵢ) (g₁ θⱼ) (g₂ θⱼ),
    bilin_quad_expand (H₂₁ θᵢ θⱼ) ψⱼ ψᵢ (g₁ θⱼ) (g₂ θⱼ) (g₁ θᵢ) (g₂ θᵢ)]
  simp only [couplingQuadK1_def, couplingQuadK2_def, couplingQuadL_def, smul_add, smul_smul]
  have hp1 : ψᵢ * ψᵢ = ψᵢ ^ 2 := by ring
  have hp2 : ψⱼ * ψⱼ = ψⱼ ^ 2 := by ring
  have hp3 : ψᵢ * ψᵢ ^ 2 = ψᵢ ^ 3 := by ring
  have hp4 : ψᵢ ^ 2 * ψᵢ = ψᵢ ^ 3 := by ring
  have hp5 : ψᵢ ^ 2 * ψᵢ ^ 2 = ψᵢ ^ 4 := by ring
  have hp6 : ψⱼ * ψⱼ ^ 2 = ψⱼ ^ 3 := by ring
  have hp7 : ψⱼ ^ 2 * ψⱼ = ψⱼ ^ 3 := by ring
  have hp8 : ψⱼ ^ 2 * ψⱼ ^ 2 = ψⱼ ^ 4 := by ring
  have hp9 : ψⱼ * ψᵢ = ψᵢ * ψⱼ := by ring
  have hp10 : ψⱼ * ψᵢ ^ 2 = ψᵢ ^ 2 * ψⱼ := by ring
  have hp11 : ψⱼ ^ 2 * ψᵢ = ψᵢ * ψⱼ ^ 2 := by ring
  have hp12 : ψⱼ ^ 2 * ψᵢ ^ 2 = ψᵢ ^ 2 * ψⱼ ^ 2 := by ring
  have hc1 : (2 : ℝ)⁻¹ * ψᵢ ^ 2 = ψᵢ ^ 2 * (2 : ℝ)⁻¹ := by ring
  have hc2 : (2 : ℝ)⁻¹ * ψⱼ ^ 2 = ψⱼ ^ 2 * (2 : ℝ)⁻¹ := by ring
  have hc3 : (2 : ℝ)⁻¹ * (ψᵢ * ψⱼ) = ψᵢ * ψⱼ * (2 : ℝ)⁻¹ := by ring
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hc1, hc2, hc3]
  module

/-! ### Third-order unaveraged interaction kernels and inner-product expansion -/

/-- Seventh unaveraged interaction kernel
$h_7(\theta_i, \theta_j) = \langle Z^{(0)}(\theta_i), K_1(\theta_i, \theta_j) \rangle
+ \langle Z^{(1)}(\theta_i), J_1(\theta_i, \theta_j) g^{(1)}(\theta_i) \rangle
+ \langle Z^{(2)}(\theta_i), G(x^\gamma(\theta_i), x^\gamma(\theta_j)) \rangle$. -/
noncomputable def interactionH7 (Z₀ Z₁ Z₂ g₁ xγ : ℝ → E) (G : E → E → E)
    (J₁ : ℝ → ℝ → E →L[ℝ] E) (K₁ : ℝ → ℝ → E) (θᵢ θⱼ : ℝ) : ℝ :=
  ⟪Z₀ θᵢ, K₁ θᵢ θⱼ⟫ + ⟪Z₁ θᵢ, J₁ θᵢ θⱼ (g₁ θᵢ)⟫ + ⟪Z₂ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫

/-- Eighth unaveraged interaction kernel
$h_8(\theta_i, \theta_j) = \langle Z^{(0)}(\theta_i), K_2(\theta_i, \theta_j) \rangle$. -/
noncomputable def interactionH8 (Z₀ : ℝ → E) (K₂ : ℝ → ℝ → E) (θᵢ θⱼ : ℝ) : ℝ :=
  ⟪Z₀ θᵢ, K₂ θᵢ θⱼ⟫

/-- Ninth unaveraged interaction kernel
$h_9(\theta_i, \theta_j) = \langle Z^{(0)}(\theta_i), L(\theta_i, \theta_j) \rangle
+ \langle Z^{(1)}(\theta_i), J_2(\theta_i, \theta_j) g^{(1)}(\theta_j) \rangle$. -/
noncomputable def interactionH9 (Z₀ Z₁ g₁ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E)
    (L : ℝ → ℝ → E) (θᵢ θⱼ : ℝ) : ℝ :=
  ⟪Z₀ θᵢ, L θᵢ θⱼ⟫ + ⟪Z₁ θᵢ, J₂ θᵢ θⱼ (g₁ θⱼ)⟫

theorem interactionH7_def (Z₀ Z₁ Z₂ g₁ xγ : ℝ → E) (G : E → E → E)
    (J₁ : ℝ → ℝ → E →L[ℝ] E) (K₁ : ℝ → ℝ → E) (θᵢ θⱼ : ℝ) :
    interactionH7 Z₀ Z₁ Z₂ g₁ xγ G J₁ K₁ θᵢ θⱼ =
      ⟪Z₀ θᵢ, K₁ θᵢ θⱼ⟫ + ⟪Z₁ θᵢ, J₁ θᵢ θⱼ (g₁ θᵢ)⟫ + ⟪Z₂ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫ :=
  rfl

theorem interactionH8_def (Z₀ : ℝ → E) (K₂ : ℝ → ℝ → E) (θᵢ θⱼ : ℝ) :
    interactionH8 Z₀ K₂ θᵢ θⱼ = ⟪Z₀ θᵢ, K₂ θᵢ θⱼ⟫ :=
  rfl

theorem interactionH9_def (Z₀ Z₁ g₁ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E)
    (L : ℝ → ℝ → E) (θᵢ θⱼ : ℝ) :
    interactionH9 Z₀ Z₁ g₁ J₂ L θᵢ θⱼ =
      ⟪Z₀ θᵢ, L θᵢ θⱼ⟫ + ⟪Z₁ θᵢ, J₂ θᵢ θⱼ (g₁ θⱼ)⟫ :=
  rfl

/-- Under zero self-Hessian ($H_{11} = 0$), `interactionH7` simplifies by replacing $K_1$ with
$J_1(\theta_i, \theta_j) g^{(2)}(\theta_i)$. -/
@[simp]
theorem interactionH7_zero_hessian (Z₀ Z₁ Z₂ g₁ g₂ xγ : ℝ → E) (G : E → E → E)
    (J₁ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    interactionH7 Z₀ Z₁ Z₂ g₁ xγ G J₁ (couplingQuadK1 g₁ g₂ J₁ 0) θᵢ θⱼ =
      ⟪Z₀ θᵢ, J₁ θᵢ θⱼ (g₂ θᵢ)⟫ + ⟪Z₁ θᵢ, J₁ θᵢ θⱼ (g₁ θᵢ)⟫ + ⟪Z₂ θᵢ, G (xγ θᵢ) (xγ θⱼ)⟫ := by
  simp [interactionH7_def]

/-- Under zero neighbor-Hessian ($H_{22} = 0$), `interactionH8` simplifies to
$\langle Z^{(0)}(\theta_i), J_2(\theta_i, \theta_j) g^{(2)}(\theta_j) \rangle$, matching the form
of `interactionH3` with $g^{(2)}$ in place of $g^{(1)}$. -/
@[simp]
theorem interactionH8_zero_hessian (Z₀ g₁ g₂ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    interactionH8 Z₀ (couplingQuadK2 g₁ g₂ J₂ 0) θᵢ θⱼ = ⟪Z₀ θᵢ, J₂ θᵢ θⱼ (g₂ θⱼ)⟫ := by
  simp [interactionH8_def]

/-- Under zero mixed Hessians ($H_{12} = H_{21} = 0$), `interactionH9` simplifies to
$\langle Z^{(1)}(\theta_i), J_2(\theta_i, \theta_j) g^{(1)}(\theta_j) \rangle$. -/
@[simp]
theorem interactionH9_zero_hessian (Z₀ Z₁ g₁ : ℝ → E) (J₂ : ℝ → ℝ → E →L[ℝ] E) (θᵢ θⱼ : ℝ) :
    interactionH9 Z₀ Z₁ g₁ J₂ (couplingQuadL g₁ 0 0) θᵢ θⱼ = ⟪Z₁ θᵢ, J₂ θᵢ θⱼ (g₁ θⱼ)⟫ := by
  simp [interactionH9_def]

/-- Inner-product expansion of the quadratic coupling expansion against
$\mathcal{Z}(\theta_i, \psi_i) = Z^{(0)}(\theta_i) + \psi_i Z^{(1)}(\theta_i)
+ \psi_i^2 Z^{(2)}(\theta_i)$: the constant and linear coefficients in $(\psi_i, \psi_j)$ are
`interactionH1`, `interactionH2`, and `interactionH3`, while the quadratic coefficients of
$\psi_i^2$, $\psi_j^2$, and $\psi_i \psi_j$ are `interactionH7`, `interactionH8`, and
`interactionH9`, followed by explicit cubic and quartic remainder terms. -/
theorem inner_couplingQuad_expansion
    (Z₀ Z₁ Z₂ g₁ xγ : ℝ → E) (G : E → E → E)
    (J₁ J₂ : ℝ → ℝ → E →L[ℝ] E) (K₁ K₂ L : ℝ → ℝ → E) (θᵢ θⱼ ψᵢ ψⱼ : ℝ) :
    ⟪Z₀ θᵢ + ψᵢ • Z₁ θᵢ + ψᵢ ^ 2 • Z₂ θᵢ,
      G (xγ θᵢ) (xγ θⱼ) + ψᵢ • J₁ θᵢ θⱼ (g₁ θᵢ) + ψⱼ • J₂ θᵢ θⱼ (g₁ θⱼ) +
        ψᵢ ^ 2 • K₁ θᵢ θⱼ + ψⱼ ^ 2 • K₂ θᵢ θⱼ + (ψᵢ * ψⱼ) • L θᵢ θⱼ⟫ =
      interactionH1 Z₀ xγ G θᵢ θⱼ +
      ψᵢ * interactionH2 Z₀ Z₁ g₁ xγ G J₁ θᵢ θⱼ +
      ψⱼ * interactionH3 Z₀ g₁ J₂ θᵢ θⱼ +
      ψᵢ ^ 2 * interactionH7 Z₀ Z₁ Z₂ g₁ xγ G J₁ K₁ θᵢ θⱼ +
      ψⱼ ^ 2 * interactionH8 Z₀ K₂ θᵢ θⱼ +
      (ψᵢ * ψⱼ) * interactionH9 Z₀ Z₁ g₁ J₂ L θᵢ θⱼ +
      ψᵢ ^ 3 * (⟪Z₁ θᵢ, K₁ θᵢ θⱼ⟫ + ⟪Z₂ θᵢ, J₁ θᵢ θⱼ (g₁ θᵢ)⟫) +
      (ψᵢ * ψⱼ ^ 2) * ⟪Z₁ θᵢ, K₂ θᵢ θⱼ⟫ +
      (ψᵢ ^ 2 * ψⱼ) * (⟪Z₁ θᵢ, L θᵢ θⱼ⟫ + ⟪Z₂ θᵢ, J₂ θᵢ θⱼ (g₁ θⱼ)⟫) +
      ψᵢ ^ 4 * ⟪Z₂ θᵢ, K₁ θᵢ θⱼ⟫ +
      (ψᵢ ^ 2 * ψⱼ ^ 2) * ⟪Z₂ θᵢ, K₂ θᵢ θⱼ⟫ +
      (ψᵢ ^ 3 * ψⱼ) * ⟪Z₂ θᵢ, L θᵢ θⱼ⟫ := by
  simp only [interactionH1_def, interactionH2_def, interactionH3_def,
    interactionH7_def, interactionH8_def, interactionH9_def,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  ring

end QuadraticCoupling

end Papers.arxiv_2310_02725
