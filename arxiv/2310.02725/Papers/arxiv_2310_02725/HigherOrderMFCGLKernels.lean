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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_02725.CouplingExpansion
public import Papers.arxiv_2310_02725.HigherOrderPhase

/-!
# Higher-Order Phase-Reduction Kernels and Averaged Interactions for the MF-CGLE

Explicit Euclidean response vectors, nine shift-invariant unaveraged interaction kernels
$h_1, \ldots, h_9$, and eight closed-form averaged multi-body interaction functions
$\overline{H}_1, \ldots, \overline{H}_8$ for the globally diffusively coupled mean-field complex
Ginzburg–Landau equation (MF-CGLE) in Nicks, Allen, and Coombes, *Insights into oscillator network
dynamics using a phase-isostable framework* (`arXiv:2310.02725v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2310.02725».HigherOrder.rHatVec`, `phiHatVec`, `mfcglZ0Vec`–`mfcglG2Vec`,
  `mfcglDiffusiveL`, `mfcglCouplingG`: MF-CGLE limit-cycle frame, phase/isostable response vectors,
  and diffusive coupling operator on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.«arxiv-2310.02725».HigherOrder.mfcglKernel1`–`mfcglKernel9`,
  `mfcglKernel1_eq_interactionH1`–`mfcglKernel9_eq_interactionH9`: nine shift-invariant MF-CGLE
  interaction kernels and inner-product bridges to `interactionH1`–`interactionH9`.
- `Papers.«arxiv-2310.02725».HigherOrder.mfcglHbar1`–`mfcglHbar8`,
  `mfcglHbar1_eq_Hbar1`–`mfcglHbar8_eq_Hbar8`: closed-form averaged multi-body interaction
  functions for Floquet exponent $\kappa = -2$ and exact agreement with `Hbar1`–`Hbar8`.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- Subsection 4.1 (`\label{sec:MFCGL}`, `\label{eq:MFCGL}`, lines 559–601) and Appendix C
  (`\label{sec:AppendixC}`, lines 1020–1066): `rHatVec`, `phiHatVec`, `mfcglZ0Vec`–`mfcglG2Vec`,
  `mfcglDiffusiveL`, `mfcglCouplingG`, `mfcglKernel1`–`mfcglKernel9`, `mfcglHbar1`–`mfcglHbar8`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725.HigherOrder

open Dynamics MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Matrix

/-! ### MF-CGLE limit-cycle frame, response vectors, and interaction kernels -/

section MFCGLKernels

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
private lemma vec2_add (a b c d : ℝ) : vec2 a b + vec2 c d = vec2 (a + c) (b + d) := by
  ext i; fin_cases i <;> rfl
private lemma vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := by
  ext i; fin_cases i <;> rfl
private lemma vec2_smul (r a b : ℝ) : r • vec2 a b = vec2 (r * a) (r * b) := by
  ext i; fin_cases i <;> rfl
private lemma inner_vec2 (a b c d : ℝ) : ⟪vec2 a b, vec2 c d⟫ = a * c + b * d := by
  simp [vec2, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Radial unit vector $\hat{r}(\theta) = (\cos\theta, -\sin\theta)^T$ parametrizing the MF-CGLE
unit-circle limit cycle $x^\gamma(\theta)$. -/
noncomputable def rHatVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, -Real.sin θ]

/-- Azimuthal unit vector $\hat{\varphi}(\theta) = (\sin\theta, \cos\theta)^T$ orthogonal to
`rHatVec θ`. -/
noncomputable def phiHatVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin θ, Real.cos θ]

/-- Zeroth-order MF-CGLE phase response vector $Z^{(0)}(\theta) = c_2\hat{r} - \hat{\varphi}$. -/
noncomputable def mfcglZ0Vec (c₂ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c₂ • rHatVec θ - phiHatVec θ

/-- First-order MF-CGLE phase response vector
$Z^{(1)}(\theta) = \sqrt{1 + c_2^2}\,\hat{\varphi}(\theta)$. -/
noncomputable def mfcglZ1Vec (c₂ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt (1 + c₂ ^ 2) • phiHatVec θ

/-- Second-order MF-CGLE phase response vector
$Z^{(2)}(\theta) = -\frac{c_2}{2}\hat{r}(\theta) + \frac{1}{2}\hat{\varphi}(\theta)$. -/
noncomputable def mfcglZ2Vec (c₂ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-c₂ / 2) • rHatVec θ + (1 / 2 : ℝ) • phiHatVec θ

/-- Zeroth-order MF-CGLE isostable response vector
$I^{(0)}(\theta) = \sqrt{1 + c_2^2}\,\hat{r}(\theta)$. -/
noncomputable def mfcglI0Vec (c₂ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt (1 + c₂ ^ 2) • rHatVec θ

/-- First-order MF-CGLE isostable response vector
$I^{(1)}(\theta) = -3\hat{r}(\theta) + c_2 \hat{\varphi}(\theta)$. -/
noncomputable def mfcglI1Vec (c₂ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-3 : ℝ) • rHatVec θ + c₂ • phiHatVec θ

/-- First-order MF-CGLE Floquet eigenfunction
$g^{(1)}(\theta) = (1 + c_2^2)^{-1/2}(\hat{r}(\theta) + c_2 \hat{\varphi}(\theta))$. -/
noncomputable def mfcglG1Vec (c₂ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 + c₂ ^ 2))⁻¹ • (rHatVec θ + c₂ • phiHatVec θ)

/-- Second-order MF-CGLE state expansion coefficient
$g^{(2)}(\theta) = \frac{1}{2(1 + c_2^2)}((3 - c_2^2)\hat{r}(\theta) + 4 c_2\hat{\varphi})$. -/
noncomputable def mfcglG2Vec (c₂ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * (1 + c₂ ^ 2))⁻¹ • ((3 - c₂ ^ 2) • rHatVec θ + (4 * c₂) • phiHatVec θ)

/-- Linear diffusive coupling operator $J_2(u, v) = (u - c_1 v, v + c_1 u)^T$ of the MF-CGLE on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mfcglDiffusiveL (c₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 0 - c₁ * v 1, v 1 + c₁ * v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Pairwise diffusive coupling function $G(x, y) = J_2(y - x)$ of the MF-CGLE. -/
noncomputable def mfcglCouplingG (c₁ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mfcglDiffusiveL c₁ (y - x)

private lemma mfcglDiffusiveL_vec2 (c₁ a b : ℝ) :
    mfcglDiffusiveL c₁ (vec2 a b) = vec2 (a - c₁ * b) (b + c₁ * a) := by
  ext i; fin_cases i <;> rfl
private lemma neg_mfcglDiffusiveL_vec2 (c₁ a b : ℝ) :
    (-mfcglDiffusiveL c₁) (vec2 a b) = vec2 (-(a - c₁ * b)) (-(b + c₁ * a)) := by
  ext i; fin_cases i <;> rfl
private lemma rHatVec_eq (θ : ℝ) : rHatVec θ = vec2 (Real.cos θ) (-Real.sin θ) := rfl
private lemma phiHatVec_eq (θ : ℝ) : phiHatVec θ = vec2 (Real.sin θ) (Real.cos θ) := rfl

/-- First MF-CGLE interaction kernel $h_1(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel1 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  (c₂ - c₁) * (Real.cos (θⱼ - θᵢ) - 1) + (1 + c₁ * c₂) * Real.sin (θⱼ - θᵢ)
/-- Second MF-CGLE interaction kernel $h_2(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel2 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  Real.sqrt (1 + c₂ ^ 2) * (c₁ * Real.cos (θⱼ - θᵢ) - Real.sin (θⱼ - θᵢ))
/-- Third MF-CGLE interaction kernel $h_3(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel3 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  -Real.sqrt (1 + c₂ ^ 2) * (c₁ * Real.cos (θⱼ - θᵢ) - Real.sin (θⱼ - θᵢ))
/-- Fourth MF-CGLE interaction kernel $h_4(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel4 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  Real.sqrt (1 + c₂ ^ 2) * (c₁ * Real.sin (θⱼ - θᵢ) + Real.cos (θⱼ - θᵢ) - 1)
/-- Fifth MF-CGLE interaction kernel $h_5(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel5 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  2 + (c₁ * c₂ - 3) * Real.cos (θⱼ - θᵢ) - (3 * c₁ + c₂) * Real.sin (θⱼ - θᵢ)
/-- Sixth MF-CGLE interaction kernel $h_6(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel6 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  (c₁ + c₂) * Real.sin (θⱼ - θᵢ) + (1 - c₁ * c₂) * Real.cos (θⱼ - θᵢ)
/-- Seventh MF-CGLE interaction kernel $h_7(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel7 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  ((c₁ - c₂) * Real.cos (θⱼ - θᵢ) - (1 + c₁ * c₂) * Real.sin (θⱼ - θᵢ)) / 2
/-- Eighth MF-CGLE interaction kernel $h_8(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel8 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  (-(3 * c₁ + c₂) * Real.cos (θⱼ - θᵢ) + (3 - c₁ * c₂) * Real.sin (θⱼ - θᵢ)) / 2
/-- Ninth MF-CGLE interaction kernel $h_9(\theta_i, \theta_j)$. -/
noncomputable def mfcglKernel9 (c₁ c₂ θᵢ θⱼ : ℝ) : ℝ :=
  (c₁ + c₂) * Real.cos (θⱼ - θᵢ) + (c₁ * c₂ - 1) * Real.sin (θⱼ - θᵢ)

theorem mfcglKernel1_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel1 c₁ c₂ θᵢ θⱼ =
    (c₂ - c₁) * (Real.cos (θⱼ - θᵢ) - 1) + (1 + c₁ * c₂) * Real.sin (θⱼ - θᵢ) := rfl
theorem mfcglKernel2_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel2 c₁ c₂ θᵢ θⱼ =
    Real.sqrt (1 + c₂ ^ 2) * (c₁ * Real.cos (θⱼ - θᵢ) - Real.sin (θⱼ - θᵢ)) := rfl
theorem mfcglKernel3_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel3 c₁ c₂ θᵢ θⱼ =
    -Real.sqrt (1 + c₂ ^ 2) * (c₁ * Real.cos (θⱼ - θᵢ) - Real.sin (θⱼ - θᵢ)) := rfl
theorem mfcglKernel4_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel4 c₁ c₂ θᵢ θⱼ =
    Real.sqrt (1 + c₂ ^ 2) * (c₁ * Real.sin (θⱼ - θᵢ) + Real.cos (θⱼ - θᵢ) - 1) := rfl
theorem mfcglKernel5_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel5 c₁ c₂ θᵢ θⱼ =
    2 + (c₁ * c₂ - 3) * Real.cos (θⱼ - θᵢ) - (3 * c₁ + c₂) * Real.sin (θⱼ - θᵢ) := rfl
theorem mfcglKernel6_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel6 c₁ c₂ θᵢ θⱼ =
    (c₁ + c₂) * Real.sin (θⱼ - θᵢ) + (1 - c₁ * c₂) * Real.cos (θⱼ - θᵢ) := rfl
theorem mfcglKernel7_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel7 c₁ c₂ θᵢ θⱼ =
    ((c₁ - c₂) * Real.cos (θⱼ - θᵢ) - (1 + c₁ * c₂) * Real.sin (θⱼ - θᵢ)) / 2 := rfl
theorem mfcglKernel8_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel8 c₁ c₂ θᵢ θⱼ =
    (-(3 * c₁ + c₂) * Real.cos (θⱼ - θᵢ) + (3 - c₁ * c₂) * Real.sin (θⱼ - θᵢ)) / 2 := rfl
theorem mfcglKernel9_def (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel9 c₁ c₂ θᵢ θⱼ =
    (c₁ + c₂) * Real.cos (θⱼ - θᵢ) + (c₁ * c₂ - 1) * Real.sin (θⱼ - θᵢ) := rfl

/-- `mfcglKernel1` equals `interactionH1` for the MF-CGLE limit cycle and diffusive coupling. -/
theorem mfcglKernel1_eq_interactionH1 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel1 c₁ c₂ θᵢ θⱼ =
    interactionH1 (mfcglZ0Vec c₂) rHatVec (mfcglCouplingG c₁) θᵢ θⱼ := by
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH1_def, mfcglKernel1_def]; dsimp only [mfcglZ0Vec, mfcglCouplingG]
  simp only [rHatVec_eq, phiHatVec_eq, vec2_smul, vec2_sub, mfcglDiffusiveL_vec2, inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  ring_nf; rw [Real.cos_sq']; ring

/-- `mfcglKernel2` equals `interactionH2` for the MF-CGLE response vectors and coupling. -/
theorem mfcglKernel2_eq_interactionH2 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel2 c₁ c₂ θᵢ θⱼ =
    interactionH2 (mfcglZ0Vec c₂) (mfcglZ1Vec c₂) (mfcglG1Vec c₂) rHatVec
      (mfcglCouplingG c₁) (fun _ _ ↦ -mfcglDiffusiveL c₁) θᵢ θⱼ := by
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  have hS : Real.sqrt (1 + c₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH2_def, mfcglKernel2_def]
  dsimp only [mfcglZ0Vec, mfcglZ1Vec, mfcglG1Vec, mfcglCouplingG]
  simp only [rHatVec_eq, phiHatVec_eq, vec2_smul, vec2_add, vec2_sub,
    neg_mfcglDiffusiveL_vec2, mfcglDiffusiveL_vec2, inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  field_simp [hS]; ring_nf; rw [Real.sq_sqrt hpos, Real.cos_sq']; ring

/-- `mfcglKernel3` equals `interactionH3` for the MF-CGLE response vectors and coupling. -/
theorem mfcglKernel3_eq_interactionH3 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel3 c₁ c₂ θᵢ θⱼ =
    interactionH3 (mfcglZ0Vec c₂) (mfcglG1Vec c₂) (fun _ _ ↦ mfcglDiffusiveL c₁) θᵢ θⱼ := by
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  have hS : Real.sqrt (1 + c₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH3_def, mfcglKernel3_def]; dsimp only [mfcglZ0Vec, mfcglG1Vec]
  simp only [rHatVec_eq, phiHatVec_eq, vec2_smul, vec2_add, vec2_sub, mfcglDiffusiveL_vec2,
    inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  field_simp [hS]; ring_nf; rw [Real.sq_sqrt hpos, Real.cos_sq']; ring

/-- `mfcglKernel4` equals `interactionH4` for the MF-CGLE isostable vector and coupling. -/
theorem mfcglKernel4_eq_interactionH4 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel4 c₁ c₂ θᵢ θⱼ =
    interactionH4 (mfcglI0Vec c₂) rHatVec (mfcglCouplingG c₁) θᵢ θⱼ := by
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH4_def, mfcglKernel4_def]; dsimp only [mfcglI0Vec, mfcglCouplingG]
  simp only [rHatVec_eq, vec2_smul, vec2_sub, mfcglDiffusiveL_vec2, inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  ring_nf; rw [Real.cos_sq']; ring

/-- `mfcglKernel5` equals `interactionH5` for the MF-CGLE response vectors and coupling. -/
theorem mfcglKernel5_eq_interactionH5 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel5 c₁ c₂ θᵢ θⱼ =
    interactionH5 (mfcglI0Vec c₂) (mfcglI1Vec c₂) (mfcglG1Vec c₂) rHatVec
      (mfcglCouplingG c₁) (fun _ _ ↦ -mfcglDiffusiveL c₁) θᵢ θⱼ := by
  have hS : Real.sqrt (1 + c₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH5_def, mfcglKernel5_def]
  dsimp only [mfcglI0Vec, mfcglI1Vec, mfcglG1Vec, mfcglCouplingG]
  simp only [rHatVec_eq, phiHatVec_eq, vec2_smul, vec2_add, vec2_sub,
    neg_mfcglDiffusiveL_vec2, mfcglDiffusiveL_vec2, inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  field_simp [hS]; ring_nf; rw [Real.cos_sq']; ring

/-- `mfcglKernel6` equals `interactionH6` for the MF-CGLE response vectors and coupling. -/
theorem mfcglKernel6_eq_interactionH6 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel6 c₁ c₂ θᵢ θⱼ =
    interactionH6 (mfcglI0Vec c₂) (mfcglG1Vec c₂) (fun _ _ ↦ mfcglDiffusiveL c₁) θᵢ θⱼ := by
  have hS : Real.sqrt (1 + c₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH6_def, mfcglKernel6_def]; dsimp only [mfcglI0Vec, mfcglG1Vec]
  simp only [rHatVec_eq, phiHatVec_eq, vec2_smul, vec2_add, mfcglDiffusiveL_vec2, inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  field_simp [hS]; ring_nf; rw [Real.cos_sq']; ring

/-- `mfcglKernel7` equals `interactionH7` with zero Hessian (`couplingQuadK1 ... 0`). -/
theorem mfcglKernel7_eq_interactionH7 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel7 c₁ c₂ θᵢ θⱼ =
    interactionH7 (mfcglZ0Vec c₂) (mfcglZ1Vec c₂) (mfcglZ2Vec c₂) (mfcglG1Vec c₂) rHatVec
      (mfcglCouplingG c₁) (fun _ _ ↦ -mfcglDiffusiveL c₁)
      (couplingQuadK1 (mfcglG1Vec c₂) (mfcglG2Vec c₂) (fun _ _ ↦ -mfcglDiffusiveL c₁) 0) θᵢ θⱼ := by
  have h1c2 : 1 + c₂ ^ 2 ≠ 0 := by positivity
  have hS : Real.sqrt (1 + c₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH7_zero_hessian, mfcglKernel7_def]
  dsimp only [mfcglZ0Vec, mfcglZ1Vec, mfcglZ2Vec, mfcglG1Vec, mfcglG2Vec, mfcglCouplingG]
  simp only [rHatVec_eq, phiHatVec_eq, vec2_smul, vec2_add, vec2_sub,
    neg_mfcglDiffusiveL_vec2, mfcglDiffusiveL_vec2, inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  field_simp [hS, h1c2]; ring_nf; rw [Real.cos_sq']; ring

/-- `mfcglKernel8` equals `interactionH8` with zero Hessian (`couplingQuadK2 ... 0`). -/
theorem mfcglKernel8_eq_interactionH8 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel8 c₁ c₂ θᵢ θⱼ =
    interactionH8 (mfcglZ0Vec c₂)
      (couplingQuadK2 (mfcglG1Vec c₂) (mfcglG2Vec c₂) (fun _ _ ↦ mfcglDiffusiveL c₁) 0) θᵢ θⱼ := by
  have h1c2 : 1 + c₂ ^ 2 ≠ 0 := by positivity
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH8_zero_hessian, mfcglKernel8_def]; dsimp only [mfcglZ0Vec, mfcglG2Vec]
  simp only [rHatVec_eq, phiHatVec_eq, vec2_smul, vec2_add, vec2_sub, mfcglDiffusiveL_vec2,
    inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  field_simp [h1c2]; ring_nf; rw [Real.cos_sq']; ring

/-- `mfcglKernel9` equals `interactionH9` with zero mixed Hessians (`couplingQuadL ... 0 0`). -/
theorem mfcglKernel9_eq_interactionH9 (c₁ c₂ θᵢ θⱼ : ℝ) : mfcglKernel9 c₁ c₂ θᵢ θⱼ =
    interactionH9 (mfcglZ0Vec c₂) (mfcglZ1Vec c₂) (mfcglG1Vec c₂)
      (fun _ _ ↦ mfcglDiffusiveL c₁) (couplingQuadL (mfcglG1Vec c₂) 0 0) θᵢ θⱼ := by
  have hS : Real.sqrt (1 + c₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hθ : θⱼ = θᵢ + (θⱼ - θᵢ) := by ring
  rw [interactionH9_zero_hessian, mfcglKernel9_def]; dsimp only [mfcglZ1Vec, mfcglG1Vec]
  simp only [rHatVec_eq, phiHatVec_eq, vec2_smul, vec2_add, mfcglDiffusiveL_vec2, inner_vec2]
  conv_rhs => rw [hθ, Real.cos_add, Real.sin_add]
  field_simp [hS]; ring_nf; rw [Real.cos_sq']; ring

end MFCGLKernels

/-! ### Averaged multi-body interaction functions for $\kappa = -2$ -/

section MFCGLHbar

/-- Closed-form MF-CGLE first-order averaged phase interaction $\overline{H}_1(\chi)$. -/
noncomputable def mfcglHbar1 (c₁ c₂ χ : ℝ) : ℝ :=
  (c₂ - c₁) * (Real.cos χ - 1) + (1 + c₁ * c₂) * Real.sin χ
/-- Closed-form MF-CGLE second-order averaged interaction $\overline{H}_2(\chi, \eta)$. -/
noncomputable def mfcglHbar2 (c₁ c₂ χ η : ℝ) : ℝ :=
  (1 + c₂ ^ 2) / 2 * (c₁ * Real.sin η + Real.cos η - 1) * (c₁ * Real.cos χ - Real.sin χ)
/-- Closed-form MF-CGLE second-order averaged interaction $\overline{H}_3(\chi, \eta)$. -/
noncomputable def mfcglHbar3 (c₁ c₂ χ η : ℝ) : ℝ :=
  -(1 + c₂ ^ 2) / 2 * (c₁ * Real.sin (η - χ) + Real.cos (η - χ) - 1) *
    (c₁ * Real.cos χ - Real.sin χ)
/-- Closed-form MF-CGLE third-order averaged interaction $\overline{H}_4(\chi, \eta, \zeta)$. -/
noncomputable def mfcglHbar4 (c₁ c₂ χ η ζ : ℝ) : ℝ :=
  (1 + c₂ ^ 2) / 4 *
    ((c₁ * Real.sin ζ + Real.cos ζ - 1) *
      (2 + (c₁ * c₂ - 3) * Real.cos η - (3 * c₁ + c₂) * Real.sin η) *
      (c₁ * Real.cos χ - Real.sin χ) +
     (c₁ * Real.sin η + Real.cos η - 1) * (c₁ * Real.sin ζ + Real.cos ζ - 1) *
      (((c₁ - c₂) * Real.cos χ - (1 + c₁ * c₂) * Real.sin χ) / 2))
/-- Closed-form MF-CGLE third-order averaged interaction $\overline{H}_5(\chi, \eta, \zeta)$. -/
noncomputable def mfcglHbar5 (c₁ c₂ χ η ζ : ℝ) : ℝ :=
  (1 + c₂ ^ 2) / 4 * (c₁ * Real.sin (ζ - η) + Real.cos (ζ - η) - 1) *
    ((c₁ + c₂) * Real.sin η + (1 - c₁ * c₂) * Real.cos η) * (c₁ * Real.cos χ - Real.sin χ)
/-- Closed-form MF-CGLE third-order averaged interaction $\overline{H}_6(\chi, \eta, \zeta)$. -/
noncomputable def mfcglHbar6 (c₁ c₂ χ η ζ : ℝ) : ℝ :=
  (1 + c₂ ^ 2) / 4 *
    (-(c₁ * Real.sin (ζ - χ) + Real.cos (ζ - χ) - 1) *
      (2 + (c₁ * c₂ - 3) * Real.cos (η - χ) - (3 * c₁ + c₂) * Real.sin (η - χ)) *
      (c₁ * Real.cos χ - Real.sin χ) +
     (c₁ * Real.sin (η - χ) + Real.cos (η - χ) - 1) *
      (c₁ * Real.sin (ζ - χ) + Real.cos (ζ - χ) - 1) *
      ((-(3 * c₁ + c₂) * Real.cos χ + (3 - c₁ * c₂) * Real.sin χ) / 2))
/-- Closed-form MF-CGLE third-order averaged interaction $\overline{H}_7(\chi, \eta, \zeta)$. -/
noncomputable def mfcglHbar7 (c₁ c₂ χ η ζ : ℝ) : ℝ :=
  -(1 + c₂ ^ 2) / 4 * (c₁ * Real.sin (ζ - η) + Real.cos (ζ - η) - 1) *
    ((c₁ + c₂) * Real.sin (η - χ) + (1 - c₁ * c₂) * Real.cos (η - χ)) *
    (c₁ * Real.cos χ - Real.sin χ)
/-- Closed-form MF-CGLE third-order averaged interaction $\overline{H}_8(\chi, \eta, \zeta)$. -/
noncomputable def mfcglHbar8 (c₁ c₂ χ η ζ : ℝ) : ℝ :=
  (1 + c₂ ^ 2) / 4 * (c₁ * Real.sin η + Real.cos η - 1) *
    (c₁ * Real.sin (ζ - χ) + Real.cos (ζ - χ) - 1) *
    ((c₁ + c₂) * Real.cos χ + (c₁ * c₂ - 1) * Real.sin χ)

theorem mfcglHbar1_def (c₁ c₂ χ : ℝ) :
    mfcglHbar1 c₁ c₂ χ = (c₂ - c₁) * (Real.cos χ - 1) + (1 + c₁ * c₂) * Real.sin χ := rfl
theorem mfcglHbar2_def (c₁ c₂ χ η : ℝ) : mfcglHbar2 c₁ c₂ χ η =
    (1 + c₂ ^ 2) / 2 * (c₁ * Real.sin η + Real.cos η - 1) * (c₁ * Real.cos χ - Real.sin χ) := rfl
theorem mfcglHbar3_def (c₁ c₂ χ η : ℝ) : mfcglHbar3 c₁ c₂ χ η =
    -(1 + c₂ ^ 2) / 2 * (c₁ * Real.sin (η - χ) + Real.cos (η - χ) - 1) *
      (c₁ * Real.cos χ - Real.sin χ) := rfl
theorem mfcglHbar4_def (c₁ c₂ χ η ζ : ℝ) : mfcglHbar4 c₁ c₂ χ η ζ = (1 + c₂ ^ 2) / 4 *
    ((c₁ * Real.sin ζ + Real.cos ζ - 1) *
      (2 + (c₁ * c₂ - 3) * Real.cos η - (3 * c₁ + c₂) * Real.sin η) *
      (c₁ * Real.cos χ - Real.sin χ) +
     (c₁ * Real.sin η + Real.cos η - 1) * (c₁ * Real.sin ζ + Real.cos ζ - 1) *
      (((c₁ - c₂) * Real.cos χ - (1 + c₁ * c₂) * Real.sin χ) / 2)) := rfl
theorem mfcglHbar5_def (c₁ c₂ χ η ζ : ℝ) : mfcglHbar5 c₁ c₂ χ η ζ =
    (1 + c₂ ^ 2) / 4 * (c₁ * Real.sin (ζ - η) + Real.cos (ζ - η) - 1) *
      ((c₁ + c₂) * Real.sin η + (1 - c₁ * c₂) * Real.cos η) * (c₁ * Real.cos χ - Real.sin χ) := rfl
theorem mfcglHbar6_def (c₁ c₂ χ η ζ : ℝ) : mfcglHbar6 c₁ c₂ χ η ζ = (1 + c₂ ^ 2) / 4 *
    (-(c₁ * Real.sin (ζ - χ) + Real.cos (ζ - χ) - 1) *
      (2 + (c₁ * c₂ - 3) * Real.cos (η - χ) - (3 * c₁ + c₂) * Real.sin (η - χ)) *
      (c₁ * Real.cos χ - Real.sin χ) +
     (c₁ * Real.sin (η - χ) + Real.cos (η - χ) - 1) *
      (c₁ * Real.sin (ζ - χ) + Real.cos (ζ - χ) - 1) *
      ((-(3 * c₁ + c₂) * Real.cos χ + (3 - c₁ * c₂) * Real.sin χ) / 2)) := rfl
theorem mfcglHbar7_def (c₁ c₂ χ η ζ : ℝ) : mfcglHbar7 c₁ c₂ χ η ζ =
    -(1 + c₂ ^ 2) / 4 * (c₁ * Real.sin (ζ - η) + Real.cos (ζ - η) - 1) *
      ((c₁ + c₂) * Real.sin (η - χ) + (1 - c₁ * c₂) * Real.cos (η - χ)) *
      (c₁ * Real.cos χ - Real.sin χ) := rfl
theorem mfcglHbar8_def (c₁ c₂ χ η ζ : ℝ) : mfcglHbar8 c₁ c₂ χ η ζ =
    (1 + c₂ ^ 2) / 4 * (c₁ * Real.sin η + Real.cos η - 1) *
      (c₁ * Real.sin (ζ - χ) + Real.cos (ζ - χ) - 1) *
      ((c₁ + c₂) * Real.cos χ + (c₁ * c₂ - 1) * Real.sin χ) := rfl

private lemma mfcglKernel4_shift (c₁ c₂ u v s : ℝ) :
    mfcglKernel4 c₁ c₂ (u - s) (v - s) = mfcglKernel4 c₁ c₂ u v := by
  simp only [mfcglKernel4_def, sub_sub_sub_cancel_right]
private lemma mfcglKernel5_shift (c₁ c₂ u v s : ℝ) :
    mfcglKernel5 c₁ c₂ (u - s) (v - s) = mfcglKernel5 c₁ c₂ u v := by
  simp only [mfcglKernel5_def, sub_sub_sub_cancel_right]
private lemma mfcglKernel6_shift (c₁ c₂ u v s : ℝ) :
    mfcglKernel6 c₁ c₂ (u - s) (v - s) = mfcglKernel6 c₁ c₂ u v := by
  simp only [mfcglKernel6_def, sub_sub_sub_cancel_right]

/-- `mfcglHbar1` equals `Hbar1` applied to `mfcglKernel1`. -/
theorem mfcglHbar1_eq_Hbar1 (c₁ c₂ χ : ℝ) :
    mfcglHbar1 c₁ c₂ χ = Hbar1 (mfcglKernel1 c₁ c₂) χ := by
  rw [Hbar1_def, show (fun u ↦ hbar1 (mfcglKernel1 c₁ c₂) u (u + χ)) =
      fun _ ↦ mfcglHbar1 c₁ c₂ χ from funext fun u ↦ by
    rw [hbar1_def, mfcglKernel1_def, mfcglHbar1_def, add_sub_cancel_left], phaseAverage_const]

/-- `mfcglHbar2` equals `Hbar2` for $\kappa = -2$ applied to `mfcglKernel2` and `mfcglKernel4`. -/
theorem mfcglHbar2_eq_Hbar2 (c₁ c₂ ω χ η : ℝ) :
    mfcglHbar2 c₁ c₂ χ η = Hbar2 (-2) ω (mfcglKernel2 c₁ c₂) (mfcglKernel4 c₁ c₂) χ η := by
  have hκ : (-2 : ℝ) < 0 := by norm_num
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  rw [Hbar2_def, show (fun u ↦ hbar2 (-2) ω (mfcglKernel2 c₁ c₂) (mfcglKernel4 c₁ c₂)
        u (u + χ) (u + η)) = fun _ ↦ mfcglHbar2 c₁ c₂ χ η from funext fun u ↦ by
    simp only [hbar2_def, q1_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂), mfcglKernel2_def,
      mfcglKernel4_def, mfcglHbar2_def, add_sub_cancel_left]
    ring_nf; rw [Real.sq_sqrt hpos]; ring, phaseAverage_const]

/-- `mfcglHbar3` equals `Hbar3` for $\kappa = -2$ applied to `mfcglKernel3` and `mfcglKernel4`. -/
theorem mfcglHbar3_eq_Hbar3 (c₁ c₂ ω χ η : ℝ) :
    mfcglHbar3 c₁ c₂ χ η = Hbar3 (-2) ω (mfcglKernel3 c₁ c₂) (mfcglKernel4 c₁ c₂) χ η := by
  have hκ : (-2 : ℝ) < 0 := by norm_num
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  rw [Hbar3_def, show (fun u ↦ hbar3 (-2) ω (mfcglKernel3 c₁ c₂) (mfcglKernel4 c₁ c₂)
        u (u + χ) (u + η)) = fun _ ↦ mfcglHbar3 c₁ c₂ χ η from funext fun u ↦ by
    simp only [hbar3_def, q1_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂), mfcglKernel3_def,
      mfcglKernel4_def, mfcglHbar3_def, add_sub_cancel_left, add_sub_add_left_eq_sub]
    ring_nf; rw [Real.sq_sqrt hpos]; ring, phaseAverage_const]

/-- `mfcglHbar4` equals `Hbar4` for $\kappa = -2$ applied to the MF-CGLE interaction kernels. -/
theorem mfcglHbar4_eq_Hbar4 (c₁ c₂ ω χ η ζ : ℝ) :
    mfcglHbar4 c₁ c₂ χ η ζ = Hbar4 (-2) ω (mfcglKernel2 c₁ c₂) (mfcglKernel4 c₁ c₂)
      (mfcglKernel5 c₁ c₂) (mfcglKernel7 c₁ c₂) χ η ζ := by
  have hκ : (-2 : ℝ) < 0 := by norm_num
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  rw [Hbar4_def, show (fun u ↦ hbar4 (-2) ω (mfcglKernel2 c₁ c₂) (mfcglKernel4 c₁ c₂)
        (mfcglKernel5 c₁ c₂) (mfcglKernel7 c₁ c₂) u (u + χ) (u + η) (u + ζ)) =
      fun _ ↦ mfcglHbar4 c₁ c₂ χ η ζ from funext fun u ↦ by
    simp only [hbar4_def, q2_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂)
        (mfcglKernel5_shift c₁ c₂), q1_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂),
      mfcglKernel2_def, mfcglKernel4_def, mfcglKernel5_def, mfcglKernel7_def, mfcglHbar4_def,
      add_sub_cancel_left]
    ring_nf; rw [Real.sq_sqrt hpos]; ring, phaseAverage_const]

/-- `mfcglHbar5` equals `Hbar5` for $\kappa = -2$ applied to the MF-CGLE interaction kernels. -/
theorem mfcglHbar5_eq_Hbar5 (c₁ c₂ ω χ η ζ : ℝ) :
    mfcglHbar5 c₁ c₂ χ η ζ = Hbar5 (-2) ω (mfcglKernel2 c₁ c₂) (mfcglKernel4 c₁ c₂)
      (mfcglKernel6 c₁ c₂) χ η ζ := by
  have hκ : (-2 : ℝ) < 0 := by norm_num
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  rw [Hbar5_def, show (fun u ↦ hbar5 (-2) ω (mfcglKernel2 c₁ c₂) (mfcglKernel4 c₁ c₂)
        (mfcglKernel6 c₁ c₂) u (u + χ) (u + η) (u + ζ)) =
      fun _ ↦ mfcglHbar5 c₁ c₂ χ η ζ from funext fun u ↦ by
    simp only [hbar5_def, q3_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂)
        (mfcglKernel6_shift c₁ c₂), mfcglKernel2_def, mfcglKernel4_def, mfcglKernel6_def,
      mfcglHbar5_def, add_sub_cancel_left, add_sub_add_left_eq_sub]
    ring_nf; rw [Real.sq_sqrt hpos]; ring, phaseAverage_const]

/-- `mfcglHbar6` equals `Hbar6` for $\kappa = -2$ applied to the MF-CGLE interaction kernels. -/
theorem mfcglHbar6_eq_Hbar6 (c₁ c₂ ω χ η ζ : ℝ) :
    mfcglHbar6 c₁ c₂ χ η ζ = Hbar6 (-2) ω (mfcglKernel3 c₁ c₂) (mfcglKernel4 c₁ c₂)
      (mfcglKernel5 c₁ c₂) (mfcglKernel8 c₁ c₂) χ η ζ := by
  have hκ : (-2 : ℝ) < 0 := by norm_num
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  rw [Hbar6_def, show (fun u ↦ hbar6 (-2) ω (mfcglKernel3 c₁ c₂) (mfcglKernel4 c₁ c₂)
        (mfcglKernel5 c₁ c₂) (mfcglKernel8 c₁ c₂) u (u + χ) (u + η) (u + ζ)) =
      fun _ ↦ mfcglHbar6 c₁ c₂ χ η ζ from funext fun u ↦ by
    simp only [hbar6_def, q2_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂)
        (mfcglKernel5_shift c₁ c₂), q1_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂),
      mfcglKernel3_def, mfcglKernel4_def, mfcglKernel5_def, mfcglKernel8_def, mfcglHbar6_def,
      add_sub_cancel_left, add_sub_add_left_eq_sub]
    ring_nf; rw [Real.sq_sqrt hpos]; ring, phaseAverage_const]

/-- `mfcglHbar7` equals `Hbar7` for $\kappa = -2$ applied to the MF-CGLE interaction kernels. -/
theorem mfcglHbar7_eq_Hbar7 (c₁ c₂ ω χ η ζ : ℝ) :
    mfcglHbar7 c₁ c₂ χ η ζ = Hbar7 (-2) ω (mfcglKernel3 c₁ c₂) (mfcglKernel4 c₁ c₂)
      (mfcglKernel6 c₁ c₂) χ η ζ := by
  have hκ : (-2 : ℝ) < 0 := by norm_num
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  rw [Hbar7_def, show (fun u ↦ hbar7 (-2) ω (mfcglKernel3 c₁ c₂) (mfcglKernel4 c₁ c₂)
        (mfcglKernel6 c₁ c₂) u (u + χ) (u + η) (u + ζ)) =
      fun _ ↦ mfcglHbar7 c₁ c₂ χ η ζ from funext fun u ↦ by
    simp only [hbar7_def, q3_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂)
        (mfcglKernel6_shift c₁ c₂), mfcglKernel3_def, mfcglKernel4_def, mfcglKernel6_def,
      mfcglHbar7_def, add_sub_cancel_left, add_sub_add_left_eq_sub]
    ring_nf; rw [Real.sq_sqrt hpos]; ring, phaseAverage_const]

/-- `mfcglHbar8` equals `Hbar8` for $\kappa = -2$ applied to `mfcglKernel4` and `mfcglKernel9`. -/
theorem mfcglHbar8_eq_Hbar8 (c₁ c₂ ω χ η ζ : ℝ) :
    mfcglHbar8 c₁ c₂ χ η ζ = Hbar8 (-2) ω (mfcglKernel4 c₁ c₂) (mfcglKernel9 c₁ c₂) χ η ζ := by
  have hκ : (-2 : ℝ) < 0 := by norm_num
  have hpos : 0 ≤ 1 + c₂ ^ 2 := by positivity
  rw [Hbar8_def, show (fun u ↦ hbar8 (-2) ω (mfcglKernel4 c₁ c₂) (mfcglKernel9 c₁ c₂)
        u (u + χ) (u + η) (u + ζ)) = fun _ ↦ mfcglHbar8 c₁ c₂ χ η ζ from funext fun u ↦ by
    simp only [hbar8_def, q1_of_shiftInvariant hκ ω (mfcglKernel4_shift c₁ c₂),
      mfcglKernel4_def, mfcglKernel9_def, mfcglHbar8_def, add_sub_cancel_left,
      add_sub_add_left_eq_sub]
    ring_nf; rw [Real.sq_sqrt hpos]; ring, phaseAverage_const]

end MFCGLHbar

end Papers.arxiv_2310_02725.HigherOrder
