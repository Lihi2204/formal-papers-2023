module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical Symplectic Geometry for Central Potentials

This module establishes the classical 6-dimensional symplectic phase space foundation and the
involutive constants of motion `(L_z², L², H)` for three-dimensional central potentials, building
directly on `TauCeti.stdSymplecticForm`, `TauCeti.SymplecticForm.poissonBracket`,
`TauCeti.centralForceHamiltonian`, and `TauCeti.angularMomentum`.

The phase space `Papers.arxiv_2305_10147.PhaseSpace` is
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`, equipped with spherical canonical
coordinates `(r, θ, φ, p_r, p_θ, p_φ)` and real, real-complex, and complex Poisson brackets
`Papers.arxiv_2305_10147.pb`, `Papers.arxiv_2305_10147.pbRC`, and
`Papers.arxiv_2305_10147.pbC`. The spherical-to-Cartesian canonical transformation and classical
angular symmetry and ladder functions build on this foundation in
`Papers.arxiv_2305_10147.ClassicalAngular`.

## Main declarations

* `Papers.arxiv_2305_10147.PhaseSpace`, `Papers.arxiv_2305_10147.pb`,
  `Papers.arxiv_2305_10147.pbC`, `Papers.arxiv_2305_10147.pbRC`,
  `Papers.arxiv_2305_10147.pbRC_eq_pbC`: 6D symplectic phase space and real / complex Poisson
  brackets.
* `Papers.arxiv_2305_10147.phaseVec`, `Papers.arxiv_2305_10147.gradCLM`,
  `Papers.arxiv_2305_10147.pb_eq_of_hasFDerivAt`: Fréchet-gradient representation and Poisson
  bracket evaluation formula.
* `Papers.arxiv_2305_10147.pb_comp_arg_eq`, `Papers.arxiv_2305_10147.pb_arg_of_pbRC_eq`,
  `Papers.arxiv_2305_10147.pb_arg_mul_eq_add`, `Papers.arxiv_2305_10147.pb_arg_local_branch`:
  phase-bracket theorems for complex ladder and symmetry functions.
* `Papers.arxiv_2305_10147.linearIndependent_fderiv_of_canonical_pb`,
  `Papers.arxiv_2305_10147.pb_comp_of_symplectic`: linear independence of canonical coordinate
  differentials and invariance of Poisson brackets under canonical transformations.
* `Papers.arxiv_2305_10147.clLz`, `Papers.arxiv_2305_10147.clLzSq`,
  `Papers.arxiv_2305_10147.clLSq`, `Papers.arxiv_2305_10147.clCentralH`,
  `Papers.arxiv_2305_10147.pb_clLz_clLSq`, `Papers.arxiv_2305_10147.pb_clLz_clCentralH`,
  `Papers.arxiv_2305_10147.pb_clLzSq_clLSq`, `Papers.arxiv_2305_10147.pb_clLzSq_clCentralH`,
  `Papers.arxiv_2305_10147.pb_clLSq_clCentralH`,
  `Papers.arxiv_2305_10147.hasDerivAt_clLSqReduced_m`,
  `Papers.arxiv_2305_10147.hasDerivAt_clCentralHReduced_l`: classical central Hamiltonian,
  involutive triple, and reduced Hamiltonians.

## Source correspondence

Formalizes Section 5, the parameter
derivatives of Section 5.1–5.3, and the general phase-bracket
identity of Section 6 (`\label{angle1}`–`\label{angle2}`) from arXiv:2305.10147v1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_10147

open scoped InnerProductSpace Real Topology

/-! ### Phase Space, Canonical Coordinates, and Poisson Brackets -/

/-- Six-dimensional classical phase space `ℝ³ × ℝ³` carrying `TauCeti.stdSymplecticForm`. -/
abbrev PhaseSpace : Type := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

/-- The radial coordinate `r` on phase space. -/
def coordR (x : PhaseSpace) : ℝ := x.1 0
/-- The polar angle coordinate `θ` on phase space. -/
def coordTheta (x : PhaseSpace) : ℝ := x.1 1
/-- The azimuthal angle coordinate `φ` on phase space. -/
def coordPhi (x : PhaseSpace) : ℝ := x.1 2
/-- The radial conjugate momentum `p_r` on phase space. -/
def coordPr (x : PhaseSpace) : ℝ := x.2 0
/-- The polar conjugate momentum `p_θ` on phase space. -/
def coordPtheta (x : PhaseSpace) : ℝ := x.2 1
/-- The azimuthal conjugate momentum `p_φ` on phase space. -/
def coordPphi (x : PhaseSpace) : ℝ := x.2 2

theorem coordR_def (x : PhaseSpace) : coordR x = x.1 0 := (rfl)
theorem coordTheta_def (x : PhaseSpace) : coordTheta x = x.1 1 := (rfl)
theorem coordPhi_def (x : PhaseSpace) : coordPhi x = x.1 2 := (rfl)
theorem coordPr_def (x : PhaseSpace) : coordPr x = x.2 0 := (rfl)
theorem coordPtheta_def (x : PhaseSpace) : coordPtheta x = x.2 1 := (rfl)
theorem coordPphi_def (x : PhaseSpace) : coordPphi x = x.2 2 := (rfl)

@[simp] theorem coordR_apply (q p : EuclideanSpace ℝ (Fin 3)) : coordR (q, p) = q 0 := (rfl)
@[simp] theorem coordTheta_apply (q p : EuclideanSpace ℝ (Fin 3)) : coordTheta (q, p) = q 1 := (rfl)
@[simp] theorem coordPhi_apply (q p : EuclideanSpace ℝ (Fin 3)) : coordPhi (q, p) = q 2 := (rfl)
@[simp] theorem coordPr_apply (q p : EuclideanSpace ℝ (Fin 3)) : coordPr (q, p) = p 0 := (rfl)
@[simp] theorem coordPtheta_apply (q p : EuclideanSpace ℝ (Fin 3)) :
    coordPtheta (q, p) = p 1 := (rfl)
@[simp] theorem coordPphi_apply (q p : EuclideanSpace ℝ (Fin 3)) : coordPphi (q, p) = p 2 := (rfl)

/-- The canonical real Poisson bracket `{F, G}` on `PhaseSpace` (`TauCeti.stdSymplecticForm`). -/
noncomputable def pb (F G : PhaseSpace → ℝ) (x : PhaseSpace) : ℝ :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket F G x

theorem pb_def (F G : PhaseSpace → ℝ) (x : PhaseSpace) :
    pb F G x = (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket F G x :=
  (rfl)

/-- The complex-bilinear Poisson bracket `{F, G}` of complex-valued functions on `PhaseSpace`. -/
noncomputable def pbC (F G : PhaseSpace → ℂ) (x : PhaseSpace) : ℂ :=
  ((pb (fun y ↦ (F y).re) (fun y ↦ (G y).re) x -
      pb (fun y ↦ (F y).im) (fun y ↦ (G y).im) x : ℝ) : ℂ) +
    Complex.I * ((pb (fun y ↦ (F y).re) (fun y ↦ (G y).im) x +
      pb (fun y ↦ (F y).im) (fun y ↦ (G y).re) x : ℝ) : ℂ)

theorem pbC_def (F G : PhaseSpace → ℂ) (x : PhaseSpace) :
    pbC F G x = ((pb (fun y ↦ (F y).re) (fun y ↦ (G y).re) x -
      pb (fun y ↦ (F y).im) (fun y ↦ (G y).im) x : ℝ) : ℂ) +
      Complex.I * ((pb (fun y ↦ (F y).re) (fun y ↦ (G y).im) x +
        pb (fun y ↦ (F y).im) (fun y ↦ (G y).re) x : ℝ) : ℂ) := (rfl)

/-- The Poisson bracket `{F, G}` of a real-valued function `F` with a complex-valued function `G`.
-/
noncomputable def pbRC (F : PhaseSpace → ℝ) (G : PhaseSpace → ℂ) (x : PhaseSpace) : ℂ :=
  ((pb F (fun y ↦ (G y).re) x : ℝ) : ℂ) + Complex.I * ((pb F (fun y ↦ (G y).im) x : ℝ) : ℂ)

theorem pbRC_def (F : PhaseSpace → ℝ) (G : PhaseSpace → ℂ) (x : PhaseSpace) :
    pbRC F G x =
      ((pb F (fun y ↦ (G y).re) x : ℝ) : ℂ) + Complex.I * ((pb F (fun y ↦ (G y).im) x : ℝ) : ℂ) :=
  (rfl)

@[simp] theorem pbC_re (F G : PhaseSpace → ℂ) (x : PhaseSpace) :
    (pbC F G x).re = pb (fun y ↦ (F y).re) (fun y ↦ (G y).re) x -
      pb (fun y ↦ (F y).im) (fun y ↦ (G y).im) x := by simp [pbC_def]
@[simp] theorem pbC_im (F G : PhaseSpace → ℂ) (x : PhaseSpace) :
    (pbC F G x).im = pb (fun y ↦ (F y).re) (fun y ↦ (G y).im) x +
      pb (fun y ↦ (F y).im) (fun y ↦ (G y).re) x := by simp [pbC_def]
@[simp] theorem pbRC_re (F : PhaseSpace → ℝ) (G : PhaseSpace → ℂ) (x : PhaseSpace) :
    (pbRC F G x).re = pb F (fun y ↦ (G y).re) x := by simp [pbRC_def]
@[simp] theorem pbRC_im (F : PhaseSpace → ℝ) (G : PhaseSpace → ℂ) (x : PhaseSpace) :
    (pbRC F G x).im = pb F (fun y ↦ (G y).im) x := by simp [pbRC_def]

/-- The real-complex Poisson bracket `pbRC F G x` agrees with `pbC (fun y ↦ (F y : ℂ)) G x`. -/
theorem pbRC_eq_pbC (F : PhaseSpace → ℝ) (G : PhaseSpace → ℂ) (x : PhaseSpace) :
    pbRC F G x = pbC (fun y ↦ (F y : ℂ)) G x := by
  rw [pbRC_def, pbC_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, pb_def,
    TauCeti.SymplecticForm.poissonBracket_const_left, sub_zero, add_zero]

/-! ### Fréchet Gradient Representation and Bracket Calculus -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three components. -/
noncomputable def phaseVec (a₀ a₁ a₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a₀, a₁, a₂]

theorem phaseVec_def (a₀ a₁ a₂ : ℝ) :
    phaseVec a₀ a₁ a₂ = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a₀, a₁, a₂] := (rfl)

@[simp] theorem phaseVec_apply_zero (a₀ a₁ a₂ : ℝ) : phaseVec a₀ a₁ a₂ 0 = a₀ := by
  simp [phaseVec_def]
@[simp] theorem phaseVec_apply_one (a₀ a₁ a₂ : ℝ) : phaseVec a₀ a₁ a₂ 1 = a₁ := by
  simp [phaseVec_def]
@[simp] theorem phaseVec_apply_two (a₀ a₁ a₂ : ℝ) : phaseVec a₀ a₁ a₂ 2 = a₂ := by
  simp [phaseVec_def]
@[simp] theorem phaseVec_zero : phaseVec 0 0 0 = 0 := by ext i; fin_cases i <;> simp [phaseVec_def]
@[simp] theorem phaseVec_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    phaseVec a₀ a₁ a₂ + phaseVec b₀ b₁ b₂ = phaseVec (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  ext i; fin_cases i <;> simp [phaseVec_def]
@[simp] theorem phaseVec_sub (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    phaseVec a₀ a₁ a₂ - phaseVec b₀ b₁ b₂ = phaseVec (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) := by
  ext i; fin_cases i <;> simp [phaseVec_def]
@[simp] theorem phaseVec_neg (a₀ a₁ a₂ : ℝ) : -phaseVec a₀ a₁ a₂ = phaseVec (-a₀) (-a₁) (-a₂) := by
  ext i; fin_cases i <;> simp [phaseVec_def]
@[simp] theorem phaseVec_smul (c a₀ a₁ a₂ : ℝ) :
    c • phaseVec a₀ a₁ a₂ = phaseVec (c * a₀) (c * a₁) (c * a₂) := by
  ext i; fin_cases i <;> simp [phaseVec_def]

/-- The real inner product of two vectors constructed by `phaseVec`. -/
@[simp] theorem inner_phaseVec (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪phaseVec a₀ a₁ a₂, phaseVec b₀ b₁ b₂⟫_ℝ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]
  change phaseVec b₀ b₁ b₂ 0 * phaseVec a₀ a₁ a₂ 0 + phaseVec b₀ b₁ b₂ 1 * phaseVec a₀ a₁ a₂ 1 +
    phaseVec b₀ b₁ b₂ 2 * phaseVec a₀ a₁ a₂ 2 = _
  simp only [phaseVec_apply_zero, phaseVec_apply_one, phaseVec_apply_two]; ring

/-- The inner product of `phaseVec a₀ a₁ a₂` with an arbitrary vector `v`. -/
theorem inner_phaseVec_right (a₀ a₁ a₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪phaseVec a₀ a₁ a₂, v⟫_ℝ = a₀ * v 0 + a₁ * v 1 + a₂ * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]
  change v 0 * phaseVec a₀ a₁ a₂ 0 + v 1 * phaseVec a₀ a₁ a₂ 1 + v 2 * phaseVec a₀ a₁ a₂ 2 = _
  simp only [phaseVec_apply_zero, phaseVec_apply_one, phaseVec_apply_two]; ring

/-- The continuous linear functional on `PhaseSpace` with partial derivatives `(a₀, a₁, a₂)` in
configuration coordinates and `(b₀, b₁, b₂)` in momentum coordinates. -/
noncomputable def gradCLM (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) : PhaseSpace →L[ℝ] ℝ :=
  (innerSL ℝ (phaseVec a₀ a₁ a₂)).coprod (innerSL ℝ (phaseVec b₀ b₁ b₂))

theorem gradCLM_def (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    gradCLM a₀ a₁ a₂ b₀ b₁ b₂ =
      (innerSL ℝ (phaseVec a₀ a₁ a₂)).coprod (innerSL ℝ (phaseVec b₀ b₁ b₂)) := (rfl)

@[simp] theorem gradCLM_apply (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (v : PhaseSpace) :
    gradCLM a₀ a₁ a₂ b₀ b₁ b₂ v =
      a₀ * v.1 0 + a₁ * v.1 1 + a₂ * v.1 2 + b₀ * v.2 0 + b₁ * v.2 1 + b₂ * v.2 2 := by
  rw [gradCLM_def, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
    inner_phaseVec_right, inner_phaseVec_right]; ring

@[simp] theorem gradCLM_zero : gradCLM 0 0 0 0 0 0 = 0 := ContinuousLinearMap.ext fun v ↦ by simp
@[simp] theorem gradCLM_add (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ) :
    gradCLM a₀ a₁ a₂ b₀ b₁ b₂ + gradCLM c₀ c₁ c₂ d₀ d₁ d₂ =
      gradCLM (a₀ + c₀) (a₁ + c₁) (a₂ + c₂) (b₀ + d₀) (b₁ + d₁) (b₂ + d₂) :=
  ContinuousLinearMap.ext fun v ↦ by simp only [add_apply, gradCLM_apply]; ring
@[simp] theorem gradCLM_sub (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ) :
    gradCLM a₀ a₁ a₂ b₀ b₁ b₂ - gradCLM c₀ c₁ c₂ d₀ d₁ d₂ =
      gradCLM (a₀ - c₀) (a₁ - c₁) (a₂ - c₂) (b₀ - d₀) (b₁ - d₁) (b₂ - d₂) :=
  ContinuousLinearMap.ext fun v ↦ by simp only [sub_apply, gradCLM_apply]; ring
@[simp] theorem gradCLM_neg (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    -gradCLM a₀ a₁ a₂ b₀ b₁ b₂ = gradCLM (-a₀) (-a₁) (-a₂) (-b₀) (-b₁) (-b₂) :=
  ContinuousLinearMap.ext fun v ↦ by simp only [neg_apply, gradCLM_apply]; ring
@[simp] theorem gradCLM_smul (c a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    c • gradCLM a₀ a₁ a₂ b₀ b₁ b₂ =
      gradCLM (c * a₀) (c * a₁) (c * a₂) (c * b₀) (c * b₁) (c * b₂) :=
  ContinuousLinearMap.ext fun v ↦ by simp only [smul_apply, smul_eq_mul, gradCLM_apply]; ring

/-- Compute `{F, G}` at `x` from `gradCLM` Fréchet derivatives of `F` and `G`. -/
theorem pb_eq_of_hasFDerivAt {F G : PhaseSpace → ℝ} {x : PhaseSpace}
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ}
    (hF : HasFDerivAt F (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) x)
    (hG : HasFDerivAt G (gradCLM c₀ c₁ c₂ d₀ d₁ d₂) x) :
    pb F G x = a₀ * d₀ + a₁ * d₁ + a₂ * d₂ - b₀ * c₀ - b₁ * c₁ - b₂ * c₂ := by
  rw [pb_def, TauCeti.stdSymplecticForm_poissonBracket hF hG, inner_phaseVec, inner_phaseVec]; ring

/-- Fréchet derivative of a constant function on `PhaseSpace` in `gradCLM` form. -/
theorem hasFDerivAt_const_gradCLM (c : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun _ : PhaseSpace ↦ c) (gradCLM 0 0 0 0 0 0) x := by
  simpa only [gradCLM_zero] using hasFDerivAt_const c x

/-- Fréchet derivative of `coordR` at `x`. -/
theorem hasFDerivAt_coordR (x : PhaseSpace) : HasFDerivAt coordR (gradCLM 1 0 0 0 0 0) x := by
  have h : coordR = fun y ↦ gradCLM 1 0 0 0 0 0 y := by ext y; simp [coordR_def]
  rw [h]; exact (gradCLM 1 0 0 0 0 0).hasFDerivAt

/-- Fréchet derivative of `coordTheta` at `x`. -/
theorem hasFDerivAt_coordTheta (x : PhaseSpace) :
    HasFDerivAt coordTheta (gradCLM 0 1 0 0 0 0) x := by
  have h : coordTheta = fun y ↦ gradCLM 0 1 0 0 0 0 y := by ext y; simp [coordTheta_def]
  rw [h]; exact (gradCLM 0 1 0 0 0 0).hasFDerivAt

/-- Fréchet derivative of `coordPhi` at `x`. -/
theorem hasFDerivAt_coordPhi (x : PhaseSpace) : HasFDerivAt coordPhi (gradCLM 0 0 1 0 0 0) x := by
  have h : coordPhi = fun y ↦ gradCLM 0 0 1 0 0 0 y := by ext y; simp [coordPhi_def]
  rw [h]; exact (gradCLM 0 0 1 0 0 0).hasFDerivAt

/-- Fréchet derivative of `coordPr` at `x`. -/
theorem hasFDerivAt_coordPr (x : PhaseSpace) : HasFDerivAt coordPr (gradCLM 0 0 0 1 0 0) x := by
  have h : coordPr = fun y ↦ gradCLM 0 0 0 1 0 0 y := by ext y; simp [coordPr_def]
  rw [h]; exact (gradCLM 0 0 0 1 0 0).hasFDerivAt

/-- Fréchet derivative of `coordPtheta` at `x`. -/
theorem hasFDerivAt_coordPtheta (x : PhaseSpace) :
    HasFDerivAt coordPtheta (gradCLM 0 0 0 0 1 0) x := by
  have h : coordPtheta = fun y ↦ gradCLM 0 0 0 0 1 0 y := by ext y; simp [coordPtheta_def]
  rw [h]; exact (gradCLM 0 0 0 0 1 0).hasFDerivAt

/-- Fréchet derivative of `coordPphi` at `x`. -/
theorem hasFDerivAt_coordPphi (x : PhaseSpace) :
    HasFDerivAt coordPphi (gradCLM 0 0 0 0 0 1) x := by
  have h : coordPphi = fun y ↦ gradCLM 0 0 0 0 0 1 y := by ext y; simp [coordPphi_def]
  rw [h]; exact (gradCLM 0 0 0 0 0 1).hasFDerivAt

/-- Chain rule for composing `g : ℝ → ℝ` with `F : PhaseSpace → ℝ` in `gradCLM` form. -/
theorem hasFDerivAt_gradCLM_comp_real {g : ℝ → ℝ} {g' : ℝ} {F : PhaseSpace → ℝ}
    {x : PhaseSpace} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hg : HasDerivAt g g' (F x))
    (hF : HasFDerivAt F (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) x) :
    HasFDerivAt (fun y ↦ g (F y))
      (gradCLM (g' * a₀) (g' * a₁) (g' * a₂) (g' * b₀) (g' * b₁) (g' * b₂)) x := by
  refine (hg.comp_hasFDerivAt x hF).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, gradCLM_apply]; ring

/-- Product rule in `gradCLM` form. -/
theorem hasFDerivAt_gradCLM_mul {F G : PhaseSpace → ℝ} {x : PhaseSpace}
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ}
    (hF : HasFDerivAt F (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) x)
    (hG : HasFDerivAt G (gradCLM c₀ c₁ c₂ d₀ d₁ d₂) x) :
    HasFDerivAt (fun y ↦ F y * G y)
      (gradCLM (F x * c₀ + G x * a₀) (F x * c₁ + G x * a₁) (F x * c₂ + G x * a₂)
        (F x * d₀ + G x * b₀) (F x * d₁ + G x * b₁) (F x * d₂ + G x * b₂)) x := by
  refine (hF.mul hG).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, gradCLM_apply]; ring

/-- Quotient rule in `gradCLM` form. -/
theorem hasFDerivAt_gradCLM_div {F G : PhaseSpace → ℝ} {x : PhaseSpace}
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ}
    (hF : HasFDerivAt F (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) x)
    (hG : HasFDerivAt G (gradCLM c₀ c₁ c₂ d₀ d₁ d₂) x) (hGx : G x ≠ 0) :
    HasFDerivAt (fun y ↦ F y / G y)
      (gradCLM ((a₀ * G x - F x * c₀) / G x ^ 2) ((a₁ * G x - F x * c₁) / G x ^ 2)
        ((a₂ * G x - F x * c₂) / G x ^ 2) ((b₀ * G x - F x * d₀) / G x ^ 2)
        ((b₁ * G x - F x * d₁) / G x ^ 2) ((b₂ * G x - F x * d₂) / G x ^ 2)) x := by
  have hinv := hasFDerivAt_gradCLM_comp_real (hasDerivAt_inv hGx) hG
  have hmul := hasFDerivAt_gradCLM_mul hF hinv
  have hfun : (fun y ↦ F y / G y) = fun y ↦ F y * (G y)⁻¹ := by ext y; exact div_eq_mul_inv _ _
  rw [hfun]
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; field_simp; ring

/-- Power rule in `gradCLM` form. -/
theorem hasFDerivAt_gradCLM_pow {F : PhaseSpace → ℝ} {x : PhaseSpace}
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (n : ℕ)
    (hF : HasFDerivAt F (gradCLM a₀ a₁ a₂ b₀ b₁ b₂) x) :
    HasFDerivAt (fun y ↦ F y ^ n)
      (gradCLM ((n : ℝ) * F x ^ (n - 1) * a₀) ((n : ℝ) * F x ^ (n - 1) * a₁)
        ((n : ℝ) * F x ^ (n - 1) * a₂) ((n : ℝ) * F x ^ (n - 1) * b₀)
        ((n : ℝ) * F x ^ (n - 1) * b₁) ((n : ℝ) * F x ^ (n - 1) * b₂)) x :=
  hasFDerivAt_gradCLM_comp_real (hasDerivAt_pow n (F x)) hF

/-! ### Algebraic Properties of Real and Complex Poisson Brackets -/

/-- Antisymmetry of the real Poisson bracket: `{F, G} = -{G, F}`. -/
theorem pb_skew (F G : PhaseSpace → ℝ) (x : PhaseSpace) : pb F G x = -pb G F x := by
  rw [pb_def, pb_def, TauCeti.SymplecticForm.neg_poissonBracket]

/-- Antisymmetry of the complex Poisson bracket: `{F, G} = -{G, F}`. -/
theorem pbC_skew (F G : PhaseSpace → ℂ) (x : PhaseSpace) : pbC F G x = -pbC G F x := by
  apply Complex.ext
  · simp only [pbC_re, Complex.neg_re, pb_skew (fun y ↦ (F y).re), pb_skew (fun y ↦ (F y).im)]; ring
  · simp only [pbC_im, Complex.neg_im, pb_skew (fun y ↦ (F y).re), pb_skew (fun y ↦ (F y).im)]; ring

@[simp] theorem pb_const_left (c : ℝ) (G : PhaseSpace → ℝ) (x : PhaseSpace) :
    pb (fun _ ↦ c) G x = 0 := TauCeti.SymplecticForm.poissonBracket_const_left _ c G x

@[simp] theorem pb_const_right (F : PhaseSpace → ℝ) (c : ℝ) (x : PhaseSpace) :
    pb F (fun _ ↦ c) x = 0 := TauCeti.SymplecticForm.poissonBracket_const_right _ F c x

@[simp] theorem pb_self (F : PhaseSpace → ℝ) (x : PhaseSpace) : pb F F x = 0 :=
  TauCeti.SymplecticForm.poissonBracket_self _ F x

/-- Additivity of the real Poisson bracket in its first argument. -/
theorem pb_add_left {F₁ F₂ : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {x : PhaseSpace}
    (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x) :
    pb (fun y ↦ F₁ y + F₂ y) G x = pb F₁ G x + pb F₂ G x := by
  rw [pb_def, pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_fun_add hF₁ hF₂, add_apply]

/-- Additivity of the real Poisson bracket in its second argument. -/
theorem pb_add_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℝ} {x : PhaseSpace}
    (hG₁ : DifferentiableAt ℝ G₁ x) (hG₂ : DifferentiableAt ℝ G₂ x) :
    pb F (fun y ↦ G₁ y + G₂ y) x = pb F G₁ x + pb F G₂ x := by
  rw [pb_skew, pb_add_left F hG₁ hG₂, pb_skew F G₁, pb_skew F G₂]; ring

/-- Subtractivity of the real Poisson bracket in its first argument. -/
theorem pb_sub_left {F₁ F₂ : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {x : PhaseSpace}
    (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x) :
    pb (fun y ↦ F₁ y - F₂ y) G x = pb F₁ G x - pb F₂ G x :=
  TauCeti.SymplecticForm.poissonBracket_sub_left _ G hF₁ hF₂

/-- Subtractivity of the real Poisson bracket in its second argument. -/
theorem pb_sub_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℝ} {x : PhaseSpace}
    (hG₁ : DifferentiableAt ℝ G₁ x) (hG₂ : DifferentiableAt ℝ G₂ x) :
    pb F (fun y ↦ G₁ y - G₂ y) x = pb F G₁ x - pb F G₂ x :=
  TauCeti.SymplecticForm.poissonBracket_sub_right _ F hG₁ hG₂

/-- Homogeneity of the real Poisson bracket in its first argument. -/
theorem pb_const_mul_left (c : ℝ) (F G : PhaseSpace → ℝ) (x : PhaseSpace) :
    pb (fun y ↦ c * F y) G x = c * pb F G x :=
  TauCeti.SymplecticForm.poissonBracket_const_mul_left _ c F G x

/-- Homogeneity of the real Poisson bracket in its second argument. -/
theorem pb_const_mul_right (F : PhaseSpace → ℝ) (c : ℝ) (G : PhaseSpace → ℝ) (x : PhaseSpace) :
    pb F (fun y ↦ c * G y) x = c * pb F G x :=
  TauCeti.SymplecticForm.poissonBracket_const_mul_right _ F c G x

/-- Chain rule in the first slot of the real Poisson bracket: `{f ∘ F, G} = f'(F x) * {F, G}`. -/
theorem pb_comp_left {f : ℝ → ℝ} {f' : ℝ} {F : PhaseSpace → ℝ} (G : PhaseSpace → ℝ)
    {x : PhaseSpace} (hf : HasDerivAt f f' (F x)) (hF : DifferentiableAt ℝ F x) :
    pb (f ∘ F) G x = f' * pb F G x := by
  rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    (hf.comp_hasFDerivAt x hF.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]

/-- Chain rule in the second slot of the real Poisson bracket: `{F, g ∘ G} = g'(G x) * {F, G}`. -/
theorem pb_comp_right (F : PhaseSpace → ℝ) {g : ℝ → ℝ} {g' : ℝ} {G : PhaseSpace → ℝ}
    {x : PhaseSpace} (hg : HasDerivAt g g' (G x)) (hG : DifferentiableAt ℝ G x) :
    pb F (g ∘ G) x = g' * pb F G x := by
  rw [pb_skew, pb_comp_left F hg hG, pb_skew F G]; ring

/-- Leibniz rule in the second slot of the real Poisson bracket:
`{F, G₁ * G₂} = G₁ x * {F, G₂} + G₂ x * {F, G₁}`. -/
theorem pb_leibniz_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℝ} {x : PhaseSpace}
    (hG₁ : DifferentiableAt ℝ G₁ x) (hG₂ : DifferentiableAt ℝ G₂ x) :
    pb F (fun y ↦ G₁ y * G₂ y) x = G₁ x * pb F G₂ x + G₂ x * pb F G₁ x := by
  have hmul : HasFDerivAt (fun y ↦ G₁ y * G₂ y)
      (G₁ x • fderiv ℝ G₂ x + G₂ x • fderiv ℝ G₁ x) x :=
    hG₁.hasFDerivAt.mul hG₂.hasFDerivAt
  rw [pb_def, pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, hmul.fderiv,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Leibniz rule in the first slot of the real Poisson bracket:
`{F₁ * F₂, G} = F₁ x * {F₂, G} + F₂ x * {F₁, G}`. -/
theorem pb_leibniz_left {F₁ F₂ : PhaseSpace → ℝ} (G : PhaseSpace → ℝ) {x : PhaseSpace}
    (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x) :
    pb (fun y ↦ F₁ y * F₂ y) G x = F₁ x * pb F₂ G x + F₂ x * pb F₁ G x := by
  rw [pb_skew, pb_leibniz_right G hF₁ hF₂, pb_skew F₂ G, pb_skew F₁ G]; ring

/-- Complex linearity of `pbRC` under multiplication by a complex constant on the right. -/
theorem pbRC_const_mul_right (F : PhaseSpace → ℝ) (c : ℂ) (G : PhaseSpace → ℂ) {x : PhaseSpace}
    (hGr : DifferentiableAt ℝ (fun y ↦ (G y).re) x)
    (hGi : DifferentiableAt ℝ (fun y ↦ (G y).im) x) :
    pbRC F (fun y ↦ c * G y) x = c * pbRC F G x := by
  have hre : (fun y ↦ (c * G y).re) = fun y ↦ c.re * (G y).re - c.im * (G y).im := by
    ext y; exact Complex.mul_re c (G y)
  have him : (fun y ↦ (c * G y).im) = fun y ↦ c.re * (G y).im + c.im * (G y).re := by
    ext y; exact Complex.mul_im c (G y)
  apply Complex.ext
  · rw [pbRC_re, hre, pb_sub_right F (hGr.const_mul c.re) (hGi.const_mul c.im),
      pb_const_mul_right, pb_const_mul_right, Complex.mul_re, pbRC_re, pbRC_im]
  · rw [pbRC_im, him, pb_add_right F (hGi.const_mul c.re) (hGr.const_mul c.im),
      pb_const_mul_right, pb_const_mul_right, Complex.mul_im, pbRC_re, pbRC_im]

/-- Leibniz rule for `pbRC` in the complex slot:
`{F, G₁ * G₂} = G₁ x * {F, G₂} + G₂ x * {F, G₁}`. -/
theorem pbRC_mul_right (F : PhaseSpace → ℝ) {G₁ G₂ : PhaseSpace → ℂ} {x : PhaseSpace}
    (hG₁r : DifferentiableAt ℝ (fun y ↦ (G₁ y).re) x)
    (hG₁i : DifferentiableAt ℝ (fun y ↦ (G₁ y).im) x)
    (hG₂r : DifferentiableAt ℝ (fun y ↦ (G₂ y).re) x)
    (hG₂i : DifferentiableAt ℝ (fun y ↦ (G₂ y).im) x) :
    pbRC F (fun y ↦ G₁ y * G₂ y) x = G₁ x * pbRC F G₂ x + G₂ x * pbRC F G₁ x := by
  have hre : (fun y ↦ (G₁ y * G₂ y).re) =
      fun y ↦ (G₁ y).re * (G₂ y).re - (G₁ y).im * (G₂ y).im := by
    ext y; exact Complex.mul_re (G₁ y) (G₂ y)
  have him : (fun y ↦ (G₁ y * G₂ y).im) =
      fun y ↦ (G₁ y).re * (G₂ y).im + (G₁ y).im * (G₂ y).re := by
    ext y; exact Complex.mul_im (G₁ y) (G₂ y)
  have hd_rr : DifferentiableAt ℝ (fun y ↦ (G₁ y).re * (G₂ y).re) x := hG₁r.mul hG₂r
  have hd_ii : DifferentiableAt ℝ (fun y ↦ (G₁ y).im * (G₂ y).im) x := hG₁i.mul hG₂i
  have hd_ri : DifferentiableAt ℝ (fun y ↦ (G₁ y).re * (G₂ y).im) x := hG₁r.mul hG₂i
  have hd_ir : DifferentiableAt ℝ (fun y ↦ (G₁ y).im * (G₂ y).re) x := hG₁i.mul hG₂r
  apply Complex.ext
  · rw [pbRC_re, hre, pb_sub_right F hd_rr hd_ii,
      pb_leibniz_right F hG₁r hG₂r, pb_leibniz_right F hG₁i hG₂i,
      Complex.add_re, Complex.mul_re, Complex.mul_re, pbRC_re, pbRC_im, pbRC_re, pbRC_im]; ring
  · rw [pbRC_im, him, pb_add_right F hd_ri hd_ir,
      pb_leibniz_right F hG₁r hG₂i, pb_leibniz_right F hG₁i hG₂r,
      Complex.add_im, Complex.mul_im, Complex.mul_im, pbRC_re, pbRC_im, pbRC_re, pbRC_im]; ring

/-- Leibniz rule for `pbC` in the second slot:
`{F, G₁ * G₂} = G₁ x * {F, G₂} + G₂ x * {F, G₁}`. -/
theorem pbC_mul_right (F : PhaseSpace → ℂ) {G₁ G₂ : PhaseSpace → ℂ} {x : PhaseSpace}
    (hG₁r : DifferentiableAt ℝ (fun y ↦ (G₁ y).re) x)
    (hG₁i : DifferentiableAt ℝ (fun y ↦ (G₁ y).im) x)
    (hG₂r : DifferentiableAt ℝ (fun y ↦ (G₂ y).re) x)
    (hG₂i : DifferentiableAt ℝ (fun y ↦ (G₂ y).im) x) :
    pbC F (fun y ↦ G₁ y * G₂ y) x = G₁ x * pbC F G₂ x + G₂ x * pbC F G₁ x := by
  have hsplit : ∀ H : PhaseSpace → ℂ,
      pbC F H x = pbRC (fun y ↦ (F y).re) H x + Complex.I * pbRC (fun y ↦ (F y).im) H x := by
    intro H; apply Complex.ext <;> simp [pbC_def, pbRC_def, sub_eq_add_neg]
  rw [hsplit (fun y ↦ G₁ y * G₂ y), hsplit G₂, hsplit G₁,
    pbRC_mul_right _ hG₁r hG₁i hG₂r hG₂i, pbRC_mul_right _ hG₁r hG₁i hG₂r hG₂i]; ring

private theorem differentiableAt_complex_of_re_im {Z : PhaseSpace → ℂ} {x : PhaseSpace}
    (hre : DifferentiableAt ℝ (fun y ↦ (Z y).re) x)
    (him : DifferentiableAt ℝ (fun y ↦ (Z y).im) x) :
    DifferentiableAt ℝ Z x := by
  have h : Z = fun y ↦ ((Z y).re : ℂ) + Complex.I * ((Z y).im : ℂ) := by
    ext y; exact (Complex.re_add_im (Z y)).symm.trans (by ring)
  rw [h]
  exact (Complex.ofRealCLM.differentiableAt.comp x hre).add
    ((Complex.ofRealCLM.differentiableAt.comp x him).const_mul Complex.I)

/-- Power rule for `pbRC`: `{F, G ^ n} = n * G x ^ (n - 1) * {F, G}`. -/
theorem pbRC_pow_right (F : PhaseSpace → ℝ) {G : PhaseSpace → ℂ} {x : PhaseSpace}
    (hGr : DifferentiableAt ℝ (fun y ↦ (G y).re) x)
    (hGi : DifferentiableAt ℝ (fun y ↦ (G y).im) x) (n : ℕ) :
    pbRC F (fun y ↦ G y ^ n) x = (n : ℂ) * G x ^ (n - 1) * pbRC F G x := by
  have hG : DifferentiableAt ℝ G x := differentiableAt_complex_of_re_im hGr hGi
  induction n with
  | zero => apply Complex.ext <;> simp [pbRC_def]
  | succ k ih =>
    have hpow_re : DifferentiableAt ℝ (fun y ↦ (G y ^ k).re) x :=
      Complex.reCLM.differentiableAt.comp x (hG.pow k)
    have hpow_im : DifferentiableAt ℝ (fun y ↦ (G y ^ k).im) x :=
      Complex.imCLM.differentiableAt.comp x (hG.pow k)
    have hfun : (fun y ↦ G y ^ (k + 1)) = fun y ↦ G y ^ k * G y := by ext y; exact pow_succ _ _
    rw [hfun, pbRC_mul_right F hpow_re hpow_im hGr hGi, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ (G x) m]; ring

/-! ### Phase-Bracket Theorems (Section 6 Foundation) -/

private theorem hasFDerivAt_complex_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasFDerivAt Complex.arg
      (Complex.imCLM.comp (z⁻¹ • (ContinuousLinearMap.id ℝ ℂ))) z := by
  have hlog : HasFDerivAt Complex.log (z⁻¹ • (1 : ℂ →L[ℝ] ℂ)) z :=
    (Complex.hasStrictFDerivAt_log_real hz).hasFDerivAt
  have h := Complex.imCLM.hasFDerivAt.comp z hlog
  have hfun : (fun w ↦ Complex.imCLM (Complex.log w)) = Complex.arg := by
    ext w; exact Complex.log_im w
  have hid : (1 : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := rfl
  rwa [← hid, ← hfun]

/-- Poisson bracket of `Complex.arg ∘ Z` with any real function `G` when `Z x ∈ Complex.slitPlane`:
`{arg Z, G} = (Re(Z) {Im(Z), G} - Im(Z) {Re(Z), G}) / (Re(Z)² + Im(Z)²)`. -/
theorem pb_comp_arg_eq {Z : PhaseSpace → ℂ} {G : PhaseSpace → ℝ} {x : PhaseSpace}
    (hZ : Z x ∈ Complex.slitPlane)
    (hZre : DifferentiableAt ℝ (fun y ↦ (Z y).re) x)
    (hZim : DifferentiableAt ℝ (fun y ↦ (Z y).im) x) :
    pb (fun y ↦ Complex.arg (Z y)) G x =
      ((Z x).re * pb (fun y ↦ (Z y).im) G x - (Z x).im * pb (fun y ↦ (Z y).re) G x) /
        ((Z x).re ^ 2 + (Z x).im ^ 2) := by
  have hZd : DifferentiableAt ℝ Z x := differentiableAt_complex_of_re_im hZre hZim
  have hcomp : HasFDerivAt (fun y ↦ Complex.arg (Z y))
      ((Complex.imCLM.comp ((Z x)⁻¹ • (ContinuousLinearMap.id ℝ ℂ))).comp (fderiv ℝ Z x)) x :=
    (hasFDerivAt_complex_arg hZ).comp x hZd.hasFDerivAt
  set v := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField G x
  have hre_v : (fderiv ℝ Z x v).re = pb (fun y ↦ (Z y).re) G x := by
    have h1 := (Complex.reCLM.hasFDerivAt.comp x hZd.hasFDerivAt).fderiv
    rw [pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
    change (fderiv ℝ Z x v).re = fderiv ℝ (Complex.reCLM ∘ Z) x v
    rw [h1]; rfl
  have him_v : (fderiv ℝ Z x v).im = pb (fun y ↦ (Z y).im) G x := by
    have h1 := (Complex.imCLM.hasFDerivAt.comp x hZd.hasFDerivAt).fderiv
    rw [pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
    change (fderiv ℝ Z x v).im = fderiv ℝ (Complex.imCLM ∘ Z) x v
    rw [h1]; rfl
  rw [pb_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hcomp.fderiv]
  change ((Z x)⁻¹ * fderiv ℝ Z x v).im = _
  rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hre_v, him_v]
  have hden : (Z x).re * (Z x).re + (Z x).im * (Z x).im = (Z x).re ^ 2 + (Z x).im ^ 2 := by ring
  rw [hden]; ring

private theorem normSq_ne_zero_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.re ^ 2 + z.im ^ 2 ≠ 0 := by
  intro h0
  have hre0 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him0 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact Complex.slitPlane_ne_zero hz (Complex.ext (by simp [hre0]) (by simp [him0]))

private theorem pb_re_im_of_pbRC_eq {Z : PhaseSpace → ℂ} {H : PhaseSpace → ℝ} {a : ℝ}
    {x : PhaseSpace} (hpb : pbRC H Z x = -Complex.I * (a : ℂ) * Z x) :
    pb H (fun y ↦ (Z y).re) x = a * (Z x).im ∧ pb H (fun y ↦ (Z y).im) x = -a * (Z x).re := by
  constructor
  · have h := congrArg Complex.re hpb
    simp only [pbRC_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h
    linarith
  · have h := congrArg Complex.im hpb
    simp only [pbRC_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h
    linarith

/-- Phase-bracket theorem for principal argument: if `Z x ∈ Complex.slitPlane`, `Z` has
differentiable real and imaginary parts at `x`, and `{H, Z} = -i a Z`, then `{arg Z, H} = a`. -/
theorem pb_arg_of_pbRC_eq {Z : PhaseSpace → ℂ} {H : PhaseSpace → ℝ} {a : ℝ} {x : PhaseSpace}
    (hZ : Z x ∈ Complex.slitPlane)
    (hZre : DifferentiableAt ℝ (fun y ↦ (Z y).re) x)
    (hZim : DifferentiableAt ℝ (fun y ↦ (Z y).im) x)
    (hpb : pbRC H Z x = -Complex.I * (a : ℂ) * Z x) :
    pb (fun y ↦ Complex.arg (Z y)) H x = a := by
  have hne := normSq_ne_zero_of_slitPlane hZ
  obtain ⟨hre, him⟩ := pb_re_im_of_pbRC_eq hpb
  rw [pb_comp_arg_eq hZ hZre hZim, pb_skew (fun y ↦ (Z y).im) H, pb_skew (fun y ↦ (Z y).re) H,
    hre, him]
  field_simp; ring

/-- Additivity of `{arg ·, G}` under complex multiplication when both factors and their product lie
in `Complex.slitPlane`. -/
theorem pb_arg_mul_eq_add {Z₁ Z₂ : PhaseSpace → ℂ} {G : PhaseSpace → ℝ} {x : PhaseSpace}
    (hZ₁ : Z₁ x ∈ Complex.slitPlane) (hZ₂ : Z₂ x ∈ Complex.slitPlane)
    (hZ₁₂ : Z₁ x * Z₂ x ∈ Complex.slitPlane)
    (hZ₁r : DifferentiableAt ℝ (fun y ↦ (Z₁ y).re) x)
    (hZ₁i : DifferentiableAt ℝ (fun y ↦ (Z₁ y).im) x)
    (hZ₂r : DifferentiableAt ℝ (fun y ↦ (Z₂ y).re) x)
    (hZ₂i : DifferentiableAt ℝ (fun y ↦ (Z₂ y).im) x) :
    pb (fun y ↦ Complex.arg (Z₁ y * Z₂ y)) G x =
      pb (fun y ↦ Complex.arg (Z₁ y)) G x + pb (fun y ↦ Complex.arg (Z₂ y)) G x := by
  have hd_rr : DifferentiableAt ℝ (fun y ↦ (Z₁ y).re * (Z₂ y).re) x := hZ₁r.mul hZ₂r
  have hd_ii : DifferentiableAt ℝ (fun y ↦ (Z₁ y).im * (Z₂ y).im) x := hZ₁i.mul hZ₂i
  have hd_ri : DifferentiableAt ℝ (fun y ↦ (Z₁ y).re * (Z₂ y).im) x := hZ₁r.mul hZ₂i
  have hd_ir : DifferentiableAt ℝ (fun y ↦ (Z₁ y).im * (Z₂ y).re) x := hZ₁i.mul hZ₂r
  have hre_eq : (fun y ↦ (Z₁ y * Z₂ y).re) =
      fun y ↦ (Z₁ y).re * (Z₂ y).re - (Z₁ y).im * (Z₂ y).im := by
    ext y; exact Complex.mul_re (Z₁ y) (Z₂ y)
  have him_eq : (fun y ↦ (Z₁ y * Z₂ y).im) =
      fun y ↦ (Z₁ y).re * (Z₂ y).im + (Z₁ y).im * (Z₂ y).re := by
    ext y; exact Complex.mul_im (Z₁ y) (Z₂ y)
  have h12r : DifferentiableAt ℝ (fun y ↦ (Z₁ y * Z₂ y).re) x := by
    rw [hre_eq]; exact hd_rr.sub hd_ii
  have h12i : DifferentiableAt ℝ (fun y ↦ (Z₁ y * Z₂ y).im) x := by
    rw [him_eq]; exact hd_ri.add hd_ir
  have hpb_re : pb (fun y ↦ (Z₁ y * Z₂ y).re) G x =
      (Z₁ x).re * pb (fun y ↦ (Z₂ y).re) G x + (Z₂ x).re * pb (fun y ↦ (Z₁ y).re) G x -
      ((Z₁ x).im * pb (fun y ↦ (Z₂ y).im) G x + (Z₂ x).im * pb (fun y ↦ (Z₁ y).im) G x) := by
    rw [hre_eq, pb_sub_left G hd_rr hd_ii, pb_leibniz_left G hZ₁r hZ₂r,
      pb_leibniz_left G hZ₁i hZ₂i]
  have hpb_im : pb (fun y ↦ (Z₁ y * Z₂ y).im) G x =
      (Z₁ x).re * pb (fun y ↦ (Z₂ y).im) G x + (Z₂ x).im * pb (fun y ↦ (Z₁ y).re) G x +
      ((Z₁ x).im * pb (fun y ↦ (Z₂ y).re) G x + (Z₂ x).re * pb (fun y ↦ (Z₁ y).im) G x) := by
    rw [him_eq, pb_add_left G hd_ri hd_ir, pb_leibniz_left G hZ₁r hZ₂i,
      pb_leibniz_left G hZ₁i hZ₂r]
  have hne1 := normSq_ne_zero_of_slitPlane hZ₁
  have hne2 := normSq_ne_zero_of_slitPlane hZ₂
  have hden_mul : (Z₁ x * Z₂ x).re ^ 2 + (Z₁ x * Z₂ x).im ^ 2 =
      ((Z₁ x).re ^ 2 + (Z₁ x).im ^ 2) * ((Z₂ x).re ^ 2 + (Z₂ x).im ^ 2) := by
    simp only [Complex.mul_re, Complex.mul_im]; ring
  rw [pb_comp_arg_eq hZ₁₂ h12r h12i, pb_comp_arg_eq hZ₁ hZ₁r hZ₁i, pb_comp_arg_eq hZ₂ hZ₂r hZ₂i,
    hden_mul, hpb_re, hpb_im]
  simp only [Complex.mul_re, Complex.mul_im]
  field_simp; ring

/-- Local smooth phase-branch bracket theorem: if `Z` has a local polar factorization
`Z(y) = ‖Z(y)‖ * exp(i ξ(y))` near `x` with `Z x ≠ 0`, `ξ` differentiable at `x`,
`{H, |Z|²} = 0`, and `{H, Z} = -i a Z`, then `{ξ, H} = a`. -/
theorem pb_arg_local_branch {Z : PhaseSpace → ℂ} {ξ : PhaseSpace → ℝ} {H : PhaseSpace → ℝ}
    {a : ℝ} {x : PhaseSpace}
    (hξ : DifferentiableAt ℝ ξ x)
    (hZ0 : Z x ≠ 0)
    (hZre : DifferentiableAt ℝ (fun y ↦ (Z y).re) x)
    (hZim : DifferentiableAt ℝ (fun y ↦ (Z y).im) x)
    (hpolar : ∀ᶠ y in nhds x, Z y = ((‖Z y‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ y : ℂ)))
    (hmod : pb H (fun y ↦ (Z y).re ^ 2 + (Z y).im ^ 2) x = 0)
    (hpb : pbRC H Z x = -Complex.I * (a : ℂ) * Z x) :
    pb ξ H x = a := by
  have hnorm_pos : 0 < ‖Z x‖ := norm_pos_iff.mpr hZ0
  have hsq_pos : 0 < (Z x).re ^ 2 + (Z x).im ^ 2 := by
    have : ‖Z x‖ ^ 2 = (Z x).re ^ 2 + (Z x).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  have hnorm_eq : (fun y ↦ ‖Z y‖) = fun y ↦ Real.sqrt ((Z y).re ^ 2 + (Z y).im ^ 2) := by
    ext y
    have hsq : ‖Z y‖ ^ 2 = (Z y).re ^ 2 + (Z y).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsq_diff : DifferentiableAt ℝ (fun y ↦ (Z y).re ^ 2 + (Z y).im ^ 2) x :=
    (hZre.pow 2).add (hZim.pow 2)
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖Z y‖) x := by
    rw [hnorm_eq]; exact (Real.hasDerivAt_sqrt hsq_pos.ne').differentiableAt.comp x hsq_diff
  have hpb_norm : pb H (fun y ↦ ‖Z y‖) x = 0 := by
    rw [hnorm_eq]
    change pb H (Real.sqrt ∘ (fun y ↦ (Z y).re ^ 2 + (Z y).im ^ 2)) x = 0
    rw [pb_comp_right H (Real.hasDerivAt_sqrt hsq_pos.ne') hsq_diff, hmod, mul_zero]
  have hre_ev : (fun y ↦ (Z y).re) =ᶠ[nhds x] fun y ↦ ‖Z y‖ * Real.cos (ξ y) := by
    filter_upwards [hpolar] with y hy
    have h := congrArg Complex.re hy
    rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h; linarith
  have him_ev : (fun y ↦ (Z y).im) =ᶠ[nhds x] fun y ↦ ‖Z y‖ * Real.sin (ξ y) := by
    filter_upwards [hpolar] with y hy
    have h := congrArg Complex.im hy
    rw [mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h; linarith
  have hpb_re_ev : pb H (fun y ↦ (Z y).re) x = pb H (fun y ↦ ‖Z y‖ * Real.cos (ξ y)) x := by
    rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
      TauCeti.SymplecticForm.poissonBracket_def,
      TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hre_ev]
  have hpb_im_ev : pb H (fun y ↦ (Z y).im) x = pb H (fun y ↦ ‖Z y‖ * Real.sin (ξ y)) x := by
    rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
      TauCeti.SymplecticForm.poissonBracket_def,
      TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ him_ev]
  have hcos_d : DifferentiableAt ℝ (fun y ↦ Real.cos (ξ y)) x :=
    (Real.hasDerivAt_cos (ξ x)).differentiableAt.comp x hξ
  have hsin_d : DifferentiableAt ℝ (fun y ↦ Real.sin (ξ y)) x :=
    (Real.hasDerivAt_sin (ξ x)).differentiableAt.comp x hξ
  have hpb_re_val : pb H (fun y ↦ (Z y).re) x = -‖Z x‖ * Real.sin (ξ x) * pb H ξ x := by
    rw [hpb_re_ev, pb_leibniz_right H hnorm_diff hcos_d, hpb_norm, mul_zero, add_zero]
    change ‖Z x‖ * pb H (Real.cos ∘ ξ) x = _
    rw [pb_comp_right H (Real.hasDerivAt_cos (ξ x)) hξ]; ring
  have hpb_im_val : pb H (fun y ↦ (Z y).im) x = ‖Z x‖ * Real.cos (ξ x) * pb H ξ x := by
    rw [hpb_im_ev, pb_leibniz_right H hnorm_diff hsin_d, hpb_norm, mul_zero, add_zero]
    change ‖Z x‖ * pb H (Real.sin ∘ ξ) x = _
    rw [pb_comp_right H (Real.hasDerivAt_sin (ξ x)) hξ]; ring
  have hZx_re : (Z x).re = ‖Z x‖ * Real.cos (ξ x) := hre_ev.self_of_nhds
  have hZx_im : (Z x).im = ‖Z x‖ * Real.sin (ξ x) := him_ev.self_of_nhds
  obtain ⟨hpb_re, hpb_im⟩ := pb_re_im_of_pbRC_eq hpb
  have h1 : ‖Z x‖ * Real.sin (ξ x) * (pb ξ H x - a) = 0 := by
    rw [pb_skew]; linear_combination -hpb_re_val + hpb_re + a * hZx_im
  have h2 : ‖Z x‖ * Real.cos (ξ x) * (pb ξ H x - a) = 0 := by
    rw [pb_skew]; linear_combination hpb_im_val - hpb_im + a * hZx_re
  have h3 : (‖Z x‖ ^ 2 * (Real.sin (ξ x) ^ 2 + Real.cos (ξ x) ^ 2)) * (pb ξ H x - a) = 0 := by
    linear_combination (‖Z x‖ * Real.sin (ξ x)) * h1 + (‖Z x‖ * Real.cos (ξ x)) * h2
  rw [Real.sin_sq_add_cos_sq, mul_one] at h3
  rcases mul_eq_zero.mp h3 with h0 | hdiff
  · exact absurd h0 (pow_ne_zero 2 hnorm_pos.ne')
  · linarith

/-! ### Functional Independence of Canonical Coordinates -/

/-- If `Q, P : Fin 3 → PhaseSpace → ℝ` satisfy `{Q_i, P_j}(x) = δ_{ij}` and
`{Q_i, Q_j}(x) = {P_i, P_j}(x) = 0`, then their six differentials at `x` are linearly independent
over `ℝ`. -/
theorem linearIndependent_fderiv_of_canonical_pb
    {Q P : Fin 3 → PhaseSpace → ℝ} {x : PhaseSpace}
    (hQP : ∀ i j, pb (Q i) (P j) x = if i = j then 1 else 0)
    (hQQ : ∀ i j, pb (Q i) (Q j) x = 0)
    (hPP : ∀ i j, pb (P i) (P j) x = 0) :
    LinearIndependent ℝ
      (Sum.elim (fun i ↦ fderiv ℝ (Q i) x) (fun j ↦ fderiv ℝ (P j) x)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))
  have eval_at (v : PhaseSpace) :
      ∑ i : Fin 3, g (Sum.inl i) * fderiv ℝ (Q i) x v +
        ∑ j : Fin 3, g (Sum.inr j) * fderiv ℝ (P j) x v = 0 := by
    have h0 := congrArg (fun L : PhaseSpace →L[ℝ] ℝ ↦ L v) hg
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] at h0
    exact h0
  rintro (k | k)
  · have h := eval_at (ω.hamiltonianVectorField (P k) x)
    have h1 : ∀ i : Fin 3, fderiv ℝ (Q i) x (ω.hamiltonianVectorField (P k) x) =
        if i = k then 1 else 0 := fun i ↦ by
      rw [← TauCeti.SymplecticForm.poissonBracket_eq_fderiv, ← pb_def, hQP]
    have h2 : ∀ j : Fin 3, fderiv ℝ (P j) x (ω.hamiltonianVectorField (P k) x) = 0 := fun j ↦ by
      rw [← TauCeti.SymplecticForm.poissonBracket_eq_fderiv, ← pb_def, hPP]
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  · have h := eval_at (ω.hamiltonianVectorField (Q k) x)
    have h1 : ∀ i : Fin 3, fderiv ℝ (Q i) x (ω.hamiltonianVectorField (Q k) x) = 0 := fun i ↦ by
      rw [← TauCeti.SymplecticForm.poissonBracket_eq_fderiv, ← pb_def, hQQ]
    have h2 : ∀ j : Fin 3, fderiv ℝ (P j) x (ω.hamiltonianVectorField (Q k) x) =
        -(if k = j then 1 else 0) := fun j ↦ by
      rw [← TauCeti.SymplecticForm.poissonBracket_eq_fderiv, ← pb_def, pb_skew, hQP]
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, zero_add, mul_neg, mul_ite, mul_one,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_eq_zero] at h
    exact h

/-! ### Classical Central Hamiltonian and Involutive Triple -/

/-- The `z`-component of angular momentum `L_z = p_φ` in spherical coordinates. -/
def clLz (x : PhaseSpace) : ℝ := coordPphi x

/-- The squared total angular momentum `L² = p_θ² + p_φ² / sin² θ` in spherical coordinates. -/
noncomputable def clLSq (x : PhaseSpace) : ℝ :=
  coordPtheta x ^ 2 + coordPphi x ^ 2 / Real.sin (coordTheta x) ^ 2

/-- The classical central-potential Hamiltonian `H = p_r² + V(r) + L² / r²`. -/
noncomputable def clCentralH (V : ℝ → ℝ) (x : PhaseSpace) : ℝ :=
  coordPr x ^ 2 + V (coordR x) + clLSq x / coordR x ^ 2

/-- The reduced polar Hamiltonian `L_m² = p_θ² + m² / sin² θ` with `p_φ` fixed to `m`. -/
noncomputable def clLSqReduced (m : ℝ) (x : PhaseSpace) : ℝ :=
  coordPtheta x ^ 2 + m ^ 2 / Real.sin (coordTheta x) ^ 2

/-- The reduced radial Hamiltonian `H_ℓ = p_r² + V(r) + ℓ² / r²` with `L²` fixed to `ℓ²`. -/
noncomputable def clCentralHReduced (V : ℝ → ℝ) (l : ℝ) (x : PhaseSpace) : ℝ :=
  coordPr x ^ 2 + V (coordR x) + l ^ 2 / coordR x ^ 2

theorem clLz_def (x : PhaseSpace) : clLz x = coordPphi x := (rfl)
theorem clLSq_def (x : PhaseSpace) :
    clLSq x = coordPtheta x ^ 2 + coordPphi x ^ 2 / Real.sin (coordTheta x) ^ 2 := (rfl)
theorem clCentralH_def (V : ℝ → ℝ) (x : PhaseSpace) :
    clCentralH V x = coordPr x ^ 2 + V (coordR x) + clLSq x / coordR x ^ 2 := (rfl)
theorem clLSqReduced_def (m : ℝ) (x : PhaseSpace) :
    clLSqReduced m x = coordPtheta x ^ 2 + m ^ 2 / Real.sin (coordTheta x) ^ 2 := (rfl)
theorem clCentralHReduced_def (V : ℝ → ℝ) (l : ℝ) (x : PhaseSpace) :
    clCentralHReduced V l x = coordPr x ^ 2 + V (coordR x) + l ^ 2 / coordR x ^ 2 := (rfl)

/-- When `p_φ = m`, `clLSq` coincides with `clLSqReduced m`. -/
theorem clLSq_eq_clLSqReduced {m : ℝ} {x : PhaseSpace} (hm : coordPphi x = m) :
    clLSq x = clLSqReduced m x := by rw [clLSq_def, clLSqReduced_def, hm]

/-- When `L² = ℓ²`, `clCentralH V` coincides with `clCentralHReduced V ℓ`. -/
theorem clCentralH_eq_clCentralHReduced {V : ℝ → ℝ} {l : ℝ} {x : PhaseSpace}
    (hl : clLSq x = l ^ 2) : clCentralH V x = clCentralHReduced V l x := by
  rw [clCentralH_def, clCentralHReduced_def, hl]

/-- Fréchet derivative of `clLz` in `gradCLM` form. -/
theorem hasFDerivAt_clLz (x : PhaseSpace) : HasFDerivAt clLz (gradCLM 0 0 0 0 0 1) x :=
  hasFDerivAt_coordPphi x

/-- Fréchet derivative of `clLSq` in `gradCLM` form away from the polar axis `sin θ = 0`. -/
theorem hasFDerivAt_clLSq {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt clLSq (gradCLM 0
      (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) 0
      0 (2 * coordPtheta x) (2 * coordPphi x / Real.sin (coordTheta x) ^ 2)) x := by
  have hpt : HasFDerivAt (fun y ↦ coordPtheta y ^ 2) (gradCLM 0 0 0 0 (2 * coordPtheta x) 0) x := by
    simpa [mul_zero, mul_one, pow_one] using hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordPtheta x)
  have hpp : HasFDerivAt (fun y ↦ coordPphi y ^ 2) (gradCLM 0 0 0 0 0 (2 * coordPphi x)) x := by
    simpa [mul_zero, mul_one, pow_one] using hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordPphi x)
  have hsin_f : HasFDerivAt (fun y ↦ Real.sin (coordTheta y))
      (gradCLM 0 (Real.cos (coordTheta x)) 0 0 0 0) x := by
    simpa [mul_zero, mul_one] using
      hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_sin (coordTheta x)) (hasFDerivAt_coordTheta x)
  have hsin2 : HasFDerivAt (fun y ↦ Real.sin (coordTheta y) ^ 2)
      (gradCLM 0 (2 * Real.sin (coordTheta x) * Real.cos (coordTheta x)) 0 0 0 0) x :=
    (hasFDerivAt_gradCLM_pow 2 hsin_f).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  refine (hpt.add (hasFDerivAt_gradCLM_div hpp hsin2 (pow_ne_zero 2 hsin))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, gradCLM_apply]; field_simp; ring

/-- Fréchet derivative of `clCentralH V` in `gradCLM` form when `V` has derivative `V'` at `r`,
`r ≠ 0`, and `sin θ ≠ 0`. -/
theorem hasFDerivAt_clCentralH {V : ℝ → ℝ} {V' : ℝ} {x : PhaseSpace}
    (hV : HasDerivAt V V' (coordR x)) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (clCentralH V) (gradCLM (V' - 2 * clLSq x / coordR x ^ 3)
      (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) /
        (coordR x ^ 2 * Real.sin (coordTheta x) ^ 3)) 0 (2 * coordPr x)
      (2 * coordPtheta x / coordR x ^ 2)
      (2 * coordPphi x / (coordR x ^ 2 * Real.sin (coordTheta x) ^ 2))) x := by
  have hpr : HasFDerivAt (fun y ↦ coordPr y ^ 2) (gradCLM 0 0 0 (2 * coordPr x) 0 0) x := by
    simpa [mul_zero, mul_one, pow_one] using hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordPr x)
  have hVr : HasFDerivAt (fun y ↦ V (coordR y)) (gradCLM V' 0 0 0 0 0) x := by
    simpa [mul_zero, mul_one] using hasFDerivAt_gradCLM_comp_real hV (hasFDerivAt_coordR x)
  have hr2 : HasFDerivAt (fun y ↦ coordR y ^ 2) (gradCLM (2 * coordR x) 0 0 0 0 0) x :=
    (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordR x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  refine ((hpr.add hVr).add
    (hasFDerivAt_gradCLM_div (hasFDerivAt_clLSq hsin) hr2 (pow_ne_zero 2 hr))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, gradCLM_apply]; field_simp; ring

/-- `L_z` and `L²` are in involution: `{L_z, L²} = 0`. -/
theorem pb_clLz_clLSq {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb clLz clLSq x = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clLSq hsin)]; ring

/-- `L_z` and `H` are in involution: `{L_z, H} = 0`. -/
theorem pb_clLz_clCentralH {V : ℝ → ℝ} {V' : ℝ} {x : PhaseSpace}
    (hV : HasDerivAt V V' (coordR x)) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb clLz (clCentralH V) x = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clCentralH hV hr hsin)]; ring

/-- `L²` and `H` are in involution: `{L², H} = 0`. -/
theorem pb_clLSq_clCentralH {V : ℝ → ℝ} {V' : ℝ} {x : PhaseSpace}
    (hV : HasDerivAt V V' (coordR x)) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb clLSq (clCentralH V) x = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clCentralH hV hr hsin)]
  field_simp; ring

/-- The squared `z`-component of angular momentum `L_z² = p_φ²` in spherical coordinates. -/
def clLzSq (x : PhaseSpace) : ℝ := clLz x ^ 2

theorem clLzSq_def (x : PhaseSpace) : clLzSq x = clLz x ^ 2 := (rfl)

@[simp] theorem clLzSq_apply (x : PhaseSpace) : clLzSq x = coordPphi x ^ 2 := (rfl)

/-- Fréchet derivative of `clLzSq` in `gradCLM` form. -/
theorem hasFDerivAt_clLzSq (x : PhaseSpace) :
    HasFDerivAt clLzSq (gradCLM 0 0 0 0 0 (2 * coordPphi x)) x := by
  have hfun : clLzSq = fun y ↦ coordPphi y ^ 2 := (rfl)
  rw [hfun]
  simpa [mul_zero, mul_one, pow_one] using hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordPphi x)

/-- `L_z²` and `L²` are in involution: `{L_z², L²} = 0`. -/
theorem pb_clLzSq_clLSq {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb clLzSq clLSq x = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLzSq x) (hasFDerivAt_clLSq hsin)]; ring

/-- `L_z²` and `H` are in involution: `{L_z², H} = 0`. -/
theorem pb_clLzSq_clCentralH {V : ℝ → ℝ} {V' : ℝ} {x : PhaseSpace}
    (hV : HasDerivAt V V' (coordR x)) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb clLzSq (clCentralH V) x = 0 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLzSq x) (hasFDerivAt_clCentralH hV hr hsin)]; ring

/-- Parameter derivative of the reduced polar Hamiltonian `L_m²` with respect to `m`:
`∂L_m²/∂m = 2 m / sin² θ`. -/
theorem hasDerivAt_clLSqReduced_m (m : ℝ) (x : PhaseSpace) :
    HasDerivAt (fun m' ↦ clLSqReduced m' x) (2 * m / Real.sin (coordTheta x) ^ 2) m := by
  have hfun : (fun m' ↦ clLSqReduced m' x) =
      fun m' ↦ coordPtheta x ^ 2 + m' ^ 2 / Real.sin (coordTheta x) ^ 2 := (rfl)
  rw [hfun]
  have h := ((hasDerivAt_pow 2 m).div_const (Real.sin (coordTheta x) ^ 2)).const_add
    (coordPtheta x ^ 2)
  convert h using 1; ring

/-- Parameter derivative of the reduced radial Hamiltonian `H_ℓ` with respect to `ℓ`:
`∂H_ℓ/∂ℓ = 2 ℓ / r²`. -/
theorem hasDerivAt_clCentralHReduced_l (V : ℝ → ℝ) (l : ℝ) (x : PhaseSpace) :
    HasDerivAt (fun l' ↦ clCentralHReduced V l' x) (2 * l / coordR x ^ 2) l := by
  have hfun : (fun l' ↦ clCentralHReduced V l' x) =
      fun l' ↦ coordPr x ^ 2 + V (coordR x) + l' ^ 2 / coordR x ^ 2 := (rfl)
  rw [hfun]
  have h := ((hasDerivAt_pow 2 l).div_const (coordR x ^ 2)).const_add
    (coordPr x ^ 2 + V (coordR x))
  convert h using 1; ring

/-! ### Invariance of Poisson Brackets Under Canonical Transformations -/

private noncomputable def clmToGrad (L : PhaseSpace →L[ℝ] ℝ) : PhaseSpace →L[ℝ] ℝ :=
  gradCLM (L (phaseVec 1 0 0, 0)) (L (phaseVec 0 1 0, 0)) (L (phaseVec 0 0 1, 0))
    (L (0, phaseVec 1 0 0)) (L (0, phaseVec 0 1 0)) (L (0, phaseVec 0 0 1))

private theorem clm_eq_gradCLM (L : PhaseSpace →L[ℝ] ℝ) : L = clmToGrad L := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = v.1 0 • (phaseVec 1 0 0, 0) + v.1 1 • (phaseVec 0 1 0, 0) +
      v.1 2 • (phaseVec 0 0 1, 0) + v.2 0 • (0, phaseVec 1 0 0) +
      v.2 1 • (0, phaseVec 0 1 0) + v.2 2 • (0, phaseVec 0 0 1) := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [phaseVec_def]
    · ext i; fin_cases i <;> simp [phaseVec_def]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, clmToGrad, gradCLM_apply]; ring

private noncomputable def projQCLM (i : Fin 3) : PhaseSpace →L[ℝ] ℝ :=
  gradCLM (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) (if i = 2 then 1 else 0) 0 0 0

private noncomputable def projPCLM (i : Fin 3) : PhaseSpace →L[ℝ] ℝ :=
  gradCLM 0 0 0 (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) (if i = 2 then 1 else 0)

private theorem projQCLM_apply (i : Fin 3) (v : PhaseSpace) : projQCLM i v = v.1 i := by
  fin_cases i <;> simp [projQCLM]

private theorem projPCLM_apply (i : Fin 3) (v : PhaseSpace) : projPCLM i v = v.2 i := by
  fin_cases i <;> simp [projPCLM]

private theorem hasFDerivAt_projQ_comp {Φ : PhaseSpace → PhaseSpace} {x : PhaseSpace}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin 3) :
    HasFDerivAt (fun y ↦ (Φ y).1 i) ((projQCLM i).comp (fderiv ℝ Φ x)) x := by
  have hfun : (fun y ↦ (Φ y).1 i) = fun y ↦ projQCLM i (Φ y) := by
    ext y; exact (projQCLM_apply i (Φ y)).symm
  rw [hfun]; exact (projQCLM i).hasFDerivAt.comp x hΦ.hasFDerivAt

private theorem hasFDerivAt_projP_comp {Φ : PhaseSpace → PhaseSpace} {x : PhaseSpace}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin 3) :
    HasFDerivAt (fun y ↦ (Φ y).2 i) ((projPCLM i).comp (fderiv ℝ Φ x)) x := by
  have hfun : (fun y ↦ (Φ y).2 i) = fun y ↦ projPCLM i (Φ y) := by
    ext y; exact (projPCLM_apply i (Φ y)).symm
  rw [hfun]; exact (projPCLM i).hasFDerivAt.comp x hΦ.hasFDerivAt

private theorem pb_comp_gradCLM_aux {Φ : PhaseSpace → PhaseSpace} {x : PhaseSpace}
    (hΦ : DifferentiableAt ℝ Φ x)
    (hQQ : ∀ i j : Fin 3, pb (fun y ↦ (Φ y).1 i) (fun y ↦ (Φ y).1 j) x = 0)
    (hPP : ∀ i j : Fin 3, pb (fun y ↦ (Φ y).2 i) (fun y ↦ (Φ y).2 j) x = 0)
    (hQP : ∀ i j : Fin 3, pb (fun y ↦ (Φ y).1 i) (fun y ↦ (Φ y).2 j) x = if i = j then 1 else 0)
    {F G : PhaseSpace → ℝ} {c₀ c₁ c₂ d₀ d₁ d₂ c'₀ c'₁ c'₂ d'₀ d'₁ d'₂ : ℝ}
    (hF : HasFDerivAt F (gradCLM c₀ c₁ c₂ d₀ d₁ d₂) (Φ x))
    (hG : HasFDerivAt G (gradCLM c'₀ c'₁ c'₂ d'₀ d'₁ d'₂) (Φ x)) :
    pb (F ∘ Φ) (G ∘ Φ) x =
      c₀ * d'₀ + c₁ * d'₁ + c₂ * d'₂ - d₀ * c'₀ - d₁ * c'₁ - d₂ * c'₂ := by
  set Lq0 := (projQCLM 0).comp (fderiv ℝ Φ x)
  set Lq1 := (projQCLM 1).comp (fderiv ℝ Φ x)
  set Lq2 := (projQCLM 2).comp (fderiv ℝ Φ x)
  set Lp0 := (projPCLM 0).comp (fderiv ℝ Φ x)
  set Lp1 := (projPCLM 1).comp (fderiv ℝ Φ x)
  set Lp2 := (projPCLM 2).comp (fderiv ℝ Φ x)
  have hQ0 : HasFDerivAt (fun y ↦ (Φ y).1 0) (clmToGrad Lq0) x := by
    rw [← clm_eq_gradCLM]; exact hasFDerivAt_projQ_comp hΦ 0
  have hQ1 : HasFDerivAt (fun y ↦ (Φ y).1 1) (clmToGrad Lq1) x := by
    rw [← clm_eq_gradCLM]; exact hasFDerivAt_projQ_comp hΦ 1
  have hQ2 : HasFDerivAt (fun y ↦ (Φ y).1 2) (clmToGrad Lq2) x := by
    rw [← clm_eq_gradCLM]; exact hasFDerivAt_projQ_comp hΦ 2
  have hP0 : HasFDerivAt (fun y ↦ (Φ y).2 0) (clmToGrad Lp0) x := by
    rw [← clm_eq_gradCLM]; exact hasFDerivAt_projP_comp hΦ 0
  have hP1 : HasFDerivAt (fun y ↦ (Φ y).2 1) (clmToGrad Lp1) x := by
    rw [← clm_eq_gradCLM]; exact hasFDerivAt_projP_comp hΦ 1
  have hP2 : HasFDerivAt (fun y ↦ (Φ y).2 2) (clmToGrad Lp2) x := by
    rw [← clm_eq_gradCLM]; exact hasFDerivAt_projP_comp hΦ 2
  have hFΦ : HasFDerivAt (F ∘ Φ)
      (c₀ • clmToGrad Lq0 + c₁ • clmToGrad Lq1 + c₂ • clmToGrad Lq2 +
        d₀ • clmToGrad Lp0 + d₁ • clmToGrad Lp1 + d₂ • clmToGrad Lp2) x := by
    refine (hF.comp x hΦ.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [← clm_eq_gradCLM, Lq0, Lq1, Lq2, Lp0, Lp1, Lp2, ContinuousLinearMap.comp_apply,
      gradCLM_apply, add_apply, smul_apply, smul_eq_mul, projQCLM_apply, projPCLM_apply]
  have hGΦ : HasFDerivAt (G ∘ Φ)
      (c'₀ • clmToGrad Lq0 + c'₁ • clmToGrad Lq1 + c'₂ • clmToGrad Lq2 +
        d'₀ • clmToGrad Lp0 + d'₁ • clmToGrad Lp1 + d'₂ • clmToGrad Lp2) x := by
    refine (hG.comp x hΦ.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [← clm_eq_gradCLM, Lq0, Lq1, Lq2, Lp0, Lp1, Lp2, ContinuousLinearMap.comp_apply,
      gradCLM_apply, add_apply, smul_apply, smul_eq_mul, projQCLM_apply, projPCLM_apply]
  simp only [clmToGrad, gradCLM_smul, gradCLM_add] at hFΦ hGΦ hQ0 hQ1 hQ2 hP0 hP1 hP2
  have eQQ01 := hQQ 0 1; have eQQ02 := hQQ 0 2; have eQQ12 := hQQ 1 2
  have ePP01 := hPP 0 1; have ePP02 := hPP 0 2; have ePP12 := hPP 1 2
  have eQP00 := hQP 0 0; have eQP01 := hQP 0 1; have eQP02 := hQP 0 2
  have eQP10 := hQP 1 0; have eQP11 := hQP 1 1; have eQP12 := hQP 1 2
  have eQP20 := hQP 2 0; have eQP21 := hQP 2 1; have eQP22 := hQP 2 2
  rw [pb_eq_of_hasFDerivAt hQ0 hQ1] at eQQ01; rw [pb_eq_of_hasFDerivAt hQ0 hQ2] at eQQ02
  rw [pb_eq_of_hasFDerivAt hQ1 hQ2] at eQQ12; rw [pb_eq_of_hasFDerivAt hP0 hP1] at ePP01
  rw [pb_eq_of_hasFDerivAt hP0 hP2] at ePP02; rw [pb_eq_of_hasFDerivAt hP1 hP2] at ePP12
  rw [pb_eq_of_hasFDerivAt hQ0 hP0] at eQP00; rw [pb_eq_of_hasFDerivAt hQ0 hP1] at eQP01
  rw [pb_eq_of_hasFDerivAt hQ0 hP2] at eQP02; rw [pb_eq_of_hasFDerivAt hQ1 hP0] at eQP10
  rw [pb_eq_of_hasFDerivAt hQ1 hP1] at eQP11; rw [pb_eq_of_hasFDerivAt hQ1 hP2] at eQP12
  rw [pb_eq_of_hasFDerivAt hQ2 hP0] at eQP20; rw [pb_eq_of_hasFDerivAt hQ2 hP1] at eQP21
  rw [pb_eq_of_hasFDerivAt hQ2 hP2] at eQP22
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at eQP00 eQP01 eQP02 eQP10 eQP11
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at eQP12 eQP20 eQP21 eQP22
  rw [pb_eq_of_hasFDerivAt hFΦ hGΦ]
  linear_combination (c₀ * c'₁ - c₁ * c'₀) * eQQ01 + (c₀ * c'₂ - c₂ * c'₀) * eQQ02 +
      (c₁ * c'₂ - c₂ * c'₁) * eQQ12 + (d₀ * d'₁ - d₁ * d'₀) * ePP01 +
      (d₀ * d'₂ - d₂ * d'₀) * ePP02 + (d₁ * d'₂ - d₂ * d'₁) * ePP12 +
      (c₀ * d'₀ - d₀ * c'₀) * eQP00 + (c₀ * d'₁ - d₁ * c'₀) * eQP01 +
      (c₀ * d'₂ - d₂ * c'₀) * eQP02 + (c₁ * d'₀ - d₀ * c'₁) * eQP10 +
      (c₁ * d'₁ - d₁ * c'₁) * eQP11 + (c₁ * d'₂ - d₂ * c'₁) * eQP12 +
      (c₂ * d'₀ - d₀ * c'₂) * eQP20 + (c₂ * d'₁ - d₁ * c'₂) * eQP21 +
      (c₂ * d'₂ - d₂ * c'₂) * eQP22

/-- A differentiable map `Φ : PhaseSpace → PhaseSpace` whose coordinate functions
`Q_i(y) = (Φ y).1 i` and `P_j(y) = (Φ y).2 j` satisfy the canonical Poisson bracket relations at
`x` preserves the Poisson bracket of any pair of functions differentiable at `Φ x`. -/
theorem pb_comp_of_symplectic {Φ : PhaseSpace → PhaseSpace} {x : PhaseSpace}
    (hΦ : DifferentiableAt ℝ Φ x)
    (hQQ : ∀ i j : Fin 3, pb (fun y ↦ (Φ y).1 i) (fun y ↦ (Φ y).1 j) x = 0)
    (hPP : ∀ i j : Fin 3, pb (fun y ↦ (Φ y).2 i) (fun y ↦ (Φ y).2 j) x = 0)
    (hQP : ∀ i j : Fin 3, pb (fun y ↦ (Φ y).1 i) (fun y ↦ (Φ y).2 j) x = if i = j then 1 else 0)
    {F G : PhaseSpace → ℝ}
    (hF : DifferentiableAt ℝ F (Φ x)) (hG : DifferentiableAt ℝ G (Φ x)) :
    pb (F ∘ Φ) (G ∘ Φ) x = pb F G (Φ x) := by
  have hFd := hF.hasFDerivAt
  have hGd := hG.hasFDerivAt
  rw [clm_eq_gradCLM (fderiv ℝ F (Φ x))] at hFd
  rw [clm_eq_gradCLM (fderiv ℝ G (Φ x))] at hGd
  simp only [clmToGrad] at hFd hGd
  rw [pb_comp_gradCLM_aux hΦ hQQ hPP hQP hFd hGd, pb_eq_of_hasFDerivAt hFd hGd]

end Papers.arxiv_2305_10147
