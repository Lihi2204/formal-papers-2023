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
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conservative ODE Benchmarks from Section 5

Formalization of the four conservative ODE test systems from Section 5 of Biswas and Ketcheson
(`arXiv:2302.05235`): rigid body (`body.tex:341-359`), 3D Lotka–Volterra (`body.tex:395-410`),
planar Kepler (`body.tex:428-462`), and perturbed Kepler (`body.tex:478-496`).

## Main declarations

- `rigidBodyRHS`, `rigidBodyG1`, `rigidBodyG2`, `rigidBodyG1_eq_two_mul_rigidBodyCasimir`,
  `rigidBodyRHS_eq_crossHamiltonianVec`, `rigidBodyG1_isConservedInvariantOn`,
  `rigidBodyG2_isConservedInvariantOn`, `rigidBody_conserves_invariants`, `rigidBodyAlpha0`,
  `rigidBodyBeta0`, `rigidBodyU0`, `rigidBody_init_values`, `rigidBody_sndFDeriv_ne_zero`,
  `rigidBodyExactSol`, `rigidBodyExactSol_isODEIVP`.
- `lotkaVolterra3DRHS`, `lotkaVolterraH1`, `lotkaVolterraH2`, `lotkaVolterraDomain`,
  `lotkaVolterraH1_isConservedInvariantOn`, `lotkaVolterraH2_isConservedInvariantOn`,
  `lotkaVolterra_conserves_invariants`, `lotkaVolterra_paper_witness`,
  `lotkaVolterra_paper_conserves_on_Icc`.
- `keplerRHS`, `keplerH`, `keplerL`, `keplerLRL`, `keplerA`, `keplerA_sq_eq`,
  `keplerH_isConservedInvariantOn`, `keplerL_isConservedInvariantOn`,
  `keplerLRL_isConservedInvariantOn`, `keplerA_isConservedInvariantOn`,
  `kepler_conserves_invariants`, `keplerInit_half_eval`.
- `perturbedKeplerRHS`, `perturbedKeplerH`, `perturbedKeplerPaperRHS`, `perturbedKeplerPaperH`,
  `perturbedKeplerH_fderiv_paperRHS`, `not_isConservedInvariantOn_perturbedKeplerH_paperRHS`,
  `perturbedKeplerH_isConservedInvariantOn`, `keplerL_isConservedInvariantOn_perturbed`,
  `perturbedKepler_conserves_invariants`, `keplerInit_perturbed_eval`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`):
  - Section 5.1 (`body.tex:341-359`, eq. `(12)`–`(13)`): `rigidBodyRHS`, `rigidBodyG1`,
    `rigidBodyG2`, `rigidBodyExactSol`, `rigidBodyExactSol_isODEIVP`,
    `rigidBody_conserves_invariants`.
  - Section 5.2 (`body.tex:395-410`, eq. `(14)`–`(15)`): `lotkaVolterra3DRHS`,
    `lotkaVolterraH1`, `lotkaVolterraH2`, `lotkaVolterra_conserves_invariants`,
    `lotkaVolterra_paper_witness`.
  - Section 5.3.1 (`body.tex:428-462`, eq. `(16)`–`(17)`): `keplerRHS`, `keplerH`, `keplerL`,
    `keplerLRL`, `keplerA`, `kepler_conserves_invariants`, `keplerInit_half_eval`.
  - Section 5.3.2 (`body.tex:478-496`, eq. `(18)`–`(19)`): `perturbedKeplerRHS`,
    `perturbedKeplerH`, `perturbedKeplerPaperRHS`, `perturbedKeplerPaperH`,
    `perturbedKepler_conserves_invariants`, `keplerInit_perturbed_eval`.

## Formalization Notes

- Section 5.2 (`body.tex:404`) requires `λ, μ, ν > 0`, `a * b * c = -1`, and
  `ν = μ * b - λ * a * b`, yet uses `(-1, -1, -1, 0, 1, -1)` where `λ = 0` and `ν = -1`.
  Positivity of `λ, μ, ν` is unneeded and omitted in our conservation theorems.
- Section 5.3.2 (`body.tex:484-491`) prints force `-μ q / r⁵` in `(18)` and potential
  `-μ / (2 r³)` in `(19a)`, giving `∇H ⋅ f = μ (q₁ p₁ + q₂ p₂) / (2 r⁵) ≠ 0` for `μ ≠ 0`. We
  prove conservation for both `(19a)` with `-(3 / 2) μ q / r⁵` (`perturbedKeplerRHS`) and
  literal `(18)` (`perturbedKeplerPaperRHS`) with `-μ / (3 r³)` (`perturbedKeplerPaperH`).
-/

public section

namespace Papers.arxiv_2302_05235

open scoped Matrix
open PaperLib

private noncomputable def coordProj (n : ℕ) (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
private lemma coordProj_apply {n : ℕ} (i : Fin n) (v : Fin n → ℝ) : coordProj n i v = v i := by rfl
private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (u : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ x i) (coordProj n i) u := hasFDerivAt_apply (𝕜 := ℝ) i u
private lemma hasFDerivAt_coord_sq {n : ℕ} (i : Fin n) (u : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ x i ^ 2) ((2 * u i) • coordProj n i) u := by
  convert (hasFDerivAt_coord i u).mul (hasFDerivAt_coord i u) using 1
  · ext x; simp [sq]
  · ext v; simp [add_apply, smul_apply, smul_eq_mul, coordProj_apply]; ring
private lemma hasFDerivAt_log_coord {n : ℕ} (i : Fin n) {u : Fin n → ℝ} (hu : 0 < u i) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ Real.log (x i)) ((u i)⁻¹ • coordProj n i) u := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_log hu.ne').comp_hasFDerivAt u (hasFDerivAt_coord i u)

private lemma hasFDerivAt_keplerRadius_inv_pow (m : ℕ) {u : Fin 4 → ℝ}
    (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ (√(x 0 ^ 2 + x 1 ^ 2) ^ m)⁻¹)
      ((-(m * u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ (m + 2))) • coordProj 4 0 +
        (-(m * u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ (m + 2))) • coordProj 4 1) u := by
  have hr : 0 < √(u 0 ^ 2 + u 1 ^ 2) := Real.sqrt_pos.mpr hu
  have hs : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) _ u :=
    (hasFDerivAt_coord_sq 0 u).add (hasFDerivAt_coord_sq 1 u)
  have hrad : HasFDerivAt (fun x : Fin 4 → ℝ ↦ √(x 0 ^ 2 + x 1 ^ 2)) _ u :=
    (Real.hasDerivAt_sqrt hu.ne').comp_hasFDerivAt u hs
  have hp : HasDerivAt (fun r : ℝ ↦ (r ^ m)⁻¹)
      (-(m * √(u 0 ^ 2 + u 1 ^ 2) ^ (m - 1)) / (√(u 0 ^ 2 + u 1 ^ 2) ^ m) ^ 2)
      √(u 0 ^ 2 + u 1 ^ 2) := (hasDerivAt_pow m _).inv (pow_ne_zero m hr.ne')
  have hL : (-(m * √(u 0 ^ 2 + u 1 ^ 2) ^ (m - 1)) / (√(u 0 ^ 2 + u 1 ^ 2) ^ m) ^ 2) •
      ((1 / (2 * √(u 0 ^ 2 + u 1 ^ 2))) • ((2 * u 0) • coordProj 4 0 +
        (2 * u 1) • coordProj 4 1)) =
      (-(m * u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ (m + 2))) • coordProj 4 0 +
        (-(m * u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ (m + 2))) • coordProj 4 1 := by
    ext v; rcases m with _ | k
    · simp
    · simp only [add_apply, smul_apply, smul_eq_mul, coordProj_apply, Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel, pow_succ, one_div]; field_simp [hr.ne']; ring
  simpa only [Function.comp_def, hL] using hp.comp_hasFDerivAt u hrad

private lemma hasFDerivAt_keplerRadius_inv {u : Fin 4 → ℝ} (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ (√(x 0 ^ 2 + x 1 ^ 2))⁻¹)
      ((-(u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3)) • coordProj 4 0 +
        (-(u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3)) • coordProj 4 1) u := by
  simpa [pow_one, one_mul] using hasFDerivAt_keplerRadius_inv_pow 1 hu

private lemma hasFDerivAt_keplerKin (u : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * (x 2 ^ 2 + x 3 ^ 2))
      (u 2 • coordProj 4 2 + u 3 • coordProj 4 3) u := by
  have hc : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * (x 2 ^ 2 + x 3 ^ 2)) _ u :=
    ((hasFDerivAt_coord_sq 2 u).add (hasFDerivAt_coord_sq 3 u)).const_mul (1 / 2 : ℝ)
  convert hc using 1; ext v; simp [add_apply, smul_apply, smul_eq_mul, coordProj_apply]; ring

/-- Right-hand side of the Euler rigid-body equations (`body.tex:342-348`, eq. `(12)`). -/
def rigidBodyRHS (α β : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(α - β) * u 1 * u 2, (1 - α) * u 2 * u 0, (β - 1) * u 0 * u 1]
/-- First component `u̇₁ = (α - β) u₂ u₃` of `rigidBodyRHS`. -/
@[simp, grind =] lemma rigidBodyRHS_zero (α β : ℝ) (u : Fin 3 → ℝ) :
    rigidBodyRHS α β u 0 = (α - β) * u 1 * u 2 := by rfl
/-- Second component `u̇₂ = (1 - α) u₃ u₁` of `rigidBodyRHS`. -/
@[simp, grind =] lemma rigidBodyRHS_one (α β : ℝ) (u : Fin 3 → ℝ) :
    rigidBodyRHS α β u 1 = (1 - α) * u 2 * u 0 := by rfl
/-- Third component `u̇₃ = (β - 1) u₁ u₂` of `rigidBodyRHS`. -/
@[simp, grind =] lemma rigidBodyRHS_two (α β : ℝ) (u : Fin 3 → ℝ) :
    rigidBodyRHS α β u 2 = (β - 1) * u 0 * u 1 := by rfl
/-- First quadratic rigid-body invariant `G₁(u) = u₁² + u₂² + u₃²` (`body.tex:356`, `(13a)`). -/
def rigidBodyG1 (u : Fin 3 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
/-- `rigidBodyG1` equals twice `Dynamics.rigidBodyCasimir`. -/
theorem rigidBodyG1_eq_two_mul_rigidBodyCasimir (u : Fin 3 → ℝ) :
    rigidBodyG1 u = 2 * Dynamics.rigidBodyCasimir u := by
  dsimp [rigidBodyG1]; rw [Dynamics.rigidBodyCasimir_def]; ring
/-- Second quadratic rigid-body invariant `G₂(u) = u₁² + β u₂² + α u₃²` (`body.tex:357`). -/
def rigidBodyG2 (α β : ℝ) (u : Fin 3 → ℝ) : ℝ := u 0 ^ 2 + β * u 1 ^ 2 + α * u 2 ^ 2

private noncomputable def rigidBodyDG2Map (α β : ℝ) :
    (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
  (2 • coordProj 3 0).smulRight (coordProj 3 0) +
    ((2 * β) • coordProj 3 1).smulRight (coordProj 3 1) +
    ((2 * α) • coordProj 3 2).smulRight (coordProj 3 2)
private lemma rigidBodyDG2Map_apply (α β : ℝ) (u v : Fin 3 → ℝ) :
    rigidBodyDG2Map α β u v = 2 * (u 0 * v 0 + β * u 1 * v 1 + α * u 2 * v 2) := by
  simp only [rigidBodyDG2Map, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, coordProj_apply]; ring
private lemma hasFDerivAt_rigidBodyG2 (α β : ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt (rigidBodyG2 α β) (rigidBodyDG2Map α β u) u := by
  have hsum : HasFDerivAt (rigidBodyG2 α β) _ u :=
    ((hasFDerivAt_coord_sq 0 u).add ((hasFDerivAt_coord_sq 1 u).const_mul β)).add
      ((hasFDerivAt_coord_sq 2 u).const_mul α)
  convert hsum using 1
  ext v; simp [rigidBodyDG2Map_apply, add_apply, smul_apply, smul_eq_mul, coordProj_apply]; ring
private lemma hasFDerivAt_rigidBodyG1 (u : Fin 3 → ℝ) :
    HasFDerivAt rigidBodyG1 (rigidBodyDG2Map 1 1 u) u := by
  convert hasFDerivAt_rigidBodyG2 1 1 u using 1; ext x; simp [rigidBodyG1, rigidBodyG2]

/-- `rigidBodyRHS α β` agrees with `Dynamics.crossHamiltonianVec` for `(1 / 2) * rigidBodyG2`. -/
theorem rigidBodyRHS_eq_crossHamiltonianVec (α β : ℝ) (u : Fin 3 → ℝ) :
    rigidBodyRHS α β u = Dynamics.crossHamiltonianVec Dynamics.rigidBodyKernelField
        (fun x ↦ (1 / 2 : ℝ) * rigidBodyG2 α β x) u := by
  have hf : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * rigidBodyG2 α β x) _ u :=
    (hasFDerivAt_rigidBodyG2 α β u).const_mul (1 / 2 : ℝ)
  have hgrad : Dynamics.grad (fun x ↦ (1 / 2 : ℝ) * rigidBodyG2 α β x) u =
      ![u 0, β * u 1, α * u 2] := by
    ext i; rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hf.fderiv,
      smul_apply, smul_eq_mul, rigidBodyDG2Map_apply]; fin_cases i <;> simp
  rw [Dynamics.crossHamiltonianVec_apply, Dynamics.rigidBodyKernelField_def, hgrad]
  ext i; fin_cases i <;> simp [Dynamics.crossProduct_apply_zero,
    Dynamics.crossProduct_apply_one, Dynamics.crossProduct_apply_two] <;> ring

/-- `rigidBodyG1` is conserved along `rigidBodyRHS α β` on `ℝ × (Fin 3 → ℝ)`. -/
theorem rigidBodyG1_isConservedInvariantOn (α β : ℝ) :
    IsConservedInvariantOn rigidBodyG1 (fun _ ↦ rigidBodyRHS α β) Set.univ := fun p _ ↦ by
  have hd := hasFDerivAt_rigidBodyG1 p.2
  exact ⟨hd.differentiableAt, by rw [hd.fderiv, rigidBodyDG2Map_apply]; simp [rigidBodyRHS]; ring⟩

/-- `rigidBodyG2 α β` is conserved along `rigidBodyRHS α β` on `ℝ × (Fin 3 → ℝ)`. -/
theorem rigidBodyG2_isConservedInvariantOn (α β : ℝ) :
    IsConservedInvariantOn (rigidBodyG2 α β) (fun _ ↦ rigidBodyRHS α β) Set.univ := fun p _ ↦ by
  have hd := hasFDerivAt_rigidBodyG2 α β p.2
  exact ⟨hd.differentiableAt, by rw [hd.fderiv, rigidBodyDG2Map_apply]; simp [rigidBodyRHS]; ring⟩

/-- Along any rigid-body ODE solution on convex `J`, `G₁` and `G₂` are constant. -/
theorem rigidBody_conserves_invariants {α β t₀ : ℝ} {u₀ : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    {J : Set ℝ} (hJ : Convex ℝ J) (ht₀ : t₀ ∈ J)
    (hode : IsODEIVP (fun _ ↦ rigidBodyRHS α β) t₀ u₀ u J) {t : ℝ} (ht : t ∈ J) :
    rigidBodyG1 (u t) = rigidBodyG1 u₀ ∧ rigidBodyG2 α β (u t) = rigidBodyG2 α β u₀ := by
  rw [← hode.1]
  exact ⟨(rigidBodyG1_isConservedInvariantOn α β).eq_on_convex hJ
      (fun _ _ ↦ trivial) hode.2 ht ht₀,
    (rigidBodyG2_isConservedInvariantOn α β).eq_on_convex hJ (fun _ _ ↦ trivial) hode.2 ht ht₀⟩

/-- Paper rigid-body parameter `α₀ = 1 + 1 / √1.51` (`body.tex:349`). -/
noncomputable def rigidBodyAlpha0 : ℝ := 1 + 1 / √(1.51 : ℝ)
/-- Paper rigid-body parameter `β₀ = 1 - 0.51 / √1.51` (`body.tex:349`). -/
noncomputable def rigidBodyBeta0 : ℝ := 1 - (0.51 : ℝ) / √(1.51 : ℝ)
/-- Paper rigid-body initial state `(0, 1, 1)` (`body.tex:349`). -/
def rigidBodyU0 : Fin 3 → ℝ := ![0, 1, 1]
/-- Exact values `G₁(0, 1, 1) = 2` and `G₂(0, 1, 1) = α₀ + β₀`. -/
theorem rigidBody_init_values :
    rigidBodyG1 rigidBodyU0 = 2 ∧
      rigidBodyG2 rigidBodyAlpha0 rigidBodyBeta0 rigidBodyU0 =
        rigidBodyAlpha0 + rigidBodyBeta0 := by
  dsimp [rigidBodyG1, rigidBodyG2, rigidBodyU0]; norm_num; ring
/-- Second Fréchet derivative `D² G₁(u)(v, w)` of `rigidBodyG1`. -/
theorem rigidBodyG1_sndFDeriv (u v w : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ rigidBodyG1) u v w = 2 * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) := by
  rw [show fderiv ℝ rigidBodyG1 = rigidBodyDG2Map 1 1 from
    funext fun y ↦ (hasFDerivAt_rigidBodyG1 y).fderiv,
    (rigidBodyDG2Map 1 1).hasFDerivAt.fderiv, rigidBodyDG2Map_apply]; ring
/-- Second Fréchet derivative `D² G₂(u)(v, w)` of `rigidBodyG2`. -/
theorem rigidBodyG2_sndFDeriv (α β : ℝ) (u v w : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ (rigidBodyG2 α β)) u v w =
      2 * (v 0 * w 0 + β * v 1 * w 1 + α * v 2 * w 2) := by
  rw [show fderiv ℝ (rigidBodyG2 α β) = rigidBodyDG2Map α β from
    funext fun y ↦ (hasFDerivAt_rigidBodyG2 α β y).fderiv,
    (rigidBodyDG2Map α β).hasFDerivAt.fderiv, rigidBodyDG2Map_apply]

/-- At `(0, 1, 1)`, `f₀ = (√1.51, 0, 0)` and both second variations equal `3.02 ≠ 0`. -/
theorem rigidBody_sndFDeriv_ne_zero :
    let f₀ := rigidBodyRHS rigidBodyAlpha0 rigidBodyBeta0 rigidBodyU0
    f₀ = ![√(1.51 : ℝ), 0, 0] ∧
      fderiv ℝ (fderiv ℝ rigidBodyG1) rigidBodyU0 f₀ f₀ = 3.02 ∧
      fderiv ℝ (fderiv ℝ (rigidBodyG2 rigidBodyAlpha0 rigidBodyBeta0))
        rigidBodyU0 f₀ f₀ = 3.02 ∧
      fderiv ℝ (fderiv ℝ rigidBodyG1) rigidBodyU0 f₀ f₀ ≠ 0 ∧
      fderiv ℝ (fderiv ℝ (rigidBodyG2 rigidBodyAlpha0 rigidBodyBeta0))
        rigidBodyU0 f₀ f₀ ≠ 0 := by
  intro f₀
  have hsqrt : √(1.51 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : √(1.51 : ℝ) ^ 2 = (1.51 : ℝ) := Real.sq_sqrt (by norm_num)
  have hf0 : f₀ = ![√(1.51 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> simp [f₀, rigidBodyAlpha0, rigidBodyBeta0, rigidBodyU0]
    field_simp [hsqrt]; linarith [hsq]
  have hv1 : fderiv ℝ (fderiv ℝ rigidBodyG1) rigidBodyU0 f₀ f₀ = 3.02 := by
    rw [rigidBodyG1_sndFDeriv, hf0]; simp; linarith [hsq]
  have hv2 : fderiv ℝ (fderiv ℝ (rigidBodyG2 rigidBodyAlpha0 rigidBodyBeta0)) rigidBodyU0 f₀ f₀ =
      3.02 := by rw [rigidBodyG2_sndFDeriv, hf0]; simp; linarith [hsq]
  exact ⟨hf0, hv1, hv2, by rw [hv1]; norm_num, by rw [hv2]; norm_num⟩

/-- Exact Jacobi elliptic solution `(√1.51 sn(t, √0.51), cn(t, √0.51), dn(t, √0.51))` of the
paper's rigid-body IVP (`body.tex:351`, parameter `m = k² = 0.51`). -/
noncomputable def rigidBodyExactSol (t : ℝ) : Fin 3 → ℝ :=
  ![√(1.51 : ℝ) * TauCeti.Real.jacobiSn √(0.51 : ℝ) t,
    TauCeti.Real.jacobiCn √(0.51 : ℝ) t,
    TauCeti.Real.jacobiDn √(0.51 : ℝ) t]

/-- Definitional unfolding of `rigidBodyExactSol`. -/
lemma rigidBodyExactSol_def (t : ℝ) :
    rigidBodyExactSol t =
      ![√(1.51 : ℝ) * TauCeti.Real.jacobiSn √(0.51 : ℝ) t,
        TauCeti.Real.jacobiCn √(0.51 : ℝ) t,
        TauCeti.Real.jacobiDn √(0.51 : ℝ) t] := by rfl

/-- First component `u₁(t) = √1.51 sn(t, √0.51)` of `rigidBodyExactSol`. -/
@[simp, grind =] lemma rigidBodyExactSol_zero (t : ℝ) :
    rigidBodyExactSol t 0 = √(1.51 : ℝ) * TauCeti.Real.jacobiSn √(0.51 : ℝ) t := by rfl

/-- Second component `u₂(t) = cn(t, √0.51)` of `rigidBodyExactSol`. -/
@[simp, grind =] lemma rigidBodyExactSol_one (t : ℝ) :
    rigidBodyExactSol t 1 = TauCeti.Real.jacobiCn √(0.51 : ℝ) t := by rfl

/-- Third component `u₃(t) = dn(t, √0.51)` of `rigidBodyExactSol`. -/
@[simp, grind =] lemma rigidBodyExactSol_two (t : ℝ) :
    rigidBodyExactSol t 2 = TauCeti.Real.jacobiDn √(0.51 : ℝ) t := by rfl

/-- Exact Jacobi elliptic solution `rigidBodyExactSol` satisfies the paper's rigid-body IVP
`IsODEIVP` on `Set.univ` (`body.tex:342-352`). -/
theorem rigidBodyExactSol_isODEIVP :
    IsODEIVP (fun _ ↦ rigidBodyRHS rigidBodyAlpha0 rigidBodyBeta0) 0 rigidBodyU0
      rigidBodyExactSol Set.univ := by
  have hk : √(0.51 : ℝ) ^ 2 < 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hk2 : √(0.51 : ℝ) ^ 2 = (0.51 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt : √(1.51 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hαβ : rigidBodyAlpha0 - rigidBodyBeta0 = √(1.51 : ℝ) := by
    dsimp [rigidBodyAlpha0, rigidBodyBeta0]
    rw [show (1 + 1 / √(1.51 : ℝ)) - (1 - 0.51 / √(1.51 : ℝ)) = (1.51 : ℝ) / √(1.51 : ℝ) by ring,
      div_eq_iff hsqrt, ← sq, Real.sq_sqrt (by norm_num)]
  have hα1 : 1 - rigidBodyAlpha0 = -1 / √(1.51 : ℝ) := by dsimp [rigidBodyAlpha0]; ring
  have hβ1 : rigidBodyBeta0 - 1 = -(0.51 : ℝ) / √(1.51 : ℝ) := by dsimp [rigidBodyBeta0]; ring
  refine ⟨?_, fun t _ ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
  · ext i; fin_cases i <;> simp [rigidBodyExactSol, rigidBodyU0, TauCeti.Real.jacobiSn_zero,
      TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiDn_zero]
  · fin_cases i
    · refine ((TauCeti.Real.hasDerivAt_jacobiSn hk t).const_mul √(1.51 : ℝ)).congr_deriv ?_
      dsimp [rigidBodyRHS, rigidBodyExactSol]; rw [hαβ]; ring
    · refine (TauCeti.Real.hasDerivAt_jacobiCn hk t).congr_deriv ?_
      dsimp [rigidBodyRHS, rigidBodyExactSol]; rw [hα1]; field_simp [hsqrt]
    · refine (TauCeti.Real.hasDerivAt_jacobiDn hk t).congr_deriv ?_
      dsimp [rigidBodyRHS, rigidBodyExactSol]; rw [hβ1, hk2]; field_simp [hsqrt]

/-- Right-hand side of the bi-Hamiltonian 3D Lotka–Volterra system (`body.tex:397-403`). -/
def lotkaVolterra3DRHS (a b c lam mu nu : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0 * (c * u 1 + u 2 + lam), u 1 * (u 0 + a * u 2 + mu), u 2 * (b * u 0 + u 1 + nu)]
/-- First component `u̇₁ = u₁ (c u₂ + u₃ + λ)` of `lotkaVolterra3DRHS`. -/
@[simp, grind =] lemma lotkaVolterra3DRHS_zero (a b c lam mu nu : ℝ) (u : Fin 3 → ℝ) :
    lotkaVolterra3DRHS a b c lam mu nu u 0 = u 0 * (c * u 1 + u 2 + lam) := by rfl
/-- Second component `u̇₂ = u₂ (u₁ + a u₃ + μ)` of `lotkaVolterra3DRHS`. -/
@[simp, grind =] lemma lotkaVolterra3DRHS_one (a b c lam mu nu : ℝ) (u : Fin 3 → ℝ) :
    lotkaVolterra3DRHS a b c lam mu nu u 1 = u 1 * (u 0 + a * u 2 + mu) := by rfl
/-- Third component `u̇₃ = u₃ (b u₁ + u₂ + ν)` of `lotkaVolterra3DRHS`. -/
@[simp, grind =] lemma lotkaVolterra3DRHS_two (a b c lam mu nu : ℝ) (u : Fin 3 → ℝ) :
    lotkaVolterra3DRHS a b c lam mu nu u 2 = u 2 * (b * u 0 + u 1 + nu) := by rfl
/-- First Casimir `H₁(u) = a b ln u₁ - b ln u₂ + ln u₃` (`body.tex:407`, eq. `(15a)`). -/
noncomputable def lotkaVolterraH1 (a b : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  a * b * Real.log (u 0) - b * Real.log (u 1) + Real.log (u 2)
/-- Second Casimir `H₂(u) = a b u₁ + u₂ - a u₃ + ν ln u₂ - μ ln u₃` (`body.tex:408`, `(15b)`). -/
noncomputable def lotkaVolterraH2 (a b mu nu : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  a * b * u 0 + u 1 - a * u 2 + nu * Real.log (u 1) - mu * Real.log (u 2)
/-- Positive-orthant state–time domain `{p | 0 < u₁ ∧ 0 < u₂ ∧ 0 < u₃}` for 3D Lotka–Volterra. -/
def lotkaVolterraDomain : Set (ℝ × (Fin 3 → ℝ)) := {p | 0 < p.2 0 ∧ 0 < p.2 1 ∧ 0 < p.2 2}
/-- Membership characterization for `lotkaVolterraDomain`. -/
@[simp, grind =] lemma mem_lotkaVolterraDomain_iff (p : ℝ × (Fin 3 → ℝ)) :
    p ∈ lotkaVolterraDomain ↔ 0 < p.2 0 ∧ 0 < p.2 1 ∧ 0 < p.2 2 := by rfl

/-- `lotkaVolterraH1 a b` is conserved on `lotkaVolterraDomain` whenever `a * b * c = -1` and
`nu = mu * b - lam * a * b` (no sign assumptions on `lam, mu, nu`). -/
theorem lotkaVolterraH1_isConservedInvariantOn {a b c lam mu nu : ℝ}
    (habc : a * b * c = -1) (hnu : nu = mu * b - lam * a * b) :
    IsConservedInvariantOn (lotkaVolterraH1 a b) (fun _ ↦ lotkaVolterra3DRHS a b c lam mu nu)
      lotkaVolterraDomain := by
  intro p ⟨hp0, hp1, hp2⟩
  have hd : HasFDerivAt (lotkaVolterraH1 a b) _ p.2 :=
    (((hasFDerivAt_log_coord 0 hp0).const_mul (a * b)).sub
      ((hasFDerivAt_log_coord 1 hp1).const_mul b)).add (hasFDerivAt_log_coord 2 hp2)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, coordProj_apply,
    lotkaVolterra3DRHS_zero, lotkaVolterra3DRHS_one, lotkaVolterra3DRHS_two]
  field_simp [hp0.ne', hp1.ne', hp2.ne']; linear_combination (p.2 1) * habc + hnu

/-- `lotkaVolterraH2 a b mu nu` is conserved on `lotkaVolterraDomain` whenever `a * b * c = -1`
and `nu = mu * b - lam * a * b` (no sign assumptions on `lam, mu, nu`). -/
theorem lotkaVolterraH2_isConservedInvariantOn {a b c lam mu nu : ℝ}
    (habc : a * b * c = -1) (hnu : nu = mu * b - lam * a * b) :
    IsConservedInvariantOn (lotkaVolterraH2 a b mu nu)
      (fun _ ↦ lotkaVolterra3DRHS a b c lam mu nu) lotkaVolterraDomain := by
  intro p ⟨_, hp1, hp2⟩
  have hd : HasFDerivAt (lotkaVolterraH2 a b mu nu) _ p.2 :=
    ((((hasFDerivAt_coord 0 p.2).const_mul (a * b)).add (hasFDerivAt_coord 1 p.2)).sub
      ((hasFDerivAt_coord 2 p.2).const_mul a)).add
      ((hasFDerivAt_log_coord 1 hp1).const_mul nu) |>.sub
      ((hasFDerivAt_log_coord 2 hp2).const_mul mu)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, coordProj_apply,
    lotkaVolterra3DRHS_zero, lotkaVolterra3DRHS_one, lotkaVolterra3DRHS_two]
  field_simp [hp1.ne', hp2.ne']; linear_combination (p.2 0 * p.2 1) * habc + p.2 0 * hnu

/-- Along any positive-orthant solution on convex `J`, `H₁` and `H₂` are constant. -/
theorem lotkaVolterra_conserves_invariants {a b c lam mu nu t₀ : ℝ}
    (habc : a * b * c = -1) (hnu : nu = mu * b - lam * a * b) {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (ht₀ : t₀ ∈ J)
    (hpos : ∀ t ∈ J, 0 < u t 0 ∧ 0 < u t 1 ∧ 0 < u t 2)
    (hode : IsODEIVP (fun _ ↦ lotkaVolterra3DRHS a b c lam mu nu) t₀ u₀ u J)
    {t : ℝ} (ht : t ∈ J) :
    lotkaVolterraH1 a b (u t) = lotkaVolterraH1 a b u₀ ∧
      lotkaVolterraH2 a b mu nu (u t) = lotkaVolterraH2 a b mu nu u₀ := by
  rw [← hode.1]
  exact ⟨(lotkaVolterraH1_isConservedInvariantOn habc hnu).eq_on_convex hJ
      (fun s hs ↦ hpos s hs) hode.2 ht ht₀,
    (lotkaVolterraH2_isConservedInvariantOn habc hnu).eq_on_convex hJ
      (fun s hs ↦ hpos s hs) hode.2 ht ht₀⟩

/-- Paper Lotka–Volterra initial state `(1, 19 / 10, 1 / 2)` (`body.tex:404`). -/
noncomputable def lotkaVolterraU0 : Fin 3 → ℝ := ![1, 19 / 10, 1 / 2]
/-- Witness for `(-1, -1, -1, 0, 1, -1)` at `(1, 1.9, 0.5)`: satisfies `a * b * c = -1` and
`ν = μ * b - λ * a * b`, violates `0 < λ ∧ 0 < μ ∧ 0 < ν`, and conserves `H₁, H₂` on `[0, 400]`.
-/
theorem lotkaVolterra_paper_witness :
    ((-1 : ℝ) * (-1) * (-1) = -1 ∧ (-1 : ℝ) = 1 * (-1) - 0 * (-1) * (-1)) ∧
      ¬ (0 < (0 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (-1 : ℝ)) ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 400 ∧ (0, lotkaVolterraU0) ∈ lotkaVolterraDomain ∧
      IsConservedInvariantOn (lotkaVolterraH1 (-1) (-1))
        (fun _ ↦ lotkaVolterra3DRHS (-1) (-1) (-1) 0 1 (-1)) lotkaVolterraDomain ∧
      IsConservedInvariantOn (lotkaVolterraH2 (-1) (-1) 1 (-1))
        (fun _ ↦ lotkaVolterra3DRHS (-1) (-1) (-1) 0 1 (-1)) lotkaVolterraDomain := by
  have habc : (-1 : ℝ) * (-1) * (-1) = -1 := by norm_num
  have hnu : (-1 : ℝ) = 1 * (-1) - 0 * (-1) * (-1) := by norm_num
  refine ⟨⟨habc, hnu⟩, by norm_num, by norm_num, ?_,
    lotkaVolterraH1_isConservedInvariantOn habc hnu,
    lotkaVolterraH2_isConservedInvariantOn habc hnu⟩
  rw [mem_lotkaVolterraDomain_iff]; dsimp [lotkaVolterraU0]; norm_num

/-- Any positive-orthant solution on `[0, 400]` with the paper's parameters conserves `H₁, H₂`. -/
theorem lotkaVolterra_paper_conserves_on_Icc {u : ℝ → Fin 3 → ℝ}
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 400, 0 < u t 0 ∧ 0 < u t 1 ∧ 0 < u t 2)
    (hode : IsODEIVP (fun _ ↦ lotkaVolterra3DRHS (-1) (-1) (-1) 0 1 (-1)) 0 lotkaVolterraU0 u
      (Set.Icc (0 : ℝ) 400)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 400) :
    lotkaVolterraH1 (-1) (-1) (u t) = lotkaVolterraH1 (-1) (-1) lotkaVolterraU0 ∧
      lotkaVolterraH2 (-1) (-1) 1 (-1) (u t) =
        lotkaVolterraH2 (-1) (-1) 1 (-1) lotkaVolterraU0 :=
  lotkaVolterra_conserves_invariants (by norm_num) (by norm_num) (convex_Icc 0 400)
    (by norm_num) hpos hode ht

/-- Right-hand side of the planar Kepler two-body problem (`body.tex:430-437`, eq. `(16)`). -/
noncomputable def keplerRHS (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 2, u 3, -u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3, -u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3]
/-- First component `q̇₁ = p₁` of `keplerRHS`. -/
@[simp, grind =] lemma keplerRHS_zero (u : Fin 4 → ℝ) : keplerRHS u 0 = u 2 := by rfl
/-- Second component `q̇₂ = p₂` of `keplerRHS`. -/
@[simp, grind =] lemma keplerRHS_one (u : Fin 4 → ℝ) : keplerRHS u 1 = u 3 := by rfl
/-- Third component `ṗ₁ = -q₁ / r³` of `keplerRHS`. -/
@[simp, grind =] lemma keplerRHS_two (u : Fin 4 → ℝ) :
    keplerRHS u 2 = -u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 := by rfl
/-- Fourth component `ṗ₂ = -q₂ / r³` of `keplerRHS`. -/
@[simp, grind =] lemma keplerRHS_three (u : Fin 4 → ℝ) :
    keplerRHS u 3 = -u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 := by rfl
/-- Kepler Hamiltonian `H(q, p) = (p₁² + p₂²) / 2 - 1 / r` (`body.tex:441`, eq. `(17a)`). -/
noncomputable def keplerH (u : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u 2 ^ 2 + u 3 ^ 2) - 1 / √(u 0 ^ 2 + u 1 ^ 2)
/-- Planar angular momentum `L(q, p) = q₁ p₂ - q₂ p₁` (`body.tex:442`, eq. `(17b)`). -/
def keplerL (u : Fin 4 → ℝ) : ℝ := u 0 * u 3 - u 1 * u 2
/-- Laplace–Runge–Lenz vector `V = (p, 0) × (0, 0, L) - (q, 0) / r` (`body.tex:448-460`). -/
noncomputable def keplerLRL (u : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![u 2, u 3, 0] ⨯₃ ![0, 0, keplerL u] - (1 / √(u 0 ^ 2 + u 1 ^ 2)) • ![u 0, u 1, 0]
/-- First component `V₁ = p₂ L - q₁ / r` of `keplerLRL`. -/
@[simp, grind =] lemma keplerLRL_zero (u : Fin 4 → ℝ) :
    keplerLRL u 0 = u 3 * keplerL u - u 0 / √(u 0 ^ 2 + u 1 ^ 2) := by
  simp [keplerLRL, Dynamics.crossProduct_apply_zero]; ring
/-- Second component `V₂ = -p₁ L - q₂ / r` of `keplerLRL`. -/
@[simp, grind =] lemma keplerLRL_one (u : Fin 4 → ℝ) :
    keplerLRL u 1 = -u 2 * keplerL u - u 1 / √(u 0 ^ 2 + u 1 ^ 2) := by
  simp [keplerLRL, Dynamics.crossProduct_apply_one]; ring
/-- Third component `V₃ = 0` of `keplerLRL`. -/
@[simp, grind =] lemma keplerLRL_two (u : Fin 4 → ℝ) : keplerLRL u 2 = 0 := by
  simp [keplerLRL, Dynamics.crossProduct_apply_two]
/-- Laplace–Runge–Lenz magnitude `A(q, p) = √(V₁² + V₂²)` (`body.tex:443`, eq. `(17c)`). -/
noncomputable def keplerA (u : Fin 4 → ℝ) : ℝ := √(keplerLRL u 0 ^ 2 + keplerLRL u 1 ^ 2)
/-- `keplerA` equals the full 3D Euclidean norm `√(∑ i : Fin 3, (keplerLRL u i)²)`. -/
theorem keplerA_eq_sqrt_sum_sq (u : Fin 4 → ℝ) :
    keplerA u = √(∑ i : Fin 3, keplerLRL u i ^ 2) := by
  dsimp [keplerA]; rw [Fin.sum_univ_three, keplerLRL_two]; congr 1; ring
private lemma keplerA_nonneg (u : Fin 4 → ℝ) : 0 ≤ keplerA u := Real.sqrt_nonneg _
/-- Non-collision Kepler state–time domain `{p | 0 < q₁² + q₂²}`. -/
def keplerDomain : Set (ℝ × (Fin 4 → ℝ)) := {p | 0 < p.2 0 ^ 2 + p.2 1 ^ 2}
/-- Membership characterization for `keplerDomain`. -/
@[simp, grind =] lemma mem_keplerDomain_iff (p : ℝ × (Fin 4 → ℝ)) :
    p ∈ keplerDomain ↔ 0 < p.2 0 ^ 2 + p.2 1 ^ 2 := by rfl
/-- Positive-eccentricity non-collision domain `{p | 0 < q₁² + q₂² ∧ 0 < keplerA p.2}`. -/
def keplerADomain : Set (ℝ × (Fin 4 → ℝ)) :=
  {p | 0 < p.2 0 ^ 2 + p.2 1 ^ 2 ∧ 0 < keplerA p.2}
/-- Membership characterization for `keplerADomain`. -/
@[simp, grind =] lemma mem_keplerADomain_iff (p : ℝ × (Fin 4 → ℝ)) :
    p ∈ keplerADomain ↔ 0 < p.2 0 ^ 2 + p.2 1 ^ 2 ∧ 0 < keplerA p.2 := by rfl

/-- Laplace–Runge–Lenz eccentricity identity `A² = 1 + 2 H L²` away from collision. -/
theorem keplerA_sq_eq {u : Fin 4 → ℝ} (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    keplerA u ^ 2 = 1 + 2 * keplerH u * keplerL u ^ 2 := by
  have hr : 0 < √(u 0 ^ 2 + u 1 ^ 2) := Real.sqrt_pos.mpr hu
  have hsq : √(u 0 ^ 2 + u 1 ^ 2) ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt hu.le
  dsimp [keplerA]; rw [Real.sq_sqrt (by positivity), keplerLRL_zero, keplerLRL_one]
  dsimp [keplerH, keplerL]
  generalize √(u 0 ^ 2 + u 1 ^ 2) = r at hr hsq ⊢
  field_simp [hr.ne']; linear_combination -hsq
/-- Bridge to `TauCeti.keplerPeriapsisRadius`: the eccentricity radical equals `keplerA u`. -/
theorem keplerPeriapsisRadius_eq {u : Fin 4 → ℝ} (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    TauCeti.keplerPeriapsisRadius 1 1 (keplerL u) (keplerH u) =
      (1 - keplerA u) / (-2 * keplerH u) := by
  rw [TauCeti.keplerPeriapsisRadius_def, show (1 : ℝ) ^ 2 + 2 * keplerH u * keplerL u ^ 2 / 1 =
      keplerA u ^ 2 by simpa [div_one, one_pow] using (keplerA_sq_eq hu).symm,
    Real.sqrt_sq (keplerA_nonneg u)]
/-- Bridge to `TauCeti.keplerApoapsisRadius` via `keplerA u`. -/
theorem keplerApoapsisRadius_eq {u : Fin 4 → ℝ} (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    TauCeti.keplerApoapsisRadius 1 1 (keplerL u) (keplerH u) =
      (1 + keplerA u) / (-2 * keplerH u) := by
  rw [TauCeti.keplerApoapsisRadius_def, show (1 : ℝ) ^ 2 + 2 * keplerH u * keplerL u ^ 2 / 1 =
      keplerA u ^ 2 by simpa [div_one, one_pow] using (keplerA_sq_eq hu).symm,
    Real.sqrt_sq (keplerA_nonneg u)]

private lemma hasFDerivAt_keplerL (u : Fin 4 → ℝ) :
    HasFDerivAt keplerL
      (u 3 • coordProj 4 0 + (-u 2) • coordProj 4 1 +
        (-u 1) • coordProj 4 2 + u 0 • coordProj 4 3) u := by
  have hsub : HasFDerivAt keplerL _ u :=
    ((hasFDerivAt_coord 0 u).mul (hasFDerivAt_coord 3 u)).sub
      ((hasFDerivAt_coord 1 u).mul (hasFDerivAt_coord 2 u))
  convert hsub using 1; ext v
  simp [add_apply, sub_apply, smul_apply, smul_eq_mul, coordProj_apply]; ring
private lemma isConservedInvariantOn_keplerL_central (force : (Fin 4 → ℝ) → ℝ)
    (rhs : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (h0 : ∀ u, rhs u 0 = u 2) (h1 : ∀ u, rhs u 1 = u 3)
    (h2 : ∀ u, rhs u 2 = force u * u 0) (h3 : ∀ u, rhs u 3 = force u * u 1) :
    IsConservedInvariantOn keplerL (fun _ ↦ rhs) keplerDomain := fun p _ ↦ by
  have hd := hasFDerivAt_keplerL p.2
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, coordProj_apply, h0, h1, h2, h3]
  ring

private lemma hasFDerivAt_keplerLRL_coord (i : Fin 3) {u : Fin 4 → ℝ}
    (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    ∃ L : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun x ↦ keplerLRL x i) L u ∧ L (keplerRHS u) = 0 := by
  have hr : 0 < √(u 0 ^ 2 + u 1 ^ 2) := Real.sqrt_pos.mpr hu
  fin_cases i
  · have hd := ((hasFDerivAt_coord 3 u).mul (hasFDerivAt_keplerL u)).sub
      ((hasFDerivAt_coord 0 u).mul (hasFDerivAt_keplerRadius_inv hu))
    have hf : ((fun x : Fin 4 → ℝ ↦ x 3) * keplerL -
        (fun x ↦ x 0) * fun x ↦ (√(x 0 ^ 2 + x 1 ^ 2))⁻¹) = fun x ↦ keplerLRL x 0 :=
      funext fun x ↦ by simp [keplerLRL_zero, div_eq_mul_inv]
    rw [hf] at hd; refine ⟨_, hd, ?_⟩
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, coordProj_apply, keplerRHS_zero,
      keplerRHS_one, keplerRHS_two, keplerRHS_three, keplerL]
    field_simp [hr.ne']; rw [Real.sq_sqrt hu.le]; ring
  · have hd := (((hasFDerivAt_coord 2 u).neg).mul (hasFDerivAt_keplerL u)).sub
      ((hasFDerivAt_coord 1 u).mul (hasFDerivAt_keplerRadius_inv hu))
    have hf : (-(fun x : Fin 4 → ℝ ↦ x 2) * keplerL -
        (fun x ↦ x 1) * fun x ↦ (√(x 0 ^ 2 + x 1 ^ 2))⁻¹) = fun x ↦ keplerLRL x 1 :=
      funext fun x ↦ by simp [keplerLRL_one, div_eq_mul_inv]
    rw [hf] at hd; refine ⟨_, hd, ?_⟩
    simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, coordProj_apply,
      keplerRHS_zero, keplerRHS_one, keplerRHS_two, keplerRHS_three, keplerL]
    field_simp [hr.ne']; rw [Real.sq_sqrt hu.le]; ring
  · dsimp; exact ⟨0, by rw [funext keplerLRL_two]; exact hasFDerivAt_const 0 u, rfl⟩

/-- Kepler Hamiltonian `keplerH` is conserved along `keplerRHS` on `keplerDomain`. -/
theorem keplerH_isConservedInvariantOn :
    IsConservedInvariantOn keplerH (fun _ ↦ keplerRHS) keplerDomain := by
  intro p hp
  have hr : 0 < √(p.2 0 ^ 2 + p.2 1 ^ 2) := Real.sqrt_pos.mpr hp
  have hd0 := (hasFDerivAt_keplerKin p.2).sub (hasFDerivAt_keplerRadius_inv hp)
  have hf : ((fun x : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * (x 2 ^ 2 + x 3 ^ 2)) -
      fun x ↦ (√(x 0 ^ 2 + x 1 ^ 2))⁻¹) = keplerH := funext fun x ↦ by simp [keplerH, one_div]
  rw [hf] at hd0; refine ⟨hd0.differentiableAt, ?_⟩
  rw [hd0.fderiv]; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, coordProj_apply,
    keplerRHS_zero, keplerRHS_one, keplerRHS_two, keplerRHS_three]
  field_simp [hr.ne']; ring
/-- Angular momentum `keplerL` is conserved along `keplerRHS` on `keplerDomain`. -/
theorem keplerL_isConservedInvariantOn :
    IsConservedInvariantOn keplerL (fun _ ↦ keplerRHS) keplerDomain :=
  isConservedInvariantOn_keplerL_central (fun u ↦ -1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3) keplerRHS
    keplerRHS_zero keplerRHS_one (fun u ↦ by simp [keplerRHS_two]; ring)
    (fun u ↦ by simp [keplerRHS_three]; ring)
/-- Each component of `keplerLRL` is conserved along `keplerRHS` on `keplerDomain`. -/
theorem keplerLRL_component_isConservedInvariantOn (i : Fin 3) :
    IsConservedInvariantOn (fun u ↦ keplerLRL u i) (fun _ ↦ keplerRHS) keplerDomain :=
  fun p hp ↦ by
    obtain ⟨L, hL, h0⟩ := hasFDerivAt_keplerLRL_coord i hp
    exact ⟨hL.differentiableAt, by rw [hL.fderiv]; exact h0⟩
/-- The full Laplace–Runge–Lenz vector `keplerLRL` is conserved along `keplerRHS`. -/
theorem keplerLRL_isConservedInvariantOn :
    IsConservedInvariantOn keplerLRL (fun _ ↦ keplerRHS) keplerDomain :=
  isConservedInvariantOn_pi_iff.mpr keplerLRL_component_isConservedInvariantOn

/-- The LRL magnitude `keplerA` is conserved along `keplerRHS` on `keplerADomain`. -/
theorem keplerA_isConservedInvariantOn :
    IsConservedInvariantOn keplerA (fun _ ↦ keplerRHS) keplerADomain := by
  intro p ⟨hp, hA⟩
  obtain ⟨L0, hL0, h0⟩ := hasFDerivAt_keplerLRL_coord 0 hp
  obtain ⟨L1, hL1, h1⟩ := hasFDerivAt_keplerLRL_coord 1 hp
  have hsum_pos : 0 < keplerLRL p.2 0 ^ 2 + keplerLRL p.2 1 ^ 2 := by
    by_contra hle; linarith [show keplerA p.2 = 0 from
      Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hle)]
  have hsum0 := (hL0.mul hL0).add (hL1.mul hL1)
  have hf : (((fun x ↦ keplerLRL x 0) * fun x ↦ keplerLRL x 0) +
      (fun x ↦ keplerLRL x 1) * fun x ↦ keplerLRL x 1) =
      fun u ↦ keplerLRL u 0 ^ 2 + keplerLRL u 1 ^ 2 := funext fun x ↦ by simp [sq]
  rw [hf] at hsum0
  have hd : HasFDerivAt keplerA _ p.2 :=
    (Real.hasDerivAt_sqrt hsum_pos.ne').comp_hasFDerivAt p.2 hsum0
  exact ⟨hd.differentiableAt, by
    rw [hd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, h0, h1, mul_zero, add_zero]⟩

/-- Along any non-collision Kepler ODE solution on convex `J`, `H, L, V, A` are conserved. -/
theorem kepler_conserves_invariants {t₀ : ℝ} {u₀ : Fin 4 → ℝ} {u : ℝ → Fin 4 → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J) (ht₀ : t₀ ∈ J) (hpos : ∀ t ∈ J, 0 < u t 0 ^ 2 + u t 1 ^ 2)
    (hode : IsODEIVP (fun _ ↦ keplerRHS) t₀ u₀ u J) {t : ℝ} (ht : t ∈ J) :
    keplerH (u t) = keplerH u₀ ∧ keplerL (u t) = keplerL u₀ ∧
      keplerLRL (u t) = keplerLRL u₀ ∧ keplerA (u t) = keplerA u₀ := by
  have hV : keplerLRL (u t) = keplerLRL u₀ := by
    rw [← hode.1]
    exact keplerLRL_isConservedInvariantOn.eq_on_convex hJ (fun s hs ↦ hpos s hs) hode.2 ht ht₀
  refine ⟨?_, ?_, hV, by dsimp [keplerA]; rw [hV]⟩ <;> rw [← hode.1]
  · exact keplerH_isConservedInvariantOn.eq_on_convex hJ (fun s hs ↦ hpos s hs) hode.2 ht ht₀
  · exact keplerL_isConservedInvariantOn.eq_on_convex hJ (fun s hs ↦ hpos s hs) hode.2 ht ht₀

/-- Eccentricity-parameterized periapsis initial state `(1 - e, 0, 0, √((1 + e) / (1 - e)))`. -/
noncomputable def keplerInit (e : ℝ) : Fin 4 → ℝ := ![1 - e, 0, 0, √((1 + e) / (1 - e))]
/-- Exact invariant and periapsis evaluations at `e = 1 / 2` (`(1 / 2, 0, 0, √3)`). -/
theorem keplerInit_half_eval :
    keplerInit (1 / 2) = ![1 / 2, 0, 0, √3] ∧
      0 < keplerInit (1 / 2) 0 ^ 2 + keplerInit (1 / 2) 1 ^ 2 ∧
      keplerH (keplerInit (1 / 2)) = -(1 / 2 : ℝ) ∧ keplerL (keplerInit (1 / 2)) = √3 / 2 ∧
      keplerLRL (keplerInit (1 / 2)) = ![1 / 2, 0, 0] ∧ keplerA (keplerInit (1 / 2)) = 1 / 2 ∧
      0 < keplerA (keplerInit (1 / 2)) ∧
      TauCeti.keplerPeriapsisRadius 1 1 (keplerL (keplerInit (1 / 2)))
        (keplerH (keplerInit (1 / 2))) = 1 / 2 := by
  have hinit : keplerInit (1 / 2) = ![1 / 2, 0, 0, √3] := by dsimp [keplerInit]; norm_num
  have hpos : 0 < keplerInit (1 / 2) 0 ^ 2 + keplerInit (1 / 2) 1 ^ 2 := by
    rw [hinit]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsqrt : √((1 / 2 : ℝ) ^ 2 + 0 ^ 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hH : keplerH (keplerInit (1 / 2)) = -(1 / 2 : ℝ) := by
    dsimp [keplerH]; rw [hinit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [hsqrt, hsq3]
    norm_num
  have hL : keplerL (keplerInit (1 / 2)) = √3 / 2 := by dsimp [keplerL]; rw [hinit]; simp; ring
  have hV : keplerLRL (keplerInit (1 / 2)) = ![1 / 2, 0, 0] := by
    ext i; fin_cases i <;> dsimp
    · rw [keplerLRL_zero, hL, hinit]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [hsqrt]
      linarith [hsq3]
    · rw [keplerLRL_one, hinit]; simp
    · rw [keplerLRL_two]
  have hA : keplerA (keplerInit (1 / 2)) = 1 / 2 := by
    dsimp [keplerA]; rw [hV]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact hsqrt
  exact ⟨hinit, hpos, hH, hL, hV, hA, by rw [hA]; norm_num,
    by rw [keplerPeriapsisRadius_eq hpos, hA, hH]; norm_num⟩

/-- Hamiltonian-consistent perturbed Kepler RHS for eq. `(19a)` (`-(3/2) μ q / r⁵`). -/
noncomputable def perturbedKeplerRHS (μ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 2, u 3,
    -u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 - (3 / 2 : ℝ) * μ * u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ 5,
    -u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 - (3 / 2 : ℝ) * μ * u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 5]
/-- Perturbed Kepler Hamiltonian `H(q, p) = (p₁² + p₂²)/2 - 1/r - μ/(2 r³)` (`body.tex:491`). -/
noncomputable def perturbedKeplerH (μ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u 2 ^ 2 + u 3 ^ 2) - 1 / √(u 0 ^ 2 + u 1 ^ 2) -
    μ / (2 * √(u 0 ^ 2 + u 1 ^ 2) ^ 3)
/-- Literal perturbed Kepler RHS printed in eq. `(18)` (`body.tex:482-485`, force `-μ q / r⁵`). -/
noncomputable def perturbedKeplerPaperRHS (μ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 2, u 3,
    -u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 - μ * u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ 5,
    -u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 - μ * u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 5]
/-- Hamiltonian `(p₁² + p₂²)/2 - 1/r - μ/(3 r³)` consistent with literal eq. `(18)`. -/
noncomputable def perturbedKeplerPaperH (μ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u 2 ^ 2 + u 3 ^ 2) - 1 / √(u 0 ^ 2 + u 1 ^ 2) -
    μ / (3 * √(u 0 ^ 2 + u 1 ^ 2) ^ 3)

private lemma hasFDerivAt_perturbedKeplerH_gen (c μ : ℝ) {u : Fin 4 → ℝ}
    (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    ∃ L : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun x ↦ keplerH x - c * μ / √(x 0 ^ 2 + x 1 ^ 2) ^ 3) L u ∧
      ∀ v : Fin 4 → ℝ, L v = u 2 * v 2 + u 3 * v 3 +
        (u 0 * v 0 + u 1 * v 1) / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 +
        3 * c * μ * (u 0 * v 0 + u 1 * v 1) / √(u 0 ^ 2 + u 1 ^ 2) ^ 5 := by
  have hc3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (√(x 0 ^ 2 + x 1 ^ 2) ^ 3)⁻¹)
      ((-(3 * u 0 / √(u 0 ^ 2 + u 1 ^ 2) ^ 5)) • coordProj 4 0 +
        (-(3 * u 1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 5)) • coordProj 4 1) u := by
    simpa using hasFDerivAt_keplerRadius_inv_pow 3 hu
  have hd0 := ((hasFDerivAt_keplerKin u).sub (hasFDerivAt_keplerRadius_inv hu)).sub
    (hc3.const_mul (c * μ))
  have hf : (((fun x : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * (x 2 ^ 2 + x 3 ^ 2)) -
      fun x ↦ (√(x 0 ^ 2 + x 1 ^ 2))⁻¹) - fun x ↦ c * μ * ((√(x 0 ^ 2 + x 1 ^ 2)) ^ 3)⁻¹) =
      fun x ↦ keplerH x - c * μ / √(x 0 ^ 2 + x 1 ^ 2) ^ 3 :=
    funext fun x ↦ by simp [keplerH, div_eq_mul_inv]
  rw [hf] at hd0
  exact ⟨_, hd0, fun v ↦ by
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, coordProj_apply]; ring⟩

private lemma isConservedInvariantOn_perturbedKeplerH_gen (c k μ : ℝ) (hck : k = 3 * c)
    {H : (Fin 4 → ℝ) → ℝ} {rhs : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hH : ∀ x, H x = keplerH x - c * μ / √(x 0 ^ 2 + x 1 ^ 2) ^ 3)
    (hrhs : ∀ x, rhs x = ![x 2, x 3,
      -x 0 / √(x 0 ^ 2 + x 1 ^ 2) ^ 3 - k * μ * x 0 / √(x 0 ^ 2 + x 1 ^ 2) ^ 5,
      -x 1 / √(x 0 ^ 2 + x 1 ^ 2) ^ 3 - k * μ * x 1 / √(x 0 ^ 2 + x 1 ^ 2) ^ 5]) :
    IsConservedInvariantOn H (fun _ ↦ rhs) keplerDomain := by
  intro p hp
  have hr : 0 < √(p.2 0 ^ 2 + p.2 1 ^ 2) := Real.sqrt_pos.mpr hp
  obtain ⟨L, hd, hL⟩ := hasFDerivAt_perturbedKeplerH_gen c μ hp
  rw [← funext hH] at hd; refine ⟨hd.differentiableAt, ?_⟩
  dsimp; rw [hd.fderiv, hL, hrhs p.2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hck]; field_simp [hr.ne']; ring

/-- Exact directional derivative of literal `(19a)` along literal `(18)`: equals
`μ * (q₁ p₁ + q₂ p₂) / (2 r⁵)`. -/
theorem perturbedKeplerH_fderiv_paperRHS (μ : ℝ) {u : Fin 4 → ℝ} (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    fderiv ℝ (perturbedKeplerH μ) u (perturbedKeplerPaperRHS μ u) =
      μ * (u 0 * u 2 + u 1 * u 3) / (2 * √(u 0 ^ 2 + u 1 ^ 2) ^ 5) := by
  have hr : 0 < √(u 0 ^ 2 + u 1 ^ 2) := Real.sqrt_pos.mpr hu
  obtain ⟨L, hd, hL⟩ := hasFDerivAt_perturbedKeplerH_gen (1 / 2) μ hu
  have hd' : HasFDerivAt (perturbedKeplerH μ) L u := by
    convert hd using 1; ext x; dsimp [perturbedKeplerH, keplerH]; ring
  rw [hd'.fderiv, hL]; dsimp [perturbedKeplerPaperRHS]; field_simp [hr.ne']; ring
/-- Literal `(19a)` is not conserved along literal `(18)` whenever `μ ≠ 0`. -/
theorem not_isConservedInvariantOn_perturbedKeplerH_paperRHS {μ : ℝ} (hμ : μ ≠ 0) :
    ¬ IsConservedInvariantOn (perturbedKeplerH μ) (fun _ ↦ perturbedKeplerPaperRHS μ)
      keplerDomain := by
  intro hcons
  have hmem : (0, (![1, 0, 1, 0] : Fin 4 → ℝ)) ∈ keplerDomain := by
    rw [mem_keplerDomain_iff]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz := (hcons _ hmem).2
  rw [perturbedKeplerH_fderiv_paperRHS μ hmem] at hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz
  norm_num at hz; exact hμ hz
/-- `perturbedKeplerH μ` is conserved along `perturbedKeplerRHS μ` on `keplerDomain`. -/
theorem perturbedKeplerH_isConservedInvariantOn (μ : ℝ) :
    IsConservedInvariantOn (perturbedKeplerH μ) (fun _ ↦ perturbedKeplerRHS μ) keplerDomain :=
  isConservedInvariantOn_perturbedKeplerH_gen (1 / 2) (3 / 2) μ (by norm_num)
    (fun x ↦ by dsimp [perturbedKeplerH, keplerH]; ring) (fun _ ↦ rfl)
/-- Angular momentum `keplerL` is conserved along `perturbedKeplerRHS μ` for all `μ`. -/
theorem keplerL_isConservedInvariantOn_perturbed (μ : ℝ) :
    IsConservedInvariantOn keplerL (fun _ ↦ perturbedKeplerRHS μ) keplerDomain :=
  isConservedInvariantOn_keplerL_central
    (fun u ↦ -1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 - (3 / 2 : ℝ) * μ / √(u 0 ^ 2 + u 1 ^ 2) ^ 5)
    (perturbedKeplerRHS μ) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun u ↦ by dsimp [perturbedKeplerRHS]; ring) (fun u ↦ by dsimp [perturbedKeplerRHS]; ring)
/-- `perturbedKeplerPaperH μ` is conserved along `perturbedKeplerPaperRHS μ` for all `μ`. -/
theorem perturbedKeplerPaperH_isConservedInvariantOn (μ : ℝ) :
    IsConservedInvariantOn (perturbedKeplerPaperH μ) (fun _ ↦ perturbedKeplerPaperRHS μ)
      keplerDomain :=
  isConservedInvariantOn_perturbedKeplerH_gen (1 / 3) 1 μ (by norm_num)
    (fun x ↦ by dsimp [perturbedKeplerPaperH, keplerH]; ring)
    (fun x ↦ by dsimp [perturbedKeplerPaperRHS]; simp [one_mul])
/-- Angular momentum `keplerL` is conserved along `perturbedKeplerPaperRHS μ` for all `μ`. -/
theorem keplerL_isConservedInvariantOn_paper (μ : ℝ) :
    IsConservedInvariantOn keplerL (fun _ ↦ perturbedKeplerPaperRHS μ) keplerDomain :=
  isConservedInvariantOn_keplerL_central
    (fun u ↦ -1 / √(u 0 ^ 2 + u 1 ^ 2) ^ 3 - μ / √(u 0 ^ 2 + u 1 ^ 2) ^ 5)
    (perturbedKeplerPaperRHS μ) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun u ↦ by dsimp [perturbedKeplerPaperRHS]; ring)
    (fun u ↦ by dsimp [perturbedKeplerPaperRHS]; ring)

/-- Along any non-collision perturbed Kepler ODE solution on convex `J`, `H` and `L` are constant.
-/
theorem perturbedKepler_conserves_invariants {μ t₀ : ℝ} {u₀ : Fin 4 → ℝ} {u : ℝ → Fin 4 → ℝ}
    {J : Set ℝ} (hJ : Convex ℝ J) (ht₀ : t₀ ∈ J) (hpos : ∀ t ∈ J, 0 < u t 0 ^ 2 + u t 1 ^ 2)
    (hode : IsODEIVP (fun _ ↦ perturbedKeplerRHS μ) t₀ u₀ u J) {t : ℝ} (ht : t ∈ J) :
    perturbedKeplerH μ (u t) = perturbedKeplerH μ u₀ ∧ keplerL (u t) = keplerL u₀ := by
  rw [← hode.1]
  exact ⟨(perturbedKeplerH_isConservedInvariantOn μ).eq_on_convex hJ
      (fun s hs ↦ hpos s hs) hode.2 ht ht₀,
    (keplerL_isConservedInvariantOn_perturbed μ).eq_on_convex hJ
      (fun s hs ↦ hpos s hs) hode.2 ht ht₀⟩

/-- Exact invariant evaluations at `e = 3 / 5` (`0.6`), `μ = 1 / 200` (`0.005`), `(2/5, 0, 0, 2)`.
-/
theorem keplerInit_perturbed_eval :
    keplerInit (3 / 5) = ![2 / 5, 0, 0, 2] ∧
      0 < keplerInit (3 / 5) 0 ^ 2 + keplerInit (3 / 5) 1 ^ 2 ∧
      perturbedKeplerH (1 / 200) (keplerInit (3 / 5)) = -(69 / 128 : ℝ) ∧
      perturbedKeplerPaperH (1 / 200) (keplerInit (3 / 5)) = -(101 / 192 : ℝ) ∧
      keplerL (keplerInit (3 / 5)) = 4 / 5 := by
  have hinit : keplerInit (3 / 5) = ![2 / 5, 0, 0, 2] := by
    dsimp [keplerInit]
    rw [show ((1 : ℝ) + 3 / 5) / (1 - 3 / 5) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hpos : 0 < keplerInit (3 / 5) 0 ^ 2 + keplerInit (3 / 5) 1 ^ 2 := by
    rw [hinit]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsqrt : √((2 / 5 : ℝ) ^ 2 + 0 ^ 2) = 2 / 5 := by
    rw [show (2 / 5 : ℝ) ^ 2 + 0 ^ 2 = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hinit, hpos, ?_, ?_, ?_⟩
  · dsimp [perturbedKeplerH]; rw [hinit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [hsqrt]; norm_num
  · dsimp [perturbedKeplerPaperH]; rw [hinit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [hsqrt]; norm_num
  · dsimp [keplerL]; rw [hinit]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]

end Papers.arxiv_2302_05235
