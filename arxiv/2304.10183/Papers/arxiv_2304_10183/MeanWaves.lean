module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Mémin, Long Li, Noé Lahaye, Gilles
   Tissot, Bertrand Chapron, "Linear wave solutions of a stochastic shallow water model",
   arXiv:2304.10183 (v1), https://arxiv.org/abs/2304.10183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10183.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ensemble-Mean Rotating Shallow Water Waves under Homogeneous Noise

Formalization of Section 4.1 (`Sec-Mean`) of Mémin, Li, Lahaye, Tissot, and Chapron (2023):
monochromatic homogeneous quadratic variation tensors, the ensemble-mean linearized RSW-LU PDE,
the $3 \times 3$ complex dispersion matrix $\mathbf{L}(\omega)$ and its exact determinant, mean
Poincaré (inertia-gravity) waves, mean geostrophic modes, and the collinearity damping dichotomy.

## Main declarations

- `Papers.arxiv_2304_10183.monochromaticVariance`: homogeneous quadratic variation tensor
  $\mathbf{a} = \alpha^2 \mathbf{k}_\sigma^\perp (\mathbf{k}_\sigma^\perp)^T$ (`eq:a-const`).
- `Papers.arxiv_2304_10183.matDiv2_const_eq_zero`,
  `Papers.arxiv_2304_10183.dotProduct_monochromaticVariance_mulVec`,
  `Papers.arxiv_2304_10183.diffOp2_monochromaticVariance_cos_sin`: quadratic diffusion symbol
  $\mathbf{k}^T \mathbf{a} \mathbf{k} = \alpha^2 (\mathbf{k}_\sigma \times \mathbf{k})^2$ and
  plane-wave diffusion action.
- `Papers.arxiv_2304_10183.IsEnsembleMeanLinearRSWLU`: ensemble-mean linearized RSW-LU system
  (`eqs:rswlu-linear-mean`).
- `Papers.arxiv_2304_10183.meanDispersionMatrix`,
  `Papers.arxiv_2304_10183.det_meanDispersionMatrix`,
  `Papers.arxiv_2304_10183.det_meanDispersionMatrix_eq_zero_iff`: $3 \times 3$ dispersion matrix
  (`eq:L-mean`) and dispersion relation (`eq:omega-mean`).
- `Papers.arxiv_2304_10183.poincarePolarizationVec`,
  `Papers.arxiv_2304_10183.meanPoincareEta`,
  `Papers.arxiv_2304_10183.meanPoincareVel`,
  `Papers.arxiv_2304_10183.meanPoincare_solves_ensembleMeanPDE`,
  `Papers.arxiv_2304_10183.meanPoincare_collinear_undamped`,
  `Papers.arxiv_2304_10183.meanPoincare_noncollinear_damped`: mean Poincaré waves
  (`eqs:mean-wave`) and wave-noise alignment dichotomy.
- `Papers.arxiv_2304_10183.geostrophicPolarizationVec`,
  `Papers.arxiv_2304_10183.meanGeostrophicEta`,
  `Papers.arxiv_2304_10183.meanGeostrophicVel`,
  `Papers.arxiv_2304_10183.meanGeostrophic_solves_ensembleMeanPDE`,
  `Papers.arxiv_2304_10183.div2_meanGeostrophicVel`,
  `Papers.arxiv_2304_10183.meanGeostrophic_balance`,
  `Papers.arxiv_2304_10183.meanGeostrophic_collinear_steady`: mean geostrophic mode
  (`eqs:steady-mean`), incompressibility, and geostrophic balance.

## Source correspondence

- `rswlu_wave_arxiv.tex`, Section 4.1 (`eq:a-const`,
  `eqs:rswlu-linear-mean`, `eq:ansatz-mean`, `eq:L-mean`, `eq:omega-mean`, `eqs:mean-wave`,
  `eqs:steady-mean`, lines 322–425).
-/

public section

namespace Papers.arxiv_2304_10183

open Matrix

/-! ### 1. Monochromatic Homogeneous Noise Variance Tensor (`eq:a-const`) -/

/-- Monochromatic homogeneous noise quadratic variation tensor
`a = α² k_σ⊥ (k_σ⊥)ᵀ` for real Fourier amplitude `α` (`rswlu_wave_arxiv.tex`, eq. `eq:a-const`). -/
def monochromaticVariance (α : ℝ) (kσ : Vec2) : Mat2 :=
  (α ^ 2) • outer2 (perp2 kσ) (perp2 kσ)

theorem monochromaticVariance_def (α : ℝ) (kσ : Vec2) :
    monochromaticVariance α kσ = (α ^ 2) • outer2 (perp2 kσ) (perp2 kσ) := by
  unfold monochromaticVariance; rfl

@[simp]
theorem monochromaticVariance_apply (α : ℝ) (kσ : Vec2) (i j : Fin 2) :
    monochromaticVariance α kσ i j = α ^ 2 * (perp2 kσ i * perp2 kσ j) := by
  simp [monochromaticVariance]

theorem monochromaticVariance_transpose (α : ℝ) (kσ : Vec2) :
    (monochromaticVariance α kσ)ᵀ = monochromaticVariance α kσ := by
  ext i j
  simp [mul_comm]

/-- A spatially constant quadratic variation tensor has vanishing matrix divergence `∇ · a = 0`
(`rswlu_wave_arxiv.tex`, line 334). -/
theorem matDiv2_const_eq_zero (a : Mat2) (x : Vec2) :
    matDiv2 (fun _ ↦ a) x = 0 := by
  refine funext fun i ↦ match i with
    | 0 => by simp [pdX_def, pdY_def]
    | 1 => by simp [pdX_def, pdY_def]

/-- Quadratic diffusion symbol `kᵀ a k = α² (k_σ × k)²` for monochromatic homogeneous noise
(`rswlu_wave_arxiv.tex`, eq. `eq:L-mean`). -/
theorem dotProduct_monochromaticVariance_mulVec (α : ℝ) (kσ k : Vec2) :
    dotProduct k ((monochromaticVariance α kσ).mulVec k) = α ^ 2 * cross2 kσ k ^ 2 := by
  have hsmul :
      (monochromaticVariance α kσ).mulVec k =
        (α ^ 2) • (outer2 (perp2 kσ) (perp2 kσ)).mulVec k := by
    ext i
    simp [monochromaticVariance, Matrix.mulVec]
    ring
  rw [hsmul, dotProduct_smul, dotProduct_outer2_mulVec, dotProduct_comm k (perp2 kσ),
    ← cross2_eq_perp2_dot, smul_eq_mul]
  ring

/-! ### 2. Plane-Wave Partial Derivatives and Diffusion Action -/

private lemma hasFDerivAt_phase (k : Vec2) (θ : ℝ) (x : Vec2) :
    HasFDerivAt (fun y : Vec2 ↦ dotProduct k y - θ)
      (k 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        k 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
  have hdot : (fun y : Vec2 ↦ dotProduct k y - θ) =
      fun y ↦ k 0 * y 0 + k 1 * y 1 - θ := by
    ext y
    simp [dotProduct, Fin.sum_univ_two]
  have h0 : HasFDerivAt (fun y : Vec2 ↦ k 0 * y 0)
      (k 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (hasFDerivAt_apply (0 : Fin 2) x).const_mul (k 0)
  have h1 : HasFDerivAt (fun y : Vec2 ↦ k 1 * y 1)
      (k 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (hasFDerivAt_apply (1 : Fin 2) x).const_mul (k 1)
  rw [hdot]
  refine ((h0.fun_add h1).fun_sub (hasFDerivAt_const θ x)).congr_fderiv ?_
  ext v
  simp

/-- `x`-partial derivative of a plane-wave cosine `cos(k · y - θ)`. -/
theorem pdX_cos_planeWave (k : Vec2) (θ : ℝ) (x : Vec2) :
    pdX (fun y ↦ Real.cos (dotProduct k y - θ)) x = -k 0 * Real.sin (dotProduct k x - θ) := by
  rw [pdX_def]
  have hf := (Real.hasDerivAt_cos (dotProduct k x - θ)).comp_hasFDerivAt x (hasFDerivAt_phase k θ x)
  have hval := congrFun (congrArg DFunLike.coe hf.fderiv) ![1, 0]
  simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hval
  exact hval.trans (by ring)

/-- `y`-partial derivative of a plane-wave cosine `cos(k · y - θ)`. -/
theorem pdY_cos_planeWave (k : Vec2) (θ : ℝ) (x : Vec2) :
    pdY (fun y ↦ Real.cos (dotProduct k y - θ)) x = -k 1 * Real.sin (dotProduct k x - θ) := by
  rw [pdY_def]
  have hf := (Real.hasDerivAt_cos (dotProduct k x - θ)).comp_hasFDerivAt x (hasFDerivAt_phase k θ x)
  have hval := congrFun (congrArg DFunLike.coe hf.fderiv) ![0, 1]
  simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hval
  exact hval.trans (by ring)

/-- `x`-partial derivative of a plane-wave sine `sin(k · y - θ)`. -/
theorem pdX_sin_planeWave (k : Vec2) (θ : ℝ) (x : Vec2) :
    pdX (fun y ↦ Real.sin (dotProduct k y - θ)) x = k 0 * Real.cos (dotProduct k x - θ) := by
  rw [pdX_def]
  have hf := (Real.hasDerivAt_sin (dotProduct k x - θ)).comp_hasFDerivAt x (hasFDerivAt_phase k θ x)
  have hval := congrFun (congrArg DFunLike.coe hf.fderiv) ![1, 0]
  simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hval
  exact hval.trans (by ring)

/-- `y`-partial derivative of a plane-wave sine `sin(k · y - θ)`. -/
theorem pdY_sin_planeWave (k : Vec2) (θ : ℝ) (x : Vec2) :
    pdY (fun y ↦ Real.sin (dotProduct k y - θ)) x = k 1 * Real.cos (dotProduct k x - θ) := by
  rw [pdY_def]
  have hf := (Real.hasDerivAt_sin (dotProduct k x - θ)).comp_hasFDerivAt x (hasFDerivAt_phase k θ x)
  have hval := congrFun (congrArg DFunLike.coe hf.fderiv) ![0, 1]
  simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hval
  exact hval.trans (by ring)

private lemma pdX_const_mul (c : ℝ) (f : Vec2 → ℝ) (x : Vec2) :
    pdX (fun y ↦ c * f y) x = c * pdX f x := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun y : Vec2 ↦ (0 : ℝ) * f y) = fun _ ↦ 0 := by ext y; ring
    rw [pdX_def, h0]
    simp
  · by_cases hd : DifferentiableAt ℝ f x
    · have h : (fun y ↦ c * f y) = c • f := rfl
      rw [pdX_def, pdX_def, h, fderiv_const_smul hd]
      simp
    · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c * f y) x := fun hcf ↦
        hd (by simpa [hc] using hcf.const_mul c⁻¹)
      rw [pdX_def, pdX_def, fderiv_zero_of_not_differentiableAt hnd,
        fderiv_zero_of_not_differentiableAt hd]
      simp

private lemma pdY_const_mul (c : ℝ) (f : Vec2 → ℝ) (x : Vec2) :
    pdY (fun y ↦ c * f y) x = c * pdY f x := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun y : Vec2 ↦ (0 : ℝ) * f y) = fun _ ↦ 0 := by ext y; ring
    rw [pdY_def, h0]
    simp
  · by_cases hd : DifferentiableAt ℝ f x
    · have h : (fun y ↦ c * f y) = c • f := rfl
      rw [pdY_def, pdY_def, h, fderiv_const_smul hd]
      simp
    · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c * f y) x := fun hcf ↦
        hd (by simpa [hc] using hcf.const_mul c⁻¹)
      rw [pdY_def, pdY_def, fderiv_zero_of_not_differentiableAt hnd,
        fderiv_zero_of_not_differentiableAt hd]
      simp

/-- Action of `-½ ∇ · (a ∇f)` on plane-wave cosine and sine modes for monochromatic homogeneous
noise (`rswlu_wave_arxiv.tex`, eqs. `eqs:rswlu-linear-mean` and `eq:L-mean`). -/
theorem diffOp2_monochromaticVariance_cos_sin (α : ℝ) (kσ k : Vec2) (θ : ℝ) (x : Vec2) :
    -(1 / 2 : ℝ) *
        diffOp2 (fun _ ↦ monochromaticVariance α kσ)
          (fun y ↦ Real.cos (dotProduct k y - θ)) x =
      (1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 * Real.cos (dotProduct k x - θ) ∧
    -(1 / 2 : ℝ) *
        diffOp2 (fun _ ↦ monochromaticVariance α kσ)
          (fun y ↦ Real.sin (dotProduct k y - θ)) x =
      (1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 * Real.sin (dotProduct k x - θ) := by
  set a := monochromaticVariance α kσ
  set w := a.mulVec k
  have hw : dotProduct k w = α ^ 2 * cross2 kσ k ^ 2 :=
    dotProduct_monochromaticVariance_mulVec α kσ k
  have hdot : dotProduct k w = k 0 * w 0 + k 1 * w 1 := by simp [dotProduct, Fin.sum_univ_two]
  constructor
  · have hvec0 : (fun y ↦ (a.mulVec (grad2 (fun z ↦ Real.cos (dotProduct k z - θ)) y)) 0) =
        fun y ↦ (-w 0) * Real.sin (dotProduct k y - θ) := by
      ext y
      simp only [w, Matrix.mulVec, grad2_def]
      rw [pdX_cos_planeWave, pdY_cos_planeWave]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two]
      ring
    have hvec1 : (fun y ↦ (a.mulVec (grad2 (fun z ↦ Real.cos (dotProduct k z - θ)) y)) 1) =
        fun y ↦ (-w 1) * Real.sin (dotProduct k y - θ) := by
      ext y
      simp only [w, Matrix.mulVec, grad2_def]
      rw [pdX_cos_planeWave, pdY_cos_planeWave]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two]
      ring
    rw [diffOp2_def, div2_def, hvec0, hvec1, pdX_const_mul, pdY_const_mul,
      pdX_sin_planeWave, pdY_sin_planeWave]
    calc
      -(1 / 2 : ℝ) * (-w 0 * (k 0 * Real.cos (dotProduct k x - θ)) +
          -w 1 * (k 1 * Real.cos (dotProduct k x - θ))) =
        (1 / 2 : ℝ) * (k 0 * w 0 + k 1 * w 1) * Real.cos (dotProduct k x - θ) := by ring
      _ = (1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 * Real.cos (dotProduct k x - θ) := by
        rw [← hdot, hw]
        ring
  · have hvec0 : (fun y ↦ (a.mulVec (grad2 (fun z ↦ Real.sin (dotProduct k z - θ)) y)) 0) =
        fun y ↦ w 0 * Real.cos (dotProduct k y - θ) := by
      ext y
      simp only [w, Matrix.mulVec, grad2_def]
      rw [pdX_sin_planeWave, pdY_sin_planeWave]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two]
      ring
    have hvec1 : (fun y ↦ (a.mulVec (grad2 (fun z ↦ Real.sin (dotProduct k z - θ)) y)) 1) =
        fun y ↦ w 1 * Real.cos (dotProduct k y - θ) := by
      ext y
      simp only [w, Matrix.mulVec, grad2_def]
      rw [pdX_sin_planeWave, pdY_sin_planeWave]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two]
      ring
    rw [diffOp2_def, div2_def, hvec0, hvec1, pdX_const_mul, pdY_const_mul,
      pdX_cos_planeWave, pdY_cos_planeWave]
    calc
      -(1 / 2 : ℝ) * (w 0 * (-k 0 * Real.sin (dotProduct k x - θ)) +
          w 1 * (-k 1 * Real.sin (dotProduct k x - θ))) =
        (1 / 2 : ℝ) * (k 0 * w 0 + k 1 * w 1) * Real.sin (dotProduct k x - θ) := by ring
      _ = (1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 * Real.sin (dotProduct k x - θ) := by
        rw [← hdot, hw]
        ring

/-! ### 3. Ensemble-Mean Linear RSW-LU System (`eqs:rswlu-linear-mean`) -/

/-- Classical pointwise PDE system satisfied by the ensemble-mean velocity `uBar = 𝔼[u]` and
surface elevation `ηBar = 𝔼[η]` under homogeneous noise (`rswlu_wave_arxiv.tex`,
eqs. `eqs:rswlu-linear-mean`, lines 344–351). -/
noncomputable def IsEnsembleMeanLinearRSWLU (f₀ g H : ℝ) (a : Mat2)
    (uBar : ℝ → Vec2 → Vec2) (ηBar : ℝ → Vec2 → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x : Vec2,
    deriv (fun s ↦ uBar s x) t + f₀ • perp2 (uBar t x) + g • grad2 (ηBar t) x -
      (1 / 2 : ℝ) • vecDiffOp2 (fun _ ↦ a) (uBar t) x = 0 ∧
    deriv (fun s ↦ ηBar s x) t + H * div2 (uBar t) x -
      (1 / 2 : ℝ) * diffOp2 (fun _ ↦ a) (ηBar t) x = 0

@[simp]
theorem IsEnsembleMeanLinearRSWLU_iff (f₀ g H : ℝ) (a : Mat2)
    (uBar : ℝ → Vec2 → Vec2) (ηBar : ℝ → Vec2 → ℝ) :
    IsEnsembleMeanLinearRSWLU f₀ g H a uBar ηBar ↔
      ∀ t : ℝ, ∀ x : Vec2,
        deriv (fun s ↦ uBar s x) t + f₀ • perp2 (uBar t x) + g • grad2 (ηBar t) x -
          (1 / 2 : ℝ) • vecDiffOp2 (fun _ ↦ a) (uBar t) x = 0 ∧
        deriv (fun s ↦ ηBar s x) t + H * div2 (uBar t) x -
          (1 / 2 : ℝ) * diffOp2 (fun _ ↦ a) (ηBar t) x = 0 := Iff.rfl

/-! ### 4. Dispersion Matrix `L(ω)` and Dispersion Relation (`eq:L-mean`, `eq:omega-mean`) -/

/-- Complex `3 × 3` ensemble-mean dispersion matrix `L(ω)` for monochromatic homogeneous noise
(`rswlu_wave_arxiv.tex`, eq. `eq:L-mean`, lines 359–366). -/
noncomputable def meanDispersionMatrix (f₀ g H α : ℝ) (kσ k : Vec2) (ω : ℂ) : Mat3C :=
  let μ : ℂ := -Complex.I * ω + ((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 : ℝ)
  ![![μ, -(f₀ : ℂ), Complex.I * (g : ℂ) * (k 0 : ℂ)],
    ![(f₀ : ℂ), μ, Complex.I * (g : ℂ) * (k 1 : ℂ)],
    ![Complex.I * (H : ℂ) * (k 0 : ℂ), Complex.I * (H : ℂ) * (k 1 : ℂ), μ]]

theorem meanDispersionMatrix_def (f₀ g H α : ℝ) (kσ k : Vec2) (ω : ℂ) :
    meanDispersionMatrix f₀ g H α kσ k ω =
      let μ : ℂ := -Complex.I * ω + ((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 : ℝ)
      ![![μ, -(f₀ : ℂ), Complex.I * (g : ℂ) * (k 0 : ℂ)],
        ![(f₀ : ℂ), μ, Complex.I * (g : ℂ) * (k 1 : ℂ)],
        ![Complex.I * (H : ℂ) * (k 0 : ℂ), Complex.I * (H : ℂ) * (k 1 : ℂ), μ]] := by
  unfold meanDispersionMatrix; rfl

/-- Exact cubic determinant factorization `det L(ω) = μ (μ² + g H |k|² + f₀²)`
(`rswlu_wave_arxiv.tex`, line 369). -/
theorem det_meanDispersionMatrix (f₀ g H α : ℝ) (kσ k : Vec2) (ω : ℂ) :
    (meanDispersionMatrix f₀ g H α kσ k ω).det =
      let μ : ℂ := -Complex.I * ω + ((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 : ℝ)
      μ * (μ ^ 2 + ((g * H * normSq2 k + f₀ ^ 2 : ℝ) : ℂ)) := by
  dsimp only
  rw [Matrix.det_fin_three]
  simp only [meanDispersionMatrix, normSq2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

/-- Complete classification of roots of `det L(ω) = 0` (`rswlu_wave_arxiv.tex`, eq. `eq:omega-mean`,
line 371): one damped geostrophic frequency `-(i/2) α² (k_σ × k)²` and two damped Poincaré
frequencies `-(i/2) α² (k_σ × k)² ± √(g H |k|² + f₀²)`. -/
theorem det_meanDispersionMatrix_eq_zero_iff (f₀ g H α : ℝ) (kσ k : Vec2) (ω : ℂ)
    (hω₀ : 0 ≤ g * H * normSq2 k + f₀ ^ 2) :
    (meanDispersionMatrix f₀ g H α kσ k ω).det = 0 ↔
      let damp : ℂ := -(Complex.I / 2) * ((α ^ 2 * cross2 kσ k ^ 2 : ℝ) : ℂ)
      let ω₀ : ℂ := ((Real.sqrt (g * H * normSq2 k + f₀ ^ 2) : ℝ) : ℂ)
      ω = damp ∨ ω = damp + ω₀ ∨ ω = damp - ω₀ := by
  rw [det_meanDispersionMatrix]
  dsimp only
  set γ : ℂ := ((α ^ 2 * cross2 kσ k ^ 2 : ℝ) : ℂ)
  set μ : ℂ := -Complex.I * ω + ((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 : ℝ)
  set ω₀ : ℂ := ((Real.sqrt (g * H * normSq2 k + f₀ ^ 2) : ℝ) : ℂ)
  have hμ_eq : μ = -Complex.I * ω + γ / 2 := by
    simp only [μ, γ, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hω₀_sq : ω₀ ^ 2 = ((g * H * normSq2 k + f₀ ^ 2 : ℝ) : ℂ) := by
    simp only [ω₀, ← Complex.ofReal_pow, Real.sq_sqrt hω₀]
  have hfac : μ ^ 2 + ((g * H * normSq2 k + f₀ ^ 2 : ℝ) : ℂ) =
      (μ - Complex.I * ω₀) * (μ + Complex.I * ω₀) := by
    rw [← hω₀_sq]
    calc
      μ ^ 2 + ω₀ ^ 2 = μ ^ 2 - Complex.I ^ 2 * ω₀ ^ 2 := by rw [Complex.I_sq]; ring
      _ = (μ - Complex.I * ω₀) * (μ + Complex.I * ω₀) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  have h1 : μ = 0 ↔ ω = -(Complex.I / 2) * γ := by
    rw [hμ_eq]
    constructor
    · intro h
      have hi := congrArg (fun z : ℂ ↦ Complex.I * z) h
      simp only [mul_zero] at hi
      ring_nf at hi ⊢
      simp only [Complex.I_sq] at hi
      linear_combination hi
    · rintro rfl
      ring_nf
      simp only [Complex.I_sq]
      ring
  have h2 : μ - Complex.I * ω₀ = 0 ↔ ω = -(Complex.I / 2) * γ - ω₀ := by
    rw [hμ_eq]
    constructor
    · intro h
      have hi := congrArg (fun z : ℂ ↦ Complex.I * z) h
      simp only [mul_zero] at hi
      ring_nf at hi ⊢
      simp only [Complex.I_sq] at hi
      linear_combination hi
    · rintro rfl
      ring_nf
      simp only [Complex.I_sq]
      ring
  have h3 : μ + Complex.I * ω₀ = 0 ↔ ω = -(Complex.I / 2) * γ + ω₀ := by
    rw [hμ_eq]
    constructor
    · intro h
      have hi := congrArg (fun z : ℂ ↦ Complex.I * z) h
      simp only [mul_zero] at hi
      ring_nf at hi ⊢
      simp only [Complex.I_sq] at hi
      linear_combination hi
    · rintro rfl
      ring_nf
      simp only [Complex.I_sq]
      ring
  rw [h1, h2, h3]
  tauto

/-! ### 5. Mean Poincaré Waves (`eqs:mean-wave`, Section 4.1.1) -/

/-- Complex Poincaré polarization eigenvector `q̂₀ = [(ω₀ k + i f₀ ℓ)/(H |k|²),
(ω₀ ℓ - i f₀ k)/(H |k|²), 1]ᵀ` (`rswlu_wave_arxiv.tex`, line 380). -/
noncomputable def poincarePolarizationVec (f₀ H : ℝ) (k : Vec2) (ω₀ : ℝ) : Fin 3 → ℂ :=
  ![((ω₀ : ℂ) * (k 0 : ℂ) + Complex.I * (f₀ : ℂ) * (k 1 : ℂ)) / ((H * normSq2 k : ℝ) : ℂ),
    ((ω₀ : ℂ) * (k 1 : ℂ) - Complex.I * (f₀ : ℂ) * (k 0 : ℂ)) / ((H * normSq2 k : ℝ) : ℂ),
    1]

/-- Nullspace verification `L(ω) q̂₀ = 0` for the Poincaré polarization vector at
`ω = -(i/2) α² (k_σ × k)² + ω₀` whenever `ω₀² = g H |k|² + f₀²`, `H ≠ 0`, and `k ≠ 0`
(`rswlu_wave_arxiv.tex`, line 378). -/
theorem meanDispersionMatrix_mulVec_poincarePolarizationVec (f₀ g H α ω₀ : ℝ) (kσ k : Vec2)
    (hω₀ : ω₀ ^ 2 = g * H * normSq2 k + f₀ ^ 2) (hH : H ≠ 0) (hk : k ≠ 0) :
    (meanDispersionMatrix f₀ g H α kσ k
        (-(Complex.I / 2) * ((α ^ 2 * cross2 kσ k ^ 2 : ℝ) : ℂ) + (ω₀ : ℂ))).mulVec
      (poincarePolarizationVec f₀ H k ω₀) = 0 := by
  have hk_sq : normSq2 k ≠ 0 := mt normSq2_eq_zero.mp hk
  have hH_c : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  have hk_c : (normSq2 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_sq
  have hω₀_c : (ω₀ : ℂ) ^ 2 = (g : ℂ) * (H : ℂ) * (normSq2 k : ℂ) + (f₀ : ℂ) ^ 2 := by
    exact_mod_cast hω₀
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i
  fin_cases i
  · simp [meanDispersionMatrix, poincarePolarizationVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hH_c, hk_c]
    ring_nf
    simp only [Complex.I_sq, hI3]
    linear_combination -2 * Complex.I * (k 0 : ℂ) * hω₀_c
  · simp [meanDispersionMatrix, poincarePolarizationVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hH_c, hk_c]
    ring_nf
    simp only [Complex.I_sq, hI3]
    linear_combination -2 * Complex.I * (k 1 : ℂ) * hω₀_c
  · simp [meanDispersionMatrix, poincarePolarizationVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hH_c, hk_c]
    ring_nf
    simp only [Complex.I_sq, normSq2_def, Complex.ofReal_add, Complex.ofReal_pow]
    ring

/-- Ensemble-mean surface elevation `𝔼[η](x, t) = η̂₀ cos(k · x - ω₀ t) exp(-½ α² (k_σ × k)² t)`
for a mean Poincaré wave (`rswlu_wave_arxiv.tex`, eq. 4.9a, line 390). -/
noncomputable def meanPoincareEta (α eta0 ω₀ : ℝ) (kσ k : Vec2)
    (t : ℝ) (x : Vec2) : ℝ :=
  eta0 * Real.cos (dotProduct k x - ω₀ * t) *
    Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)

theorem meanPoincareEta_def (α eta0 ω₀ : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) :
    meanPoincareEta α eta0 ω₀ kσ k t x =
      eta0 * Real.cos (dotProduct k x - ω₀ * t) *
        Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t) := by
  unfold meanPoincareEta; rfl

/-- Ensemble-mean horizontal velocity `𝔼[u](x, t)` for a mean Poincaré wave
(`rswlu_wave_arxiv.tex`, eqs. 4.9b–4.9d, lines 393–400). -/
noncomputable def meanPoincareVel (f₀ H α eta0 ω₀ : ℝ) (kσ k : Vec2)
    (t : ℝ) (x : Vec2) : Vec2 :=
  (eta0 / (H * normSq2 k) * Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)) •
    ((ω₀ * Real.cos (dotProduct k x - ω₀ * t)) • k +
      (f₀ * Real.sin (dotProduct k x - ω₀ * t)) • perp2 k)

theorem meanPoincareVel_def (f₀ H α eta0 ω₀ : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) :
    meanPoincareVel f₀ H α eta0 ω₀ kσ k t x =
      (eta0 / (H * normSq2 k) * Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)) •
        ((ω₀ * Real.cos (dotProduct k x - ω₀ * t)) • k +
          (f₀ * Real.sin (dotProduct k x - ω₀ * t)) • perp2 k) := by
  unfold meanPoincareVel; rfl

/-- Along-wave (pressure-wave) velocity component `𝔼[u_∥](x, t)` (`rswlu_wave_arxiv.tex`,
eq. 4.9c, line 396). -/
noncomputable def meanPoincareUPar (H α eta0 ω₀ : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) : ℝ :=
  (eta0 * ω₀ / (H * Real.sqrt (normSq2 k))) * Real.cos (dotProduct k x - ω₀ * t) *
    Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)

theorem meanPoincareUPar_def (H α eta0 ω₀ : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) :
    meanPoincareUPar H α eta0 ω₀ kσ k t x =
      (eta0 * ω₀ / (H * Real.sqrt (normSq2 k))) * Real.cos (dotProduct k x - ω₀ * t) *
        Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t) := by
  unfold meanPoincareUPar; rfl

/-- Cross-wave (vorticity-wave) velocity component `𝔼[u_⊥](x, t)` (`rswlu_wave_arxiv.tex`,
eq. 4.9d, line 399). -/
noncomputable def meanPoincareUPerp (f₀ H α eta0 ω₀ : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) : ℝ :=
  (eta0 * f₀ / (H * Real.sqrt (normSq2 k))) * Real.sin (dotProduct k x - ω₀ * t) *
    Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)

theorem meanPoincareUPerp_def (f₀ H α eta0 ω₀ : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) :
    meanPoincareUPerp f₀ H α eta0 ω₀ kσ k t x =
      (eta0 * f₀ / (H * Real.sqrt (normSq2 k))) * Real.sin (dotProduct k x - ω₀ * t) *
        Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t) := by
  unfold meanPoincareUPerp; rfl

/-- Orthogonal basis decomposition `𝔼[u] = 𝔼[u_∥] (k / |k|) + 𝔼[u_⊥] (k⊥ / |k|)`
(`rswlu_wave_arxiv.tex`, eq. 4.9b, line 393). -/
theorem meanPoincareVel_eq_decomp (f₀ H α eta0 ω₀ : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2)
    (hk : k ≠ 0) :
    meanPoincareVel f₀ H α eta0 ω₀ kσ k t x =
      meanPoincareUPar H α eta0 ω₀ kσ k t x • ((Real.sqrt (normSq2 k))⁻¹ • k) +
      meanPoincareUPerp f₀ H α eta0 ω₀ kσ k t x • ((Real.sqrt (normSq2 k))⁻¹ • perp2 k) := by
  have hk_pos : 0 < normSq2 k :=
    lt_of_le_of_ne (normSq2_nonneg k) (Ne.symm (mt normSq2_eq_zero.mp hk))
  have hsqrt : Real.sqrt (normSq2 k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
  refine funext fun i ↦ match i with
    | 0 => by
      simp only [meanPoincareVel, meanPoincareUPar, meanPoincareUPerp, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hsqrt]
      rw [Real.sq_sqrt (le_of_lt hk_pos)]
      ring
    | 1 => by
      simp only [meanPoincareVel, meanPoincareUPar, meanPoincareUPerp, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hsqrt]
      rw [Real.sq_sqrt (le_of_lt hk_pos)]
      ring

private lemma hasDerivAt_cos_exp_time (ω₀ r t φ : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (φ - ω₀ * s) * Real.exp (-r * s))
      ((ω₀ * Real.sin (φ - ω₀ * t) - r * Real.cos (φ - ω₀ * t)) * Real.exp (-r * t)) t := by
  have hlin1 : HasDerivAt (fun s ↦ φ - ω₀ * s) (-ω₀) t :=
    ((hasDerivAt_const t φ).fun_sub ((hasDerivAt_id t).const_mul ω₀)).congr_deriv (by ring)
  let h1_raw := (Real.hasDerivAt_cos (φ - ω₀ * t)).comp t hlin1
  have h1 : HasDerivAt (fun s ↦ Real.cos (φ - ω₀ * s)) (ω₀ * Real.sin (φ - ω₀ * t)) t :=
    h1_raw.congr_deriv (by ring)
  have hlin2 : HasDerivAt (fun s ↦ -r * s) (-r) t :=
    ((hasDerivAt_id t).const_mul (-r)).congr_deriv (by ring)
  have h2_raw : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * -r) t :=
    (Real.hasDerivAt_exp (-r * t)).comp t hlin2
  have h2 : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t :=
    h2_raw.congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma hasDerivAt_sin_exp_time (ω₀ r t φ : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (φ - ω₀ * s) * Real.exp (-r * s))
      ((-ω₀ * Real.cos (φ - ω₀ * t) - r * Real.sin (φ - ω₀ * t)) * Real.exp (-r * t)) t := by
  have hlin1 : HasDerivAt (fun s ↦ φ - ω₀ * s) (-ω₀) t :=
    ((hasDerivAt_const t φ).fun_sub ((hasDerivAt_id t).const_mul ω₀)).congr_deriv (by ring)
  let h1_raw := (Real.hasDerivAt_sin (φ - ω₀ * t)).comp t hlin1
  have h1 : HasDerivAt (fun s ↦ Real.sin (φ - ω₀ * s)) (-ω₀ * Real.cos (φ - ω₀ * t)) t :=
    h1_raw.congr_deriv (by ring)
  have hlin2 : HasDerivAt (fun s ↦ -r * s) (-r) t :=
    ((hasDerivAt_id t).const_mul (-r)).congr_deriv (by ring)
  have h2_raw : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * -r) t :=
    (Real.hasDerivAt_exp (-r * t)).comp t hlin2
  have h2 : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t :=
    h2_raw.congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma diffOp2_const_mul (a : Vec2 → Mat2) (c : ℝ) (f : Vec2 → ℝ) (x : Vec2) :
    diffOp2 a (fun y ↦ c * f y) x = c * diffOp2 a f x := by
  have hgrad : (fun y ↦ (a y).mulVec (grad2 (fun z ↦ c * f z) y)) =
      fun y ↦ c • ((a y).mulVec (grad2 f y)) := by
    ext y i
    simp only [Matrix.mulVec, grad2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      pdX_const_mul, pdY_const_mul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  rw [diffOp2_def, diffOp2_def, hgrad, div2_def, div2_def]
  have h0 : (fun y ↦ (c • (a y).mulVec (grad2 f y)) 0) =
      fun y ↦ c * ((a y).mulVec (grad2 f y)) 0 := rfl
  have h1 : (fun y ↦ (c • (a y).mulVec (grad2 f y)) 1) =
      fun y ↦ c * ((a y).mulVec (grad2 f y)) 1 := rfl
  rw [h0, h1, pdX_const_mul, pdY_const_mul]
  ring

private lemma diffOp2_const_add (a : Mat2) (f₁ f₂ : Vec2 → ℝ)
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (x : Vec2) :
    diffOp2 (fun _ ↦ a) (fun y ↦ f₁ y + f₂ y) x =
      diffOp2 (fun _ ↦ a) f₁ x + diffOp2 (fun _ ↦ a) f₂ x := by
  have hd1 : Differentiable ℝ f₁ := hf₁.differentiable two_ne_zero
  have hd2 : Differentiable ℝ f₂ := hf₂.differentiable two_ne_zero
  have hgrad : (fun y ↦ a.mulVec (grad2 (fun z ↦ f₁ z + f₂ z) y)) =
      fun y ↦ a.mulVec (grad2 f₁ y) + a.mulVec (grad2 f₂ y) := by
    ext y i
    have hpx : pdX (fun z ↦ f₁ z + f₂ z) y = pdX f₁ y + pdX f₂ y := by
      rw [pdX_def, pdX_def, pdX_def, fderiv_fun_add (hd1 y) (hd2 y)]
      simp
    have hpy : pdY (fun z ↦ f₁ z + f₂ z) y = pdY f₁ y + pdY f₂ y := by
      rw [pdY_def, pdY_def, pdY_def, fderiv_fun_add (hd1 y) (hd2 y)]
      simp
    simp only [Matrix.mulVec, grad2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      hpx, hpy, dotProduct, Fin.sum_univ_two, Pi.add_apply]
    ring
  have hdiff_grad : ∀ {f : Vec2 → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ (grad2 f) := by
    intro f hf
    rw [differentiable_pi]
    intro i
    rcases i with ⟨_ | _ | n, hi⟩
    · have h0 : (fun y ↦ grad2 f y ⟨0, hi⟩) = fun y ↦ fderiv ℝ f y ![1, 0] := by
        ext y; exact (grad2_zero f y).trans (pdX_def f y)
      rw [h0]
      exact ((hf.fderiv_right (m := 1) le_rfl).clm_apply
        (contDiff_const (c := (![1, 0] : Vec2)))).differentiable one_ne_zero
    · have h1 : (fun y ↦ grad2 f y ⟨1, hi⟩) = fun y ↦ fderiv ℝ f y ![0, 1] := by
        ext y; exact (grad2_one f y).trans (pdY_def f y)
      rw [h1]
      exact ((hf.fderiv_right (m := 1) le_rfl).clm_apply
        (contDiff_const (c := (![0, 1] : Vec2)))).differentiable one_ne_zero
    · omega
  have hdiff_mul : ∀ {f : Vec2 → ℝ}, ContDiff ℝ 2 f →
      Differentiable ℝ (fun y ↦ a.mulVec (grad2 f y)) := by
    intro f hf
    rw [differentiable_pi]
    intro i
    have hfg := hdiff_grad hf
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((differentiable_const _).mul (differentiable_pi.mp hfg 0)).add
      ((differentiable_const _).mul (differentiable_pi.mp hfg 1))
  have hm1 := hdiff_mul hf₁
  have hm2 := hdiff_mul hf₂
  rw [diffOp2_def, diffOp2_def, diffOp2_def, hgrad, div2_def, div2_def, div2_def]
  have hpx0 : pdX (fun y ↦ (a.mulVec (grad2 f₁ y) + a.mulVec (grad2 f₂ y)) 0) x =
      pdX (fun y ↦ (a.mulVec (grad2 f₁ y)) 0) x +
      pdX (fun y ↦ (a.mulVec (grad2 f₂ y)) 0) x := by
    rw [pdX_def, pdX_def, pdX_def]
    change (fderiv ℝ (fun y ↦ (a.mulVec (grad2 f₁ y)) 0 + (a.mulVec (grad2 f₂ y)) 0) x) ![1, 0] = _
    rw [fderiv_fun_add ((differentiable_pi.mp hm1 0) x) ((differentiable_pi.mp hm2 0) x)]
    simp
  have hpy1 : pdY (fun y ↦ (a.mulVec (grad2 f₁ y) + a.mulVec (grad2 f₂ y)) 1) x =
      pdY (fun y ↦ (a.mulVec (grad2 f₁ y)) 1) x +
      pdY (fun y ↦ (a.mulVec (grad2 f₂ y)) 1) x := by
    rw [pdY_def, pdY_def, pdY_def]
    change (fderiv ℝ (fun y ↦ (a.mulVec (grad2 f₁ y)) 1 + (a.mulVec (grad2 f₂ y)) 1) x) ![0, 1] = _
    rw [fderiv_fun_add ((differentiable_pi.mp hm1 1) x) ((differentiable_pi.mp hm2 1) x)]
    simp
  rw [hpx0, hpy1]
  ring

private lemma contDiff_phase (k : Vec2) (θ : ℝ) :
    ContDiff ℝ 2 (fun y : Vec2 ↦ dotProduct k y - θ) := by
  have hdot : (fun y : Vec2 ↦ dotProduct k y - θ) = fun y ↦ k 0 * y 0 + k 1 * y 1 - θ := by
    ext y
    simp [dotProduct, Fin.sum_univ_two]
  rw [hdot]
  have hy0 : ContDiff ℝ 2 (fun y : Vec2 ↦ y 0) := contDiff_pi.mp contDiff_id 0
  have hy1 : ContDiff ℝ 2 (fun y : Vec2 ↦ y 1) := contDiff_pi.mp contDiff_id 1
  exact ((contDiff_const.mul hy0).add (contDiff_const.mul hy1)).sub contDiff_const

private lemma contDiff_cos_planeWave (k : Vec2) (θ : ℝ) :
    ContDiff ℝ 2 (fun y : Vec2 ↦ Real.cos (dotProduct k y - θ)) :=
  Real.contDiff_cos.comp (contDiff_phase k θ)

private lemma contDiff_sin_planeWave (k : Vec2) (θ : ℝ) :
    ContDiff ℝ 2 (fun y : Vec2 ↦ Real.sin (dotProduct k y - θ)) :=
  Real.contDiff_sin.comp (contDiff_phase k θ)

/-- Exact classical PDE solution theorem: `(meanPoincareVel, meanPoincareEta)` solves the
ensemble-mean linearized RSW-LU system (`eqs:rswlu-linear-mean`) for all `(t, x)` whenever
`ω₀² = g H |k|² + f₀²`, `H ≠ 0`, and `k ≠ 0` (`rswlu_wave_arxiv.tex`, eqs. `eqs:mean-wave`). -/
theorem meanPoincare_solves_ensembleMeanPDE (f₀ g H α eta0 ω₀ : ℝ) (kσ k : Vec2)
    (hω₀ : ω₀ ^ 2 = g * H * normSq2 k + f₀ ^ 2) (hH : H ≠ 0) (hk : k ≠ 0) :
    IsEnsembleMeanLinearRSWLU f₀ g H (monochromaticVariance α kσ)
      (meanPoincareVel f₀ H α eta0 ω₀ kσ k) (meanPoincareEta α eta0 ω₀ kσ k) := by
  have hk_sq : normSq2 k ≠ 0 := mt normSq2_eq_zero.mp hk
  have hden : H * normSq2 k ≠ 0 := mul_ne_zero hH hk_sq
  intro t x
  set r : ℝ := (1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2
  set E : ℝ := Real.exp (-r * t)
  set φ : ℝ := dotProduct k x
  set A : ℝ := eta0 / (H * normSq2 k)
  obtain ⟨hdiff_cos, hdiff_sin⟩ := diffOp2_monochromaticVariance_cos_sin α kσ k (ω₀ * t) x
  constructor
  · have hu_t : (fun s ↦ meanPoincareVel f₀ H α eta0 ω₀ kσ k s x) =
        fun s ↦ A • ((ω₀ * (Real.cos (φ - ω₀ * s) * Real.exp (-r * s))) • k +
          (f₀ * (Real.sin (φ - ω₀ * s) * Real.exp (-r * s))) • perp2 k) := by
      ext s i
      simp only [meanPoincareVel, A, r, φ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hderiv_u : deriv (fun s ↦ meanPoincareVel f₀ H α eta0 ω₀ kσ k s x) t =
        A • (((ω₀ ^ 2 * Real.sin (φ - ω₀ * t) - r * ω₀ * Real.cos (φ - ω₀ * t)) * E) • k +
          ((-f₀ * ω₀ * Real.cos (φ - ω₀ * t) - r * f₀ * Real.sin (φ - ω₀ * t)) * E) • perp2 k) := by
      rw [hu_t]
      have hd_cos := hasDerivAt_cos_exp_time ω₀ r t φ
      have hd_sin := hasDerivAt_sin_exp_time ω₀ r t φ
      have ht1 : HasDerivAt (fun s ↦ (ω₀ * (Real.cos (φ - ω₀ * s) * Real.exp (-r * s))) • k)
          ((ω₀ * ((ω₀ * Real.sin (φ - ω₀ * t) - r * Real.cos (φ - ω₀ * t)) * E)) • k) t :=
        (hd_cos.const_mul ω₀).smul_const k
      have ht2 : HasDerivAt (fun s ↦ (f₀ * (Real.sin (φ - ω₀ * s) * Real.exp (-r * s))) • perp2 k)
          ((f₀ * ((-ω₀ * Real.cos (φ - ω₀ * t) - r * Real.sin (φ - ω₀ * t)) * E)) • perp2 k) t :=
        (hd_sin.const_mul f₀).smul_const (perp2 k)
      have hvec : HasDerivAt
          (fun s ↦ A • ((ω₀ * (Real.cos (φ - ω₀ * s) * Real.exp (-r * s))) • k +
            (f₀ * (Real.sin (φ - ω₀ * s) * Real.exp (-r * s))) • perp2 k))
          (A • ((ω₀ * ((ω₀ * Real.sin (φ - ω₀ * t) - r * Real.cos (φ - ω₀ * t)) * E)) • k +
            (f₀ * ((-ω₀ * Real.cos (φ - ω₀ * t) - r * Real.sin (φ - ω₀ * t)) * E)) • perp2 k)) t :=
        (ht1.fun_add ht2).const_smul A
      rw [hvec.deriv]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hgrad_η : grad2 (meanPoincareEta α eta0 ω₀ kσ k t) x =
        (-eta0 * E * Real.sin (φ - ω₀ * t)) • k := by
      have hη_y : meanPoincareEta α eta0 ω₀ kσ k t =
          fun y ↦ (eta0 * E) * Real.cos (dotProduct k y - ω₀ * t) := by
        ext y
        simp only [meanPoincareEta, r, E]
        ring
      refine funext fun i ↦ match i with
        | 0 => by
          simp only [grad2_zero, hη_y, pdX_const_mul, pdX_cos_planeWave, φ, Pi.smul_apply,
            smul_eq_mul]
          ring
        | 1 => by
          simp only [grad2_one, hη_y, pdY_const_mul, pdY_cos_planeWave, φ, Pi.smul_apply,
            smul_eq_mul]
          ring
    have hvdiff_u : -(1 / 2 : ℝ) • vecDiffOp2 (fun _ ↦ monochromaticVariance α kσ)
        (meanPoincareVel f₀ H α eta0 ω₀ kσ k t) x =
        A • ((r * ω₀ * Real.cos (φ - ω₀ * t) * E) • k +
          (r * f₀ * Real.sin (φ - ω₀ * t) * E) • perp2 k) := by
      refine funext fun i ↦ match i with
        | 0 => by
          have hu0 : (fun y ↦ meanPoincareVel f₀ H α eta0 ω₀ kσ k t y 0) =
              fun y ↦ (A * E * ω₀ * k 0) * Real.cos (dotProduct k y - ω₀ * t) +
                (A * E * f₀ * perp2 k 0) * Real.sin (dotProduct k y - ω₀ * t) := by
            ext y
            simp only [meanPoincareVel, A, r, E, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            ring
          rw [Pi.smul_apply, smul_eq_mul, vecDiffOp2_def]
          simp only [Matrix.cons_val_zero, hu0, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [diffOp2_const_add _ _ _
            (contDiff_const.mul (contDiff_cos_planeWave k (ω₀ * t)))
            (contDiff_const.mul (contDiff_sin_planeWave k (ω₀ * t))) x,
            diffOp2_const_mul, diffOp2_const_mul]
          have h1 := congrArg (fun z ↦ (A * E * ω₀ * k 0) * z) hdiff_cos
          have h2 := congrArg (fun z ↦ (A * E * f₀ * perp2 k 0) * z) hdiff_sin
          simp only [r, φ] at h1 h2 ⊢
          linarith [show -(1 / 2 : ℝ) * (A * E * ω₀ * k 0 *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.cos (dotProduct k y - ω₀ * t)) x +
                A * E * f₀ * perp2 k 0 *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.sin (dotProduct k y - ω₀ * t)) x) =
              (A * E * ω₀ * k 0) * (-(1 / 2 : ℝ) *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.cos (dotProduct k y - ω₀ * t)) x) +
              (A * E * f₀ * perp2 k 0) * (-(1 / 2 : ℝ) *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.sin (dotProduct k y - ω₀ * t)) x) by ring]
        | 1 => by
          have hu1 : (fun y ↦ meanPoincareVel f₀ H α eta0 ω₀ kσ k t y 1) =
              fun y ↦ (A * E * ω₀ * k 1) * Real.cos (dotProduct k y - ω₀ * t) +
                (A * E * f₀ * perp2 k 1) * Real.sin (dotProduct k y - ω₀ * t) := by
            ext y
            simp only [meanPoincareVel, A, r, E, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            ring
          rw [Pi.smul_apply, smul_eq_mul, vecDiffOp2_def]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hu1, Pi.smul_apply, Pi.add_apply,
            smul_eq_mul]
          rw [diffOp2_const_add _ _ _
            (contDiff_const.mul (contDiff_cos_planeWave k (ω₀ * t)))
            (contDiff_const.mul (contDiff_sin_planeWave k (ω₀ * t))) x,
            diffOp2_const_mul, diffOp2_const_mul]
          have h1 := congrArg (fun z ↦ (A * E * ω₀ * k 1) * z) hdiff_cos
          have h2 := congrArg (fun z ↦ (A * E * f₀ * perp2 k 1) * z) hdiff_sin
          simp only [r, φ] at h1 h2 ⊢
          linarith [show -(1 / 2 : ℝ) * (A * E * ω₀ * k 1 *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.cos (dotProduct k y - ω₀ * t)) x +
                A * E * f₀ * perp2 k 1 *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.sin (dotProduct k y - ω₀ * t)) x) =
              (A * E * ω₀ * k 1) * (-(1 / 2 : ℝ) *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.cos (dotProduct k y - ω₀ * t)) x) +
              (A * E * f₀ * perp2 k 1) * (-(1 / 2 : ℝ) *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.sin (dotProduct k y - ω₀ * t)) x) by ring]
    rw [sub_eq_add_neg, ← neg_smul, hderiv_u, hvdiff_u, hgrad_η]
    refine funext fun i ↦ match i with
      | 0 => by
        simp only [meanPoincareVel, perp2_zero, perp2_one, A, r, E, φ, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul]
        field_simp [hden]
        ring_nf
        rw [hω₀]
        ring
      | 1 => by
        simp only [meanPoincareVel, perp2_zero, perp2_one, A, r, E, φ, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul]
        field_simp [hden]
        ring_nf
        rw [hω₀]
        ring
  · have hη_t : (fun s ↦ meanPoincareEta α eta0 ω₀ kσ k s x) =
        fun s ↦ eta0 * (Real.cos (φ - ω₀ * s) * Real.exp (-r * s)) := by
      ext s
      simp only [meanPoincareEta, r, φ]
      ring
    have hderiv_η : deriv (fun s ↦ meanPoincareEta α eta0 ω₀ kσ k s x) t =
        eta0 * (ω₀ * Real.sin (φ - ω₀ * t) - r * Real.cos (φ - ω₀ * t)) * E := by
      rw [hη_t, ((hasDerivAt_cos_exp_time ω₀ r t φ).const_mul eta0).deriv]
      simp only [E]
      ring
    have hdiv_u : div2 (meanPoincareVel f₀ H α eta0 ω₀ kσ k t) x =
        -A * normSq2 k * ω₀ * Real.sin (φ - ω₀ * t) * E := by
      have hu0 : (fun y ↦ meanPoincareVel f₀ H α eta0 ω₀ kσ k t y 0) =
          fun y ↦ (A * E * ω₀ * k 0) * Real.cos (dotProduct k y - ω₀ * t) +
            (A * E * f₀ * perp2 k 0) * Real.sin (dotProduct k y - ω₀ * t) := by
        ext y
        simp only [meanPoincareVel, A, r, E, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have hu1 : (fun y ↦ meanPoincareVel f₀ H α eta0 ω₀ kσ k t y 1) =
          fun y ↦ (A * E * ω₀ * k 1) * Real.cos (dotProduct k y - ω₀ * t) +
            (A * E * f₀ * perp2 k 1) * Real.sin (dotProduct k y - ω₀ * t) := by
        ext y
        simp only [meanPoincareVel, A, r, E, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [div2_def, hu0, hu1, pdX_def, pdY_def]
      have hd0 : Differentiable ℝ
          (fun y ↦ (A * E * ω₀ * k 0) * Real.cos (dotProduct k y - ω₀ * t)) :=
        (contDiff_const.mul (contDiff_cos_planeWave k (ω₀ * t))).differentiable two_ne_zero
      have hd1 : Differentiable ℝ
          (fun y ↦ (A * E * f₀ * perp2 k 0) * Real.sin (dotProduct k y - ω₀ * t)) :=
        (contDiff_const.mul (contDiff_sin_planeWave k (ω₀ * t))).differentiable two_ne_zero
      have hd2 : Differentiable ℝ
          (fun y ↦ (A * E * ω₀ * k 1) * Real.cos (dotProduct k y - ω₀ * t)) :=
        (contDiff_const.mul (contDiff_cos_planeWave k (ω₀ * t))).differentiable two_ne_zero
      have hd3 : Differentiable ℝ
          (fun y ↦ (A * E * f₀ * perp2 k 1) * Real.sin (dotProduct k y - ω₀ * t)) :=
        (contDiff_const.mul (contDiff_sin_planeWave k (ω₀ * t))).differentiable two_ne_zero
      rw [fderiv_fun_add (hd0 x) (hd1 x), fderiv_fun_add (hd2 x) (hd3 x)]
      simp only [add_apply, ← pdX_def, ← pdY_def, pdX_const_mul, pdY_const_mul,
        pdX_cos_planeWave, pdX_sin_planeWave, pdY_cos_planeWave, pdY_sin_planeWave,
        perp2_zero, perp2_one, normSq2_def, φ]
      ring
    have hdiff_η : -(1 / 2 : ℝ) * diffOp2 (fun _ ↦ monochromaticVariance α kσ)
        (meanPoincareEta α eta0 ω₀ kσ k t) x =
        eta0 * r * Real.cos (φ - ω₀ * t) * E := by
      have hη_y : meanPoincareEta α eta0 ω₀ kσ k t =
          fun y ↦ (eta0 * E) * Real.cos (dotProduct k y - ω₀ * t) := by
        ext y
        simp only [meanPoincareEta, r, E]
        ring
      rw [hη_y, diffOp2_const_mul]
      have h1 := congrArg (fun z ↦ (eta0 * E) * z) hdiff_cos
      simp only [r, φ] at h1 ⊢
      linarith [show -(1 / 2 : ℝ) * (eta0 * E * diffOp2 (fun _ ↦ monochromaticVariance α kσ)
            (fun y ↦ Real.cos (dotProduct k y - ω₀ * t)) x) =
          (eta0 * E) * (-(1 / 2 : ℝ) * diffOp2 (fun _ ↦ monochromaticVariance α kσ)
            (fun y ↦ Real.cos (dotProduct k y - ω₀ * t)) x) by ring]
    rw [sub_eq_add_neg, ← neg_mul, hderiv_η, hdiv_u, hdiff_η]
    simp only [A, r, E, φ]
    field_simp [hden]
    ring

/-- Collinear noise (`k_σ × k = 0`) leaves mean Poincaré waves completely undamped
(`rswlu_wave_arxiv.tex`, line 372 and line 402). -/
theorem meanPoincare_collinear_undamped (f₀ H α eta0 ω₀ : ℝ) (kσ k : Vec2)
    (hcol : cross2 kσ k = 0) (t : ℝ) (x : Vec2) :
    meanPoincareEta α eta0 ω₀ kσ k t x = eta0 * Real.cos (dotProduct k x - ω₀ * t) ∧
    meanPoincareVel f₀ H α eta0 ω₀ kσ k t x =
      (eta0 / (H * normSq2 k)) •
        ((ω₀ * Real.cos (dotProduct k x - ω₀ * t)) • k +
          (f₀ * Real.sin (dotProduct k x - ω₀ * t)) • perp2 k) := by
  simp [meanPoincareEta, meanPoincareVel, hcol]

/-- Non-collinear noise (`α ≠ 0` and `k_σ × k ≠ 0`) exponentially damps mean Poincaré waves with
strictly positive damping rate `r = ½ α² (k_σ × k)² > 0` (`rswlu_wave_arxiv.tex`, line 402). -/
theorem meanPoincare_noncollinear_damped (α eta0 ω₀ : ℝ) (kσ k : Vec2)
    (hα : α ≠ 0) (hnc : cross2 kσ k ≠ 0) (t : ℝ) (x : Vec2) :
    0 < (1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 ∧
    |meanPoincareEta α eta0 ω₀ kσ k t x| ≤
      |eta0| * Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t) := by
  constructor
  · positivity
  · simp only [meanPoincareEta, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (dotProduct k x - ω₀ * t)| ≤ 1 := Real.abs_cos_le_one _
    calc
      |eta0| * |Real.cos (dotProduct k x - ω₀ * t)| *
          Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t) ≤
        |eta0| * 1 * Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t) := by
          gcongr
      _ = |eta0| * Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t) := by ring

/-! ### 6. Mean Geostrophic Mode (`eqs:steady-mean`, Section 4.1.2) -/

/-- Complex geostrophic polarization eigenvector `q̂₀ = [-i (g / f₀) ℓ, i (g / f₀) k, 1]ᵀ`
(`rswlu_wave_arxiv.tex`, eq. 4.10, line 408). -/
noncomputable def geostrophicPolarizationVec (f₀ g : ℝ) (k : Vec2) : Fin 3 → ℂ :=
  ![-Complex.I * ((g : ℂ) / (f₀ : ℂ)) * (k 1 : ℂ),
    Complex.I * ((g : ℂ) / (f₀ : ℂ)) * (k 0 : ℂ),
    1]

/-- Nullspace verification `L(ω) q̂₀ = 0` for the geostrophic polarization vector at
`ω = -(i/2) α² (k_σ × k)²` whenever `f₀ ≠ 0` (`rswlu_wave_arxiv.tex`, line 406). -/
theorem meanDispersionMatrix_mulVec_geostrophicPolarizationVec (f₀ g H α : ℝ) (kσ k : Vec2)
    (hf₀ : f₀ ≠ 0) :
    (meanDispersionMatrix f₀ g H α kσ k
        (-(Complex.I / 2) * ((α ^ 2 * cross2 kσ k ^ 2 : ℝ) : ℂ))).mulVec
      (geostrophicPolarizationVec f₀ g k) = 0 := by
  have hf₀_c : (f₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf₀
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i
  fin_cases i <;>
    simp [meanDispersionMatrix, geostrophicPolarizationVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    field_simp [hf₀_c] <;>
    ring_nf <;>
    simp only [Complex.I_sq, hI3] <;>
    ring

/-- Counterexample showing `ω = -½ |α|² (k_σ × k)²` printed on line 406 (missing factor `i`
from `eq:omega-mean`, line 371) is not a root of `det L(ω) = 0` when `α ≠ 0` and
`k_σ × k ≠ 0`. -/
theorem errata_line406_geostrophic_eigenvalue_counterexample :
    Matrix.det
      (meanDispersionMatrix 1e-4 9.81 100 1 ![1, 0] ![0, 1] (-((1 / 2 : ℝ) : ℂ))) ≠ 0 := by
  intro h
  rw [det_meanDispersionMatrix_eq_zero_iff] at h
  · rcases h with h | h | h
    · have him := congrArg Complex.im h
      simp [cross2_def] at him
    · have him := congrArg Complex.im h
      simp [cross2_def] at him
    · have him := congrArg Complex.im h
      simp [cross2_def] at him
  · norm_num [normSq2_def]

/-- Ensemble-mean geostrophic surface elevation
`𝔼[η](x, t) = f₀ η̂₀ cos(k · x) exp(-½ α² (k_σ × k)² t)` (`rswlu_wave_arxiv.tex`, eq. 4.11a). -/
noncomputable def meanGeostrophicEta (f₀ α eta0 : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) : ℝ :=
  f₀ * eta0 * Real.cos (dotProduct k x) *
    Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)

theorem meanGeostrophicEta_def (f₀ α eta0 : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) :
    meanGeostrophicEta f₀ α eta0 kσ k t x =
      f₀ * eta0 * Real.cos (dotProduct k x) *
        Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t) := by
  unfold meanGeostrophicEta; rfl

/-- Ensemble-mean geostrophic velocity
`𝔼[u](x, t) = -g η̂₀ k⊥ sin(k · x) exp(-½ α² (k_σ × k)² t)` (`rswlu_wave_arxiv.tex`, eq. 4.11b). -/
noncomputable def meanGeostrophicVel (g α eta0 : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) : Vec2 :=
  (-g * eta0 * Real.sin (dotProduct k x) *
    Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)) • perp2 k

theorem meanGeostrophicVel_def (g α eta0 : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) :
    meanGeostrophicVel g α eta0 kσ k t x =
      (-g * eta0 * Real.sin (dotProduct k x) *
        Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)) • perp2 k := by
  unfold meanGeostrophicVel; rfl

/-- Incompressibility `∇ · 𝔼[u] = 0` of the mean geostrophic mode (pure vorticity wave,
`rswlu_wave_arxiv.tex`, line 425). -/
theorem div2_meanGeostrophicVel (g α eta0 : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) :
    div2 (meanGeostrophicVel g α eta0 kσ k t) x = 0 := by
  set E := Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)
  have hu0 : (fun y ↦ meanGeostrophicVel g α eta0 kσ k t y 0) =
      fun y ↦ (-g * eta0 * E * perp2 k 0) * Real.sin (dotProduct k y - 0) := by
    ext y
    simp only [meanGeostrophicVel, E, sub_zero, Pi.smul_apply, smul_eq_mul]
    ring
  have hu1 : (fun y ↦ meanGeostrophicVel g α eta0 kσ k t y 1) =
      fun y ↦ (-g * eta0 * E * perp2 k 1) * Real.sin (dotProduct k y - 0) := by
    ext y
    simp only [meanGeostrophicVel, E, sub_zero, Pi.smul_apply, smul_eq_mul]
    ring
  rw [div2_def, hu0, hu1, pdX_const_mul, pdY_const_mul, pdX_sin_planeWave, pdY_sin_planeWave]
  simp only [perp2_zero, perp2_one, sub_zero]
  ring

/-- Exact pointwise geostrophic balance `f₀ 𝔼[u]⊥ + g ∇𝔼[η] = 0` (`rswlu_wave_arxiv.tex`,
line 425). -/
theorem meanGeostrophic_balance (f₀ g α eta0 : ℝ) (kσ k : Vec2) (t : ℝ) (x : Vec2) :
    f₀ • perp2 (meanGeostrophicVel g α eta0 kσ k t x) +
      g • grad2 (meanGeostrophicEta f₀ α eta0 kσ k t) x = 0 := by
  set E := Real.exp (-((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2) * t)
  have hη : meanGeostrophicEta f₀ α eta0 kσ k t =
      fun y ↦ (f₀ * eta0 * E) * Real.cos (dotProduct k y - 0) := by
    ext y
    simp only [meanGeostrophicEta, E, sub_zero]
    ring
  refine funext fun i ↦ match i with
    | 0 => by
      simp only [meanGeostrophicVel, grad2_zero, hη, perp2_zero, perp2_one, pdX_const_mul,
        pdX_cos_planeWave, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, E]
      simp only [sub_zero]
      ring
    | 1 => by
      simp only [meanGeostrophicVel, grad2_one, hη, perp2_zero, perp2_one, pdY_const_mul,
        pdY_cos_planeWave, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, E]
      simp only [sub_zero]
      ring

/-- Exact classical PDE solution theorem: `(meanGeostrophicVel, meanGeostrophicEta)` solves the
ensemble-mean linearized RSW-LU system (`eqs:rswlu-linear-mean`) for all `(t, x)`
(`rswlu_wave_arxiv.tex`, eqs. `eqs:steady-mean`). -/
theorem meanGeostrophic_solves_ensembleMeanPDE (f₀ g H α eta0 : ℝ) (kσ k : Vec2) :
    IsEnsembleMeanLinearRSWLU f₀ g H (monochromaticVariance α kσ)
      (meanGeostrophicVel g α eta0 kσ k) (meanGeostrophicEta f₀ α eta0 kσ k) := by
  intro t x
  set r : ℝ := (1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2
  set E : ℝ := Real.exp (-r * t)
  set φ : ℝ := dotProduct k x
  obtain ⟨hdiff_cos, hdiff_sin⟩ := diffOp2_monochromaticVariance_cos_sin α kσ k 0 x
  constructor
  · have hu_t : (fun s ↦ meanGeostrophicVel g α eta0 kσ k s x) =
        fun s ↦ (-g * eta0 * Real.sin φ * Real.exp (-r * s)) • perp2 k := rfl
    have hderiv_u : deriv (fun s ↦ meanGeostrophicVel g α eta0 kσ k s x) t =
        (r * g * eta0 * Real.sin φ * E) • perp2 k := by
      rw [hu_t]
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * E) t := by
        have hlin : HasDerivAt (fun s ↦ -r * s) (-r) t :=
          ((hasDerivAt_id t).const_mul (-r)).congr_deriv (by ring)
        have hraw : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t :=
          (Real.hasDerivAt_exp (-r * t)).comp t hlin
        exact hraw.congr_deriv (by ring)
      have hvec := (hd_exp.const_mul (-g * eta0 * Real.sin φ)).smul_const (perp2 k)
      rw [hvec.deriv]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hvdiff_u : -(1 / 2 : ℝ) • vecDiffOp2 (fun _ ↦ monochromaticVariance α kσ)
        (meanGeostrophicVel g α eta0 kσ k t) x =
        (-r * g * eta0 * Real.sin φ * E) • perp2 k := by
      refine funext fun i ↦ match i with
        | 0 => by
          have hu0 : (fun y ↦ meanGeostrophicVel g α eta0 kσ k t y 0) =
              fun y ↦ (-g * eta0 * E * perp2 k 0) * Real.sin (dotProduct k y - 0) := by
            ext y
            simp only [meanGeostrophicVel, E, r, sub_zero, Pi.smul_apply, smul_eq_mul]
            ring
          rw [Pi.smul_apply, smul_eq_mul, vecDiffOp2_def]
          simp only [Matrix.cons_val_zero, hu0, Pi.smul_apply, smul_eq_mul]
          rw [diffOp2_const_mul]
          have h2 := congrArg (fun z ↦ (-g * eta0 * E * perp2 k 0) * z) hdiff_sin
          simp only [r, φ, sub_zero] at h2 ⊢
          linarith [show -(1 / 2 : ℝ) * (-g * eta0 * E * perp2 k 0 *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.sin (dotProduct k y - 0)) x) =
              (-g * eta0 * E * perp2 k 0) * (-(1 / 2 : ℝ) *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.sin (dotProduct k y - 0)) x) by ring]
        | 1 => by
          have hu1 : (fun y ↦ meanGeostrophicVel g α eta0 kσ k t y 1) =
              fun y ↦ (-g * eta0 * E * perp2 k 1) * Real.sin (dotProduct k y - 0) := by
            ext y
            simp only [meanGeostrophicVel, E, r, sub_zero, Pi.smul_apply, smul_eq_mul]
            ring
          rw [Pi.smul_apply, smul_eq_mul, vecDiffOp2_def]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hu1, Pi.smul_apply, smul_eq_mul]
          rw [diffOp2_const_mul]
          have h2 := congrArg (fun z ↦ (-g * eta0 * E * perp2 k 1) * z) hdiff_sin
          simp only [r, φ, sub_zero] at h2 ⊢
          linarith [show -(1 / 2 : ℝ) * (-g * eta0 * E * perp2 k 1 *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.sin (dotProduct k y - 0)) x) =
              (-g * eta0 * E * perp2 k 1) * (-(1 / 2 : ℝ) *
                diffOp2 (fun _ ↦ monochromaticVariance α kσ)
                  (fun y ↦ Real.sin (dotProduct k y - 0)) x) by ring]
    have hbal := meanGeostrophic_balance f₀ g α eta0 kσ k t x
    have hsum : deriv (fun s ↦ meanGeostrophicVel g α eta0 kσ k s x) t -
        (1 / 2 : ℝ) • vecDiffOp2 (fun _ ↦ monochromaticVariance α kσ)
          (meanGeostrophicVel g α eta0 kσ k t) x = 0 := by
      rw [sub_eq_add_neg, ← neg_smul, hderiv_u, hvdiff_u]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    rw [sub_eq_add_neg] at hsum ⊢
    calc
      deriv (fun s ↦ meanGeostrophicVel g α eta0 kσ k s x) t +
          f₀ • perp2 (meanGeostrophicVel g α eta0 kσ k t x) +
          g • grad2 (meanGeostrophicEta f₀ α eta0 kσ k t) x +
          -((1 / 2 : ℝ) • vecDiffOp2 (fun _ ↦ monochromaticVariance α kσ)
            (meanGeostrophicVel g α eta0 kσ k t) x) =
        (deriv (fun s ↦ meanGeostrophicVel g α eta0 kσ k s x) t +
          -((1 / 2 : ℝ) • vecDiffOp2 (fun _ ↦ monochromaticVariance α kσ)
            (meanGeostrophicVel g α eta0 kσ k t) x)) +
        (f₀ • perp2 (meanGeostrophicVel g α eta0 kσ k t x) +
          g • grad2 (meanGeostrophicEta f₀ α eta0 kσ k t) x) := by abel
      _ = 0 := by rw [hsum, hbal, add_zero]
  · have hη_t : (fun s ↦ meanGeostrophicEta f₀ α eta0 kσ k s x) =
        fun s ↦ (f₀ * eta0 * Real.cos φ) * Real.exp (-r * s) := rfl
    have hderiv_η : deriv (fun s ↦ meanGeostrophicEta f₀ α eta0 kσ k s x) t =
        -r * f₀ * eta0 * Real.cos φ * E := by
      rw [hη_t]
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * E) t := by
        have hlin : HasDerivAt (fun s ↦ -r * s) (-r) t :=
          ((hasDerivAt_id t).const_mul (-r)).congr_deriv (by ring)
        have hraw : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t :=
          (Real.hasDerivAt_exp (-r * t)).comp t hlin
        exact hraw.congr_deriv (by ring)
      rw [(hd_exp.const_mul (f₀ * eta0 * Real.cos φ)).deriv]
      ring
    have hdiff_η : -(1 / 2 : ℝ) * diffOp2 (fun _ ↦ monochromaticVariance α kσ)
        (meanGeostrophicEta f₀ α eta0 kσ k t) x =
        r * f₀ * eta0 * Real.cos φ * E := by
      have hη_y : meanGeostrophicEta f₀ α eta0 kσ k t =
          fun y ↦ (f₀ * eta0 * E) * Real.cos (dotProduct k y - 0) := by
        ext y
        simp only [meanGeostrophicEta, E, r, sub_zero]
        ring
      rw [hη_y, diffOp2_const_mul]
      have h1 := congrArg (fun z ↦ (f₀ * eta0 * E) * z) hdiff_cos
      simp only [r, φ, sub_zero] at h1 ⊢
      linarith [show -(1 / 2 : ℝ) * (f₀ * eta0 * E * diffOp2 (fun _ ↦ monochromaticVariance α kσ)
            (fun y ↦ Real.cos (dotProduct k y - 0)) x) =
          (f₀ * eta0 * E) * (-(1 / 2 : ℝ) * diffOp2 (fun _ ↦ monochromaticVariance α kσ)
            (fun y ↦ Real.cos (dotProduct k y - 0)) x) by ring]
    rw [sub_eq_add_neg, ← neg_mul, hderiv_η, div2_meanGeostrophicVel, hdiff_η]
    ring

/-- Collinear noise (`k_σ × k = 0`) renders the mean geostrophic mode strictly steady in time
(`rswlu_wave_arxiv.tex`, line 425). -/
theorem meanGeostrophic_collinear_steady (f₀ g α eta0 : ℝ) (kσ k : Vec2)
    (hcol : cross2 kσ k = 0) (t : ℝ) (x : Vec2) :
    meanGeostrophicEta f₀ α eta0 kσ k t x = f₀ * eta0 * Real.cos (dotProduct k x) ∧
    meanGeostrophicVel g α eta0 kσ k t x = (-g * eta0 * Real.sin (dotProduct k x)) • perp2 k := by
  simp [meanGeostrophicEta, meanGeostrophicVel, hcol]

end Papers.arxiv_2304_10183
