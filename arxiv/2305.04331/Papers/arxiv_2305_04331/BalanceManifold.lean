module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, Kaushik
   Srinivasan, and James C. McWilliams, "The High-Frequency and Rare Events Barriers to Neural
   Closures of Atmospheric Dynamics", arXiv:2305.04331 (v3), https://arxiv.org/abs/2305.04331.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2305_04331.Lorenz80

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The Balance Equation Manifold and Three-Dimensional Reduced Closures of the Lorenz 1980 Model

This module formalizes the analytic Balance Equation (BE) manifold construction and the unified
three-dimensional reduced closure differential equations for the Lorenz 1980 primitive-equation
truncation studied in Mickaël D. Chekroun, Honghu Liu, Kaushik Srinivasan, and James C. McWilliams,
*The High-Frequency and Rare Events Barriers to Neural Closures of Atmospheric Dynamics*
(`arXiv:2305.04331v3`).

## Main declarations

* `Papers.arxiv_2305_04331.beHeightMap`, `Papers.arxiv_2305_04331.beHeightFDeriv`,
  `Papers.arxiv_2305_04331.contDiff_beHeightMap`,
  `Papers.arxiv_2305_04331.hasFDerivAt_beHeightMap`,
  `Papers.arxiv_2305_04331.l80RhsX_zero_eq_zero_iff_beHeightMap`,
  `Papers.arxiv_2305_04331.beHeightMap_lobeInvolution`: explicit nonlinear BE height
  parameterization `Gᵢ(y) = yᵢ - (2 c² / aᵢ) y_{next(i)} y_{prev(i)}`, its smoothness and
  explicit Fréchet derivative, its characterization as the exact `x = 0` momentum balance
  `l80RhsX p 0 y z = 0` under nonvanishing wavenumbers, and its universal equivariance under the
  two-lobe and Klein-four modal involutions.
* `Papers.arxiv_2305_04331.beLinearParam`, `Papers.arxiv_2305_04331.mulVec_beLinearParam`,
  `Papers.arxiv_2305_04331.mulVec_eq_iff_beLinearParam`: linear-algebraic BE parameterization
  `Φ(y) = M(y, G(y))⁻¹ d(y, G(y))` and exact unique solvability on the nonsingular locus
  `IsUnit (M y (G y)).det`.
* `Papers.arxiv_2305_04331.l80BEMatrix`, `Papers.arxiv_2305_04331.l80BERhs`,
  `Papers.arxiv_2305_04331.l80BEMatrix_mulVec_eq_iff_fderiv_beHeightMap`,
  `Papers.arxiv_2305_04331.l80BEManifold`,
  `Papers.arxiv_2305_04331.det_l80BEMatrix_zero_of_isModeOneSymmetric`,
  `Papers.arxiv_2305_04331.isUnit_det_l80BEMatrix_benchmarkL80Params_zero`,
  `Papers.arxiv_2305_04331.exists_open_nhds_zero_isUnit_det_l80BEMatrix`,
  `Papers.arxiv_2305_04331.l80BEManifold_lobeInvolution`: concrete `3 × 3` Lorenz 1980 BE
  tangency matrix and right-hand side characterizing `(DG(y))(ẏ(x, y)) = ż(x, y, z)`,
  open-neighborhood invertibility around `y = 0` instantiated on `benchmarkL80Params`, and global
  `lobeInvolution` equivariance of `l80BEManifold` under `L80Params.IsModeOneSymmetric`.
* `Papers.arxiv_2305_04331.closureRhs`, `Papers.arxiv_2305_04331.closureVecField`,
  `Papers.arxiv_2305_04331.beClosureVecField`, `Papers.arxiv_2305_04331.IsClosureSolution`,
  `Papers.arxiv_2305_04331.isClosureSolution_iff_hasDerivAt`,
  `Papers.arxiv_2305_04331.IsL80Solution.isClosureSolution_of_eq`,
  `Papers.arxiv_2305_04331.contDiff_closureVecField`,
  `Papers.arxiv_2305_04331.exists_maximal_closureIntegralCurve`,
  `Papers.arxiv_2305_04331.closureVecField_lobeInvolution`,
  `Papers.arxiv_2305_04331.beClosureVecField_lobeInvolution`: unified three-dimensional reduced
  closure ODE covering both the analytic BE closure and neural closures, projection consistency from
  exact Lorenz 1980 solutions, smoothness and maximal flow transfer, and two-lobe symmetry
  preservation.

## Source correspondence

* `L80_arXiv_v3.tex`, Appendix B (`\label{Sect_Appendix_BE}`):
  * Eq. (B1) (`\label{BE_z_in_y}`): `beHeightMap`, `l80RhsX_zero_eq_zero_iff_beHeightMap`,
    `beHeightMap_lobeInvolution`.
  * Eq. (B2) (`\label{Eq_phi}`): `beLinearParam`, `mulVec_eq_iff_beLinearParam`,
    `l80BEMatrix`, `l80BERhs`, `l80BEMatrix_mulVec_eq_iff_fderiv_beHeightMap`, `l80BEManifold`,
    `exists_open_nhds_zero_isUnit_det_l80BEMatrix`, `l80BEManifold_lobeInvolution`.
  * Eq. (B3) (`\label{BE_in_y}`) and Section II (`\label{Sec_sensitivity}`), Eq. (6)
    (`\label{Eq_low-passNN}`): `closureRhs`, `closureVecField`, `closureVecField_eq_be_form`,
    `beClosureVecField`, `IsClosureSolution`, `IsL80Solution.isClosureSolution_of_eq`,
    `closureVecField_lobeInvolution`, `beClosureVecField_lobeInvolution`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ContDiff

namespace Papers.arxiv_2305_04331

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private noncomputable def toLpFin3CLM : (Fin 3 → ℝ) →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap

private noncomputable def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (β := fun _ : Fin 3 ↦ ℝ) i

private lemma contDiff_toLp_fin3 {n : WithTop ℕ∞} {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {f : Fin 3 → α → ℝ} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun a ↦ (WithLp.toLp 2 (fun i ↦ f i a) : E3)) :=
  toLpFin3CLM.contDiff.comp (contDiff_pi.mpr hf)

private lemma e3_basis_decomp (w : E3) :
    w 0 • (WithLp.toLp 2 ![1, 0, 0] : E3) + w 1 • (WithLp.toLp 2 ![0, 1, 0] : E3) +
      w 2 • (WithLp.toLp 2 ![0, 0, 1] : E3) = w := by
  ext i; fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma hasDerivAt_e3_iff {f : ℝ → E3} {v : E3} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (v i) t := by
  constructor
  · intro hf i
    exact (coordCLM i).hasFDerivAt.comp_hasDerivAt t hf
  · intro hf
    let e0 : E3 := WithLp.toLp 2 ![1, 0, 0]
    let e1 : E3 := WithLp.toLp 2 ![0, 1, 0]
    let e2 : E3 := WithLp.toLp 2 ![0, 0, 1]
    have hsum : HasDerivAt (fun s ↦ f s 0 • e0 + f s 1 • e1 + f s 2 • e2)
        (v 0 • e0 + v 1 • e1 + v 2 • e2) t :=
      (((hf 0).smul_const e0).fun_add ((hf 1).smul_const e1)).fun_add ((hf 2).smul_const e2)
    have hf_eq : (fun s ↦ f s 0 • e0 + f s 1 • e1 + f s 2 • e2) = f :=
      funext fun s ↦ e3_basis_decomp (f s)
    have hv_eq : v 0 • e0 + v 1 • e1 + v 2 • e2 = v := e3_basis_decomp v
    rwa [hf_eq, hv_eq] at hsum

/-! ### 1. Explicit Balance Equation Height Parameterization -/

/-- Nonlinear Balance Equation height parameterization
`Gᵢ(y) = yᵢ - (2 c² / aᵢ) y_{next(i)} y_{prev(i)}` expressing the balanced height field `z` in
terms of the rotational streamfunction modes `y`. -/
noncomputable def beHeightMap (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ y i - (2 * c ^ 2 / a i) * y (nextMode i) * y (prevMode i)

/-- Definitional unfolding of `beHeightMap`. -/
theorem beHeightMap_def (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    beHeightMap a c y =
      WithLp.toLp 2 fun i ↦ y i - (2 * c ^ 2 / a i) * y (nextMode i) * y (prevMode i) := rfl

@[simp, grind =]
theorem beHeightMap_apply (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (y : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    beHeightMap a c y i = y i - (2 * c ^ 2 / a i) * y (nextMode i) * y (prevMode i) := rfl

@[simp, grind =]
theorem beHeightMap_zero_y (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    beHeightMap a c 0 = 0 := by
  ext i; simp

@[simp, grind =]
theorem beHeightMap_zero_c (a y : EuclideanSpace ℝ (Fin 3)) :
    beHeightMap a 0 y = y := by
  ext i; simp

/-- Smoothness (`ContDiff ℝ ⊤`) of the Balance Equation height parameterization `beHeightMap a c`.
-/
theorem contDiff_beHeightMap (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ContDiff ℝ ⊤ (beHeightMap a c) :=
  contDiff_toLp_fin3 fun i ↦
    (coordCLM i).contDiff.sub
      (((contDiff_const.mul (coordCLM (nextMode i)).contDiff)).mul
        (coordCLM (prevMode i)).contDiff)

/-- Continuous linear map giving the Fréchet derivative of `beHeightMap a c` at `y ∈ ℝ³`. -/
noncomputable def beHeightFDeriv (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      PiLp.proj (p := 2) (β := fun _ : Fin 3 ↦ ℝ) i -
        ((2 * c ^ 2 / a i) * y (prevMode i)) •
          PiLp.proj (p := 2) (β := fun _ : Fin 3 ↦ ℝ) (nextMode i) -
        ((2 * c ^ 2 / a i) * y (nextMode i)) •
          PiLp.proj (p := 2) (β := fun _ : Fin 3 ↦ ℝ) (prevMode i))

@[simp, grind =]
theorem beHeightFDeriv_apply (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    beHeightFDeriv a c y v i =
      v i - (2 * c ^ 2 / a i) * y (prevMode i) * v (nextMode i) -
        (2 * c ^ 2 / a i) * y (nextMode i) * v (prevMode i) := by
  change (v i - ((2 * c ^ 2 / a i) * y (prevMode i)) * v (nextMode i) -
    ((2 * c ^ 2 / a i) * y (nextMode i)) * v (prevMode i)) = _
  ring

@[simp, grind =]
theorem beHeightFDeriv_zero_y (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    beHeightFDeriv a c 0 v = v := by
  ext i; simp

/-- Explicit Fréchet derivative of `beHeightMap a c` at any streamfunction state `y ∈ ℝ³`. -/
theorem hasFDerivAt_beHeightMap (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (beHeightMap a c) (beHeightFDeriv a c y) y := by
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun w : E3 ↦ beHeightMap a c w i)
        ((coordCLM i).comp (beHeightFDeriv a c y)) y := by
    intro i
    have hprod :=
      ((coordCLM (nextMode i)).hasFDerivAt (x := y)).fun_mul
        ((coordCLM (prevMode i)).hasFDerivAt (x := y))
    have hsub := ((coordCLM i).hasFDerivAt (x := y)).fun_sub (hprod.const_mul (2 * c ^ 2 / a i))
    have hfn_i : (fun w : E3 ↦ coordCLM i w -
        2 * c ^ 2 / a i * (coordCLM (nextMode i) w * coordCLM (prevMode i) w)) =
        (fun w : E3 ↦ beHeightMap a c w i) := by
      funext w
      simp only [coordCLM, PiLp.proj_apply, beHeightMap_apply]
      ring
    rw [hfn_i] at hsub
    refine hsub.congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, coordCLM,
      PiLp.proj_apply, smul_eq_mul, beHeightFDeriv_apply]
    ring
  let e0 : E3 := WithLp.toLp 2 ![1, 0, 0]
  let e1 : E3 := WithLp.toLp 2 ![0, 1, 0]
  let e2 : E3 := WithLp.toLp 2 ![0, 0, 1]
  have hsum := (((hcoord 0).smul_const e0).fun_add ((hcoord 1).smul_const e1)).fun_add
    ((hcoord 2).smul_const e2)
  have hfn : (fun w : E3 ↦ beHeightMap a c w 0 • e0 + beHeightMap a c w 1 • e1 +
      beHeightMap a c w 2 • e2) = beHeightMap a c :=
    funext fun w ↦ e3_basis_decomp (beHeightMap a c w)
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext v i
  have hv := e3_basis_decomp (beHeightFDeriv a c y v)
  simpa [coordCLM, e0, e1, e2] using congrArg (fun u : E3 ↦ u i) hv

/-- Evaluation of `fderiv ℝ (beHeightMap a c) y` as `beHeightFDeriv a c y`. -/
theorem fderiv_beHeightMap (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (beHeightMap a c) y = beHeightFDeriv a c y :=
  (hasFDerivAt_beHeightMap a c y).fderiv

/-- Leading-order `x = 0` momentum balance characterization: when every modal wavenumber `p.a i`
is nonzero, the divergent velocity right-hand side `l80RhsX p 0 y z` vanishes if and only if
`z = beHeightMap p.a p.c y`. -/
theorem l80RhsX_zero_eq_zero_iff_beHeightMap {p : L80Params} (ha : ∀ i, p.a i ≠ 0)
    (y z : EuclideanSpace ℝ (Fin 3)) :
    l80RhsX p 0 y z = 0 ↔ z = beHeightMap p.a p.c y := by
  constructor
  · intro h
    ext i
    have hi : l80RhsX p 0 y z i = 0 := by simpa using congrArg (fun v : E3 ↦ v i) h
    rw [l80RhsX_apply] at hi
    simp only [PiLp.zero_apply, mul_zero, zero_mul, sub_zero, zero_add] at hi
    rw [beHeightMap_apply]
    have hmul : p.a i * (z i - (y i - 2 * p.c ^ 2 / p.a i * y (nextMode i) * y (prevMode i))) =
        0 := by
      have hdiv : p.a i * (2 * p.c ^ 2 / p.a i) = 2 * p.c ^ 2 := mul_div_cancel₀ _ (ha i)
      linear_combination -hi + y (nextMode i) * y (prevMode i) * hdiv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ha i))
  · rintro rfl
    ext i
    rw [l80RhsX_apply, beHeightMap_apply]
    simp only [PiLp.zero_apply, mul_zero, zero_mul, sub_zero, zero_add]
    have hdiv : p.a i * (2 * p.c ^ 2 / p.a i) = 2 * p.c ^ 2 := mul_div_cancel₀ _ (ha i)
    linear_combination y (nextMode i) * y (prevMode i) * hdiv

private lemma modeSign_triad_balance (m i : Fin 3) :
    (if nextMode i = m then (1 : ℝ) else -1) * (if prevMode i = m then (1 : ℝ) else -1) =
      (if i = m then (1 : ℝ) else -1) := by
  rcases fin3_cases m with rfl | rfl | rfl <;> rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one,
      prevMode_two] <;>
    norm_num

private lemma beHeightMap_modeSignInvolution (m : Fin 3) (a : E3) (c : ℝ) (y : E3) :
    beHeightMap a c (modeSignInvolution m y) = modeSignInvolution m (beHeightMap a c y) := by
  ext i
  let s : Fin 3 → ℝ := fun k ↦ if k = m then 1 else -1
  have hcoord : ∀ (v : E3) (k : Fin 3), modeSignInvolution m v k = s k * v k := fun _ _ ↦ rfl
  simp only [beHeightMap_apply, hcoord]
  have ht : s (nextMode i) * s (prevMode i) = s i := modeSign_triad_balance m i
  linear_combination -(2 * c ^ 2 / a i) * y (nextMode i) * y (prevMode i) * ht

/-- Universal `lobeInvolution` equivariance of the Balance Equation height parameterization. -/
theorem beHeightMap_lobeInvolution (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    beHeightMap a c (lobeInvolution y) = lobeInvolution (beHeightMap a c y) :=
  beHeightMap_modeSignInvolution 0 a c y

/-- Universal `modeTwoInvolution` equivariance of `beHeightMap`. -/
theorem beHeightMap_modeTwoInvolution (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    beHeightMap a c (modeTwoInvolution y) = modeTwoInvolution (beHeightMap a c y) :=
  beHeightMap_modeSignInvolution 1 a c y

/-- Universal `modeThreeInvolution` equivariance of `beHeightMap`. -/
theorem beHeightMap_modeThreeInvolution (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    beHeightMap a c (modeThreeInvolution y) = modeThreeInvolution (beHeightMap a c y) :=
  beHeightMap_modeSignInvolution 2 a c y

/-! ### 2. Linear-System Balance Equation Manifold Parameterization -/

/-- General linear-algebraic Balance Equation parameterization
`Φ(y) = [M(y, G(y))]⁻¹ d(y, G(y))` associated with a `3 × 3` state-dependent matrix family `M`,
right-hand side family `d`, and height map `G`. -/
noncomputable def beLinearParam
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((M y (G y))⁻¹.mulVec (d y (G y)))

/-- Definitional unfolding of `beLinearParam`. -/
theorem beLinearParam_def
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    beLinearParam M d G y = WithLp.toLp 2 ((M y (G y))⁻¹.mulVec (d y (G y))) := rfl

@[simp, grind =]
theorem beLinearParam_apply
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    beLinearParam M d G y i = ((M y (G y))⁻¹.mulVec (d y (G y))) i := rfl

/-- Whenever `M y (G y)` has invertible determinant, `beLinearParam M d G y` solves the linear
balance system `M(y, G(y)) Φ(y) = d(y, G(y))`. -/
theorem mulVec_beLinearParam
    {M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 3)} (hM : IsUnit (M y (G y)).det) :
    (M y (G y)).mulVec (fun i ↦ beLinearParam M d G y i) = d y (G y) := by
  change (M y (G y)).mulVec ((M y (G y))⁻¹.mulVec (d y (G y))) = d y (G y)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

/-- Unique solvability of the linear BE system: whenever `IsUnit (M y (G y)).det`, a vector
`v : Fin 3 → ℝ` satisfies `(M y (G y)).mulVec v = d y (G y)` if and only if
`WithLp.toLp 2 v = beLinearParam M d G y`. -/
theorem mulVec_eq_iff_beLinearParam
    {M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 3)} (hM : IsUnit (M y (G y)).det) (v : Fin 3 → ℝ) :
    (M y (G y)).mulVec v = d y (G y) ↔ WithLp.toLp 2 v = beLinearParam M d G y := by
  constructor
  · intro hv
    ext i
    rw [beLinearParam_apply, ← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM,
      Matrix.one_mulVec]
  · intro hv
    have hv' : v = fun i ↦ beLinearParam M d G y i := funext fun i ↦
      congrArg (fun w : E3 ↦ w i) hv
    rw [hv', mulVec_beLinearParam d hM]

/-- Jacobian matrix of `beHeightMap a c` at `y` in the standard modal coordinates on `Fin 3`. -/
noncomputable def beHeightJacMatrix (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i m ↦
    if m = i then 1
    else if m = nextMode i then -(2 * c ^ 2 / a i) * y (prevMode i)
    else -(2 * c ^ 2 / a i) * y (nextMode i)

/-- Matrix of the `x`-linear part of the divided rotational vector field `l80VecY p x y`. -/
noncomputable def l80YLinMatrix (p : L80Params) (y : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun m n ↦
    if n = m then -1
    else if n = nextMode m then -(p.a m)⁻¹ * p.a (prevMode m) * p.b (prevMode m) * y (prevMode m)
    else -(p.a m)⁻¹ * p.a (nextMode m) * p.b (nextMode m) * y (nextMode m)

/-- Matrix of the `x`-linear part of the height vector field `l80VecZ p x y z`. -/
noncomputable def l80ZLinMatrix (p : L80Params) (z : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i n ↦
    if n = i then p.g0 * p.a i
    else if n = nextMode i then -p.b (prevMode i) * (z (prevMode i) - p.h (prevMode i))
    else -p.b (nextMode i) * (z (nextMode i) - p.h (nextMode i))

/-- Concrete `3 × 3` Lorenz 1980 Balance Equation matrix `M(y, z)` representing the linear
operator `x ↦ l80VecZ_lin(x, z) - DG(y)(l80VecY_lin(x, y))`. -/
noncomputable def l80BEMatrix (p : L80Params) (y z : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  l80ZLinMatrix p z - beHeightJacMatrix p.a p.c y * l80YLinMatrix p y

/-- Concrete right-hand side vector `d(y, z) = DG(y)(l80VecY(0, y)) - l80VecZ(0, y, z)` of the
Lorenz 1980 Balance Equation linear system. -/
noncomputable def l80BERhs (p : L80Params) (y z : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun i ↦ beHeightFDeriv p.a p.c y (l80VecY p 0 y) i - l80VecZ p 0 y z i

/-- Definitional unfolding of `l80BEMatrix`. -/
theorem l80BEMatrix_def (p : L80Params) (y z : EuclideanSpace ℝ (Fin 3)) :
    l80BEMatrix p y z = l80ZLinMatrix p z - beHeightJacMatrix p.a p.c y * l80YLinMatrix p y := rfl

/-- Definitional unfolding of `l80BERhs`. -/
theorem l80BERhs_def (p : L80Params) (y z : EuclideanSpace ℝ (Fin 3)) :
    l80BERhs p y z = fun i ↦ beHeightFDeriv p.a p.c y (l80VecY p 0 y) i - l80VecZ p 0 y z i := rfl

@[simp, grind =]
theorem l80BERhs_apply (p : L80Params) (y z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    l80BERhs p y z i = beHeightFDeriv p.a p.c y (l80VecY p 0 y) i - l80VecZ p 0 y z i := rfl

private lemma beHeightJacMatrix_mulVec (a : E3) (c : ℝ) (y v : E3) (i : Fin 3) :
    ((beHeightJacMatrix a c y).mulVec (fun m ↦ v m)) i = beHeightFDeriv a c y v i := by
  rw [beHeightFDeriv_apply]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, beHeightJacMatrix, Matrix.of_apply,
      nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one, prevMode_two] <;>
    norm_num <;>
    ring

private lemma l80VecY_decomp {p : L80Params} (ha : ∀ i, p.a i ≠ 0) (x y : E3) :
    l80VecY p x y =
      l80VecY p 0 y + WithLp.toLp 2 ((l80YLinMatrix p y).mulVec (fun n ↦ x n)) := by
  ext m
  rw [PiLp.add_apply, l80VecY_apply, l80VecY_apply, l80RhsY_apply, l80RhsY_apply]
  change (p.a m)⁻¹ * _ = (p.a m)⁻¹ * _ + ((l80YLinMatrix p y).mulVec (fun n ↦ x n)) m
  rcases fin3_cases m with rfl | rfl | rfl
  · have ham : (p.a 0)⁻¹ * p.a 0 = 1 := inv_mul_cancel₀ (ha 0)
    simp only [PiLp.zero_apply, mul_zero, zero_mul, sub_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, l80YLinMatrix, Matrix.of_apply, nextMode_zero, prevMode_zero]
    norm_num; linear_combination -(x 0) * ham
  · have ham : (p.a 1)⁻¹ * p.a 1 = 1 := inv_mul_cancel₀ (ha 1)
    simp only [PiLp.zero_apply, mul_zero, zero_mul, sub_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, l80YLinMatrix, Matrix.of_apply, nextMode_one, prevMode_one]
    norm_num; linear_combination -(x 1) * ham
  · have ham : (p.a 2)⁻¹ * p.a 2 = 1 := inv_mul_cancel₀ (ha 2)
    simp only [PiLp.zero_apply, mul_zero, zero_mul, sub_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, l80YLinMatrix, Matrix.of_apply, nextMode_two, prevMode_two]
    norm_num; linear_combination -(x 2) * ham

private lemma l80VecZ_decomp (p : L80Params) (x y z : E3) (i : Fin 3) :
    l80VecZ p x y z i = l80VecZ p 0 y z i + ((l80ZLinMatrix p z).mulVec (fun n ↦ x n)) i := by
  rw [l80VecZ_apply, l80VecZ_apply, l80RhsZ_apply, l80RhsZ_apply]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [PiLp.zero_apply, mul_zero, zero_mul, sub_zero, zero_add,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, l80ZLinMatrix, Matrix.of_apply,
      nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one, prevMode_two] <;>
    norm_num <;>
    ring

/-- Tangency characterization of the concrete Lorenz 1980 Balance Equation linear system: when
every modal wavenumber `p.a i` is nonzero, `x` solves `(l80BEMatrix p y z) x = l80BERhs p y z`
if and only if the height-graph tangency relation
`(fderiv ℝ (beHeightMap p.a p.c) y) (l80VecY p x y) = l80VecZ p x y z` holds. -/
theorem l80BEMatrix_mulVec_eq_iff_fderiv_beHeightMap {p : L80Params} (ha : ∀ i, p.a i ≠ 0)
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    (l80BEMatrix p y z).mulVec (fun i ↦ x i) = l80BERhs p y z ↔
      (fderiv ℝ (beHeightMap p.a p.c) y) (l80VecY p x y) = l80VecZ p x y z := by
  rw [fderiv_beHeightMap]
  let vx : E3 := WithLp.toLp 2 ((l80YLinMatrix p y).mulVec (fun n ↦ x n))
  have hy_lin : ∀ i,
      ((beHeightJacMatrix p.a p.c y * l80YLinMatrix p y).mulVec (fun n ↦ x n)) i =
        beHeightFDeriv p.a p.c y (l80VecY p x y) i -
          beHeightFDeriv p.a p.c y (l80VecY p 0 y) i := by
    intro i
    rw [← Matrix.mulVec_mulVec]
    have hjac := beHeightJacMatrix_mulVec p.a p.c y vx i
    have hvy : beHeightFDeriv p.a p.c y (l80VecY p x y) =
        beHeightFDeriv p.a p.c y (l80VecY p 0 y) + beHeightFDeriv p.a p.c y vx := by
      rw [← map_add, ← l80VecY_decomp ha x y]
    simpa [vx, hvy] using hjac
  constructor
  · intro hmul
    ext i
    have hi := congrFun hmul i
    rw [l80BEMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, hy_lin i, l80BERhs_apply] at hi
    have hz := l80VecZ_decomp p x y z i
    linarith
  · intro htan
    funext i
    have hi : beHeightFDeriv p.a p.c y (l80VecY p x y) i = l80VecZ p x y z i :=
      congrArg (fun w : E3 ↦ w i) htan
    rw [l80BEMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, hy_lin i, l80BERhs_apply]
    have hz := l80VecZ_decomp p x y z i
    linarith

/-- Concrete Lorenz 1980 Balance Equation manifold parameterization `Φ(y) = x_BE(y)` obtained by
solving `l80BEMatrix p y (beHeightMap p.a p.c y) x = l80BERhs p y (beHeightMap p.a p.c y)`. -/
noncomputable def l80BEManifold (p : L80Params) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  beLinearParam (l80BEMatrix p) (l80BERhs p) (beHeightMap p.a p.c) y

/-- Definitional unfolding of `l80BEManifold`. -/
theorem l80BEManifold_def (p : L80Params) (y : EuclideanSpace ℝ (Fin 3)) :
    l80BEManifold p y = beLinearParam (l80BEMatrix p) (l80BERhs p) (beHeightMap p.a p.c) y := rfl

/-- Exact determinant formula for `l80BEMatrix p 0 0` under `p.IsModeOneSymmetric`. -/
theorem det_l80BEMatrix_zero_of_isModeOneSymmetric {p : L80Params} (hp : p.IsModeOneSymmetric) :
    (l80BEMatrix p 0 0).det =
      (p.g0 * p.a 0 + 1) * ((p.g0 * p.a 1 + 1) * (p.g0 * p.a 2 + 1) - (p.b 0 * p.h 0) ^ 2) := by
  rcases (L80Params.isModeOneSymmetric_iff p).mp hp with ⟨hh1, hh2, -, -⟩
  have hjac0 : beHeightJacMatrix p.a p.c 0 = 1 := by
    ext i m
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases m with rfl | rfl | rfl <;>
      simp [beHeightJacMatrix]
  have hylin0 : l80YLinMatrix p 0 = -1 := by
    ext m n
    rcases fin3_cases m with rfl | rfl | rfl <;> rcases fin3_cases n with rfl | rfl | rfl <;>
      simp [l80YLinMatrix]
  rw [l80BEMatrix_def, hjac0, hylin0, Matrix.one_mul, sub_neg_eq_add, Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne', Fin.isValue, ne_eq,
    not_false_eq_true, zero_ne_one, one_ne_zero, add_zero, l80ZLinMatrix,
    Matrix.of_apply, nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one,
    prevMode_two, PiLp.zero_apply, zero_sub, hh1, hh2, neg_zero, mul_zero, mul_neg]
  norm_num
  ring

/-- Strict positivity of `(l80BEMatrix p 0 (beHeightMap p.a p.c 0)).det` whenever
`p.HasPosWavenumbers`, `p.IsModeOneSymmetric`, `0 ≤ p.g0`, and `p.b 0 * p.h 0 = 0` (covering both
flat orography `p.h = 0` and `p.b 0 = 0` as in `benchmarkL80Params`). -/
theorem det_l80BEMatrix_zero_pos {p : L80Params} (ha : p.HasPosWavenumbers)
    (hp : p.IsModeOneSymmetric) (hg : 0 ≤ p.g0) (hbh : p.b 0 * p.h 0 = 0) :
    0 < (l80BEMatrix p 0 (beHeightMap p.a p.c 0)).det := by
  rw [beHeightMap_zero_y, det_l80BEMatrix_zero_of_isModeOneSymmetric hp, hbh]
  have h0 : 0 < p.g0 * p.a 0 + 1 := by
    linarith [mul_nonneg hg ((L80Params.hasPosWavenumbers_iff p).mp ha 0).le]
  have h1 : 0 < p.g0 * p.a 1 + 1 := by
    linarith [mul_nonneg hg ((L80Params.hasPosWavenumbers_iff p).mp ha 1).le]
  have h2 : 0 < p.g0 * p.a 2 + 1 := by
    linarith [mul_nonneg hg ((L80Params.hasPosWavenumbers_iff p).mp ha 2).le]
  have hsq : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hsq, sub_zero]
  positivity

/-- Non-vacuous invertibility of the Lorenz 1980 BE matrix at the origin for
`benchmarkL80Params`. -/
theorem isUnit_det_l80BEMatrix_benchmarkL80Params_zero :
    IsUnit (l80BEMatrix benchmarkL80Params 0
      (beHeightMap benchmarkL80Params.a benchmarkL80Params.c 0)).det := by
  refine isUnit_iff_ne_zero.mpr (det_l80BEMatrix_zero_pos hasPosWavenumbers_benchmarkL80Params
    isModeOneSymmetric_benchmarkL80Params g0_pos_benchmarkL80Params.le ?_).ne'
  rw [benchmarkL80Params_b]
  simp

private lemma continuous_l80BEMatrix_entry (p : L80Params) (i j : Fin 3) :
    Continuous (fun y : E3 ↦ l80BEMatrix p y (beHeightMap p.a p.c y) i j) := by
  have hG : Continuous (beHeightMap p.a p.c) := (contDiff_beHeightMap p.a p.c).continuous
  have hZ : ∀ r s, Continuous (fun y : E3 ↦ l80ZLinMatrix p (beHeightMap p.a p.c y) r s) := by
    intro r s
    dsimp only [l80ZLinMatrix, Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (((coordCLM (prevMode r)).continuous.comp hG).sub
        continuous_const)
    · exact continuous_const.mul (((coordCLM (nextMode r)).continuous.comp hG).sub
        continuous_const)
  have hJ : ∀ r s, Continuous (fun y : E3 ↦ beHeightJacMatrix p.a p.c y r s) := by
    intro r s
    dsimp only [beHeightJacMatrix, Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (coordCLM (prevMode r)).continuous
    · exact continuous_const.mul (coordCLM (nextMode r)).continuous
  have hY : ∀ r s, Continuous (fun y : E3 ↦ l80YLinMatrix p y r s) := by
    intro r s
    dsimp only [l80YLinMatrix, Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (coordCLM (prevMode r)).continuous
    · exact continuous_const.mul (coordCLM (nextMode r)).continuous
  have hprod : Continuous (fun y : E3 ↦
      (beHeightJacMatrix p.a p.c y * l80YLinMatrix p y) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    exact (((hJ i 0).mul (hY 0 j)).add ((hJ i 1).mul (hY 1 j))).add ((hJ i 2).mul (hY 2 j))
  exact (hZ i j).sub hprod

private lemma continuous_det_l80BEMatrix (p : L80Params) :
    Continuous (fun y : E3 ↦ (l80BEMatrix p y (beHeightMap p.a p.c y)).det) := by
  have he := continuous_l80BEMatrix_entry p
  have hfn : (fun y : E3 ↦ (l80BEMatrix p y (beHeightMap p.a p.c y)).det) = fun y ↦
      l80BEMatrix p y (beHeightMap p.a p.c y) 0 0 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 1 1 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 2 2 -
        l80BEMatrix p y (beHeightMap p.a p.c y) 0 0 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 1 2 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 2 1 -
        l80BEMatrix p y (beHeightMap p.a p.c y) 0 1 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 1 0 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 2 2 +
        l80BEMatrix p y (beHeightMap p.a p.c y) 0 1 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 1 2 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 2 0 +
        l80BEMatrix p y (beHeightMap p.a p.c y) 0 2 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 1 0 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 2 1 -
        l80BEMatrix p y (beHeightMap p.a p.c y) 0 2 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 1 1 *
          l80BEMatrix p y (beHeightMap p.a p.c y) 2 0 :=
    funext fun y ↦ Matrix.det_fin_three (l80BEMatrix p y (beHeightMap p.a p.c y))
  rw [hfn]
  exact (((((((he 0 0).mul (he 1 1)).mul (he 2 2)).sub
    (((he 0 0).mul (he 1 2)).mul (he 2 1))).sub
    (((he 0 1).mul (he 1 0)).mul (he 2 2))).add
    (((he 0 1).mul (he 1 2)).mul (he 2 0))).add
    (((he 0 2).mul (he 1 0)).mul (he 2 1))).sub
    (((he 0 2).mul (he 1 1)).mul (he 2 0))

/-- Whenever `l80BEMatrix p 0 (beHeightMap p.a p.c 0)` is invertible, there exists an open
neighborhood `U` of `0` in `ℝ³` throughout which `l80BEMatrix p y (beHeightMap p.a p.c y)` has
invertible determinant. -/
theorem exists_open_nhds_zero_isUnit_det_l80BEMatrix {p : L80Params}
    (h0 : IsUnit (l80BEMatrix p 0 (beHeightMap p.a p.c 0)).det) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∧
        ∀ y ∈ U, IsUnit (l80BEMatrix p y (beHeightMap p.a p.c y)).det := by
  refine ⟨{y | (l80BEMatrix p y (beHeightMap p.a p.c y)).det ≠ 0},
    isOpen_ne.preimage (continuous_det_l80BEMatrix p), isUnit_iff_ne_zero.mp h0,
    fun y hy ↦ isUnit_iff_ne_zero.mpr hy⟩

/-- Concrete open-neighborhood invertibility around `y = 0` for `benchmarkL80Params`. -/
theorem exists_open_nhds_zero_isUnit_det_benchmarkL80Params :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∧
        ∀ y ∈ U, IsUnit (l80BEMatrix benchmarkL80Params y
          (beHeightMap benchmarkL80Params.a benchmarkL80Params.c y)).det :=
  exists_open_nhds_zero_isUnit_det_l80BEMatrix isUnit_det_l80BEMatrix_benchmarkL80Params_zero

private def lobeDiagMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1, -1]

private lemma lobeDiagMatrix_mul_self : lobeDiagMatrix * lobeDiagMatrix = 1 := by
  rw [lobeDiagMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma det_lobeDiagMatrix : lobeDiagMatrix.det = 1 := by
  rw [lobeDiagMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

private lemma inv_conj_lobeDiagMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (lobeDiagMatrix * A * lobeDiagMatrix)⁻¹ = lobeDiagMatrix * A⁻¹ * lobeDiagMatrix := by
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    calc
      (lobeDiagMatrix * A * lobeDiagMatrix) * (lobeDiagMatrix * A⁻¹ * lobeDiagMatrix)
          = lobeDiagMatrix * (A * (lobeDiagMatrix * lobeDiagMatrix) * A⁻¹) * lobeDiagMatrix := by
            simp only [Matrix.mul_assoc]
      _ = lobeDiagMatrix * 1 * lobeDiagMatrix := by
            rw [lobeDiagMatrix_mul_self, Matrix.mul_one, Matrix.mul_nonsing_inv A hA]
      _ = 1 := by rw [Matrix.mul_one, lobeDiagMatrix_mul_self]
  · have hconj : ¬ IsUnit (lobeDiagMatrix * A * lobeDiagMatrix).det := by
      have hdet : (lobeDiagMatrix * A * lobeDiagMatrix).det = A.det := by
        rw [Matrix.det_mul, Matrix.det_mul, det_lobeDiagMatrix]; ring
      rwa [hdet]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hconj, Matrix.nonsing_inv_apply_not_isUnit A hA,
      Matrix.mul_zero, Matrix.zero_mul]

private lemma toLp_lobeDiagMatrix_mulVec (v : Fin 3 → ℝ) :
    (WithLp.toLp 2 (lobeDiagMatrix.mulVec v) : E3) = lobeInvolution (WithLp.toLp 2 v) := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [lobeDiagMatrix, Matrix.mulVec_diagonal]

private lemma l80BEMatrix_lobeInvolution {p : L80Params} (hp : p.IsModeOneSymmetric)
    (y z : E3) :
    l80BEMatrix p (lobeInvolution y) (lobeInvolution z) =
      lobeDiagMatrix * l80BEMatrix p y z * lobeDiagMatrix := by
  rcases (L80Params.isModeOneSymmetric_iff p).mp hp with ⟨hh1, hh2, -, -⟩
  have hZ : l80ZLinMatrix p (lobeInvolution z) =
      lobeDiagMatrix * l80ZLinMatrix p z * lobeDiagMatrix := by
    ext i n
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases n with rfl | rfl | rfl <;>
      simp only [lobeDiagMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, l80ZLinMatrix,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one, prevMode_two,
        lobeInvolution_apply_zero, lobeInvolution_apply_one, lobeInvolution_apply_two, hh1, hh2] <;>
      norm_num
  have hJ : beHeightJacMatrix p.a p.c (lobeInvolution y) =
      lobeDiagMatrix * beHeightJacMatrix p.a p.c y * lobeDiagMatrix := by
    ext i m
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases m with rfl | rfl | rfl <;>
      simp only [lobeDiagMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, beHeightJacMatrix,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one, prevMode_two,
        lobeInvolution_apply_zero, lobeInvolution_apply_one, lobeInvolution_apply_two] <;>
      norm_num
  have hY : l80YLinMatrix p (lobeInvolution y) =
      lobeDiagMatrix * l80YLinMatrix p y * lobeDiagMatrix := by
    ext m n
    rcases fin3_cases m with rfl | rfl | rfl <;> rcases fin3_cases n with rfl | rfl | rfl <;>
      simp only [lobeDiagMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, l80YLinMatrix,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        nextMode_zero, nextMode_one, nextMode_two, prevMode_zero, prevMode_one, prevMode_two,
        lobeInvolution_apply_zero, lobeInvolution_apply_one, lobeInvolution_apply_two] <;>
      norm_num
  rw [l80BEMatrix_def, hZ, hJ, hY]
  have hprod : (lobeDiagMatrix * beHeightJacMatrix p.a p.c y * lobeDiagMatrix) *
      (lobeDiagMatrix * l80YLinMatrix p y * lobeDiagMatrix) =
      lobeDiagMatrix * (beHeightJacMatrix p.a p.c y * l80YLinMatrix p y) * lobeDiagMatrix := by
    calc
      (lobeDiagMatrix * beHeightJacMatrix p.a p.c y * lobeDiagMatrix) *
          (lobeDiagMatrix * l80YLinMatrix p y * lobeDiagMatrix)
          = lobeDiagMatrix * (beHeightJacMatrix p.a p.c y *
              (lobeDiagMatrix * lobeDiagMatrix) * l80YLinMatrix p y) * lobeDiagMatrix := by
            simp only [Matrix.mul_assoc]
      _ = lobeDiagMatrix * (beHeightJacMatrix p.a p.c y * l80YLinMatrix p y) * lobeDiagMatrix := by
            rw [lobeDiagMatrix_mul_self, Matrix.mul_one]
  rw [hprod, ← Matrix.sub_mul, ← Matrix.mul_sub, ← l80BEMatrix_def]

private lemma l80BERhs_lobeInvolution {p : L80Params} (hp : p.IsModeOneSymmetric) (y z : E3) :
    l80BERhs p (lobeInvolution y) (lobeInvolution z) =
      lobeDiagMatrix.mulVec (l80BERhs p y z) := by
  have hvy : l80VecY p 0 (lobeInvolution y) = lobeInvolution (l80VecY p 0 y) := by
    have hrhs := l80RhsY_lobeInvolution p 0 y
    rw [map_zero] at hrhs
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [l80VecY_apply, lobeInvolution_apply_zero, l80VecY_apply]
      have h0 := congrArg (fun v : E3 ↦ v 0) hrhs
      rw [lobeInvolution_apply_zero] at h0
      rw [h0]
    · rw [l80VecY_apply, lobeInvolution_apply_one, l80VecY_apply]
      have h1 := congrArg (fun v : E3 ↦ v 1) hrhs
      rw [lobeInvolution_apply_one] at h1
      rw [h1]; ring
    · rw [l80VecY_apply, lobeInvolution_apply_two, l80VecY_apply]
      have h2 := congrArg (fun v : E3 ↦ v 2) hrhs
      rw [lobeInvolution_apply_two] at h2
      rw [h2]; ring
  have hvz : l80VecZ p 0 (lobeInvolution y) (lobeInvolution z) =
      lobeInvolution (l80VecZ p 0 y z) := by
    rw [l80VecZ_def, l80VecZ_def]
    have hrhs := l80RhsZ_lobeInvolution hp 0 y z
    rwa [map_zero] at hrhs
  have hfderiv : ∀ v : E3,
      beHeightFDeriv p.a p.c (lobeInvolution y) (lobeInvolution v) =
        lobeInvolution (beHeightFDeriv p.a p.c y v) := by
    intro v
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [beHeightFDeriv_apply, nextMode_zero, nextMode_one, nextMode_two,
        prevMode_zero, prevMode_one, prevMode_two, lobeInvolution_apply_zero,
        lobeInvolution_apply_one, lobeInvolution_apply_two] <;>
      ring
  funext i
  rw [l80BERhs_apply, hvy, hfderiv, hvz]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [lobeDiagMatrix, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, l80BERhs_apply, lobeInvolution_apply_zero, lobeInvolution_apply_one,
      lobeInvolution_apply_two] <;>
    ring

/-- Global two-lobe equivariance of `l80BEManifold p` whenever `p.IsModeOneSymmetric`. -/
theorem l80BEManifold_lobeInvolution {p : L80Params} (hp : p.IsModeOneSymmetric)
    (y : EuclideanSpace ℝ (Fin 3)) :
    l80BEManifold p (lobeInvolution y) = lobeInvolution (l80BEManifold p y) := by
  rw [l80BEManifold_def, l80BEManifold_def, beLinearParam_def, beLinearParam_def,
    beHeightMap_lobeInvolution, l80BEMatrix_lobeInvolution hp, l80BERhs_lobeInvolution hp,
    inv_conj_lobeDiagMatrix, Matrix.mulVec_mulVec]
  have hcancel : (lobeDiagMatrix * (l80BEMatrix p y (beHeightMap p.a p.c y))⁻¹ * lobeDiagMatrix) *
      lobeDiagMatrix = lobeDiagMatrix * (l80BEMatrix p y (beHeightMap p.a p.c y))⁻¹ := by
    rw [Matrix.mul_assoc, lobeDiagMatrix_mul_self, Matrix.mul_one]
  rw [hcancel, ← Matrix.mulVec_mulVec, toLp_lobeDiagMatrix_mulVec]

/-! ### 3. Unified Three-Dimensional Reduced Closure ODE -/

/-- Unweighted right-hand side `l80RhsY p (Φ y) y` of the three-dimensional reduced closure ODE
`aᵢ dyᵢ/dt = closureRhsᵢ(y)` obtained by substituting `x = Φ(y)` into the rotational equation. -/
noncomputable def closureRhs (p : L80Params)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  l80RhsY p (Φ y) y

/-- Definitional unfolding of `closureRhs`. -/
theorem closureRhs_def (p : L80Params) (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    closureRhs p Φ y = l80RhsY p (Φ y) y := rfl

@[simp, grind =]
theorem closureRhs_apply (p : L80Params) (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    closureRhs p Φ y i =
      -p.a (prevMode i) * p.b (prevMode i) * Φ y (nextMode i) * y (prevMode i) -
        p.a (nextMode i) * p.b (nextMode i) * y (nextMode i) * Φ y (prevMode i) +
        p.c * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i) -
        p.a i * Φ y i -
        p.nu0 * (p.a i) ^ 2 * y i :=
  l80RhsY_apply p (Φ y) y i

/-- Divided three-dimensional autonomous closure vector field `l80VecY p (Φ y) y` on `ℝ³`. -/
noncomputable def closureVecField (p : L80Params)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  l80VecY p (Φ y) y

/-- Definitional unfolding of `closureVecField`. -/
theorem closureVecField_def (p : L80Params)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    closureVecField p Φ y = l80VecY p (Φ y) y := rfl

@[simp, grind =]
theorem closureVecField_apply (p : L80Params)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    closureVecField p Φ y i = (p.a i)⁻¹ * closureRhs p Φ y i :=
  l80VecY_apply p (Φ y) y i

/-- Expanded coordinate form of `closureVecField p Φ y i` matching the divided three-dimensional
Balance Equation closure when `∀ i, p.a i ≠ 0`. -/
theorem closureVecField_eq_be_form {p : L80Params} (ha : ∀ i, p.a i ≠ 0)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    closureVecField p Φ y i =
      -(p.a i)⁻¹ * p.a (prevMode i) * p.b (prevMode i) * Φ y (nextMode i) * y (prevMode i) -
        (p.a i)⁻¹ * p.a (nextMode i) * p.b (nextMode i) * y (nextMode i) * Φ y (prevMode i) +
        p.c * (p.a i)⁻¹ * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i) -
        Φ y i - p.nu0 * p.a i * y i := by
  rw [closureVecField_apply, closureRhs_apply]
  have hai : (p.a i)⁻¹ * p.a i = 1 := inv_mul_cancel₀ (ha i)
  linear_combination (-Φ y i - p.nu0 * p.a i * y i) * hai

/-- Analytic Balance Equation three-dimensional closure vector field driven by `l80BEManifold p`. -/
noncomputable def beClosureVecField (p : L80Params) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  closureVecField p (l80BEManifold p)

/-- Definitional unfolding of `beClosureVecField`. -/
theorem beClosureVecField_def (p : L80Params) :
    beClosureVecField p = closureVecField p (l80BEManifold p) := rfl

@[simp, grind =]
theorem beClosureVecField_apply (p : L80Params) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    beClosureVecField p y i = closureVecField p (l80BEManifold p) y i := rfl

/-- Global differentiable solution `y : ℝ → ℝ³` of the unweighted three-dimensional reduced closure
ODE `aᵢ dyᵢ/dt = closureRhsᵢ(y)`. -/
def IsClosureSolution (p : L80Params) (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Differentiable ℝ y ∧ ∀ t i, p.a i * deriv (fun s ↦ y s i) t = closureRhs p Φ (y t) i

/-- Definitional unfolding of `IsClosureSolution`. -/
theorem isClosureSolution_def (p : L80Params)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsClosureSolution p Φ y =
      (Differentiable ℝ y ∧ ∀ t i, p.a i * deriv (fun s ↦ y s i) t = closureRhs p Φ (y t) i) := rfl

@[simp, grind =]
theorem isClosureSolution_iff (p : L80Params)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsClosureSolution p Φ y ↔
      Differentiable ℝ y ∧ ∀ t i, p.a i * deriv (fun s ↦ y s i) t = closureRhs p Φ (y t) i :=
  Iff.rfl

/-- When every modal wavenumber `p.a i` is nonzero, `y` solves `IsClosureSolution p Φ y` if and
only if `y` is everywhere an integral curve of `closureVecField p Φ`. -/
theorem isClosureSolution_iff_hasDerivAt {p : L80Params} (ha : ∀ i, p.a i ≠ 0)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsClosureSolution p Φ y ↔ ∀ t, HasDerivAt y (closureVecField p Φ (y t)) t := by
  constructor
  · rintro ⟨hdy, hry⟩ t
    refine hasDerivAt_e3_iff.mpr fun i ↦ ?_
    have hdi : HasDerivAt (fun s ↦ y s i) (deriv (fun s ↦ y s i) t) t :=
      ((coordCLM i).differentiableAt.comp t (hdy t)).hasDerivAt
    have hval : deriv (fun s ↦ y s i) t = closureVecField p Φ (y t) i := by
      rw [closureVecField_apply, ← hry t i, inv_mul_cancel_left₀ (ha i)]
    rwa [hval] at hdi
  · intro hderiv
    refine ⟨fun t ↦ (hderiv t).differentiableAt, fun t i ↦ ?_⟩
    rw [(hasDerivAt_e3_iff.mp (hderiv t) i).deriv, closureVecField_apply,
      mul_inv_cancel_left₀ (ha i)]

/-- Exact projection consistency: if `(x, y, z)` solves the full nine-dimensional Lorenz 1980 ODE
and `x t = Φ (y t)` along the trajectory, then `y` solves the reduced closure ODE driven by `Φ`. -/
theorem IsL80Solution.isClosureSolution_of_eq {p : L80Params}
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x y z : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsL80Solution p x y z)
    (hx : ∀ t, x t = Φ (y t)) :
    IsClosureSolution p Φ y := by
  rcases (isL80Solution_iff p x y z).mp hsol with ⟨-, hdy, -, -, hry, -⟩
  refine ⟨hdy, fun t i ↦ ?_⟩
  rw [hry t i, hx t, ← closureRhs_def]

/-- Smoothness transfer: if a parameterization `Φ : ℝ³ → ℝ³` is `ContDiff ℝ n`, then the reduced
closure vector field `closureVecField p Φ` is also `ContDiff ℝ n`. -/
theorem contDiff_closureVecField {n : WithTop ℕ∞} (p : L80Params)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ n Φ) :
    ContDiff ℝ n (closureVecField p Φ) := by
  have hy_i : ∀ i, ContDiff ℝ n (fun y : E3 ↦ y i) := fun i ↦ (coordCLM i).contDiff
  have hΦ_i : ∀ i, ContDiff ℝ n (fun y : E3 ↦ Φ y i) := fun i ↦ (coordCLM i).contDiff.comp hΦ
  have heq : closureVecField p Φ = fun y ↦ WithLp.toLp 2 fun i ↦
      (p.a i)⁻¹ * (-p.a (prevMode i) * p.b (prevMode i) * Φ y (nextMode i) * y (prevMode i) -
        p.a (nextMode i) * p.b (nextMode i) * y (nextMode i) * Φ y (prevMode i) +
        p.c * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i) -
        p.a i * Φ y i - p.nu0 * (p.a i) ^ 2 * y i) := by
    ext y i
    rw [closureVecField_apply, closureRhs_apply]
  rw [heq]
  refine contDiff_toLp_fin3 fun i ↦ contDiff_const.mul ?_
  exact (((((contDiff_const.mul (hΦ_i (nextMode i))).mul (hy_i (prevMode i))).sub
    ((contDiff_const.mul (hy_i (nextMode i))).mul (hΦ_i (prevMode i)))).add
    ((contDiff_const.mul (hy_i (nextMode i))).mul (hy_i (prevMode i)))).sub
    (contDiff_const.mul (hΦ_i i))).sub (contDiff_const.mul (hy_i i))

/-- Maximal open-interval integral curve existence, uniqueness, and finite-time compact escape for
any smooth (`ContDiff ℝ ⊤`) reduced closure `closureVecField p Φ`. -/
theorem exists_maximal_closureIntegralCurve (p : L80Params)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ ⊤ Φ)
    (y₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = y₀ ∧
      (∀ t ∈ J, HasDerivAt γ (closureVecField p Φ (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3)), IsOpen I → I.OrdConnected →
        (0 : ℝ) ∈ I → δ 0 = y₀ → (∀ t ∈ I, HasDerivAt δ (closureVecField p Φ (δ t)) t) →
        I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → δ 0 = y₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (closureVecField p Φ (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  have hv : ContDiffOn ℝ 1 (closureVecField p Φ) univ :=
    ((contDiff_closureVecField p hΦ).of_le (by simp)).contDiffOn
  obtain ⟨J, γ, hJo, hJord, h0J, hγ0, hsol, huniqI, huniqT, hesc⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (mem_univ y₀)
  refine ⟨J, γ, hJo, hJord, h0J, hγ0, fun t ht ↦ (hsol t ht).2,
    fun I δ hIo hIord h0I hδ0 hδ ↦ huniqI I δ hIo hIord h0I hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩),
    fun T δ hT hδ0 hδ ↦ huniqT T δ hT hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩),
    fun hbdd K hK ↦ hesc hbdd K hK (subset_univ K)⟩

/-- Forward uniqueness on `[0, ∞)` for reduced closure solutions driven by a `C¹` parameterization
`Φ` when `∀ i, p.a i ≠ 0`. -/
theorem eqOn_Ici_of_isClosureSolution {p : L80Params} (ha : ∀ i, p.a i ≠ 0)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ 1 Φ)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsClosureSolution p Φ y₁) (h₂ : IsClosureSolution p Φ y₂) (h0 : y₁ 0 = y₂ 0) :
    EqOn y₁ y₂ (Ici 0) := by
  have hd₁ := (isClosureSolution_iff_hasDerivAt ha Φ y₁).mp h₁
  have hd₂ := (isClosureSolution_iff_hasDerivAt ha Φ y₂).mp h₂
  exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_closureVecField p hΦ).contDiffOn
    (fun t _ ↦ ⟨mem_univ _, (hd₁ t).hasDerivWithinAt⟩)
    (fun t _ ↦ ⟨mem_univ _, (hd₂ t).hasDerivWithinAt⟩) h0

/-- Lobe-symmetry transfer for `closureRhs`: any `lobeInvolution`-equivariant parameterization `Φ`
induces a `lobeInvolution`-equivariant unweighted closure right-hand side. -/
theorem closureRhs_lobeInvolution (p : L80Params)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ y, Φ (lobeInvolution y) = lobeInvolution (Φ y))
    (y : EuclideanSpace ℝ (Fin 3)) :
    closureRhs p Φ (lobeInvolution y) = lobeInvolution (closureRhs p Φ y) := by
  rw [closureRhs_def, closureRhs_def, hΦ y, l80RhsY_lobeInvolution]

/-- Lobe-symmetry transfer for `closureVecField`: any `lobeInvolution`-equivariant parameterization
`Φ` induces a `lobeInvolution`-equivariant three-dimensional closure vector field. -/
theorem closureVecField_lobeInvolution (p : L80Params)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ y, Φ (lobeInvolution y) = lobeInvolution (Φ y))
    (y : EuclideanSpace ℝ (Fin 3)) :
    closureVecField p Φ (lobeInvolution y) = lobeInvolution (closureVecField p Φ y) := by
  have hrhs := closureRhs_lobeInvolution p hΦ y
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [closureVecField_apply, lobeInvolution_apply_zero, closureVecField_apply]
    have h0 := congrArg (fun v : E3 ↦ v 0) hrhs
    rw [lobeInvolution_apply_zero] at h0
    rw [h0]
  · rw [closureVecField_apply, lobeInvolution_apply_one, closureVecField_apply]
    have h1 := congrArg (fun v : E3 ↦ v 1) hrhs
    rw [lobeInvolution_apply_one] at h1
    rw [h1]; ring
  · rw [closureVecField_apply, lobeInvolution_apply_two, closureVecField_apply]
    have h2 := congrArg (fun v : E3 ↦ v 2) hrhs
    rw [lobeInvolution_apply_two] at h2
    rw [h2]; ring

/-- Trajectory reflection symmetry for reduced closures: if `Φ` is `lobeInvolution`-equivariant and
`y` solves `IsClosureSolution p Φ y`, then `t ↦ lobeInvolution (y t)` also solves
`IsClosureSolution p Φ`. -/
theorem IsClosureSolution.lobeInvolution {p : L80Params}
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ y, Φ (Papers.arxiv_2305_04331.lobeInvolution y) =
      Papers.arxiv_2305_04331.lobeInvolution (Φ y))
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsClosureSolution p Φ y) :
    IsClosureSolution p Φ (fun t ↦ Papers.arxiv_2305_04331.lobeInvolution (y t)) := by
  rcases hsol with ⟨hdy, hry⟩
  let σCLM : E3 →L[ℝ] E3 :=
    Papers.arxiv_2305_04331.lobeInvolution.toLinearIsometry.toContinuousLinearMap
  refine ⟨σCLM.differentiable.comp hdy, fun t i ↦ ?_⟩
  rw [closureRhs_lobeInvolution p hΦ (y t)]
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [lobeInvolution_apply_zero]
    exact hry t 0
  · simp only [lobeInvolution_apply_one]
    have hn1 : deriv (fun s ↦ -(y s) 1) t = -deriv (fun s ↦ y s 1) t := deriv.neg
    rw [hn1]
    linear_combination -(hry t 1)
  · simp only [lobeInvolution_apply_two]
    have hn2 : deriv (fun s ↦ -(y s) 2) t = -deriv (fun s ↦ y s 2) t := deriv.neg
    rw [hn2]
    linear_combination -(hry t 2)

/-- Unconditional two-lobe equivariance of the analytic Balance Equation closure vector field
`beClosureVecField p` whenever `p.IsModeOneSymmetric`. -/
theorem beClosureVecField_lobeInvolution {p : L80Params} (hp : p.IsModeOneSymmetric)
    (y : EuclideanSpace ℝ (Fin 3)) :
    beClosureVecField p (lobeInvolution y) = lobeInvolution (beClosureVecField p y) := by
  rw [beClosureVecField_def]
  exact closureVecField_lobeInvolution p (l80BEManifold_lobeInvolution hp) y

/-- Concrete two-lobe equivariance of `beClosureVecField benchmarkL80Params`. -/
theorem beClosureVecField_benchmarkL80Params_lobeInvolution (y : EuclideanSpace ℝ (Fin 3)) :
    beClosureVecField benchmarkL80Params (lobeInvolution y) =
      lobeInvolution (beClosureVecField benchmarkL80Params y) :=
  beClosureVecField_lobeInvolution isModeOneSymmetric_benchmarkL80Params y

end Papers.arxiv_2305_04331
