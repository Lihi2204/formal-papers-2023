module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04410.Defs
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
public import PaperLib.Analysis.Sobolev.BanachAubinLions

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Sobolev Bridge and Space-Time Aubin–Lions Extraction

Connects smooth periodic vector fields (`IsSmoothTorus`) on $\mathbb{T}^3$ to the periodic
Sobolev Hilbert space `UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1`, establishes the
Fourier-coefficient differentiation identities, proves Rellich–Kondrachov compactness of the
embedding `H1Torus3 →L[ℝ] L2Torus3`, and packages a space-time $L^2((0, T) \times \mathbb{T}^3)$
Aubin–Lions extraction theorem.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Canonical Sobolev/L² Product Spaces and Compact Embedding -/

/-- Scoped positivity fact for the $2\pi$ period of $\mathbb{T}^3$. -/
scoped instance instFact_twoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Product periodic Sobolev space $H^1(\mathbb{T}^3; \mathbb{R}^3)$. -/
abbrev H1Torus3 : Type := Fin 3 → UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1

/-- Coordinatewise $L^2$ space $(L^2(\mathbb{T}^3, \mu_T; \mathbb{R}))^3$. -/
abbrev L2Torus3 : Type := Fin 3 → Lp ℝ 2 μT

private def lpCastMeasureReal {μ₁ μ₂ : Measure Torus3} (h : μ₁ = μ₂) :
    Lp ℝ 2 μ₁ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℝ (Lp ℝ 2 μ₁)

private theorem coeFn_lpCastMeasureReal {μ₁ μ₂ : Measure Torus3} (h : μ₁ = μ₂)
    (u : Lp ℝ 2 μ₁) : (lpCastMeasureReal h u : Torus3 → ℝ) = u := by
  subst h; rfl

private def singleFin3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (i : Fin 3) :
    X →L[ℝ] (Fin 3 → X) :=
  LinearMap.mkContinuous (LinearMap.single ℝ (fun _ : Fin 3 ↦ X) i) 1 fun x ↦ by
    rw [one_mul]; change ‖Pi.single (M := fun _ : Fin 3 ↦ X) i x‖ ≤ ‖x‖; rw [Pi.norm_single]

private def coordInjectCLM (i : Fin 3) : ℝ →L[ℝ] Vec3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

private theorem coordInjectCLM_apply (i : Fin 3) (r : ℝ) :
    coordInjectCLM i r = r • EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Coordinate projection equivalence `Lp Vec3 2 μT ≃L[ℝ] L2Torus3`. -/
def lpVec3EquivCoord : Lp Vec3 2 μT ≃L[ℝ] L2Torus3 :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i : Fin 3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μT)
    (∑ i : Fin 3,
      ((coordInjectCLM i).compLpL 2 μT).comp (ContinuousLinearMap.proj (R := ℝ) i))
    (fun f ↦ Lp.ext <| by
      let term (i : Fin 3) : Lp Vec3 2 μT :=
        (coordInjectCLM i).compLp ((EuclideanSpace.proj (𝕜 := ℝ) i).compLp f)
      have hterm (i : Fin 3) : (term i : Torus3 → Vec3) =ᵐ[μT]
          fun z ↦ f z i • EuclideanSpace.single i (1 : ℝ) := by
        filter_upwards [(coordInjectCLM i).coeFn_compLp ((EuclideanSpace.proj (𝕜 := ℝ) i).compLp f),
          (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp f] with z hz1 hz2
        rw [show term i = (coordInjectCLM i).compLp ((EuclideanSpace.proj (𝕜 := ℝ) i).compLp f)
          from rfl, hz1, coordInjectCLM_apply, hz2]; rfl
      have hlhs : (∑ i : Fin 3, ((coordInjectCLM i).compLpL 2 μT).comp
          (ContinuousLinearMap.proj (R := ℝ) i))
          (ContinuousLinearMap.pi (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μT) f) =
          ∑ i : Fin 3, term i := by
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply]; rfl
      rw [hlhs]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, ae_all_iff.2 hterm] with z hzs htz
      rw [hzs]
      ext j
      change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i : Fin 3, (term i : Torus3 → Vec3) z) = _
      rw [map_sum]
      simp_rw [htz, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [PiLp.single_eq_same]
      · intro i _ hij; change _ * (EuclideanSpace.single i (1 : ℝ)) j = 0; simp [Ne.symm hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim)
    (fun g ↦ funext fun i ↦ Lp.ext <| by
      let term (j : Fin 3) : Lp Vec3 2 μT := (coordInjectCLM j).compLp (g j)
      have hterm (j : Fin 3) : (term j : Torus3 → Vec3) =ᵐ[μT]
          fun z ↦ g j z • EuclideanSpace.single j (1 : ℝ) := (coordInjectCLM j).coeFn_compLp (g j)
      have hL : (ContinuousLinearMap.pi (fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 μT))
          ((∑ j : Fin 3, ((coordInjectCLM j).compLpL 2 μT).comp
            (ContinuousLinearMap.proj (R := ℝ) j)) g) i =
          (EuclideanSpace.proj (𝕜 := ℝ) i).compLp (∑ j : Fin 3, term j) := by
        simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]; rfl
      rw [hL]
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp (∑ j : Fin 3, term j),
        Lp.coeFn_fun_finsetSum Finset.univ term, ae_all_iff.2 hterm] with z hz1 hzs htz
      rw [hz1, hzs, map_sum, Finset.sum_eq_single i]
      · rw [htz i]; simp
      · intro j _ hji; rw [htz j]; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim)

/-- Componentwise a.e. equality for `lpVec3EquivCoord`. -/
theorem coeFn_lpVec3EquivCoord (f : Lp Vec3 2 μT) (i : Fin 3) :
    (lpVec3EquivCoord f i : Torus3 → ℝ) =ᵐ[μT] fun z ↦ f z i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp f

/-- Componentwise a.e. equality for `lpVec3EquivCoord.symm`. -/
theorem coeFn_lpVec3EquivCoord_symm (g : L2Torus3) (i : Fin 3) :
    (fun z ↦ (lpVec3EquivCoord.symm g : Torus3 → Vec3) z i) =ᵐ[μT] g i := by
  have h := coeFn_lpVec3EquivCoord (lpVec3EquivCoord.symm g) i
  rw [lpVec3EquivCoord.apply_symm_apply] at h; exact h.symm

/-- Exact Pythagorean $L^2$ norm identity across `lpVec3EquivCoord`. -/
theorem norm_sq_lpVec3EquivCoord (f : Lp Vec3 2 μT) :
    ‖f‖ ^ 2 = ∑ i : Fin 3, ‖lpVec3EquivCoord f i‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    show (fun z : Torus3 ↦ ‖f z‖ ^ 2) = fun z ↦ ∑ i : Fin 3, ‖f z i‖ ^ 2 from
      funext fun z ↦ EuclideanSpace.norm_sq_eq (f z),
    integral_finsetSum _ fun i _ ↦
      ((Lp.memLp (lpVec3EquivCoord f i)).integrable_norm_pow two_ne_zero).congr
        ((coeFn_lpVec3EquivCoord f i).mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((coeFn_lpVec3EquivCoord f i).symm.mono fun z hz ↦ by
    dsimp only at hz ⊢; rw [hz])

/-- Norm contraction `‖lpVec3EquivCoord f‖ ≤ ‖f‖` under the supremum norm on `L2Torus3`. -/
theorem norm_lpVec3EquivCoord_le (f : Lp Vec3 2 μT) :
    ‖lpVec3EquivCoord f‖ ≤ ‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun i ↦ ?_
  have hsq : ‖lpVec3EquivCoord f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_lpVec3EquivCoord]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖lpVec3EquivCoord f j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (lpVec3EquivCoord f i), norm_nonneg f]

/-- Canonical compact inclusion `h1ToL2Torus3 : H1Torus3 →L[ℝ] L2Torus3`. -/
def h1ToL2Torus3 : H1Torus3 →L[ℝ] L2Torus3 :=
  ContinuousLinearMap.pi fun i : Fin 3 ↦
    (lpCastMeasureReal μT_def.symm).toLinearIsometry.toContinuousLinearMap.comp
      ((UnitAddTorus.PeriodicSobolev.toL2 (d := 3) (L := 2 * Real.pi) (m := 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) i))

/-- Componentwise a.e. equality for `h1ToL2Torus3`. -/
theorem coeFn_h1ToL2Torus3 (u : H1Torus3) (i : Fin 3) :
    (h1ToL2Torus3 u i : Torus3 → ℝ) =ᵐ[μT]
      (UnitAddTorus.PeriodicSobolev.toL2 (u i) : Torus3 → ℝ) :=
  Eventually.of_forall fun z ↦ by
    rw [show (h1ToL2Torus3 u i : Torus3 → ℝ) z =
      (lpCastMeasureReal μT_def.symm (UnitAddTorus.PeriodicSobolev.toL2 (u i)) : Torus3 → ℝ) z
      from rfl, coeFn_lpCastMeasureReal]

/-- Injectivity of `h1ToL2Torus3`. -/
theorem h1ToL2Torus3_injective : Function.Injective h1ToL2Torus3 := by
  intro u v huv; ext1 i
  have hi := congrFun huv i
  change lpCastMeasureReal μT_def.symm (UnitAddTorus.PeriodicSobolev.toL2 (u i)) =
    lpCastMeasureReal μT_def.symm (UnitAddTorus.PeriodicSobolev.toL2 (v i)) at hi
  exact UnitAddTorus.PeriodicSobolev.toL2_injective ((lpCastMeasureReal μT_def.symm).injective hi)

/-- Rellich–Kondrachov compactness of `h1ToL2Torus3 : H1Torus3 →L[ℝ] L2Torus3`. -/
theorem isCompactOperator_h1ToL2Torus3 : IsCompactOperator h1ToL2Torus3 := by
  let projH1 (i : Fin 3) :
      H1Torus3 →L[ℝ] UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1 :=
    ContinuousLinearMap.proj (R := ℝ) i
  let coordL (i : Fin 3) : H1Torus3 →L[ℝ] Lp ℝ 2 μT :=
    (lpCastMeasureReal μT_def.symm).toLinearIsometry.toContinuousLinearMap.comp
      ((UnitAddTorus.PeriodicSobolev.toL2 (d := 3) (L := 2 * Real.pi) (m := 0)).comp
        ((UnitAddTorus.PeriodicSobolev.toLower (d := 3) (L := 2 * Real.pi) (Nat.zero_le 1)).comp
          (projH1 i)))
  have hdecomp : h1ToL2Torus3 = ∑ i : Fin 3, (singleFin3 (X := Lp ℝ 2 μT) i).comp (coordL i) := by
    ext1 u; funext i
    simp only [h1ToL2Torus3, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_sum, Finset.sum_apply, singleFin3, coordL, projH1, LinearMap.mkContinuous_apply,
      LinearMap.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcoord_cpt (i : Fin 3) : IsCompactOperator (coordL i) :=
    (((UnitAddTorus.PeriodicSobolev.isCompactOperator_toLower (d := 3) (L := 2 * Real.pi)
        zero_lt_one).comp_clm (projH1 i)).clm_comp
      (UnitAddTorus.PeriodicSobolev.toL2 (d := 3) (L := 2 * Real.pi) (m := 0))).clm_comp
      (lpCastMeasureReal μT_def.symm).toLinearIsometry.toContinuousLinearMap
  rw [hdecomp]
  change _ ∈ compactOperator (RingHom.id ℝ) H1Torus3 L2Torus3
  exact Submodule.sum_mem _ fun i _ ↦ (hcoord_cpt i).clm_comp (singleFin3 i)

/-! ### 2. Fourier Coefficient Differentiation and Smooth-to-Sobolev Embedding -/

private noncomputable def modeLinear (k : Fin 3 → ℤ) : Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, (k i : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i

private theorem modeLinear_apply (k : Fin 3 → ℤ) (x : Vec3) :
    modeLinear k x = ∑ i : Fin 3, (k i : ℝ) * x i := by
  simp [modeLinear, smul_eq_mul]

private theorem modeLinear_single (k : Fin 3 → ℤ) (j : Fin 3) :
    modeLinear k (EuclideanSpace.single j (1 : ℝ)) = (k j : ℝ) := by
  rw [modeLinear_apply, Finset.sum_eq_single j]
  · simp [PiLp.single_eq_same]
  · intro i _ hij; simp [hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private theorem mFourier_neg_toTorus3 (k : Fin 3 → ℤ) (x : Vec3) :
    UnitAddTorus.mFourier (-k) (toTorus3 x) =
      Complex.exp (((-(modeLinear k x) : ℝ) : ℂ) * Complex.I) := by
  have hto : toTorus3 x = fun i : Fin 3 ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
    ext i; exact toTorus3_apply x i
  rw [hto, TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, modeLinear_apply]
  push_cast
  rw [Finset.sum_neg_distrib, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hpi]

private theorem periodicLift_re_mFourier_neg (k : Fin 3 → ℤ) (x : Vec3) :
    periodicLift (fun z ↦ (UnitAddTorus.mFourier (-k) z).re) x = Real.cos (modeLinear k x) := by
  rw [periodicLift_apply, mFourier_neg_toTorus3, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem periodicLift_im_mFourier_neg (k : Fin 3 → ℤ) (x : Vec3) :
    periodicLift (fun z ↦ (UnitAddTorus.mFourier (-k) z).im) x = -Real.sin (modeLinear k x) := by
  rw [periodicLift_apply, mFourier_neg_toTorus3, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private theorem isSmoothTorus_re_mFourier_neg (k : Fin 3 → ℤ) :
    IsSmoothTorus (fun z ↦ (UnitAddTorus.mFourier (-k) z).re) :=
  (isSmoothTorus_iff.2 <| by
    rw [show periodicLift (fun z ↦ (UnitAddTorus.mFourier (-k) z).re) =
        fun x ↦ Real.cos (modeLinear k x) from funext (periodicLift_re_mFourier_neg k)]
    exact Real.contDiff_cos.comp (modeLinear k).contDiff)

private theorem isSmoothTorus_im_mFourier_neg (k : Fin 3 → ℤ) :
    IsSmoothTorus (fun z ↦ (UnitAddTorus.mFourier (-k) z).im) :=
  (isSmoothTorus_iff.2 <| by
    rw [show periodicLift (fun z ↦ (UnitAddTorus.mFourier (-k) z).im) =
        fun x ↦ -Real.sin (modeLinear k x) from funext (periodicLift_im_mFourier_neg k)]
    exact (Real.contDiff_sin.comp (modeLinear k).contDiff).neg)

private theorem torusPartialDeriv_re_mFourier_neg (k : Fin 3 → ℤ) (j : Fin 3) (z : Torus3) :
    torusPartialDeriv j (fun w ↦ (UnitAddTorus.mFourier (-k) w).re) z =
      (k j : ℝ) * (UnitAddTorus.mFourier (-k) z).im := by
  rw [← toTorus3_principalLift z, torusPartialDeriv_periodicLift,
    show periodicLift (fun w ↦ (UnitAddTorus.mFourier (-k) w).re) =
      Real.cos ∘ modeLinear k from funext (periodicLift_re_mFourier_neg k),
    ((Real.hasDerivAt_cos (modeLinear k (principalLift z))).comp_hasFDerivAt (principalLift z)
      (modeLinear k).hasFDerivAt).fderiv, smul_apply, smul_eq_mul, modeLinear_single]
  have him := periodicLift_im_mFourier_neg k (principalLift z)
  rw [periodicLift_apply] at him; rw [him]; ring

private theorem torusPartialDeriv_im_mFourier_neg (k : Fin 3 → ℤ) (j : Fin 3) (z : Torus3) :
    torusPartialDeriv j (fun w ↦ (UnitAddTorus.mFourier (-k) w).im) z =
      -(k j : ℝ) * (UnitAddTorus.mFourier (-k) z).re := by
  rw [← toTorus3_principalLift z, torusPartialDeriv_periodicLift,
    show periodicLift (fun w ↦ (UnitAddTorus.mFourier (-k) w).im) =
      (-Real.sin) ∘ modeLinear k from funext (periodicLift_im_mFourier_neg k),
    ((Real.hasDerivAt_sin (modeLinear k (principalLift z))).neg.comp_hasFDerivAt (principalLift z)
      (modeLinear k).hasFDerivAt).fderiv, smul_apply, smul_eq_mul, modeLinear_single]
  have hre := periodicLift_re_mFourier_neg k (principalLift z)
  rw [periodicLift_apply] at hre; rw [hre]; ring

/-- Cosine Fourier coefficient differentiation identity on $\mathbb{T}^3$:
`torusCosCoeff (torusPartialDeriv j f) k = -(k j : ℝ) * torusSinCoeff f k`. -/
theorem torusCosCoeff_torusPartialDeriv {f : Torus3 → ℝ} (hf : IsSmoothTorus f)
    (j : Fin 3) (k : Fin 3 → ℤ) :
    UnitAddTorus.torusCosCoeff (torusPartialDeriv j f) k =
      -(k j : ℝ) * UnitAddTorus.torusSinCoeff f k := by
  have hibp := integral_mul_torusPartialDeriv (isSmoothTorus_re_mFourier_neg k) hf j
  simp only [torusPartialDeriv_re_mFourier_neg] at hibp
  have hl : ∫ z, (UnitAddTorus.mFourier (-k) z).re * torusPartialDeriv j f z ∂μT =
      (2 * Real.pi) ^ 3 * UnitAddTorus.torusCosCoeff (torusPartialDeriv j f) k := by
    rw [integral_μT_real, UnitAddTorus.torusCosCoeff_def]; simp [smul_eq_mul]
  have hr : - ∫ z, ((k j : ℝ) * (UnitAddTorus.mFourier (-k) z).im) * f z ∂μT =
      (2 * Real.pi) ^ 3 * (-(k j : ℝ) * UnitAddTorus.torusSinCoeff f k) := by
    simp_rw [mul_assoc, integral_const_mul, integral_μT_real, UnitAddTorus.torusSinCoeff_def]
    simp only [smul_eq_mul]; ring
  rw [hl, hr] at hibp
  exact mul_left_cancel₀ (by positivity) hibp

/-- Sine Fourier coefficient differentiation identity on $\mathbb{T}^3$:
`torusSinCoeff (torusPartialDeriv j f) k = (k j : ℝ) * torusCosCoeff f k`. -/
theorem torusSinCoeff_torusPartialDeriv {f : Torus3 → ℝ} (hf : IsSmoothTorus f)
    (j : Fin 3) (k : Fin 3 → ℤ) :
    UnitAddTorus.torusSinCoeff (torusPartialDeriv j f) k =
      (k j : ℝ) * UnitAddTorus.torusCosCoeff f k := by
  have hibp := integral_mul_torusPartialDeriv (isSmoothTorus_im_mFourier_neg k) hf j
  simp only [torusPartialDeriv_im_mFourier_neg] at hibp
  have hl : ∫ z, (UnitAddTorus.mFourier (-k) z).im * torusPartialDeriv j f z ∂μT =
      (2 * Real.pi) ^ 3 * UnitAddTorus.torusSinCoeff (torusPartialDeriv j f) k := by
    rw [integral_μT_real, UnitAddTorus.torusSinCoeff_def]; simp [smul_eq_mul]
  have hr : - ∫ z, (-(k j : ℝ) * (UnitAddTorus.mFourier (-k) z).re) * f z ∂μT =
      (2 * Real.pi) ^ 3 * ((k j : ℝ) * UnitAddTorus.torusCosCoeff f k) := by
    simp_rw [mul_assoc, integral_const_mul, integral_μT_real, UnitAddTorus.torusCosCoeff_def]
    simp only [smul_eq_mul]; ring
  rw [hl, hr] at hibp
  exact mul_left_cancel₀ (by positivity) hibp

private theorem periodicFreqSq_twoPi (k : Fin 3 → ℤ) :
    UnitAddTorus.periodicFreqSq (2 * Real.pi) k = ∑ j : Fin 3, (k j : ℝ) ^ 2 := by
  rw [UnitAddTorus.periodicFreqSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

private theorem hasSum_periodicSobolev_one_of_ae_isSmoothTorus {f : Torus3 → ℝ}
    (hf : IsSmoothTorus f) {u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi))}
    (hu : (u : Torus3 → ℝ) =ᵐ[volume] f) :
    HasSum (fun k : Fin 3 → ℤ ↦
        (2 * Real.pi) ^ 3 * (1 + UnitAddTorus.periodicFreqSq (2 * Real.pi) k) ^ 1 *
          (UnitAddTorus.torusCosCoeff u k ^ 2 + UnitAddTorus.torusSinCoeff u k ^ 2))
      ((∫ z, f z ^ 2 ∂μT) + ∑ j : Fin 3, ∫ z, torusPartialDeriv j f z ^ 2 ∂μT) := by
  let df (j : Fin 3) : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) :=
    (μT_def ▸ (hf.partialDeriv j).memLp 2).toLp (torusPartialDeriv j f)
  have hdf_ae (j : Fin 3) : (df j : Torus3 → ℝ) =ᵐ[volume] torusPartialDeriv j f :=
    (UnitAddTorus.ae_periodicBoxMeasure_iff (d := 3) (by positivity)).1
      (μT_def ▸ (hf.partialDeriv j).memLp 2).coeFn_toLp
  have hcos_df (j : Fin 3) (k : Fin 3 → ℤ) :
      UnitAddTorus.torusCosCoeff (df j) k = -(k j : ℝ) * UnitAddTorus.torusSinCoeff u k := by
    rw [UnitAddTorus.torusCosCoeff_congr_ae (hdf_ae j),
      torusCosCoeff_torusPartialDeriv hf j k, UnitAddTorus.torusSinCoeff_congr_ae hu]
  have hsin_df (j : Fin 3) (k : Fin 3 → ℤ) :
      UnitAddTorus.torusSinCoeff (df j) k = (k j : ℝ) * UnitAddTorus.torusCosCoeff u k := by
    rw [UnitAddTorus.torusSinCoeff_congr_ae (hdf_ae j),
      torusSinCoeff_torusPartialDeriv hf j k, UnitAddTorus.torusCosCoeff_congr_ae hu]
  have hs_sum := (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure (d := 3) (L := 2 * Real.pi)
      (by positivity) u).add
    (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
      UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure (d := 3) (L := 2 * Real.pi) (by positivity)
        (df j))
  have hnorm_eq {g : Torus3 → ℝ} {v : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi))}
      (hv : (v : Torus3 → ℝ) =ᵐ[volume] g) : ‖v‖ ^ 2 = ∫ z, g z ^ 2 ∂μT := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, μT_def]
    exact integral_congr_ae ((UnitAddTorus.ae_periodicBoxMeasure_iff (d := 3) (by positivity)).2 hv
      |>.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz, Real.norm_eq_abs, sq_abs])
  rw [hnorm_eq hu] at hs_sum
  simp_rw [hnorm_eq (hdf_ae _)] at hs_sum
  refine hs_sum.congr_fun fun k ↦ ?_
  simp only [hcos_df, hsin_df, pow_one, periodicFreqSq_twoPi, Fin.sum_univ_three]; ring

/-- Any smooth periodic function `f : Torus3 → ℝ` belongs to $H^1_{2\pi}(\mathbb{T}^3)$. -/
theorem memPeriodicSobolev_one_of_isSmoothTorus {f : Torus3 → ℝ} (hf : IsSmoothTorus f) :
    UnitAddTorus.MemPeriodicSobolev (2 * Real.pi) 1 ((μT_def ▸ hf.memLp 2).toLp f) := by
  have hu : (((μT_def ▸ hf.memLp 2).toLp f :
      Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi))) : Torus3 → ℝ) =ᵐ[volume] f :=
    (UnitAddTorus.ae_periodicBoxMeasure_iff (d := 3) (by positivity)).1
      (μT_def ▸ hf.memLp 2).coeFn_toLp
  have hs := ((hasSum_periodicSobolev_one_of_ae_isSmoothTorus hf hu).summable).mul_left
    (((2 * Real.pi) ^ 3)⁻¹)
  rw [UnitAddTorus.memPeriodicSobolev_iff]
  refine hs.congr fun k ↦ ?_
  have hpi : (2 * Real.pi) ^ 3 ≠ 0 := by positivity
  field_simp [hpi]

/-- Embed a smooth periodic vector field `u : Torus3 → Vec3` into `H1Torus3`. -/
def smoothToH1Torus3 {u : Torus3 → Vec3} (hu : IsSmoothTorus u) : H1Torus3 :=
  fun i : Fin 3 ↦
    ⟨(μT_def ▸ (hu.coord i).memLp 2).toLp (fun z ↦ u z i),
      memPeriodicSobolev_one_of_isSmoothTorus (hu.coord i)⟩

/-- `h1ToL2Torus3` maps `smoothToH1Torus3 hu` to `lpVec3EquivCoord ((hu.memLp 2).toLp u)`. -/
@[simp]
theorem h1ToL2Torus3_smoothToH1Torus3 {u : Torus3 → Vec3} (hu : IsSmoothTorus u) :
    h1ToL2Torus3 (smoothToH1Torus3 hu) = lpVec3EquivCoord ((hu.memLp 2).toLp u) := by
  funext i; refine Lp.ext ?_
  have h3 : ((smoothToH1Torus3 hu i).val : Torus3 → ℝ) =ᵐ[μT] fun z ↦ u z i := by
    rw [μT_def]; exact (μT_def ▸ (hu.coord i).memLp 2).coeFn_toLp
  filter_upwards [coeFn_h1ToL2Torus3 (smoothToH1Torus3 hu) i, h3,
    coeFn_lpVec3EquivCoord ((hu.memLp 2).toLp u) i, (hu.memLp 2).coeFn_toLp] with z h1 hz3 h4 h5
  rw [h1, UnitAddTorus.PeriodicSobolev.toL2_apply, hz3, h4, h5]

/-- Exact componentwise $H^1$ squared-norm sum for `smoothToH1Torus3 hu`. -/
theorem sum_norm_sq_smoothToH1Torus3 {u : Torus3 → Vec3} (hu : IsSmoothTorus u) :
    ∑ i : Fin 3, ‖smoothToH1Torus3 hu i‖ ^ 2 =
      (∫ z, ‖u z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad u z‖ ^ 2 ∂μT := by
  have hcoord (i : Fin 3) : ‖smoothToH1Torus3 hu i‖ ^ 2 =
      (∫ z, (u z i) ^ 2 ∂μT) +
        ∑ j : Fin 3, ∫ z, torusPartialDeriv j (fun w ↦ u w i) z ^ 2 ∂μT := by
    have hae : ((smoothToH1Torus3 hu i).val : Torus3 → ℝ) =ᵐ[volume] fun z ↦ u z i :=
      (UnitAddTorus.ae_periodicBoxMeasure_iff (d := 3) (by positivity)).1
        (μT_def ▸ (hu.coord i).memLp 2).coeFn_toLp
    exact (UnitAddTorus.PeriodicSobolev.hasSum_norm_sq (smoothToH1Torus3 hu i)).unique
      (hasSum_periodicSobolev_one_of_ae_isSmoothTorus (hu.coord i) hae)
  have hint_sq {g : Torus3 → ℝ} (hg : IsSmoothTorus g) : Integrable (fun z ↦ g z ^ 2) μT :=
    (hg.memLp 2).integrable_norm_pow two_ne_zero |>.congr
      (Eventually.of_forall fun z ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  simp_rw [hcoord, Finset.sum_add_distrib]
  congr 1
  · have hpt : (fun z : Torus3 ↦ ‖u z‖ ^ 2) = fun z ↦ ∑ i : Fin 3, (u z i) ^ 2 := funext fun z ↦
      by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hpt, integral_finsetSum _ fun i _ ↦ hint_sq (hu.coord i)]
  · have hpt : (fun z : Torus3 ↦ ‖torusSpatialGrad u z‖ ^ 2) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, torusPartialDeriv j (fun w ↦ u w i) z ^ 2 := by
      ext z; rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [torusSpatialGrad_apply, Real.norm_eq_abs, sq_abs]
    rw [hpt, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_sq ((hu.coord i).partialDeriv j)]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum _ fun j _ ↦ hint_sq ((hu.coord i).partialDeriv j)).symm

/-- Componentwise $H^1$ squared-norm bound for `smoothToH1Torus3 hu`. -/
theorem norm_sq_smoothToH1Torus3_coord_le {u : Torus3 → Vec3} (hu : IsSmoothTorus u)
    (i : Fin 3) :
    ‖smoothToH1Torus3 hu i‖ ^ 2 ≤
      (∫ z, ‖u z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad u z‖ ^ 2 ∂μT := by
  rw [← sum_norm_sq_smoothToH1Torus3 hu]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖smoothToH1Torus3 hu j‖) (Finset.mem_univ i)

/-- Squared-norm bound for `smoothToH1Torus3 hu` in `H1Torus3`. -/
theorem norm_sq_smoothToH1Torus3_le {u : Torus3 → Vec3} (hu : IsSmoothTorus u) :
    ‖smoothToH1Torus3 hu‖ ^ 2 ≤
      (∫ z, ‖u z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad u z‖ ^ 2 ∂μT := by
  have hnn : 0 ≤ (∫ z, ‖u z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad u z‖ ^ 2 ∂μT :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hbd : ‖smoothToH1Torus3 hu‖ ≤
      Real.sqrt ((∫ z, ‖u z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad u z‖ ^ 2 ∂μT) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦
      Real.le_sqrt_of_sq_le (norm_sq_smoothToH1Torus3_coord_le hu i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq (Real.sq_sqrt hnn)

/-! ### 3. Space-Time Aubin–Lions Extraction on $\mathbb{T}^3$ -/

private noncomputable def basisCos (k : Fin 3 → ℤ) :
    UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1 :=
  UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs
    (fun j ↦ (if j = k then (1 / 2 : ℝ) else 0) + (if j = -k then (1 / 2 : ℝ) else 0))
    (fun _ ↦ 0) (fun j ↦ by simp only [neg_eq_iff_eq_neg, neg_neg]; ring) (fun _ ↦ by ring)
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1, hj.2])

private noncomputable def basisSin (k : Fin 3 → ℤ) :
    UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1 :=
  UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs
    (fun _ ↦ 0)
    (fun j ↦ (if j = k then (1 / 2 : ℝ) else 0) - (if j = -k then (1 / 2 : ℝ) else 0))
    (fun _ ↦ rfl) (fun j ↦ by simp only [neg_eq_iff_eq_neg, neg_neg]; ring)
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1, hj.2])

private def symmFreqBox (R : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

private theorem mem_symmFreqBox_iff {R : ℕ} {k : Fin 3 → ℤ} :
    k ∈ symmFreqBox R ↔ ∀ i : Fin 3, -(R : ℤ) ≤ k i ∧ k i ≤ (R : ℤ) := by
  simp only [symmFreqBox, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem neg_mem_symmFreqBox_iff (R : ℕ) (k : Fin 3 → ℤ) :
    -k ∈ symmFreqBox R ↔ k ∈ symmFreqBox R := by
  simp only [mem_symmFreqBox_iff, Pi.neg_apply]
  exact ⟨fun h i ↦ by have := h i; omega, fun h i ↦ by have := h i; omega⟩

private theorem symmFreqBox_symmClosure (R : ℕ) :
    symmFreqBox R ∪ (symmFreqBox R).image Neg.neg = symmFreqBox R := by
  ext k; simp only [Finset.mem_union, Finset.mem_image]
  exact ⟨fun h ↦ h.elim id fun ⟨j, hj, hjk⟩ ↦
    hjk ▸ (neg_mem_symmFreqBox_iff R j).2 hj, Or.inl⟩

private theorem tendsto_symmFreqBox :
    Tendsto symmFreqBox atTop (atTop : Filter (Finset (Fin 3 → ℤ))) := by
  rw [tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup fun k ↦ Finset.univ.sup fun i : Fin 3 ↦ (k i).natAbs, fun R hR k hk ↦ ?_⟩
  rw [mem_symmFreqBox_iff]
  intro i
  have hle : (k i).natAbs ≤ R :=
    (Finset.le_sup (f := fun i : Fin 3 ↦ (k i).natAbs) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun k ↦ Finset.univ.sup fun i : Fin 3 ↦ (k i).natAbs) hk).trans hR)
  omega

private theorem sum_symmFreqBox_half_pair (R : ℕ) (c : (Fin 3 → ℤ) → ℝ) (σ : ℝ)
    (hc : ∀ j, c (-j) = σ * c j) (j : Fin 3 → ℤ) :
    (∑ k ∈ symmFreqBox R,
        c k * ((if j = k then (1 / 2 : ℝ) else 0) + σ * (if j = -k then (1 / 2 : ℝ) else 0))) =
      if j ∈ symmFreqBox R then ((1 + σ ^ 2) / 2) * c j else 0 := by
  simp_rw [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq]
  have hkeq (k : Fin 3 → ℤ) : (j = -k) ↔ (-j = k) := by rw [← neg_inj, neg_neg]
  have h2 : (∑ k ∈ symmFreqBox R, if j = -k then c k * (σ * (1 / 2)) else 0) =
      if j ∈ symmFreqBox R then c (-j) * (σ * (1 / 2)) else 0 := by
    rw [show (∑ k ∈ symmFreqBox R, if j = -k then c k * (σ * (1 / 2)) else 0) =
        ∑ k ∈ symmFreqBox R, if -j = k then c k * (σ * (1 / 2)) else 0 from
      Finset.sum_congr rfl fun k _ ↦ by simp only [hkeq k]]
    simp only [Finset.sum_ite_eq, neg_mem_symmFreqBox_iff]
  rw [h2]; by_cases hj : j ∈ symmFreqBox R <;> simp [hj, hc j]; ring

private theorem freqTrunc_symmFreqBox_eq_sum (R : ℕ)
    (u : UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1) :
    UnitAddTorus.PeriodicSobolev.freqTrunc (symmFreqBox R) u =
      ∑ k ∈ symmFreqBox R,
        (UnitAddTorus.torusCosCoeff u.val k • basisCos k +
          UnitAddTorus.torusSinCoeff u.val k • basisSin k) := by
  apply UnitAddTorus.PeriodicSobolev.ext
  refine UnitAddTorus.eq_of_torusCoeff_eq_periodic (by positivity) (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [UnitAddTorus.PeriodicSobolev.torusCosCoeff_freqTrunc, symmFreqBox_symmClosure]
    conv_rhs =>
      rw [← UnitAddTorus.PeriodicSobolev.cosCoeffCLM_apply (d := 3) (L := 2 * Real.pi) (m := 1),
        map_sum]
    have hterm (k : Fin 3 → ℤ) :
        UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 3) (L := 2 * Real.pi) (m := 1) j
          (UnitAddTorus.torusCosCoeff u.val k • basisCos k +
            UnitAddTorus.torusSinCoeff u.val k • basisSin k) =
          UnitAddTorus.torusCosCoeff u.val k *
            ((if j = k then (1 / 2 : ℝ) else 0) + 1 * (if j = -k then (1 / 2 : ℝ) else 0)) := by
      rw [map_add, map_smul, map_smul, UnitAddTorus.PeriodicSobolev.cosCoeffCLM_apply,
        UnitAddTorus.PeriodicSobolev.cosCoeffCLM_apply, basisCos, basisSin,
        UnitAddTorus.PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        UnitAddTorus.PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
      simp only [smul_eq_mul, mul_zero, add_zero, one_mul]
    simp_rw [hterm]
    have hs := sum_symmFreqBox_half_pair R (fun k ↦ UnitAddTorus.torusCosCoeff u.val k) 1
      (fun k ↦ by rw [UnitAddTorus.torusCosCoeff_neg, one_mul]) j
    simpa only [one_pow, one_add_one_eq_two, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using
      hs.symm
  · rw [UnitAddTorus.PeriodicSobolev.torusSinCoeff_freqTrunc, symmFreqBox_symmClosure]
    conv_rhs =>
      rw [← UnitAddTorus.PeriodicSobolev.sinCoeffCLM_apply (d := 3) (L := 2 * Real.pi) (m := 1),
        map_sum]
    have hterm (k : Fin 3 → ℤ) :
        UnitAddTorus.PeriodicSobolev.sinCoeffCLM (d := 3) (L := 2 * Real.pi) (m := 1) j
          (UnitAddTorus.torusCosCoeff u.val k • basisCos k +
            UnitAddTorus.torusSinCoeff u.val k • basisSin k) =
          UnitAddTorus.torusSinCoeff u.val k *
            ((if j = k then (1 / 2 : ℝ) else 0) + (-1) * (if j = -k then (1 / 2 : ℝ) else 0)) := by
      rw [map_add, map_smul, map_smul, UnitAddTorus.PeriodicSobolev.sinCoeffCLM_apply,
        UnitAddTorus.PeriodicSobolev.sinCoeffCLM_apply, basisCos, basisSin,
        UnitAddTorus.PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
        UnitAddTorus.PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      simp only [smul_eq_mul, mul_zero, zero_add]; ring
    simp_rw [hterm]
    have hs := sum_symmFreqBox_half_pair R (fun k ↦ UnitAddTorus.torusSinCoeff u.val k) (-1)
      (fun k ↦ by rw [UnitAddTorus.torusSinCoeff_neg, neg_one_mul]) j
    simpa only [neg_one_sq, one_add_one_eq_two, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using
      hs.symm

private theorem aestronglyMeasurable_finPi {α X : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : α → Fin 3 → X}
    (hf : ∀ i : Fin 3, AEStronglyMeasurable (fun x ↦ f x i) μ) :
    AEStronglyMeasurable f μ := by
  have hsum : f = ∑ i : Fin 3, fun x ↦ singleFin3 i (f x i) := by
    ext x i
    simp only [Finset.sum_apply, singleFin3, LinearMap.mkContinuous_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (singleFin3 i).continuous.comp_aestronglyMeasurable (hf i)

private theorem aestronglyMeasurable_smoothToH1Torus3 {T : ℝ} {w : ℝ → Torus3 → Vec3}
    (hw_meas : AEStronglyMeasurable (Function.uncurry w)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hw_sm : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), IsSmoothTorus (w t)) :
    AEStronglyMeasurable
      (fun t ↦ @dite H1Torus3 (IsSmoothTorus (w t)) (Classical.propDecidable _)
        (fun h ↦ smoothToH1Torus3 h) (fun _ ↦ 0))
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let uFun : ℝ → H1Torus3 := fun t ↦ if h : IsSmoothTorus (w t) then smoothToH1Torus3 h else 0
  change AEStronglyMeasurable uFun μI
  refine aestronglyMeasurable_finPi fun i ↦ ?_
  have hwi_meas : AEStronglyMeasurable (Function.uncurry fun t z ↦ w t z i) (μI.prod μT) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw_meas
  have hpi : (2 * Real.pi) ^ 3 ≠ 0 := by positivity
  have hcos_meas (k : Fin 3 → ℤ) :
      AEStronglyMeasurable (fun t ↦ UnitAddTorus.torusCosCoeff (fun z ↦ w t z i) k) μI := by
    rw [show (fun t ↦ UnitAddTorus.torusCosCoeff (fun z ↦ w t z i) k) =
        fun t ↦ ((2 * Real.pi) ^ 3)⁻¹ *
          ∫ z, (UnitAddTorus.mFourier (-k) z).re * w t z i ∂μT from funext fun t ↦ by
      rw [integral_μT_real, UnitAddTorus.torusCosCoeff_def]
      simp only [smul_eq_mul]; field_simp [hpi]]
    exact (((Complex.continuous_re.comp (UnitAddTorus.mFourier (-k)).continuous).comp
      continuous_snd).aestronglyMeasurable.mul hwi_meas).integral_prod_right'.const_mul _
  have hsin_meas (k : Fin 3 → ℤ) :
      AEStronglyMeasurable (fun t ↦ UnitAddTorus.torusSinCoeff (fun z ↦ w t z i) k) μI := by
    rw [show (fun t ↦ UnitAddTorus.torusSinCoeff (fun z ↦ w t z i) k) =
        fun t ↦ ((2 * Real.pi) ^ 3)⁻¹ *
          ∫ z, (UnitAddTorus.mFourier (-k) z).im * w t z i ∂μT from funext fun t ↦ by
      rw [integral_μT_real, UnitAddTorus.torusSinCoeff_def]
      simp only [smul_eq_mul]; field_simp [hpi]]
    exact (((Complex.continuous_im.comp (UnitAddTorus.mFourier (-k)).continuous).comp
      continuous_snd).aestronglyMeasurable.mul hwi_meas).integral_prod_right'.const_mul _
  let approx (R : ℕ) (t : ℝ) : UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1 :=
    ∑ k ∈ symmFreqBox R,
      (UnitAddTorus.torusCosCoeff (fun z ↦ w t z i) k • basisCos k +
        UnitAddTorus.torusSinCoeff (fun z ↦ w t z i) k • basisSin k)
  refine aestronglyMeasurable_of_tendsto_ae (f := approx) atTop (fun R ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((hcos_meas k).smul_const (basisCos k)).add ((hsin_meas k).smul_const (basisSin k))) ?_
  filter_upwards [hw_sm] with t ht
  refine ((UnitAddTorus.PeriodicSobolev.tendsto_freqTrunc (uFun t i)).comp
    tendsto_symmFreqBox).congr fun R ↦ ?_
  dsimp only [Function.comp_apply]
  rw [freqTrunc_symmFreqBox_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hu_ae : ((uFun t i).val : Torus3 → ℝ) =ᵐ[volume] fun z ↦ w t z i := by
    simp only [uFun, dite_eq_left ht, smoothToH1Torus3]
    exact (UnitAddTorus.ae_periodicBoxMeasure_iff (d := 3) (by positivity)).1
      (μT_def ▸ (ht.coord i).memLp 2).coeFn_toLp
  rw [UnitAddTorus.torusCosCoeff_congr_ae hu_ae, UnitAddTorus.torusSinCoeff_congr_ae hu_ae]

/-- **Space-time $L^2((0, T) \times \mathbb{T}^3)$ Aubin–Lions compactness theorem** for
families of smooth periodic vector fields with uniform $L^2(0, T; H^1(\mathbb{T}^3))$ and
$L^2(0, T; L^2(\mathbb{T}^3))$ time-derivative bounds. -/
theorem exists_subseq_tendsto_spaceTime_L2_of_H1_bound
    {T : ℝ} (hT : 0 < T) {W : ℕ → ℝ → Torus3 → Vec3} {DW : ℕ → ℝ → Lp Vec3 2 μT}
    (hW_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (W n))
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hW_sm : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), IsSmoothTorus (W n t))
    (hW_int : ∀ n, IntegrableOn
      (fun t ↦ (∫ z, ‖W n t z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad (W n t) z‖ ^ 2 ∂μT)
      (Set.Ioo 0 T) volume)
    (hW_bd : ∃ C₀ : ℝ, ∀ n,
      ∫ t in Set.Ioo 0 T,
        ((∫ z, ‖W n t z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad (W n t) z‖ ^ 2 ∂μT) ≤ C₀)
    (hDW_mem : ∀ n, MemLp (DW n) 2 (volume.restrict (Set.Ioo 0 T)))
    (hDW_bd : ∃ C₁ : ℝ, ∀ n, ∫ t in Set.Ioo 0 T, ‖DW n t‖ ^ 2 ≤ C₁)
    (hanti : ∀ n, ∃ c : Lp Vec3 2 μT, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∃ ht : MemLp (W n t) 2 μT, ht.toLp (W n t) = c + ∫ s in (0 : ℝ)..t, DW n s) :
    ∃ (φ : ℕ → ℕ) (w_lim : ℝ → Torus3 → Vec3),
      StrictMono φ ∧
      AEStronglyMeasurable (Function.uncurry w_lim)
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      Tendsto (fun k ↦ eLpNorm (fun p : ℝ × Torus3 ↦ W (φ k) p.1 p.2 - w_lim p.1 p.2) 2
        ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) := by
  classical
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C₀, hC₀⟩ := hW_bd; obtain ⟨C₁, hC₁⟩ := hDW_bd
  let uFun (n : ℕ) (t : ℝ) : H1Torus3 :=
    if h : IsSmoothTorus (W n t) then smoothToH1Torus3 h else 0
  have hu_meas (n : ℕ) : AEStronglyMeasurable (uFun n) μI :=
    aestronglyMeasurable_smoothToH1Torus3 (hW_meas n) (hW_sm n)
  have hu_sq_int (n : ℕ) : Integrable (fun t ↦ ‖uFun n t‖ ^ 2) μI := by
    refine (hW_int n).mono' ((hu_meas n).norm.pow 2) ?_
    filter_upwards [hW_sm n] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [uFun, dite_eq_left ht] using norm_sq_smoothToH1Torus3_le ht
  have hu_mem (n : ℕ) : MemLp (uFun n) 2 μI :=
    (memLp_two_iff_integrable_sq_norm (hu_meas n)).2 (hu_sq_int n)
  let u : ℕ → Lp H1Torus3 2 μI := fun n ↦ (hu_mem n).toLp (uFun n)
  have hu_bdd (n : ℕ) : ‖u n‖ ≤ Real.sqrt (max C₀ 0) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [(hu_mem n).norm_toLp_sq]
    exact (integral_mono_ae (hu_sq_int n) (hW_int n) (by
      filter_upwards [hW_sm n] with t ht
      simpa only [uFun, dite_eq_left ht] using norm_sq_smoothToH1Torus3_le ht)).trans
      ((hC₀ n).trans (le_max_left _ _))
  let v : ℕ → Lp L2Torus3 2 μI := fun n ↦
    lpVec3EquivCoord.toContinuousLinearMap.compLp ((hDW_mem n).toLp (DW n))
  have hv_bdd (n : ℕ) : ‖v n‖ ≤ Real.sqrt (max C₁ 0) := by
    have hop : ‖lpVec3EquivCoord.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa only [one_mul, ContinuousLinearEquiv.coe_coe] using norm_lpVec3EquivCoord_le x
    have h1 : ‖v n‖ ≤ ‖(hDW_mem n).toLp (DW n)‖ :=
      (ContinuousLinearMap.norm_compLp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hop)
    refine h1.trans (Real.le_sqrt_of_sq_le ?_)
    rw [(hDW_mem n).norm_toLp_sq]; exact (hC₁ n).trans (le_max_left _ _)
  have hanti' : ∀ n, ∃ c : L2Torus3,
      (fun t ↦ ContinuousLinearMap.id ℝ L2Torus3 (h1ToL2Torus3 (u n t))) =ᵐ[μI]
        fun t ↦ c + ∫ s in (0 : ℝ)..t, v n s := by
    intro n; obtain ⟨c, hc⟩ := hanti n; refine ⟨lpVec3EquivCoord c, ?_⟩
    have hv_ae : (v n : ℝ → L2Torus3) =ᵐ[μI] fun s ↦ lpVec3EquivCoord (DW n s) := by
      filter_upwards [lpVec3EquivCoord.toContinuousLinearMap.coeFn_compLp
        ((hDW_mem n).toLp (DW n)), (hDW_mem n).coeFn_toLp] with s hs1 hs2
      rw [hs1, ContinuousLinearEquiv.coe_coe, hs2]
    have hv_ii : IntervalIntegrable (DW n) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 ((hDW_mem n).integrable one_le_two)
    filter_upwards [(hu_mem n).coeFn_toLp, hW_sm n, hc, ae_restrict_mem measurableSet_Ioo]
      with t hut ht_sm ⟨ht_lp, ht_eq⟩ ht_Ioo
    have hu_eq : u n t = smoothToH1Torus3 ht_sm := by
      rw [hut]; dsimp only [uFun]; rw [dite_eq_left ht_sm]
    have htoLp_eq : ((ht_sm.memLp 2).toLp (W n t)) = ht_lp.toLp (W n t) :=
      Lp.ext ((ht_sm.memLp 2).coeFn_toLp.trans ht_lp.coeFn_toLp.symm)
    rw [ContinuousLinearMap.id_apply, hu_eq, h1ToL2Torus3_smoothToH1Torus3, htoLp_eq, ht_eq,
      map_add]
    congr 1
    have hv_ii_t : IntervalIntegrable (DW n) volume 0 t :=
      hv_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht_Ioo)))
    change lpVec3EquivCoord.toContinuousLinearMap (∫ s in (0 : ℝ)..t, DW n s) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm lpVec3EquivCoord.toContinuousLinearMap
      hv_ii_t]
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc 0 t ⊆ Set.Ioo 0 T := by
      rw [uIoc_of_le ht_Ioo.1.le]; exact Ioc_subset_Ioo_right ht_Ioo.2
    exact ((ae_restrict_iff' measurableSet_Ioo).1 hv_ae).mono fun s hs hmem ↦ (hs (hsub hmem)).symm
  obtain ⟨φ, u_lim, hφ_mono, hφ_tendsto⟩ :=
    TauCeti.exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral (p := 2) (q := 2)
      ENNReal.ofNat_ne_top (by norm_num) isCompactOperator_h1ToL2Torus3
      Function.injective_id hT hu_bdd hv_bdd hanti'
  have hcoord_tendsto (i : Fin 3) :
      ∃ U_lim : Torus3 × ℝ → ℝ, AEStronglyMeasurable U_lim (μT.prod μI) ∧
        Tendsto (fun k ↦ eLpNorm (fun q : Torus3 × ℝ ↦ W (φ k) q.2 q.1 i - U_lim q) 2
          (μT.prod μI)) atTop (𝓝 0) := by
    let castUniv : Lp ℝ 2 μT ≃ₗᵢ[ℝ] Lp ℝ 2 (μT.restrict Set.univ) :=
      lpCastMeasureReal (Measure.restrict_univ (μ := μT)).symm
    let proj_i : L2Torus3 →L[ℝ] Lp ℝ 2 (μT.restrict Set.univ) :=
      castUniv.toLinearIsometry.toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℝ) i)
    have hlim_i : Tendsto (fun k ↦ proj_i.compLp (h1ToL2Torus3.compLp (u (φ k)))) atTop
        (𝓝 (proj_i.compLp u_lim)) :=
      ((proj_i.compLpL 2 μI).continuous.tendsto u_lim).comp hφ_tendsto
    have hst := TauCeti.tendsto_eLpNorm_spaceTime_two_of_tendsto_Lp_Lp hlim_i
      (U := fun k q ↦ W (φ k) q.2 q.1 i)
      (fun k ↦ by
        rw [Measure.restrict_univ]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
          (hW_meas (φ k))).comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving)
      (fun k ↦ by
        filter_upwards [proj_i.coeFn_compLp (h1ToL2Torus3.compLp (u (φ k))),
          h1ToL2Torus3.coeFn_compLp (u (φ k)), (hu_mem (φ k)).coeFn_toLp, hW_sm (φ k)]
          with t h1 h2 h3 ht_sm
        have h_val : u (φ k) t = smoothToH1Torus3 ht_sm := by
          rw [h3]; dsimp only [uFun]; rw [dite_eq_left ht_sm]
        have h_eq : (proj_i.compLp (h1ToL2Torus3.compLp (u (φ k))) t : Torus3 → ℝ) =
            (castUniv ((lpVec3EquivCoord ((ht_sm.memLp 2).toLp (W (φ k) t))) i) : Torus3 → ℝ) := by
          rw [h1, h2]; simp only [proj_i, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, h_val, h1ToL2Torus3_smoothToH1Torus3]; rfl
        rw [h_eq, coeFn_lpCastMeasureReal, Measure.restrict_univ]
        exact ((coeFn_lpVec3EquivCoord ((ht_sm.memLp 2).toLp (W (φ k) t)) i).mp
          ((ht_sm.memLp 2).coeFn_toLp.mono fun z hz2 hz1 ↦ by
            dsimp only at hz1 hz2 ⊢; exact (hz1.trans (congrArg (fun v : Vec3 ↦ v i) hz2)).symm)))
    simpa only [Measure.restrict_univ] using hst
  choose U_lim hU_meas hU_tend using hcoord_tendsto
  let w_lim : ℝ → Torus3 → Vec3 := fun t z ↦ WithLp.toLp 2 fun i : Fin 3 ↦ U_lim i (z, t)
  refine ⟨φ, w_lim, hφ_mono,
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_finPi fun i ↦ (hU_meas i).comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving), ?_⟩
  have hterm_tend (i : Fin 3) : Tendsto (fun k ↦ eLpNorm (fun p : ℝ × Torus3 ↦
      (W (φ k) p.1 p.2 i - U_lim i (p.2, p.1)) • EuclideanSpace.single i (1 : ℝ))
      2 (μI.prod μT)) atTop (𝓝 0) := by
    have hswap (k : ℕ) : eLpNorm (fun p : ℝ × Torus3 ↦
          (W (φ k) p.1 p.2 i - U_lim i (p.2, p.1)) • EuclideanSpace.single i (1 : ℝ))
          2 (μI.prod μT) =
        eLpNorm (fun q : Torus3 × ℝ ↦ W (φ k) q.2 q.1 i - U_lim i q) 2 (μT.prod μI) := by
      have hm_diff : AEStronglyMeasurable
          (fun q : Torus3 × ℝ ↦ W (φ k) q.2 q.1 i - U_lim i q) (μT.prod μI) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
          (hW_meas (φ k))).comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving).sub (hU_meas i)
      have hm_swap := hm_diff.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving
      have h1 := eLpNorm_congr_norm_ae (p := 2)
        ((coordInjectCLM i).continuous.comp_aestronglyMeasurable hm_swap) hm_swap
        (Eventually.of_forall fun p ↦ by
          rw [coordInjectCLM_apply, norm_smul, show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by simp,
            mul_one])
      exact h1.trans (eLpNorm_comp_measurePreserving hm_diff Measure.measurePreserving_swap)
    simp_rw [hswap]; exact hU_tend i
  have hsum_tend : Tendsto (fun k ↦ ∑ i : Fin 3, eLpNorm (fun p : ℝ × Torus3 ↦
      (W (φ k) p.1 p.2 i - U_lim i (p.2, p.1)) • EuclideanSpace.single i (1 : ℝ))
      2 (μI.prod μT)) atTop (𝓝 0) := by
    simp_rw [Fin.sum_univ_three]
    simpa only [zero_add] using ((hterm_tend 0).add (hterm_tend 1)).add (hterm_tend 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend (fun _ ↦ bot_le)
    fun k ↦ ?_
  have hfun : (fun p : ℝ × Torus3 ↦ W (φ k) p.1 p.2 - w_lim p.1 p.2) =
      ∑ i : Fin 3, fun p : ℝ × Torus3 ↦
        (W (φ k) p.1 p.2 i - U_lim i (p.2, p.1)) • EuclideanSpace.single i (1 : ℝ) := by
    ext p j; simp only [Finset.sum_apply]
    change _ = (EuclideanSpace.proj (𝕜 := ℝ) j)
      (∑ i : Fin 3, (W (φ k) p.1 p.2 i - U_lim i (p.2, p.1)) • EuclideanSpace.single i (1 : ℝ))
    rw [map_sum, Finset.sum_eq_single j]
    · simp [w_lim, PiLp.single_eq_same]
    · intro i _ hij; simp [Ne.symm hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hfun]; exact eLpNorm_sum_le one_le_two

end Papers.arxiv_2307_04410

end
