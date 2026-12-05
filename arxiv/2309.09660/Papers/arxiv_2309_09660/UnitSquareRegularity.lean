module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unconditional Unit-Square $H^2$-Regularity and Exact Section 4 Benchmark

This module aligns `unitSquareOpen` with `TauCeti.PDE.unitSquareDomain`, proves unconditional
$H^2$-regularity of the homogeneous Dirichlet Poisson problem on $(0, 1)^2$ via Fourier sine
expansion (`\label{r}`), and verifies the exact Section 4 benchmark
$u(x, y) = \sin(\pi x)\sin(\pi y)$ (`\label{s-1}`).

## Main declarations

* `unitSquareOpens`, `coe_unitSquareDomain_eq_unitSquareOpen`,
  `unitSquareOpens_eq_unitSquareDomain`, `unitSquareOpens_eq_openBox`.
* `exists_wkp2_isWeakSolutionDirichlet_unitSquareOpen`.
* `benchmarkExactFun`, `benchmarkForcingFun`, `benchmarkForcingLp`, `benchmarkExactWkp`,
  `value_benchmarkExactWkp_ae`, `benchmarkExactWkp_firstOrder_mem_w1p0`,
  `benchmarkExactWkp_isWeakSolution`, `benchmarkExactFun_center`, `benchmarkForcingLp_ne_zero`.

## Source correspondence

`main.tex` (`arXiv:2309.09660`, Sections 3–4): `\label{r}` and
`\label{s-1}` (lines 348–400).
-/

public section

namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood PaperLib.FiniteElement.TaylorHood
open scoped ContDiff ENNReal Gradient InnerProductSpace Real RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Domain Alignment Between `unitSquareOpen` and `TauCeti.PDE.unitSquareDomain` -/

section DomainAlignment

private abbrev box0 : Fin 2 → ℝ := fun _ ↦ 0
private abbrev box1 : Fin 2 → ℝ := fun _ ↦ 1
private lemma box0_lt_box1 : ∀ i : Fin 2, box0 i < box1 i := fun _ ↦ zero_lt_one
private abbrev unitBox : Opens Vec2 := TauCeti.PDE.openBox box0 box1

/-- The open unit square `(0, 1)^2 ⊂ Vec2` packaged as a `TopologicalSpace.Opens Vec2`. -/
@[expose] def unitSquareOpens : Opens Vec2 := ⟨unitSquareOpen, isOpen_unitSquareOpen⟩
/-- Definitional expansion of `unitSquareOpens`. -/
theorem unitSquareOpens_def : unitSquareOpens = ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ := rfl
/-- Underlying set of `unitSquareOpens`. -/
@[simp] theorem coe_unitSquareOpens : (unitSquareOpens : Set Vec2) = unitSquareOpen := rfl
/-- `TauCeti.PDE.unitSquareDomain` coincides set-theoretically with `unitSquareOpen`. -/
theorem coe_unitSquareDomain_eq_unitSquareOpen :
    (TauCeti.PDE.unitSquareDomain : Set Vec2) = unitSquareOpen := by
  ext x; rw [SetLike.mem_coe, TauCeti.PDE.unitSquareDomain_def, TauCeti.PDE.mem_openBox_iff,
    Fin.forall_fin_two, mem_unitSquareOpen_iff, mem_Ioo, mem_Ioo]
/-- `unitSquareOpens` equals `TauCeti.PDE.unitSquareDomain`. -/
theorem unitSquareOpens_eq_unitSquareDomain : unitSquareOpens = TauCeti.PDE.unitSquareDomain :=
  Opens.ext coe_unitSquareDomain_eq_unitSquareOpen.symm
/-- `unitSquareOpens` equals `TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)`. -/
theorem unitSquareOpens_eq_openBox :
    unitSquareOpens = TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) :=
  unitSquareOpens_eq_unitSquareDomain.trans TauCeti.PDE.unitSquareDomain_def

end DomainAlignment

/-! ### 2. Sine and Cosine Basis Calculus and Orthogonality on `(0, 1)^2` -/

section SineHessianOrthogonality

private noncomputable abbrev basisVec := EuclideanSpace.basisFun (Fin 2) ℝ
private noncomputable abbrev lamBox := TauCeti.PDE.openBoxDirichletEigenvalue box0 box1
private noncomputable abbrev basisBox := TauCeti.PDE.openBoxSineHilbertBasis box0_lt_box1
private noncomputable abbrev Wkp2 := TauCeti.Wkp volume unitBox 2 2
private noncomputable abbrev W1p2 := TauCeti.W1p volume unitBox 2
private noncomputable abbrev W1p02 := TauCeti.W1p0 volume unitBox 2
private noncomputable abbrev L2Box := Lp ℝ 2 (volume.restrict (unitBox : Set Vec2))

private lemma opNorm_sq_cmm_fin2_le (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Vec2) ℝ) :
    ‖B‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, (B ![basisVec i, basisVec j]) ^ 2 := by
  let σ : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 := ⟨fun r ↦ (r 0, r 1), fun p ↦ ![p.1, p.2],
    fun r ↦ funext fun k ↦ by fin_cases k <;> rfl, fun _ ↦ rfl⟩
  rw [← show ∑ r : Fin 2 → Fin 2, (B fun k ↦ basisVec (r k)) ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, (B ![basisVec i, basisVec j]) ^ 2 by
    rw [← Fintype.sum_prod_type (f := fun p : Fin 2 × Fin 2 ↦ (B ![basisVec p.1, basisVec p.2])^2)]
    exact Fintype.sum_equiv σ _ _ fun r ↦ by congr 2; ext k; fin_cases k <;> rfl]
  have hnn : 0 ≤ ∑ r : Fin 2 → Fin 2, (B fun k ↦ basisVec (r k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMultilinearMap.opNorm_le_bound
      (Real.sqrt_nonneg _) fun v ↦ ?_) 2).trans_eq (Real.sq_sqrt hnn)
  have hexp : B v = ∑ r : Fin 2 → Fin 2,
      (∏ k, inner ℝ (basisVec (r k)) (v k)) * B fun k ↦ basisVec (r k) := by
    conv_lhs => rw [show v = fun k ↦ ∑ i : Fin 2, inner ℝ (basisVec i) (v k) • basisVec i from
      funext fun k ↦ (basisVec.sum_repr' (v k)).symm]
    rw [B.map_sum_finset, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [B.map_smul_univ, smul_eq_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 → Fin 2))
    (fun r ↦ ∏ k, inner ℝ (basisVec (r k)) (v k)) (fun r ↦ B fun k ↦ basisVec (r k))
  rw [show ∑ r : Fin 2 → Fin 2, (∏ k, inner ℝ (basisVec (r k)) (v k)) ^ 2 = (∏ k : Fin 2, ‖v k‖)^2
    by simp_rw [← Finset.prod_pow, ← Fintype.prod_sum fun k i ↦ inner ℝ (basisVec i) (v k) ^ 2]
       exact Finset.prod_congr rfl fun k _ ↦ by
         simpa only [Real.norm_eq_abs, sq_abs] using basisVec.sum_sq_norm_inner_right (v k)] at hcs
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [Real.norm_eq_abs, sq_abs, hexp]; exact hcs.trans_eq (by rw [mul_pow, Real.sq_sqrt hnn]; ring)

private noncomputable def sineMode (m : Fin 2 → ℕ) (x : Vec2) : ℝ :=
  TauCeti.PDE.normalizedBoxSineMode box0 box1 (fun i ↦ m i + 1) x
private noncomputable def cosineMode (m : Fin 2 → ℕ) (x : Vec2) : ℝ :=
  2 * Real.cos (((m 0 + 1 : ℕ) : ℝ) * π * x 0) * Real.cos (((m 1 + 1 : ℕ) : ℝ) * π * x 1)
private lemma sineMode_eq (m : Fin 2 → ℕ) (x : Vec2) : sineMode m x =
    2 * Real.sin (((m 0 + 1 : ℕ) : ℝ) * π * x 0) * Real.sin (((m 1 + 1 : ℕ) : ℝ) * π * x 1) := by
  simp only [sineMode, TauCeti.PDE.normalizedBoxSineMode_apply, TauCeti.PDE.boxSineMode_apply,
    Fin.prod_univ_two, box0, box1, sub_zero, div_one]
  rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
private lemma contDiff_sineMode (m : Fin 2 → ℕ) : ContDiff ℝ ⊤ (sineMode m) :=
  TauCeti.PDE.contDiff_normalizedBoxSineMode box0 box1 (fun i ↦ m i + 1)
private lemma intOn_unitBox {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (unitBox : Set Vec2) volume :=
  (hf.continuousOn.integrableOn_compact
    (TauCeti.PDE.isBounded_openBox box0 box1).isCompact_closure).mono_set subset_closure

private lemma setIntegral_Ioo_cos_mul_cos (p q : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, Real.cos (((p + 1 : ℕ) : ℝ) * π * t) *
      Real.cos (((q + 1 : ℕ) : ℝ) * π * t) = if p = q then 1 / 2 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let g : ℝ → ℝ := fun θ ↦ Real.cos (((p + 1 : ℕ) : ℝ) * θ) * Real.cos (((q + 1 : ℕ) : ℝ) * θ)
  rw [show (fun t : ℝ ↦ Real.cos (((p + 1 : ℕ) : ℝ) * π * t) *
        Real.cos (((q + 1 : ℕ) : ℝ) * π * t)) = fun t ↦ g (π * t) by ext t; simp [g, mul_assoc],
    intervalIntegral.integral_comp_mul_left g Real.pi_ne_zero, mul_zero, mul_one, smul_eq_mul]
  simp_rw [show ∀ θ : ℝ, g θ = (1 / 2 : ℝ) * (Real.cos ((((p : ℤ) - q : ℤ) : ℝ) * θ) +
      Real.cos ((((p + q + 2 : ℕ) : ℤ) : ℝ) * θ)) from fun θ ↦ by
    dsimp only [g]; rw [show (((p : ℤ) - q : ℤ) : ℝ) * θ = ((p + 1 : ℕ) : ℝ) * θ -
      ((q + 1 : ℕ) : ℝ) * θ by push_cast; ring, show (((p + q + 2 : ℕ) : ℤ) : ℝ) * θ =
      ((p + 1 : ℕ) : ℝ) * θ + ((q + 1 : ℕ) : ℝ) * θ by push_cast; ring,
      ← Real.two_mul_cos_mul_cos]; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 π)
      (Continuous.intervalIntegrable (by fun_prop) 0 π),
    TauCeti.integral_cos_int_mul ((p : ℤ) - q), TauCeti.integral_cos_int_mul (p + q + 2 : ℕ),
    ite_eq_right (by omega : ((p + q + 2 : ℕ) : ℤ) ≠ 0), add_zero]
  by_cases hpq : p = q
  · rw [ite_eq_left (by omega : (p : ℤ) - q = 0), ite_eq_left hpq]; norm_num; field_simp
  · rw [ite_eq_right (by omega : (p : ℤ) - q ≠ 0), ite_eq_right hpq]; norm_num

private lemma setIntegral_cosineMode_mul (m m' : Fin 2 → ℕ) :
    ∫ x in (unitBox : Set Vec2), cosineMode m x * cosineMode m' x = if m = m' then 1 else 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
      (volume.restrict (unitBox : Set Vec2))
      (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi, ← show (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) = (unitBox : Set Vec2) by ext x; simp [unitBox]]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  let fc : Fin 2 → ℝ → ℝ := fun i t ↦
    Real.cos (((m i + 1 : ℕ) : ℝ) * π * t) * Real.cos (((m' i + 1 : ℕ) : ℝ) * π * t)
  simp_rw [show ∀ x : Vec2, cosineMode m x * cosineMode m' x = 4 * ∏ i : Fin 2, fc i (x i) from
    fun x ↦ by simp only [cosineMode, fc, Fin.prod_univ_two]; ring, integral_const_mul]
  rw [show (∫ x in (unitBox : Set Vec2), ∏ i : Fin 2, fc i (x i)) =
      ∏ i : Fin 2, ∫ t in Ioo (0 : ℝ) 1, fc i t by
    rw [← integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 ↦ volume.restrict (Ioo (0 : ℝ) 1)) fc,
      ← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]; rfl,
    Fin.prod_univ_two, setIntegral_Ioo_cos_mul_cos, setIntegral_Ioo_cos_mul_cos]
  by_cases hmm : m = m'
  · subst hmm; simp; norm_num
  · rw [ite_eq_right hmm]; rcases (show m 0 ≠ m' 0 ∨ m 1 ≠ m' 1 by
      by_contra h; push Not at h; exact hmm (funext fun i ↦ by fin_cases i <;> tauto)) with
      h | h <;> simp [h]

private lemma fderiv_eq_deriv_line {f : Vec2 → ℝ} {x : Vec2} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) {d : ℝ} (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • basisVec i)) d 0) :
    fderiv ℝ f x (basisVec i) = d :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add x)
    (by simp)).unique hd
private lemma hasDerivAt_coord0 (C : ℝ) {f df : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (df s) s)
    (g : ℝ → ℝ) (a b : ℝ) (x : Vec2) :
    HasDerivAt (fun t : ℝ ↦ C * f (a * (x + t • basisVec 0) 0) * g (b * (x + t • basisVec 0) 1))
      (C * a * df (a * x 0) * g (b * x 1)) 0 := by
  rw [show (fun t : ℝ ↦ C * f (a * (x + t • basisVec 0) 0) * g (b * (x + t • basisVec 0) 1)) =
      fun t : ℝ ↦ C * g (b * x 1) * f (a * x 0 + a * t) by ext t; simp [mul_add]; ring]
  have h0 : HasDerivAt (fun t : ℝ ↦ a * x 0 + a * t) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add (a * x 0)
  exact (((hf (a * x 0)).comp_of_eq 0 h0 (by ring)).const_mul
    (C * g (b * x 1))).congr_deriv (by ring)
private lemma hasDerivAt_coord1 (C : ℝ) (f : ℝ → ℝ) {g dg : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (dg s) s) (a b : ℝ) (x : Vec2) :
    HasDerivAt (fun t : ℝ ↦ C * f (a * (x + t • basisVec 1) 0) * g (b * (x + t • basisVec 1) 1))
      (C * b * f (a * x 0) * dg (b * x 1)) 0 := by
  rw [show (fun t : ℝ ↦ C * f (a * (x + t • basisVec 1) 0) * g (b * (x + t • basisVec 1) 1)) =
      fun t : ℝ ↦ C * f (a * x 0) * g (b * x 1 + b * t) by ext t; simp [mul_add]]
  have h1 : HasDerivAt (fun t : ℝ ↦ b * x 1 + b * t) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add (b * x 1)
  exact (((hg (b * x 1)).comp_of_eq 0 h1 (by ring)).const_mul
    (C * f (a * x 0))).congr_deriv (by ring)

private noncomputable def hessCoeff (i j : Fin 2) (m : Fin 2 → ℕ) : ℝ :=
  if i = j then -((((m i + 1 : ℕ) : ℝ) * π) ^ 2)
  else (((m 0 + 1 : ℕ) : ℝ) * π) * (((m 1 + 1 : ℕ) : ℝ) * π)
private noncomputable def hessMode (i j : Fin 2) (m : Fin 2 → ℕ) : Vec2 → ℝ :=
  if i = j then sineMode m else cosineMode m
private lemma continuous_hessMode (i j : Fin 2) (m : Fin 2 → ℕ) : Continuous (hessMode i j m) := by
  by_cases hij : i = j <;> simp only [hessMode, hij, ↓reduceIte]
  · exact (contDiff_sineMode m).continuous
  · have : Continuous fun x : Vec2 ↦ x 0 := PiLp.continuous_apply 2 _ 0
    have : Continuous fun x : Vec2 ↦ x 1 := PiLp.continuous_apply 2 _ 1; unfold cosineMode; fun_prop

private lemma iteratedFDeriv_two_sineMode_basisVec (m : Fin 2 → ℕ) (x : Vec2) (i j : Fin 2) :
    iteratedFDeriv ℝ 2 (sineMode m) x ![basisVec i, basisVec j] =
      hessCoeff i j m * hessMode i j m x := by
  let ω0 : ℝ := ((m 0 + 1 : ℕ) : ℝ) * π; let ω1 : ℝ := ((m 1 + 1 : ℕ) : ℝ) * π
  have hdf0 : ∀ y, fderiv ℝ (sineMode m) y (basisVec 0) =
      2 * ω0 * Real.cos (ω0 * y 0) * Real.sin (ω1 * y 1) := fun y ↦
    fderiv_eq_deriv_line ((contDiff_sineMode m).differentiable (by simp) y) 0 <| by
      simpa only [sineMode_eq, ω0, ω1] using hasDerivAt_coord0 2 Real.hasDerivAt_sin _ ω0 ω1 y
  have hdf1 : ∀ y, fderiv ℝ (sineMode m) y (basisVec 1) =
      2 * ω1 * Real.sin (ω0 * y 0) * Real.cos (ω1 * y 1) := fun y ↦
    fderiv_eq_deriv_line ((contDiff_sineMode m).differentiable (by simp) y) 1 <| by
      simpa only [sineMode_eq, ω0, ω1] using hasDerivAt_coord1 2 _ Real.hasDerivAt_sin ω0 ω1 y
  have hdf : DifferentiableAt ℝ (fderiv ℝ (sineMode m)) x :=
    (((contDiff_sineMode m).of_le le_top : ContDiff ℝ 2 _).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero x
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp x hdf.hasFDerivAt
  rw [iteratedFDeriv_two_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).comp
    (fderiv ℝ (fderiv ℝ (sineMode m)) x)) (basisVec i) = _
  rw [← hcomp.fderiv]; refine fderiv_eq_deriv_line hcomp.differentiableAt i ?_
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact ((hasDerivAt_coord0 (2 * ω0) Real.hasDerivAt_cos Real.sin ω0 ω1 x).congr_deriv
      (by simp [hessCoeff, hessMode, sineMode_eq, ω0, ω1]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simpa only [Function.comp_apply,
        ContinuousLinearMap.apply_apply, Fin.mk_zero] using hdf0 (x + t • basisVec 0))
  · exact ((hasDerivAt_coord0 (2 * ω1) Real.hasDerivAt_sin Real.cos ω0 ω1 x).congr_deriv
      (by simp [hessCoeff, hessMode, cosineMode, ω0, ω1, zero_ne_one]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simpa only [Function.comp_apply,
        ContinuousLinearMap.apply_apply, Fin.mk_zero, Fin.mk_one] using hdf1 (x + t • basisVec 0))
  · exact ((hasDerivAt_coord1 (2 * ω0) Real.cos Real.hasDerivAt_sin ω0 ω1 x).congr_deriv
      (by simp [hessCoeff, hessMode, cosineMode, ω0, ω1, one_ne_zero]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simpa only [Function.comp_apply,
        ContinuousLinearMap.apply_apply, Fin.mk_zero, Fin.mk_one] using hdf0 (x + t • basisVec 1))
  · exact ((hasDerivAt_coord1 (2 * ω1) Real.sin Real.hasDerivAt_cos ω0 ω1 x).congr_deriv
      (by simp [hessCoeff, hessMode, sineMode_eq, ω0, ω1]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simpa only [Function.comp_apply,
        ContinuousLinearMap.apply_apply, Fin.mk_one] using hdf1 (x + t • basisVec 1))

private lemma setIntegral_hessMode_mul (i j : Fin 2) (m m' : Fin 2 → ℕ) :
    ∫ x in (unitBox : Set Vec2), hessMode i j m x * hessMode i j m' x =
      if m = m' then 1 else 0 := by
  by_cases hij : i = j <;> simp only [hessMode, hij, ↓reduceIte]
  · by_cases hmm : m = m'
    · subst hmm; simp only [↓reduceIte]; simp_rw [← sq]
      exact TauCeti.PDE.setIntegral_sq_normalizedBoxSineMode box0_lt_box1 (fun _ ↦ Nat.succ_pos _)
    · rw [ite_eq_right hmm]; exact TauCeti.PDE.setIntegral_normalizedBoxSineMode_mul_eq_zero
        box0_lt_box1 (fun _ ↦ Nat.succ_pos _) (fun _ ↦ Nat.succ_pos _)
        fun h ↦ hmm (funext fun r ↦ Nat.succ.inj (congrFun h r))
  · exact setIntegral_cosineMode_mul m m'

private lemma sum_hessCoeff_sq (m : Fin 2 → ℕ) :
    ∑ i : Fin 2, ∑ j : Fin 2, (hessCoeff i j m) ^ 2 = (lamBox m) ^ 2 := by
  dsimp only [lamBox]; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  simp only [hessCoeff, ↓reduceIte, box0, box1, sub_zero, div_one, zero_ne_one, one_ne_zero]; ring

end SineHessianOrthogonality

/-! ### 3. Unconditional Dirichlet $H^2$-Regularity on `(0, 1)^2` -/
section UnitSquareH2Regularity

private lemma one_le_lamBox (m : Fin 2 → ℕ) : 1 ≤ lamBox m := by
  dsimp only [lamBox]; rw [TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  simp only [box0, box1, sub_zero, div_one]
  have hm : (1 : ℝ) ≤ ((m 0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m 0)
  have h0 : (1 : ℝ) ≤ ((m 0 + 1 : ℕ) : ℝ) * π := by nlinarith [Real.two_le_pi]
  nlinarith [sq_nonneg (((m 1 + 1 : ℕ) : ℝ) * π)]

private lemma integral_hessSq_line (F : Finset (Fin 2 → ℕ)) (α : (Fin 2 → ℕ) → ℝ) (i j : Fin 2) :
    (∫ x in (unitBox : Set Vec2), (∑ m ∈ F, α m * (hessCoeff i j m * hessMode i j m x)) ^ 2) =
      ∑ m ∈ F, (α m) ^ 2 * (hessCoeff i j m) ^ 2 := by
  have hcm : ∀ m m', Continuous fun x : Vec2 ↦ (α m * α m' * hessCoeff i j m * hessCoeff i j m') *
      (hessMode i j m x * hessMode i j m' x) := fun m m' ↦
    continuous_const.mul ((continuous_hessMode i j m).mul (continuous_hessMode i j m'))
  simp_rw [show ∀ x : Vec2, (∑ m ∈ F, α m * (hessCoeff i j m * hessMode i j m x)) ^ 2 =
      ∑ m ∈ F, ∑ m' ∈ F, (α m * α m' * hessCoeff i j m * hessCoeff i j m') *
        (hessMode i j m x * hessMode i j m' x) from fun x ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    MeasureTheory.integral_finsetSum _ fun m _ ↦
      intOn_unitBox (continuous_finsetSum F fun m' _ ↦ hcm m m')]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun m' _ ↦ intOn_unitBox (hcm m m')]
  simp_rw [integral_const_mul, setIntegral_hessMode_mul,
    show ∀ m', (α m * α m' * hessCoeff i j m * hessCoeff i j m') * (if m = m' then (1:ℝ) else 0)
      = if m' = m then (α m) ^ 2 * (hessCoeff i j m) ^ 2 else 0 from fun m' ↦ by
      by_cases hmm : m' = m <;> [subst hmm; skip] <;> simp [*, Ne.symm]; ring,
    Finset.sum_ite_eq' F m, ite_eq_left hm]

private lemma norm_iteratedGradient_sum_sineMode_sq (e : (Fin 2 → ℕ) → Wkp2)
    (he : ∀ m, (TauCeti.Wkp.value 2 (e m) : Vec2 → ℝ) =ᵐ[volume.restrict (unitBox : Set Vec2)]
      sineMode m) (α : (Fin 2 → ℕ) → ℝ) (F : Finset (Fin 2 → ℕ)) :
    ‖TauCeti.Wkp.iteratedGradient 1 (∑ m ∈ F, α m • e m)‖ ^ 2 ≤
      ∑ m ∈ F, (α m) ^ 2 * (lamBox m) ^ 2 := by
  let Φ : Vec2 → ℝ := fun x ↦ ∑ m ∈ F, (α m • sineMode m) x
  have hΦ_cd : ContDiff ℝ ⊤ Φ := ContDiff.sum fun m _ ↦ contDiff_const.smul (contDiff_sineMode m)
  have hΦ_cdOn : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) Φ (unitBox : Set Vec2) := by
    simpa using (hΦ_cd.of_le le_top).contDiffOn
  have hsmul : ∀ m, (TauCeti.Wkp.value 2 (α m • e m) : Vec2 → ℝ)
      =ᵐ[volume.restrict (unitBox : Set Vec2)] fun x ↦ (α m • sineMode m) x := fun m ↦ by
    rw [TauCeti.Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul (α m) (TauCeti.Wkp.value 2 (e m)), he m] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]; rfl
  have hS_ae : (TauCeti.Wkp.value 2 (∑ m ∈ F, α m • e m) : Vec2 → ℝ)
      =ᵐ[volume.restrict (unitBox : Set Vec2)] Φ := by
    filter_upwards [TauCeti.Wkp.value_finsetSum_ae 2 F (fun m ↦ α m • e m),
      ae_all_iff.2 hsmul] with x hsum hm_eq; rw [hsum]; exact Finset.sum_congr rfl fun m _ ↦ hm_eq m
  rw [TauCeti.Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 1 _ hΦ_cdOn hS_ae]
  have hmem := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 _ hΦ_cdOn hS_ae 2 le_rfl
  rw [(Lp.norm_eq_lpNorm_of_ae_eq hmem.coeFn_toLp).symm, hmem.norm_toLp_sq]
  have hderiv_sum : ∀ x (i j : Fin 2), iteratedFDeriv ℝ 2 Φ x ![basisVec i, basisVec j] =
      ∑ m ∈ F, α m * (hessCoeff i j m * hessMode i j m x) := fun x i j ↦ by
    rw [show Φ = fun y ↦ ∑ m ∈ F, (α m • sineMode m) y from rfl,
      iteratedFDeriv_sum (f := fun m y ↦ (α m • sineMode m) y) (i := 2) fun m _ ↦
        (contDiff_const.smul (contDiff_sineMode m)).of_le le_top]
    simp only [Finset.sum_apply, sum_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [iteratedFDeriv_const_smul_apply ((contDiff_sineMode m).of_le le_top).contDiffAt,
      smul_apply, smul_eq_mul, iteratedFDeriv_two_sineMode_basisVec]
  have hcont_ij : ∀ i j : Fin 2, Continuous fun x : Vec2 ↦
      (∑ m ∈ F, α m * (hessCoeff i j m * hessMode i j m x)) ^ 2 := fun i j ↦
    (continuous_finsetSum F fun m _ ↦
      continuous_const.mul (continuous_const.mul (continuous_hessMode i j m))).pow 2
  refine (setIntegral_mono_on (intOn_unitBox ((hΦ_cd.continuous_iteratedFDeriv le_top).norm.pow 2))
    (by simp_rw [hderiv_sum]; exact intOn_unitBox (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ hcont_ij i j))
    (TauCeti.PDE.openBox box0 box1).isOpen.measurableSet
    fun x _ ↦ opNorm_sq_cmm_fin2_le (iteratedFDeriv ℝ 2 Φ x)).trans_eq ?_
  simp_rw [hderiv_sum, MeasureTheory.integral_finsetSum _ fun i _ ↦
    intOn_unitBox (continuous_finsetSum Finset.univ fun j _ ↦ hcont_ij i j),
    show ∀ i : Fin 2, (∫ x in (unitBox : Set Vec2),
      ∑ j : Fin 2, (∑ m ∈ F, α m * (hessCoeff i j m * hessMode i j m x)) ^ 2) =
      ∑ j : Fin 2, ∑ m ∈ F, (α m) ^ 2 * (hessCoeff i j m) ^ 2 from fun i ↦ by
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ intOn_unitBox (hcont_ij i j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_hessSq_line F α i j]
  calc ∑ i : Fin 2, ∑ j : Fin 2, ∑ m ∈ F, (α m) ^ 2 * (hessCoeff i j m) ^ 2
      = ∑ m ∈ F, ∑ i : Fin 2, ∑ j : Fin 2, (α m) ^ 2 * (hessCoeff i j m) ^ 2 := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ = ∑ m ∈ F, (α m) ^ 2 * (lamBox m) ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by simp_rw [← Finset.mul_sum, sum_hessCoeff_sq]

private lemma energyFormH1_lap_finsetSum {ι : Type*} (F : Finset ι) (u : ι → W1p2) (v : W1p2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (∑ m ∈ F, u m) v =
      ∑ m ∈ F, TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u m) v := by
  induction F using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, TauCeti.PDE.energyFormH1_zero_left]
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; simp_rw [
      TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, TauCeti.W1p.gradient_add, inner_add_left]
private lemma firstOrder_finsetSum_smul {ι : Type*} (F : Finset ι) (α : ι → ℝ)
    (e : ι → Wkp2) (u : ι → W1p2) (he : ∀ m, TauCeti.Wkp.firstOrder 1 (e m) = u m) :
    TauCeti.Wkp.firstOrder 1 (∑ m ∈ F, α m • e m) = ∑ m ∈ F, α m • u m := by
  rw [← TauCeti.Wkp.firstOrderL_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, TauCeti.Wkp.firstOrderL_apply, he m]
private lemma energyFormH1_sum_sineMode (u0 : (Fin 2 → ℕ) → W1p02)
    (hu0_val : ∀ m, TauCeti.W1p.value (u0 m : W1p2) = basisBox m)
    (hu0_eq : ∀ m (v : W1p02), TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u0 m : W1p2) (v : W1p2) =
      lamBox m * ⟪TauCeti.W1p.value (u0 m : W1p2), TauCeti.W1p.value (v : W1p2)⟫_ℝ)
    (c : (Fin 2 → ℕ) → ℝ) (F : Finset (Fin 2 → ℕ)) (v : W1p02) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (∑ m ∈ F, (c m / lamBox m) • (u0 m : W1p2)) (v : W1p2) =
      ⟪∑ m ∈ F, c m • basisBox m, TauCeti.W1p.value (v : W1p2)⟫_ℝ := by
  rw [energyFormH1_lap_finsetSum, sum_inner]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hne : lamBox m ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_lamBox m)).ne'
  rw [TauCeti.PDE.energyFormH1_smul_left, hu0_eq m v, hu0_val m,
    real_inner_smul_left (x := basisBox m), ← mul_assoc, div_mul_cancel₀ _ hne]

private lemma norm_sum_sineMode_sq (u0 : (Fin 2 → ℕ) → W1p02)
    (hu0_val : ∀ m, TauCeti.W1p.value (u0 m : W1p2) = basisBox m)
    (hu0_eq : ∀ m (v : W1p02), TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u0 m : W1p2) (v : W1p2) =
      lamBox m * ⟪TauCeti.W1p.value (u0 m : W1p2), TauCeti.W1p.value (v : W1p2)⟫_ℝ)
    (e : (Fin 2 → ℕ) → Wkp2) (he : ∀ m, (TauCeti.Wkp.value 2 (e m) : Vec2 → ℝ)
      =ᵐ[volume.restrict (unitBox : Set Vec2)] sineMode m)
    (he_first : ∀ m, TauCeti.Wkp.firstOrder 1 (e m) = (u0 m : W1p2))
    (c : (Fin 2 → ℕ) → ℝ) (F : Finset (Fin 2 → ℕ)) :
    ‖∑ m ∈ F, (c m / lamBox m) • e m‖ ^ 2 ≤ 3 * ∑ m ∈ F, (c m) ^ 2 := by
  let α : (Fin 2 → ℕ) → ℝ := fun m ↦ c m / lamBox m; let S : Wkp2 := ∑ m ∈ F, α m • e m
  have hlam_ne : ∀ m, lamBox m ≠ 0 := fun m ↦ (lt_of_lt_of_le zero_lt_one (one_le_lamBox m)).ne'
  have hS_first : TauCeti.Wkp.firstOrder 1 S = ∑ m ∈ F, α m • (u0 m : W1p2) :=
    firstOrder_finsetSum_smul F α e (fun m ↦ (u0 m : W1p2)) he_first
  have hS_mem : TauCeti.Wkp.firstOrder 1 S ∈ TauCeti.w1p0Submodule volume unitBox 2 := by
    rw [hS_first]; exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (u0 m).2
  have hval : TauCeti.Wkp.value 2 S = ∑ m ∈ F, α m • basisBox m := by
    rw [← TauCeti.Wkp.valueL_apply, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, TauCeti.Wkp.valueL_apply, ← TauCeti.Wkp.value_firstOrder, he_first m, hu0_val m]
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq,
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (TauCeti.Wkp.lowerOrder 1 S),
    TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one]
  have hval_sq : ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 S)‖ ^ 2 = ∑ m ∈ F, (α m) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.Wkp.value_firstOrder, hval,
      basisBox.orthonormal.inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
  have hgrad_sq : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 S)‖ ^ 2 =
      ∑ m ∈ F, (c m) ^ 2 / lamBox m := by
    have heq := energyFormH1_sum_sineMode u0 hu0_val hu0_eq c F ⟨TauCeti.Wkp.firstOrder 1 S, hS_mem⟩
    change TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (∑ m ∈ F, α m • (u0 m : W1p2)) (TauCeti.Wkp.firstOrder 1 S) = _ at heq
    rw [← hS_first, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
      at heq; rw [heq, TauCeti.Wkp.value_firstOrder, hval, basisBox.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [α]; ring
  have hig : ‖TauCeti.Wkp.iteratedGradient 1 S‖ ^ 2 ≤ ∑ m ∈ F, (c m) ^ 2 :=
    (norm_iteratedGradient_sum_sineMode_sq e he α F).trans_eq <| Finset.sum_congr rfl fun m _ ↦
      by dsimp only [α]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (hlam_ne m))]
  have h1 : ∑ m ∈ F, (α m) ^ 2 ≤ ∑ m ∈ F, (c m) ^ 2 := Finset.sum_le_sum fun m _ ↦ by
    dsimp only [α]; rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith [one_le_lamBox m])
  have h2 : ∑ m ∈ F, (c m) ^ 2 / lamBox m ≤ ∑ m ∈ F, (c m) ^ 2 := Finset.sum_le_sum fun m _ ↦
    div_le_self (sq_nonneg _) (one_le_lamBox m)
  linarith [hval_sq, hgrad_sq, hig]

private lemma l2_inner_eq_real_inner {U : Opens Vec2}
    (f g : Lp ℝ 2 (volume.restrict (U : Set Vec2))) :
    ∫ x in (U : Set Vec2), f x * g x = ⟪f, g⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma exists_wkp2_isWeakSolutionDirichlet_unitBox (g : L2Box) :
    ∃ w : Wkp2, ∃ hw0 : TauCeti.Wkp.firstOrder 1 w ∈ TauCeti.w1p0Submodule volume unitBox 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 g ⟨TauCeti.Wkp.firstOrder 1 w, hw0⟩ ∧
      ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤ ‖g‖ := by
  let c : (Fin 2 → ℕ) → ℝ := fun m ↦ basisBox.repr g m; let α := fun m ↦ c m / lamBox m
  have hlam_ne : ∀ m, lamBox m ≠ 0 := fun m ↦ (lt_of_lt_of_le zero_lt_one (one_le_lamBox m)).ne'
  choose e he_ae using fun m : Fin 2 → ℕ ↦
    TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := unitBox)
      (p := 2) 2 isOpen_univ ((contDiff_sineMode m).of_le le_top).contDiffOn
      (TauCeti.PDE.isBounded_openBox box0 box1).isCompact_closure subset_closure (subset_univ _)
  choose u0 hu0_val hu0_eq using TauCeti.PDE.exists_w1p0_openBoxSineHilbertBasis box0_lt_box1
  have he_first : ∀ m, TauCeti.Wkp.firstOrder 1 (e m) = (u0 m : W1p2) := fun m ↦
    TauCeti.W1p.ext_value <| by
      rw [TauCeti.Wkp.value_firstOrder, hu0_val m]
      exact Lp.ext ((he_ae m).trans (TauCeti.PDE.coeFn_openBoxSineHilbertBasis box0_lt_box1 m).symm)
  let S : Finset (Fin 2 → ℕ) → Wkp2 := fun F ↦ ∑ m ∈ F, α m • e m
  have hS_first : ∀ F, TauCeti.Wkp.firstOrder 1 (S F) = ∑ m ∈ F, α m • (u0 m : W1p2) := fun F ↦
    firstOrder_finsetSum_smul F α e (fun m ↦ (u0 m : W1p2)) he_first
  have hS_mem : ∀ F, TauCeti.Wkp.firstOrder 1 (S F) ∈ TauCeti.w1p0Submodule volume unitBox 2 :=
    fun F ↦ by rw [hS_first F]; exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (u0 m).2
  have hhasSum_c2 : HasSum (fun m ↦ (c m) ^ 2) (‖g‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq g]; refine (basisBox.hasSum_inner_mul_inner g g).congr_fun
      fun m ↦ by dsimp only [c]; rw [real_inner_comm, ← basisBox.repr_apply_apply g m, ← sq]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (show CauchySeq S by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨F₀, hF₀⟩ :=
      hhasSum_c2.summable.vanishing (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < ε ^ 2 / 12))
    refine ⟨F₀, fun F₁ hF₁ F₂ hF₂ ↦ ?_⟩
    have hsub : ∀ F, F₀ ≤ F → dist (S F) (S F₀) < ε / 2 := fun F hFF₀ ↦ by
      have hball := hF₀ (F \ F₀) Finset.sdiff_disjoint
      rw [mem_ball_zero_iff, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hball
      rw [dist_eq_norm, show S F - S F₀ = S (F \ F₀) by
        dsimp only [S]; rw [← Finset.sum_sdiff hFF₀, add_sub_cancel_right]]
      have hnsq : ‖S (F \ F₀)‖ ^ 2 < (ε / 2) ^ 2 :=
        (norm_sum_sineMode_sq u0 hu0_val hu0_eq e he_ae he_first c (F \ F₀)).trans_lt (by
          rw [show (ε / 2) ^ 2 = 3 * (ε ^ 2 / 12) by ring]
          exact mul_lt_mul_of_pos_left hball three_pos)
      nlinarith [norm_nonneg (S (F \ F₀))]
    exact (dist_triangle_right _ _ _).trans_lt (by linarith [hsub F₁ hF₁, hsub F₂ hF₂]))
  have hw0 : TauCeti.Wkp.firstOrder 1 w ∈ TauCeti.w1p0Submodule volume unitBox 2 :=
    (TauCeti.w1p0Submodule volume unitBox 2).isClosed.mem_of_tendsto (by
      simp_rw [← TauCeti.Wkp.firstOrderL_apply]; exact (((TauCeti.Wkp.firstOrderL (mu := volume)
        (Omega := unitBox) (p := 2) 1).continuous.tendsto w).comp hw)) (Eventually.of_forall hS_mem)
  have hig_bound : ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤ ‖g‖ := by
    refine le_of_tendsto_of_tendsto' (by
      simp_rw [← TauCeti.Wkp.iteratedGradientL_apply]; exact (((TauCeti.Wkp.iteratedGradientL
        (mu := volume) (Omega := unitBox) (p := 2) 1).continuous.norm.tendsto w).comp hw))
      tendsto_const_nhds fun F ↦ ?_
    dsimp only [Function.comp_apply]; rw [TauCeti.Wkp.iteratedGradientL_apply]
    have hig_F : ‖TauCeti.Wkp.iteratedGradient 1 (S F)‖ ^ 2 ≤ ∑ m ∈ F, (c m) ^ 2 :=
      (norm_iteratedGradient_sum_sineMode_sq e he_ae α F).trans_eq <| Finset.sum_congr rfl
        fun m _ ↦ by dsimp only [α]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (hlam_ne m))]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| hig_F.trans
      ((hhasSum_c2.summable.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans_eq hhasSum_c2.tsum_eq)
  refine ⟨w, hw0, (TauCeti.PDE.isWeakSolutionDirichlet_iff g ⟨TauCeti.Wkp.firstOrder 1 w, hw0⟩).2
    fun v ↦ ?_, hig_bound⟩
  have hL_tend : Tendsto (fun F ↦ TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (TauCeti.Wkp.firstOrder 1 (S F)) (v : W1p2)) atTop (nhds
      (TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (TauCeti.Wkp.firstOrder 1 w) (v : W1p2))) := by
    simp_rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, ← TauCeti.W1p.gradientL_apply,
      ← TauCeti.Wkp.firstOrderL_apply]
    exact ((Continuous.inner ((TauCeti.W1p.gradientL (mu := volume) (Omega := unitBox) (p := 2)
      ).comp (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := unitBox) (p := 2) 1)).continuous
      continuous_const).tendsto w).comp hw
  have hR_tend := (Continuous.inner (𝕜 := ℝ) continuous_id
    (continuous_const (y := TauCeti.W1p.value (v : W1p2))) |>.tendsto g).comp
    (basisBox.hasSum_repr g)
  have huniq := tendsto_nhds_unique hL_tend (hR_tend.congr fun F ↦ by
    change ⟪∑ m ∈ F, c m • basisBox m, TauCeti.W1p.value (v : W1p2)⟫_ℝ = _
    rw [← energyFormH1_sum_sineMode u0 hu0_val hu0_eq c F v, ← hS_first F])
  dsimp only [id_eq] at huniq
  rw [huniq, ← l2_inner_eq_real_inner g (TauCeti.W1p.value (v : W1p2))]

/-- **Unconditional Dirichlet $H^2$-regularity on the open unit square `(0, 1)^2`**
(`\label{r}`): for every forcing $g \in L^2((0, 1)^2)$, there exists a weak Dirichlet solution
$w \in W^{2,2}((0, 1)^2)$ with $w \in W^{1,2}_0((0, 1)^2)$ solving $-\Delta w = g$ weakly and
satisfying $\|D^2 w\|_{L^2((0, 1)^2)} \le \|g\|_{L^2((0, 1)^2)}$. -/
theorem exists_wkp2_isWeakSolutionDirichlet_unitSquareOpen
    (g : Lp ℝ 2 (volume.restrict unitSquareOpen)) :
    ∃ w : TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 2,
      ∃ hw0 : TauCeti.Wkp.firstOrder 1 w ∈
          TauCeti.w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2,
        TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 g
          ⟨TauCeti.Wkp.firstOrder 1 w, hw0⟩ ∧
        ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤ ‖g‖ := by
  have hgen : ∀ (Ω : Opens Vec2) (_ : Ω = unitBox) (f : Lp ℝ 2 (volume.restrict (Ω : Set Vec2))),
      ∃ w : TauCeti.Wkp volume Ω 2 2,
        ∃ hw0 : TauCeti.Wkp.firstOrder 1 w ∈ TauCeti.w1p0Submodule volume Ω 2,
          TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f ⟨TauCeti.Wkp.firstOrder 1 w, hw0⟩ ∧
          ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤ ‖f‖ := by
    rintro Ω rfl f; exact exists_wkp2_isWeakSolutionDirichlet_unitBox f
  exact hgen unitSquareOpens unitSquareOpens_eq_openBox g

end UnitSquareH2Regularity

/-! ### 4. Concrete Section 4 Benchmark Solution (`\label{s-1}`) -/
section Section4Benchmark

/-- Exact Section 4 benchmark solution $u(x, y) = \sin(\pi x)\sin(\pi y)$ on `(0, 1)^2`
(`\label{s-1}`). -/
@[expose] noncomputable def benchmarkExactFun (x : Vec2) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)
/-- Definitional expansion of `benchmarkExactFun`. -/
theorem benchmarkExactFun_def :
    benchmarkExactFun = fun x : Vec2 ↦ Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl
/-- Pointwise evaluation of `benchmarkExactFun`. -/
@[simp] theorem benchmarkExactFun_apply (x : Vec2) :
    benchmarkExactFun x = Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl
private lemma benchmarkExactFun_eq_smul_sineMode :
    benchmarkExactFun = (1 / 2 : ℝ) • sineMode (fun _ ↦ 0) := by
  ext x; rw [benchmarkExactFun_apply, Pi.smul_apply, smul_eq_mul, sineMode_eq]
  simp only [Nat.zero_add, Nat.cast_one, one_mul]; ring
/-- `benchmarkExactFun` is globally $C^\infty$ on `Vec2`. -/
theorem contDiff_benchmarkExactFun : ContDiff ℝ ⊤ benchmarkExactFun :=
  benchmarkExactFun_eq_smul_sineMode ▸ (contDiff_sineMode (fun _ ↦ 0)).const_smul (1 / 2 : ℝ)
/-- Exact Poisson forcing $f(x, y) = -\Delta u(x, y) = 2 \pi^2 \sin(\pi x)\sin(\pi y)$ on
`(0, 1)^2`. -/
@[expose] noncomputable def benchmarkForcingFun (x : Vec2) : ℝ :=
  2 * Real.pi ^ 2 * benchmarkExactFun x
/-- Definitional expansion of `benchmarkForcingFun`. -/
theorem benchmarkForcingFun_def :
    benchmarkForcingFun = fun x : Vec2 ↦ 2 * Real.pi ^ 2 * benchmarkExactFun x := rfl
/-- Pointwise evaluation of `benchmarkForcingFun`. -/
@[simp] theorem benchmarkForcingFun_apply (x : Vec2) :
    benchmarkForcingFun x = 2 * Real.pi ^ 2 * benchmarkExactFun x := rfl

private lemma memLp_benchmarkForcingFun :
    MemLp benchmarkForcingFun 2 (volume.restrict unitSquareOpen) := by
  have : IsFiniteMeasure (volume.restrict unitSquareOpen) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen]; exact ENNReal.one_lt_top⟩
  refine MemLp.of_bound
    (contDiff_benchmarkExactFun.continuous.const_mul (2 * π ^ 2)).aestronglyMeasurable (2 * π ^ 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, benchmarkForcingFun_apply, benchmarkExactFun_apply, abs_mul, abs_mul,
    abs_of_nonneg (by positivity), abs_of_pos (sq_pos_of_pos Real.pi_pos), abs_mul]
  exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    ).trans (Real.abs_sin_le_one _)) (by positivity)).trans_eq (mul_one _)

/-- Section 4 Poisson forcing `benchmarkForcingFun` in `Lp ℝ 2 (volume.restrict unitSquareOpen)`.
-/
noncomputable def benchmarkForcingLp : Lp ℝ 2 (volume.restrict unitSquareOpen) :=
  memLp_benchmarkForcingFun.toLp benchmarkForcingFun
/-- Almost-everywhere representative of `benchmarkForcingLp`. -/
theorem coeFn_benchmarkForcingLp :
    (benchmarkForcingLp : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen] benchmarkForcingFun :=
  memLp_benchmarkForcingFun.coeFn_toLp
private lemma exists_benchmarkExactWkp (k : ℕ) :
    ∃ u : TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1),
      (TauCeti.Wkp.value (k + 1) u : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen]
        benchmarkExactFun :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ⟨unitSquareOpen, isOpen_unitSquareOpen⟩) (p := 2) (k + 1) isOpen_univ
    (contDiff_benchmarkExactFun.of_le le_top).contDiffOn isCompact_unitSquareClosed
    (closure_unitSquareOpen ▸ subset_closure) (subset_univ _)

/-- Canonical Sobolev lift of `benchmarkExactFun` into $W^{k+1,2}((0, 1)^2)$ for $k \in \mathbb{N}$.
-/
noncomputable def benchmarkExactWkp (k : ℕ) :
    TauCeti.Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1) :=
  (exists_benchmarkExactWkp k).choose
/-- Almost-everywhere representative of `benchmarkExactWkp k` on `(0, 1)^2`. -/
theorem value_benchmarkExactWkp_ae (k : ℕ) :
    (TauCeti.Wkp.value (k + 1) (benchmarkExactWkp k) : Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen]
      benchmarkExactFun :=
  (exists_benchmarkExactWkp k).choose_spec

private lemma exists_w1p0_benchmarkExact :
    ∃ u : TauCeti.W1p0 volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2,
      (TauCeti.W1p.value (u : TauCeti.W1p volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2) :
        Vec2 → ℝ) =ᵐ[volume.restrict unitSquareOpen] benchmarkExactFun ∧
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 benchmarkForcingLp u := by
  have hgen : ∀ (Ω : Opens Vec2) (_ : Ω = unitBox) (f : Lp ℝ 2 (volume.restrict (Ω : Set Vec2))),
      (f : Vec2 → ℝ) =ᵐ[volume.restrict (Ω : Set Vec2)] benchmarkForcingFun →
      ∃ u : TauCeti.W1p0 volume Ω 2, (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : Vec2 → ℝ)
          =ᵐ[volume.restrict (Ω : Set Vec2)] benchmarkExactFun ∧
        TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u := by
    rintro Ω rfl f hf
    obtain ⟨u0, hu0_val, hu0_eq⟩ := TauCeti.PDE.exists_w1p0_openBoxSineHilbertBasis box0_lt_box1 0
    have heig : lamBox (fun _ ↦ 0) = 2 * π ^ 2 := by
      dsimp only [lamBox]; rw [TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
      simp only [box0, box1, Nat.zero_add, Nat.cast_one, one_mul, sub_zero, div_one]; ring
    refine ⟨(1 / 2 : ℝ) • u0, ?_, (TauCeti.PDE.isWeakSolutionDirichlet_iff f ((1 / 2 : ℝ) • u0)).2
        fun v ↦ ?_⟩
    · change (TauCeti.W1p.value ((1 / 2 : ℝ) • (u0 : W1p2)) : Vec2 → ℝ) =ᵐ[_] _
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, hu0_val]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (basisBox 0),
        TauCeti.PDE.coeFn_openBoxSineHilbertBasis box0_lt_box1 0] with x hsmul hB
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hB, benchmarkExactFun_eq_smul_sineMode, Pi.smul_apply,
        smul_eq_mul]; rfl
    · change TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 ((1 / 2 : ℝ) • (u0 : W1p2)) (v : W1p2) = _
      rw [TauCeti.PDE.energyFormH1_smul_left, hu0_eq v, show TauCeti.PDE.openBoxDirichletEigenvalue
        box0 box1 0 = 2 * π ^ 2 from heig, hu0_val]
      have hf_eq : f = (π ^ 2 : ℝ) • basisBox 0 := Lp.ext <| by
        filter_upwards [hf, Lp.coeFn_smul (π ^ 2 : ℝ) (basisBox 0),
          TauCeti.PDE.coeFn_openBoxSineHilbertBasis box0_lt_box1 0] with x hfx hsx hBx
        rw [hfx, hsx, Pi.smul_apply, smul_eq_mul, hBx, benchmarkForcingFun_apply,
          benchmarkExactFun_eq_smul_sineMode, Pi.smul_apply, smul_eq_mul]; dsimp only [sineMode]
        simp only [Nat.zero_add, Pi.zero_apply]; ring
      rw [hf_eq, show (1 / 2 : ℝ) * (2 * π ^ 2 * ⟪basisBox 0, TauCeti.W1p.value (v : W1p2)⟫_ℝ) =
          ⟪(π ^ 2 : ℝ) • basisBox 0, TauCeti.W1p.value (v : W1p2)⟫_ℝ by
          rw [real_inner_smul_left]; ring,
        ← l2_inner_eq_real_inner ((π ^ 2 : ℝ) • basisBox 0) (TauCeti.W1p.value (v : W1p2))]
  exact hgen unitSquareOpens unitSquareOpens_eq_openBox benchmarkForcingLp coeFn_benchmarkForcingLp

private lemma firstOrder_benchmarkExactWkp_eq (k : ℕ) :
    TauCeti.Wkp.firstOrder k (benchmarkExactWkp k) =
      (exists_w1p0_benchmarkExact.choose :
        TauCeti.W1p volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2) := by
  apply TauCeti.W1p.ext_value; rw [TauCeti.Wkp.value_firstOrder]
  exact Lp.ext ((value_benchmarkExactWkp_ae k).trans exists_w1p0_benchmarkExact.choose_spec.1.symm)
/-- Every $W^{k+1,2}((0, 1)^2)$ lift `benchmarkExactWkp k` has first-order trace in
$W^{1,2}_0((0, 1)^2)$. -/
theorem benchmarkExactWkp_firstOrder_mem_w1p0 (k : ℕ) :
    TauCeti.Wkp.firstOrder k (benchmarkExactWkp k) ∈
      TauCeti.w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 := by
  rw [firstOrder_benchmarkExactWkp_eq k]; exact exists_w1p0_benchmarkExact.choose.2
/-- Every $W^{k+1,2}((0, 1)^2)$ lift `benchmarkExactWkp k` is a weak Dirichlet solution of
$-\Delta u = 2\pi^2 u$ on `(0, 1)^2` (`\eqref{s-1}`). -/
theorem benchmarkExactWkp_isWeakSolution (k : ℕ) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 benchmarkForcingLp
      ⟨TauCeti.Wkp.firstOrder k (benchmarkExactWkp k),
        benchmarkExactWkp_firstOrder_mem_w1p0 k⟩ := by
  convert exists_w1p0_benchmarkExact.choose_spec.2 using 1
  exact Subtype.ext (firstOrder_benchmarkExactWkp_eq k)
/-- Non-degeneracy witness: `benchmarkExactFun` attains value `1` at `(1/2, 1/2)`. -/
theorem benchmarkExactFun_center : benchmarkExactFun (vec2 (1 / 2) (1 / 2)) = 1 := by
  rw [benchmarkExactFun_apply, vec2_zero, vec2_one,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_mul]
/-- Non-degeneracy witness: the Section 4 Poisson forcing `benchmarkForcingLp` is nonzero in
$L^2((0, 1)^2)$. -/
theorem benchmarkForcingLp_ne_zero : benchmarkForcingLp ≠ 0 := fun h0 ↦ by
  have hae : benchmarkForcingFun =ᵐ[volume.restrict unitSquareOpen] (0 : Vec2 → ℝ) := by
    filter_upwards [coeFn_benchmarkForcingLp, Lp.coeFn_zero ℝ 2 (volume.restrict unitSquareOpen)]
      with x h1 h2; rw [← h1, h0, h2]
  have hval := Measure.eqOn_open_of_ae_eq (μ := volume) hae isOpen_unitSquareOpen
    (contDiff_benchmarkExactFun.continuous.const_mul (2 * π ^ 2)).continuousOn continuousOn_const
    (x := vec2 (1 / 2 : ℝ) (1 / 2)) (by
      rw [mem_unitSquareOpen_iff, vec2_zero, vec2_one]; constructor <;> constructor <;> norm_num)
  rw [benchmarkForcingFun_apply, benchmarkExactFun_center, mul_one] at hval
  exact (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)).ne' hval

end Section4Benchmark
end Papers.arxiv_2309_09660
end
