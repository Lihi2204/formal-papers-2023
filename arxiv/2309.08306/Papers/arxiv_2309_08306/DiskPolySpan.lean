/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08306.BoundaryMultipliers
public import Papers.arxiv_2309_08306.HalfPlanePowers

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Cyclic Semigroup Spans of Circle-Zero Polynomials on $H^2(\mathbb{D})$

Formalization of Proposition 4.1 (`\label{prop poly}`, `\label{pN}`) and Proposition 4.5
(`\label{prop z+w}`) from Section 4 of Y. Liang and J. R. Partington, *Cyclic nearly invariant
subspaces for semigroups of isometries* (`main.tex`, lines 419–455,
arXiv:2309.08306v1), including the codimension-one correction to Proposition 4.5 for $w \neq 1$,
under standard Lean axioms.

## Source correspondence & errata
- `main.tex` (arXiv:2309.08306v1), Section 4 (lines 419–455).
- **Erratum (Proposition 4.5, `main.tex:432–454`):** evaluating
  $(\bar{z} + \bar{w}) f = \bar{\beta} \bar{z} - \alpha \phi^\delta$ at $z = 0$ treated
  $\bar{z} = 1/z$ as zero to conclude $f(0) = -\alpha w e^{-\delta}$; the actual value is
  $f(0) = \bar{\beta} = -\alpha w \phi^\delta(-w)$. For $w = 1$, $A(z + 1) = K_{z^2\phi^\delta}$;
  for $w \in \mathbb{T} \setminus \{1\}$, `diskCircleZPlusWOrthVec δ w` spans
  $K_{z^2\phi^\delta} \cap A(z + w)^\perp \neq 0$, so $A(z + w)$ has codimension $1$.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Polynomial Set Submodule Topology Hardy OperatorTheory TauCeti
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right id_apply)
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real
namespace Papers.arxiv_2309_08306

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev tc (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)
private abbrev fLinf (k : ℤ) : LinfT := fourierLp (T := 1) ∞ k
private lemma μT_eq_volume : μT = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
private lemma star_mul_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [RCLike.star_def, Complex.conj_mul', hz]; norm_num
private lemma star_tc_self (t : UnitAddCircle) : star (tc t) * tc t = 1 :=
  star_mul_one (Circle.norm_coe _)
private lemma tc_pow (t : UnitAddCircle) (m : ℕ) : (fourier (T := 1) (m : ℤ) t : ℂ) = tc t ^ m :=
  by rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
private lemma coe_add_ae (f g : HardySpace) :
    ((f + g : HardySpace) : L2T) =ᵐ[μT] fun t ↦ (f : L2T) t + (g : L2T) t := Lp.coeFn_add _ _
private lemma coe_smul_ae (c : ℂ) (f : HardySpace) :
    ((c • f : HardySpace) : L2T) =ᵐ[μT] fun t ↦ c * (f : L2T) t := Lp.coeFn_smul c _
private lemma ae_hb_nat (m : ℕ) : ((hardyBasis m : HardySpace) : L2T) =ᵐ[μT] fun t ↦ tc t ^ m :=
  (coeFn_fourierLp (T := 1) 2 (m : ℤ)).mono fun _ h ↦ by
    rw [coe_hardyBasis, coe_fourierBasis, h, tc_pow]
private lemma ae_hb0 : ((hardyBasis 0 : HardySpace) : L2T) =ᵐ[μT] fun _ ↦ (1 : ℂ) :=
  (ae_hb_nat 0).mono fun _ h ↦ by simpa using h
private lemma coe_toeplitz_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) (f : HardySpace) :
    ((toeplitz a f : HardySpace) : L2T) =ᵐ[μT] fun t ↦ a t * (f : L2T) t :=
  coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha f ▸
    (Lp.multiplicationOperator_ae a (f : L2T)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
private lemma toeplitz_mul_apply {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra) (f : HardySpace) :
    toeplitz (a * b) f = toeplitz a (toeplitz b f) := (DFunLike.congr_fun
  (toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff _).mp hb)) f).symm
private lemma coe_shift_pow_ae (m : ℕ) (f : HardySpace) : (((hardyShift ^ m) f : HardySpace) :
    L2T) =ᵐ[μT] fun t ↦ tc t ^ m * (f : L2T) t := hardyShift_pow m ▸ by
  filter_upwards [coe_toeplitz_ae (isInnerMultiplier_fourierLp_natCast m).mem_hardyMultiplierAlgebra
    f, coeFn_fourierLp (T := 1) ∞ (m : ℤ)] with _ htp hf; rw [htp, hf, tc_pow]
private lemma coe_shift_ae (f : HardySpace) : ((hardyShift f : HardySpace) : L2T) =ᵐ[μT]
    fun t ↦ tc t * (f : L2T) t := by simpa using coe_shift_pow_ae 1 f
private lemma coe_expMul_ae (lam : ℝ≥0) (f : HardySpace) : ((diskExpMul lam f : HardySpace) :
    L2T) =ᵐ[μT] fun t ↦ diskExpInner (lam : ℝ) t * (f : L2T) t := diskExpMul_def lam ▸
  coe_toeplitz_ae (diskExpInner_spec lam.coe_nonneg).1.mem_hardyMultiplierAlgebra f
private lemma coe_expMul_one_ae (lam : ℝ≥0) : ((diskExpMul lam (hardyBasis 0) : HardySpace) :
    L2T) =ᵐ[μT] fun t ↦ diskExpInner (lam : ℝ) t := by
  filter_upwards [coe_expMul_ae lam (hardyBasis 0), ae_hb0] with _ h1 h0; rw [h1, h0, mul_one]
private lemma diskExpInner_add (δ₁ δ₂ : ℝ) :
    diskExpInner (δ₁ + δ₂) = diskExpInner δ₁ * diskExpInner δ₂ := by
  rw [← cayleyLinfEquiv_symm_halfPlaneExpInner, halfPlaneExpInner_add, cayleyLinfEquiv_symm_mul,
    cayleyLinfEquiv_symm_halfPlaneExpInner, cayleyLinfEquiv_symm_halfPlaneExpInner]
private lemma ae_fLinf_mul_exp (m : ℕ) (δ : ℝ) : ((fLinf (m : ℤ) * diskExpInner δ : LinfT) :
    UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ tc t ^ m * diskExpInner δ t :=
  (Lp.coeFn_mul (fLinf (m : ℤ)) (diskExpInner δ)).mp
    ((coeFn_fourierLp (T := 1) ∞ (m : ℤ)).mono fun _ fz hm ↦ by rw [hm, Pi.mul_apply, fz, tc_pow])
private lemma exists_mk_tc {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∃ x : ℝ, tc (x : UnitAddCircle) = ζ := by
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective
    ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨x, by simpa [AddCircle.homeomorphCircle_apply] using congrArg Subtype.val ht⟩
private lemma ae_tc_ne (ζ : ℂ) : ∀ᵐ t : UnitAddCircle ∂μT, tc t ≠ ζ := by
  by_cases hζ : ‖ζ‖ = 1
  · obtain ⟨x₀, hx₀⟩ := exists_mk_tc hζ
    have hne : ∀ᵐ t : UnitAddCircle ∂μT, t ≠ ↑x₀ := by
      rw [ae_iff, μT_eq_volume, show {t : UnitAddCircle | ¬t ≠ ↑x₀} = {↑x₀} by ext; simp,
        ← AddCircle.volume_preimage_coe_eq_zero_iff]
      refine measure_mono_null (fun x hx ↦ ?_) ((Set.countable_range fun k : ℤ ↦ x₀ +
        k).measure_zero _); obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
          (QuotientAddGroup.eq_iff_sub_mem.mp hx); exact ⟨k, by simp [zsmul_eq_mul] at hk; linarith⟩
    exact hne.mono fun _ ht heq ↦ ht ((AddCircle.homeomorphCircle (T := (1 : ℝ))
      one_ne_zero).injective (Circle.ext (by
        simpa [AddCircle.homeomorphCircle_apply] using heq.trans hx₀.symm)))
  · exact Eventually.of_forall fun _ heq ↦ hζ (heq ▸ Circle.norm_coe _)
private lemma ae_tc_add_ne (w : Circle) : ∀ᵐ t : UnitAddCircle ∂μT, tc t + (w : ℂ) ≠ 0 :=
  (ae_tc_ne (-(w : ℂ))).mono fun _ h h0 ↦ h (eq_neg_of_add_eq_zero_left h0)
private lemma inner_diskSpanA_eq_zero {δ : ℝ} {h v : HardySpace}
    (horth : ∀ lam : ℝ≥0, (lam : ℝ) ≤ δ → ⟪diskExpMul lam h, v⟫_ℂ = 0)
    {f : HardySpace} (hf : f ∈ diskSpanA δ h) : ⟪f, v⟫_ℂ = 0 := inner_eq_zero_symm.mp <|
  (diskSpanA_le_iff (isClosed_orthogonal _)).mpr (fun lam hlam _ hm ↦ by
    rcases mem_span_singleton.mp hm with ⟨_, rfl⟩
    rw [inner_smul_left, inner_eq_zero_symm.mp (horth lam hlam), mul_zero])
    hf _ (subset_span (Set.mem_singleton _))
private lemma fd_modelSpace (n : ℕ) : FiniteDimensional ℂ ↥(modelSpace (fLinf (n : ℤ))) :=
  (modelSpace_fourierLp_natCast n).symm ▸ FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
private lemma modelSpace_mono {m n : ℕ} (hmn : m ≤ n) :
    modelSpace (fLinf (m : ℤ)) ≤ modelSpace (fLinf (n : ℤ)) := by
  rw [modelSpace_fourierLp_natCast m, modelSpace_fourierLp_natCast n, span_le]
  rintro _ ⟨k, rfl⟩; exact subset_span ⟨⟨k, lt_of_lt_of_le k.isLt hmn⟩, rfl⟩

/-! ### Circle-Zero Polynomials in $H^\infty(\mathbb{T})$ and $H^2(\mathbb{D})$ -/
section CircleZeroPolynomials

/-- Linear factor $z + w$ in $L^\infty(\mathbb{T})$ (`fourierLp ∞ 1 + w • 1`). -/
def diskCircleZeroFactor (w : ℂ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  fLinf 1 + w • (1 : LinfT)
/-- Definitional formula for `diskCircleZeroFactor`. -/
theorem diskCircleZeroFactor_def (w : ℂ) : diskCircleZeroFactor w =
    fourierLp (T := 1) ∞ 1 + w • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by rfl
/-- Every linear factor `diskCircleZeroFactor w` belongs to `hardyMultiplierAlgebra`. -/
theorem diskCircleZeroFactor_mem_hardyMultiplierAlgebra (w : ℂ) :
    diskCircleZeroFactor w ∈ hardyMultiplierAlgebra :=
  add_mem (isInnerMultiplier_fourierLp_natCast 1).mem_hardyMultiplierAlgebra
    (Subalgebra.smul_mem _ (one_mem _) w)
/-- Almost-everywhere boundary formula for `diskCircleZeroFactor w` on $\mathbb{T}$. -/
theorem ae_diskCircleZeroFactor (w : ℂ) :
    (diskCircleZeroFactor w : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ) + w := by
  filter_upwards [Lp.coeFn_add (fLinf 1) (w • (1 : LinfT)), coeFn_fourierLp (T := 1) ∞ 1,
    Lp.coeFn_smul w (1 : LinfT), Lp.coeFn_one (E := ℂ) (μ := μT)] with _ ha hf hs h1
  rw [diskCircleZeroFactor_def, ha, Pi.add_apply, hf, fourier_apply, one_zsmul, hs,
    Pi.smul_apply, h1, Pi.one_apply, smul_eq_mul, mul_one]
/-- Toeplitz operator of `diskCircleZeroFactor w` acts as `hardyShift + w • id`. -/
@[simp, grind =] theorem toeplitz_diskCircleZeroFactor_apply (w : ℂ) (f : HardySpace) :
    toeplitz (diskCircleZeroFactor w) f = hardyShift f + w • f := by
  rw [diskCircleZeroFactor_def, map_add, add_apply, ← hardyShift_def,
    ← Algebra.algebraMap_eq_smul_one, toeplitz_algebraMap, smul_apply, id_apply]
/-- Product $\prod_{j=1}^n (z + w_j)$ in $L^\infty(\mathbb{T})$. -/
def diskCircleZeroProd {n : ℕ} (w : Fin n → Circle) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := ∏ j : Fin n, diskCircleZeroFactor (w j : ℂ)
/-- Definitional formula for `diskCircleZeroProd`. -/
theorem diskCircleZeroProd_def {n : ℕ} (w : Fin n → Circle) :
    diskCircleZeroProd w = ∏ j : Fin n, diskCircleZeroFactor (w j : ℂ) := by rfl
/-- At $n = 0$, `diskCircleZeroProd w` equals `1`. -/
@[simp, grind =] theorem diskCircleZeroProd_zero (w : Fin 0 → Circle) :
    diskCircleZeroProd w = 1 := by simp [diskCircleZeroProd_def]
/-- Every circle-zero product `diskCircleZeroProd w` belongs to `hardyMultiplierAlgebra`. -/
theorem diskCircleZeroProd_mem_hardyMultiplierAlgebra {n : ℕ} (w : Fin n → Circle) :
    diskCircleZeroProd w ∈ hardyMultiplierAlgebra :=
  Subalgebra.prod_mem _ fun j _ ↦ diskCircleZeroFactor_mem_hardyMultiplierAlgebra (w j : ℂ)
/-- Almost-everywhere boundary formula for `diskCircleZeroProd w` on $\mathbb{T}$. -/
theorem ae_diskCircleZeroProd {n : ℕ} (w : Fin n → Circle) :
    (diskCircleZeroProd w : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ ∏ j : Fin n, ((AddCircle.toCircle t : ℂ) + (w j : ℂ)) := by
  induction n with
  | zero => exact (Lp.coeFn_one (E := ℂ) (μ := μT)).mono fun _ h ↦
      (by simpa [diskCircleZeroProd_def] using h)
  | succ n ih =>
    rw [show diskCircleZeroProd w = diskCircleZeroProd (fun j ↦ w j.castSucc) *
      diskCircleZeroFactor (w (Fin.last n) : ℂ) by simp [diskCircleZeroProd_def,
      Fin.prod_univ_castSucc]]
    filter_upwards [Lp.coeFn_mul (diskCircleZeroProd fun j ↦ w j.castSucc) (diskCircleZeroFactor
      (w (Fin.last n) : ℂ)), ih _, ae_diskCircleZeroFactor (w (Fin.last n) : ℂ)] with t hm hih hf
    rw [hm, Pi.mul_apply, hih, hf, Fin.prod_univ_castSucc]
/-- Polynomial $\widetilde{p}_n(z) = \prod_{j=1}^n (z + w_j)$ in $H^2(\mathbb{D})$. -/
def diskCirclePoly {n : ℕ} (w : Fin n → Circle) : HardySpace :=
  toeplitz (diskCircleZeroProd w) (hardyBasis 0)
/-- Definitional formula for `diskCirclePoly`. -/
theorem diskCirclePoly_def {n : ℕ} (w : Fin n → Circle) :
    diskCirclePoly w = toeplitz (diskCircleZeroProd w) (hardyBasis 0) := by rfl
/-- At $n = 0$, `diskCirclePoly w` equals `hardyBasis 0`. -/
@[simp, grind =] theorem diskCirclePoly_zero (w : Fin 0 → Circle) :
    diskCirclePoly w = hardyBasis 0 := by
  rw [diskCirclePoly_def, diskCircleZeroProd_zero, ← (algebraMap ℂ LinfT).map_one,
    toeplitz_algebraMap]; simp
/-- At $n = 1$, `diskCirclePoly ![w]` equals
`toeplitz (diskCircleZeroFactor (w : ℂ)) (hardyBasis 0)`. -/
@[simp, grind =] theorem diskCirclePoly_singleton (w : Circle) :
    diskCirclePoly ![w] = toeplitz (diskCircleZeroFactor (w : ℂ)) (hardyBasis 0) := by
  rw [diskCirclePoly_def, diskCircleZeroProd_def, Fin.prod_univ_one]; rfl
private lemma diskCirclePoly_succ {n : ℕ} (w : Fin (n + 1) → Circle) :
    diskCirclePoly w = hardyShift (diskCirclePoly fun j : Fin n ↦ w j.castSucc) +
      (w (Fin.last n) : ℂ) • diskCirclePoly fun j : Fin n ↦ w j.castSucc := by
  rw [diskCirclePoly_def, show diskCircleZeroProd w = diskCircleZeroFactor (w (Fin.last n) : ℂ) *
      diskCircleZeroProd fun j ↦ w j.castSucc by simp [diskCircleZeroProd_def,
      Fin.prod_univ_castSucc, mul_comm], toeplitz_mul_apply
    (diskCircleZeroProd_mem_hardyMultiplierAlgebra _), ← diskCirclePoly_def,
    toeplitz_diskCircleZeroFactor_apply]
/-- Disk-function formula `(diskCirclePoly w).diskFunction z = ∏ j, (z + w j)` on $B(0, 1)$. -/
@[simp, grind =] theorem diskFunction_diskCirclePoly {n : ℕ} (w : Fin n → Circle) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (diskCirclePoly w).diskFunction z = ∏ j : Fin n, (z + (w j : ℂ)) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  induction n with
  | zero => simp [HardySpace.diskFunction_hardyBasis]
  | succ n ih =>
    rw [diskCirclePoly_succ w, HardySpace.diskFunction_add _ _ hz_lt, diskFunction_hardyShift _
      hz_lt, HardySpace.diskFunction_smul, ih _, Fin.prod_univ_castSucc]; ring
/-- Almost-everywhere boundary formula for `diskCirclePoly w` on $\mathbb{T}$. -/
theorem ae_diskCirclePoly {n : ℕ} (w : Fin n → Circle) :
    ((diskCirclePoly w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ)
      =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ ∏ j : Fin n, ((AddCircle.toCircle t : ℂ) + (w j : ℂ)) := by
  filter_upwards [coe_toeplitz_ae (diskCircleZeroProd_mem_hardyMultiplierAlgebra w) (hardyBasis 0),
    ae_diskCircleZeroProd w, ae_hb0] with _ hmul hprod hf0
  rw [diskCirclePoly_def, hmul, hprod, hf0, mul_one]
/-- Every `diskCirclePoly w` lies in `modelSpace (fourierLp ∞ ((n + 1 : ℕ) : ℤ))`. -/
theorem diskCirclePoly_mem_modelSpace {n : ℕ} (w : Fin n → Circle) :
    diskCirclePoly w ∈ modelSpace (fourierLp (T := 1) ∞ ((n + 1 : ℕ) : ℤ)) := by
  induction n with
  | zero => rw [diskCirclePoly_zero, modelSpace_fourierLp_natCast 1]; exact subset_span ⟨0, rfl⟩
  | succ n ih =>
    rw [diskCirclePoly_succ w]; refine add_mem ((?_ : (modelSpace (fLinf ((n + 1 : ℕ) : ℤ))).map
      hardyShift.toLinearMap ≤ modelSpace (fLinf ((n + 2 : ℕ) : ℤ))) ⟨_, ih _, rfl⟩)
      (smul_mem _ _ (modelSpace_mono (Nat.le_succ _) (ih _)))
    rw [modelSpace_fourierLp_natCast (n + 1), modelSpace_fourierLp_natCast (n + 2), map_span_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩; exact subset_span ⟨⟨k + 1, by omega⟩, (hardyShift_hardyBasis k).symm⟩

end CircleZeroPolynomials

/-! ### Non-$L^2$ Boundary Pole Lemma for Circle-Zero Polynomials -/
section BoundaryPoleLemma

private lemma norm_tc_sub_le (x x₀ : ℝ) :
    ‖tc (x : UnitAddCircle) - tc (x₀ : UnitAddCircle)‖ ≤ 2 * Real.pi * |x - x₀| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hd (t : ℝ) : HasDerivAt f (f t * ((2 * Real.pi : ℝ) * Complex.I)) t :=
    ((((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp.mul_const
      Complex.I).cexp).congr_deriv (by simp [f])
  have hv (t : ℝ) : tc (t : UnitAddCircle) = f t := by
    dsimp only [tc, f]; rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  rw [hv x, hv x₀]; simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hd t).differentiableAt) (fun t _ ↦ by
      rw [(hd t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      simp [abs_of_pos Real.pi_pos]) (Set.mem_univ x₀) (Set.mem_univ x)
private lemma ae_poly_mul_eq_zero {P : Polynomial ℂ} (hP : P ≠ 0) {k : L2T}
    (hk : ∀ᵐ t : UnitAddCircle ∂μT, P.eval (tc t) * k t = 0) : k = 0 := Lp.ext <| by
  filter_upwards [hk, (ae_ball_iff P.roots.toFinset.countable_toSet).mpr fun ζ _ ↦ ae_tc_ne ζ,
    Lp.coeFn_zero ℂ 2 μT] with _ hm hn h0
  rw [h0, Pi.zero_apply]; exact (mul_eq_zero.mp hm).resolve_left fun hp ↦
    hn _ (Multiset.mem_toFinset.mpr (mem_roots'.mpr ⟨hP, hp⟩)) rfl

/-- **Non-$L^2$ boundary pole lemma (multiplicity form):** if $P \neq 0$ has a unit-circle root
$\zeta_0$ of multiplicity strictly exceeding its multiplicity in $Q$, and $P(e^{2\pi i t}) k(t) =
Q(e^{2\pi i t})$ a.e. on $\mathbb{T}$ for $k \in H^2(\mathbb{T})$, then $Q = 0$ and $k = 0$. -/
theorem eq_zero_of_rootMultiplicity_lt_poly_mul_ae_eq_on_circle
    {P Q : Polynomial ℂ} (hP : P ≠ 0) {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1)
    (hm : Q.rootMultiplicity ζ₀ < P.rootMultiplicity ζ₀) {k : HardySpace}
    (hk : ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      P.eval (AddCircle.toCircle t : ℂ) *
        (k : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = Q.eval (AddCircle.toCircle t : ℂ)) :
    Q = 0 ∧ k = 0 := by
  by_cases hQ : Q = 0
  · exact ⟨hQ, Subtype.ext (ae_poly_mul_eq_zero hP (by simpa [hQ] using hk))⟩
  exfalso; let m := Q.rootMultiplicity ζ₀; obtain ⟨Q₁, hQ₁⟩ := pow_rootMultiplicity_dvd Q ζ₀
  obtain ⟨P₂, hP₂⟩ := (pow_dvd_pow (X - C ζ₀) (hm : m + 1 ≤ _)).trans
    (pow_rootMultiplicity_dvd P ζ₀)
  let P₁ := (X - C ζ₀) * P₂; obtain ⟨x₀, ht₀_val⟩ := exists_mk_tc hζ₀
  have hQ₁_nz : Q₁.eval ζ₀ ≠ 0 := fun h0 ↦ (rootMultiplicity_le_iff hQ ζ₀ m).mp le_rfl <| by
    obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr h0; exact ⟨Q₂, by rw [hQ₁, hQ₂, pow_succ]; ring⟩
  have hae_cancel : ∀ᵐ t : UnitAddCircle ∂μT, P₁.eval (tc t) * (k : L2T) t = Q₁.eval (tc t) := by
    filter_upwards [hk, ae_tc_ne ζ₀] with t ht hne
    refine mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hne)) ?_
    rw [← mul_assoc, show (tc t - ζ₀) ^ m * P₁.eval (tc t) = P.eval (tc t) by
      rw [show P = (X - C ζ₀) ^ m * P₁ by rw [hP₂, pow_succ, mul_assoc]]; simp, ht,
      show Q = (X - C ζ₀) ^ m * Q₁ from hQ₁]; simp [m]
  let c₀ := ‖Q₁.eval ζ₀‖ / 2; have hc₀ : 0 < c₀ := half_pos (norm_pos_iff.mpr hQ₁_nz)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp
    (Q₁.continuous.continuousAt.comp ((continuous_subtype_val.comp
      AddCircle.continuous_toCircle).comp continuous_quotient_mk').continuousAt :
      ContinuousAt (fun x : ℝ ↦ Q₁.eval (tc (x : UnitAddCircle))) x₀) c₀ hc₀)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z : ℂ ↦ P₂.eval z) P₂.continuous.continuousOn
  let C₁ := 2 * Real.pi * max 1 M; let ε := min (1 / 8) (r₁ / 4)
  let δ := min ε ((c₀ / (2 * C₁)) ^ 2 / (2 * (‖(k : L2T)‖ ^ 2 + 1)))
  have hδ_pos : 0 < δ := (by positivity); have hC₁ : C₁ ≠ 0 := (by positivity)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ8 : 8 * δ ≤ 1 := (by linarith [min_le_left (1 / 8 : ℝ) (r₁ / 4)])
  have hδr : 4 * δ ≤ r₁ := (by linarith [min_le_right (1 / 8 : ℝ) (r₁ / 4)])
  let s := Ioc (x₀ - 1 / 2) (x₀ - 1 / 2 + 1); let I := Ioo (x₀ + δ) (x₀ + 2 * δ)
  have hI_sub : I ⊆ s := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmp := UnitAddCircle.measurePreserving_mk (x₀ - 1 / 2); rw [← μT_eq_volume] at hmp
  have hk_int := (Lp.memLp (k : L2T)).integrable_norm_pow two_ne_zero
  have hpre_int : IntegrableOn (fun x : ℝ ↦ ‖(k : L2T) (x : UnitAddCircle)‖ ^ 2) s volume :=
    (hmp.integrable_comp hk_int.aestronglyMeasurable).mpr hk_int
  have hae_I : ∀ᵐ x : ℝ ∂(volume.restrict I),
      (c₀ / (2 * C₁ * δ)) ^ 2 ≤ ‖(k : L2T) (x : UnitAddCircle)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset
      hI_sub (hmp.quasiMeasurePreserving.ae hae_cancel)] with x hx hxeq
    let z := tc (x : UnitAddCircle)
    have hQ_ge : c₀ ≤ ‖Q₁.eval z‖ := by
      have hd : ‖Q₁.eval z - Q₁.eval ζ₀‖ < c₀ := by simpa [z, ht₀_val, dist_eq_norm] using hr₁ (
        by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hx.1])]; linarith [hx.2])
      linarith [(norm_sub_norm_le (Q₁.eval ζ₀) (Q₁.eval z)).trans_eq (norm_sub_rev _ _),
        show ‖Q₁.eval ζ₀‖ = 2 * c₀ by dsimp only [c₀]; ring]
    have hP_le : ‖P₁.eval z‖ ≤ C₁ * (2 * δ) := by
      rw [show P₁.eval z = (z - ζ₀) * P₂.eval z by simp [P₁], norm_mul, ← ht₀_val]
      refine (mul_le_mul (norm_tc_sub_le x x₀) ((hM _ (mem_sphere_zero_iff_norm.mpr
        (Circle.norm_coe _))).trans (le_max_right 1 M)) (norm_nonneg _) (by positivity)).trans ?_
      rw [abs_of_pos (by linarith [hx.1])]; dsimp only [C₁]; rw [mul_right_comm]; gcongr
      linarith [hx.2]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀' (by positivity)).mpr <| by
      nlinarith [norm_nonneg ((k : L2T) (x : UnitAddCircle)), hQ_ge, hP_le, show ‖Q₁.eval z‖ =
        ‖P₁.eval z‖ * ‖(k : L2T) (x : UnitAddCircle)‖ by rw [← hxeq, norm_mul]]) 2
  have hbot : 2 * (‖(k : L2T)‖ ^ 2 + 1) ≤ ∫ x in I, ‖(k : L2T) (x : UnitAddCircle)‖ ^ 2 := by
    refine le_trans ?_ (integral_mono_ae (integrableOn_const (hs := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) (hpre_int.mono_set hI_sub) hae_I)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), show (x₀ + 2 * δ - (x₀ + δ)) * (c₀ / (2 * C₁ * δ)) ^ 2
        = (c₀ / (2 * C₁)) ^ 2 / δ by field_simp [hC₁, hδ_pos.ne']; ring, le_div_iff₀ hδ_pos]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have htop : ∫ x in I, ‖(k : L2T) (x : UnitAddCircle)‖ ^ 2 ≤ ‖(k : L2T)‖ ^ 2 := by
    have h2 := UnitAddCircle.integral_preimage (x₀ - 1 / 2) (fun t ↦ ‖(k : L2T) t‖ ^ 2)
    rw [← μT_eq_volume] at h2
    refine (setIntegral_mono_set hpre_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hI_sub)).trans_eq (by rw [h2, Lp.integral_norm_sq_eq_norm_sq])
  linarith [sq_nonneg ‖(k : L2T)‖]
/-- **Non-$L^2$ boundary pole lemma (degree form):** if $P \neq 0$ has all its roots on the unit
circle, $\deg Q < \deg P$, and $P(e^{2\pi i t}) k(t) = Q(e^{2\pi i t})$ a.e. on $\mathbb{T}$ for
$k \in H^2(\mathbb{T})$, then $Q = 0$ and $k = 0$. -/
theorem eq_zero_of_poly_mul_ae_eq_poly_on_circle
    {P Q : Polynomial ℂ} (hP : P ≠ 0) (hroots : ∀ ζ : ℂ, P.IsRoot ζ → ‖ζ‖ = 1)
    (hdeg : Q.natDegree < P.natDegree) {k : HardySpace}
    (hk : ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      P.eval (AddCircle.toCircle t : ℂ) *
        (k : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = Q.eval (AddCircle.toCircle t : ℂ)) :
    Q = 0 ∧ k = 0 := by
  by_cases hQ : Q = 0
  · exact ⟨hQ, Subtype.ext (ae_poly_mul_eq_zero hP (by simpa [hQ] using hk))⟩
  have := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have := Polynomial.card_roots' Q
  obtain ⟨ζ₀, hζ₀_lt⟩ : ∃ ζ₀ : ℂ, Q.roots.count ζ₀ < P.roots.count ζ₀ := by
    by_contra hnone; push Not at hnone
    have := Multiset.card_le_card (Multiset.le_iff_count.mpr hnone); omega
  simp only [Polynomial.count_roots] at hζ₀_lt; exact
    eq_zero_of_rootMultiplicity_lt_poly_mul_ae_eq_on_circle hP (hroots ζ₀
      ((Polynomial.rootMultiplicity_pos hP).mp (Nat.zero_lt_of_lt hζ₀_lt))) hζ₀_lt hk

end BoundaryPoleLemma

/-! ### Proposition 4.1: $A(\widetilde{p}_n) \vee \phi^\delta K_{z^n} = K_{z^{n+1}\phi^\delta}$ -/
section PropPoly

private lemma hb_repr_adj_pow : ∀ (m : ℕ) (f : HardySpace) (j : ℕ),
    hardyBasis.repr ((adjoint hardyShift ^ m) f) j = hardyBasis.repr f (j + m)
  | 0, _, _ => by simp
  | m + 1, f, j => by
    rw [pow_succ, mul_apply_eq_comp, hb_repr_adj_pow m, hardyBasis_repr_adjoint_hardyShift,
      add_assoc]
private lemma eq_smul_add_shift_pow (g : HardySpace) : ∀ m : ℕ,
    (∀ k : ℕ, 1 ≤ k → k ≤ m → hardyBasis.repr g k = 0) → g = g.diskFunction 0 • hardyBasis 0 +
      (hardyShift ^ (m + 1)) ((adjoint hardyShift ^ (m + 1)) g)
  | 0, _ => by simpa [pow_one] using eq_smul_add_hardyShift g
  | m + 1, hm => by
    have hg := eq_smul_add_shift_pow g m fun k hk1 hkm ↦ hm k hk1 (Nat.le_succ_of_le hkm)
    have hu := eq_smul_add_hardyShift ((adjoint hardyShift ^ (m + 1)) g)
    rw [HardySpace.diskFunction_apply_zero, ← Nat.cast_zero (R := ℤ), ← hardyBasis_repr,
      hb_repr_adj_pow, zero_add, hm _ (Nat.succ_pos m) le_rfl, zero_smul, zero_add] at hu
    refine hg.trans (congrArg (g.diskFunction 0 • hardyBasis 0 + ·) ?_)
    rw [congrArg (hardyShift ^ (m + 1)) hu, ← mul_apply_eq_comp, ← pow_succ]; congr 1
    rw [← mul_apply_eq_comp, ← pow_succ']
private lemma ae_sum_hb : ∀ (m : ℕ) (c : ℕ → ℂ),
    ((∑ i : Fin m, c i • hardyBasis (i : ℕ) : HardySpace) : L2T) =ᵐ[μT]
      fun t ↦ ∑ i : Fin m, c i * tc t ^ (i : ℕ)
  | 0, _ => Eventually.of_forall fun _ ↦ by simp
  | m + 1, c => by
    filter_upwards [ae_sum_hb m c, coe_add_ae (∑ i : Fin m, c i • hardyBasis (i : ℕ))
      (c m • hardyBasis m), coe_smul_ae (c m) (hardyBasis m), ae_hb_nat m] with _ hih ha hs hf
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; rw [ha, hih, hs, hf]
private lemma orthProdSubOne : ∀ (n : ℕ) (w : Fin n → Circle), ∃ u : L2T, u ∈ hardySubmoduleᗮ ∧
    (u : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ (∏ j : Fin n, (1 + (w j : ℂ) * star (tc t))) - 1
  | 0, _ => ⟨0, zero_mem _, Eventually.of_forall fun _ ↦ by simp⟩
  | n + 1, w => by
    obtain ⟨u', hu'_orth, hu'_ae⟩ := orthProdSubOne n (fun j ↦ w j.castSucc)
    let s_neg : L2T := fLinf (-1) • u'; let e_m1 : L2T := (fourierBasis (T := 1) (-1 : ℤ) : L2T)
    have hs_orth : s_neg ∈ hardySubmoduleᗮ := (mem_orthogonal _ _).mpr fun x hx ↦ by
      have h := (mem_orthogonal _ _).mp hu'_orth _ (hardyShift ⟨x, hx⟩).property
      rwa [hardyShift_def, coe_toeplitz_fourierLp_one_apply, ← Lp.multiplicationOperator_apply,
        ← adjoint_inner_right, Lp.adjoint_multiplicationOperator, star_fourierLp,
        Lp.multiplicationOperator_apply] at h
    refine ⟨u' + (w (Fin.last n) : ℂ) • (s_neg + e_m1), add_mem hu'_orth (smul_mem _ _
      (add_mem hs_orth (by simpa [e_m1] using fourierBasis_mem_hardySubmodule_orthogonal 0))), ?_⟩
    filter_upwards [Lp.coeFn_add u' ((w (Fin.last n) : ℂ) • (s_neg + e_m1)), Lp.coeFn_smul
      (w (Fin.last n) : ℂ) (s_neg + e_m1), Lp.coeFn_add s_neg e_m1, coeFn_fourierLp_smul (T := 1)
      (-1 : ℤ) u', coeFn_fourierLp (T := 1) 2 (-1 : ℤ), hu'_ae] with t hadd hsm hse hsneg hm1 hu'
    have hst : (fourier (T := 1) (-1 : ℤ) t : ℂ) = star (tc t) := by
      rw [RCLike.star_def, fourier_neg, fourier_apply, one_zsmul]
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hse, Pi.add_apply, hsneg,
      show (e_m1 : UnitAddCircle → ℂ) t = star (tc t) by dsimp only [e_m1]; rw [coe_fourierBasis,
        hm1, hst], hst, hu', Fin.prod_univ_castSucc]; ring
private lemma eq_zero_of_ae_conj_mul_zero {φ : LinfT} {f g : HardySpace}
    (hfg : (f : L2T) =ᵐ[μT] fun t ↦ star ((g : L2T) t * tc t) * φ t) (hg : g = 0) : f = 0 := by
  subst hg; exact Subtype.ext (Lp.ext (hfg.mono fun _ hf ↦ by simp [hf]))
private lemma eq_zero_circleProd_toeplitz {n' : ℕ} (w : Fin (n' + 1) → Circle) {δ : ℝ} (hδ : 0 ≤ δ)
    {h ψ : HardySpace} (hh_mod : h ∈ modelSpace (diskExpInner δ))
    (hshift : toeplitz (diskCircleZeroProd w) h = toeplitz (diskExpInner δ) ψ) : h = 0 := by
  have hφδ_in := (diskExpInner_spec hδ).1
  obtain ⟨k, hk⟩ := (mem_modelSpace_iff_exists_ae_eq_conj_mul_inner hφδ_in h).mp hh_mod
  have hψ_ae : (ψ : L2T) =ᵐ[μT] fun t ↦
      (∏ j : Fin (n' + 1), (tc t + (w j : ℂ))) * star (tc t) * star ((k : L2T) t) := by
    filter_upwards [coe_toeplitz_ae (diskCircleZeroProd_mem_hardyMultiplierAlgebra w) h,
      coe_toeplitz_ae hφδ_in.mem_hardyMultiplierAlgebra ψ, ae_diskCircleZeroProd w, hk,
      hφδ_in.ae_norm_eq_one] with t hth htψ hzp hkt hφ1
    have heq := congrFun (congrArg (fun x : HardySpace ↦ ((x : L2T) : _ → ℂ)) hshift) t
    rw [hth, htψ] at heq; exact mul_left_cancel₀ (by rw [← norm_pos_iff, hφ1]; exact zero_lt_one)
      (by rw [← heq, hzp, hkt, star_mul]; ring)
  have hprod_id (z : ℂ) (hz : z * star z = 1) : z ^ (n' + 1) * star (∏ j : Fin (n' + 1),
      (z + (w j : ℂ))) = (∏ j : Fin (n' + 1), star (w j : ℂ)) * ∏ j, (z + (w j : ℂ)) := by
    rw [star_prod, show z ^ (n' + 1) = ∏ _ : Fin (n' + 1), z by simp, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by
      rw [star_add]; linear_combination hz - star_mul_one (Circle.norm_coe (w j))
  have hψ_coeff (m : ℕ) (hm : n' + 1 ≤ m) : hardyBasis.repr ψ m = 0 := by
    let v : HardySpace := (hardyShift ^ (m - n')) (toeplitz (diskCircleZeroProd w) k)
    have hint : ⟪ψ, hardyBasis m⟫_ℂ = (∏ j, star (w j : ℂ)) * ⟪hardyBasis 0, v⟫_ℂ := by
      rw [coe_inner, coe_inner, L2.inner_def, L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hψ_ae, ae_hb_nat m, ae_hb0, coe_shift_pow_ae (m - n') (toeplitz
        (diskCircleZeroProd w) k), coe_toeplitz_ae (diskCircleZeroProd_mem_hardyMultiplierAlgebra w)
        k, ae_diskCircleZeroProd w] with t hψt hbm hb0 hvsh hpk hzp
      have hzm : tc t ^ (n' + 1) * tc t ^ (m - n') = tc t ^ m * tc t := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      simp only [RCLike.inner_apply, starRingEnd_apply]; rw [hbm, hψt, hb0, star_one, mul_one,
        show (v : L2T) t = _ from rfl, hvsh, hpk, hzp, star_mul, star_mul, star_star, star_star]
      linear_combination -((k : L2T) t * star (∏ j, (tc t + (w j : ℂ)))) * hzm +
        (tc t ^ (m - n') * (k : L2T) t) * hprod_id _ ((mul_comm _ _).trans (star_tc_self t))
    have hv0 : ⟪hardyBasis 0, v⟫_ℂ = 0 := by
      dsimp only [v]; rw [show m - n' = m - n' - 1 + 1 by omega, pow_succ', mul_apply_eq_comp,
        ← adjoint_inner_left, adjoint_hardyShift_hardyBasis_zero, inner_zero_left]
    rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm, hint, hv0, mul_zero, map_zero]
  have hψ_sum : ψ = ∑ i : Fin (n' + 1), hardyBasis.repr ψ (i : ℕ) • hardyBasis (i : ℕ) :=
    ((hardyBasis.hasSum_repr ψ).unique (hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      rw [hψ_coeff j (by simpa using hj), zero_smul])).trans (Fin.sum_univ_eq_sum_range _ _).symm
  let c_w := ∏ j : Fin (n' + 1), (w j : ℂ); let P : Polynomial ℂ := ∏ j, (X + C (w j : ℂ))
  let Q : Polynomial ℂ :=
    ∑ i : Fin (n' + 1), C (c_w * star (hardyBasis.repr ψ (i : ℕ))) * X ^ (n' - (i : ℕ))
  have hP_nz : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_add_C_ne_zero _
  have hQ_deg : Q.natDegree < P.natDegree := by
    rw [natDegree_prod _ _ fun _ _ ↦ X_add_C_ne_zero _]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]; exact (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_X_pow_le _
      _).trans (Nat.sub_le _ _)).trans_lt (Nat.lt_succ_self _)
  have hP_roots : ∀ ζ : ℂ, P.IsRoot ζ → ‖ζ‖ = 1 := fun ζ hζ ↦ by
    simp only [P, IsRoot, eval_prod, Finset.prod_eq_zero_iff, eval_add, eval_X, eval_C,
      add_eq_zero_iff_eq_neg] at hζ; rcases hζ with ⟨j, _, rfl⟩; simp
  have hk_ae : ∀ᵐ t : UnitAddCircle ∂μT, P.eval (tc t) * (k : L2T) t = Q.eval (tc t) := by
    have hψ_fin := ae_sum_hb (n' + 1) (hardyBasis.repr ψ); rw [← hψ_sum] at hψ_fin
    have hcw : c_w * ∏ j : Fin (n' + 1), star (w j : ℂ) = 1 := by
      simp only [c_w, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun _ _ ↦
        (mul_comm _ _).trans (star_mul_one (Circle.norm_coe _))
    filter_upwards [hψ_ae, hψ_fin] with t hψt hψf
    set z := tc t; have hz_st : z * star z = 1 := (mul_comm _ _).trans (star_tc_self t)
    calc P.eval z * (k : L2T) t = c_w * z ^ n' * star ((ψ : L2T) t) := by
          rw [hψt, star_mul, star_mul, star_star, star_star, show P.eval z = ∏ j, (z + (w j : ℂ))
            by simp [P, eval_prod]]; linear_combination c_w * (k : L2T) t *
            star (∏ j, (z + (w j : ℂ))) * pow_succ z n' - c_w * (k : L2T) t * hprod_id z hz_st -
            ((∏ j, (z + (w j : ℂ))) * (k : L2T) t) * hcw
      _ = Q.eval z := by
          rw [hψf, star_sum, Finset.mul_sum, ← coe_evalRingHom, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, star_mul, star_pow]
          have hi : z ^ n' * star z ^ (i : ℕ) = z ^ (n' - (i : ℕ)) := by
            nth_rw 1 [← Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.isLt)]
            rw [pow_add, mul_assoc, ← mul_pow, hz_st, one_pow, mul_one]
          linear_combination c_w * star (hardyBasis.repr ψ (i : ℕ)) * hi
  exact eq_zero_of_ae_conj_mul_zero hk
    (eq_zero_of_poly_mul_ae_eq_poly_on_circle hP_nz hP_roots hQ_deg hk_ae).2
private lemma propPoly_pt_id {n : ℕ} (w : Fin n → ℂ) {c₀ z ht φ_δ φ_μ φ_lam : ℂ}
    (hz : star z * z = 1) (hφ : star φ_δ * φ_lam = star φ_μ) :
    (c₀ + z * (∏ j : Fin n, (z + w j)) * ht + c₀ * ((∏ j : Fin n, (1 + w j * star z)) - 1)) *
      star φ_μ = (φ_lam * ∏ j : Fin n, (z + w j)) *
        star (star ((c₀ + z ^ (n + 1) * ht) * z) * (z ^ (n + 1) * φ_δ)) := by
  set P := ∏ j : Fin n, (z + w j)
  have hprod : star z ^ n * P = ∏ j : Fin n, (1 + w j * star z) := by
    rw [show star z ^ n = ∏ _ : Fin n, star z by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by linear_combination hz
  have hzn : z ^ n * star z ^ n = 1 := by rw [← mul_pow, mul_comm, hz, one_pow]
  simp only [star_mul, star_pow, star_star]; rw [← hφ, ← hprod]
  linear_combination -(c₀ * P * φ_lam * star φ_δ * star z ^ n + P * ht * φ_lam * star φ_δ *
    (z ^ (n + 1) * star z ^ n)) * hz - (P * ht * φ_lam * star φ_δ * z) * hzn
private lemma diskSpanA_poly_le {n : ℕ} (w : Fin n → Circle) (δ : ℝ) :
    diskSpanA δ (diskCirclePoly w) ≤ modelSpace (fLinf (n + 1 : ℤ) * diskExpInner δ) := by
  rw [diskSpanA_le_iff (isClosed_modelSpace _)]; intro t ht; let s : ℝ := δ - (t : ℝ)
  have hds_alg := (diskExpInner_spec (sub_nonneg.mpr ht)).1.mem_hardyMultiplierAlgebra
  have hprod : fLinf (n + 1 : ℤ) * diskExpInner δ =
      diskExpInner (t : ℝ) * (fLinf ((n + 1 : ℕ) : ℤ) * diskExpInner s) := by
    rw [← Nat.cast_succ n, show δ = (t : ℝ) + s by dsimp only [s]; ring, diskExpInner_add]; ring
  rw [mem_modelSpace_iff]; intro u
  let Tt : HardySpace →ₗᵢ[ℂ] HardySpace := ⟨(diskExpMul t).toLinearMap, norm_diskExpMul_apply t⟩
  rw [hprod, toeplitz_mul_apply (mul_mem (isInnerMultiplier_fourierLp_natCast
    (n + 1)).mem_hardyMultiplierAlgebra hds_alg), ← diskExpMul_def, toeplitz_mul_apply hds_alg]
  change ⟪Tt _, Tt _⟫_ℂ = _; rw [Tt.inner_map_map]
  exact (mem_modelSpace_iff _ _).mp (diskCirclePoly_mem_modelSpace w) _
private lemma propPoly_orth_coeff {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {f₀ g : HardySpace}
    (hf₀_orth : f₀ ∈ (Submodule.map (toeplitz (diskExpInner δ) : HardySpace →ₗ[ℂ] HardySpace)
      (modelSpace (fLinf (n : ℤ))))ᗮ)
    (hfg : (f₀ : L2T) =ᵐ[μT]
      fun t ↦ star ((g : L2T) t * tc t) * (fLinf (n + 1 : ℤ) * diskExpInner δ) t) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → hardyBasis.repr g k = 0 := fun k hk1 hkn ↦ by
  have hφδ_in := (diskExpInner_spec hδ).1; let m := n - k; have hkm : m + k = n := by omega
  have hinner : ⟪toeplitz (diskExpInner δ) (hardyBasis m), f₀⟫_ℂ = 0 := (mem_orthogonal _ _).mp
    hf₀_orth _ ⟨hardyBasis m, (modelSpace_fourierLp_natCast n).symm ▸
      subset_span ⟨⟨m, by omega⟩, rfl⟩, rfl⟩
  have hθ_ae := ae_fLinf_mul_exp (n + 1) δ; rw [Nat.cast_succ] at hθ_ae
  rw [← star_eq_zero, ← hinner, HilbertBasis.repr_apply_apply, RCLike.star_def,
    inner_conj_symm g (hardyBasis k), coe_inner, coe_inner, L2.inner_def, L2.inner_def, eq_comm]
  refine integral_congr_ae ?_
  filter_upwards [coe_toeplitz_ae hφδ_in.mem_hardyMultiplierAlgebra (hardyBasis m), hfg, hθ_ae,
    ae_hb_nat m, ae_hb_nat k, hφδ_in.ae_norm_eq_one] with t htm hft hθ hbm hbk hφ1
  simp only [RCLike.inner_apply, starRingEnd_apply]
  rw [htm, hbm, hft, hθ, hbk, star_mul, star_mul, star_pow, ← hkm, pow_succ, pow_add,
    show star (tc t) * star ((g : L2T) t) * (tc t ^ m * tc t ^ k * tc t * diskExpInner δ t) *
      (star (tc t) ^ m * star (diskExpInner δ t)) = (star (diskExpInner δ t) *
      diskExpInner δ t) * (star (tc t) * tc t) * (star (tc t) * tc t) ^ m *
      (tc t ^ k * star ((g : L2T) t)) by ring,
    star_mul_one hφ1, star_tc_self t, one_pow, one_mul, one_mul, one_mul]
private lemma propPoly_orth_eq_zero {n : ℕ} (w : Fin n → Circle) {δ : ℝ} (hδ : 0 < δ)
    {f₀ : HardySpace} (hf₀_K : f₀ ∈ modelSpace (fLinf (n + 1 : ℤ) * diskExpInner δ))
    (hf₀_orth : f₀ ∈ (diskSpanA δ (diskCirclePoly w) ⊔
      Submodule.map (toeplitz (diskExpInner δ) : HardySpace →ₗ[ℂ] HardySpace)
        (modelSpace (fLinf (n : ℤ))))ᗮ) : f₀ = 0 := by
  let K := modelSpace (fLinf (n + 1 : ℤ) * diskExpInner δ)
  have hφδ_in := (diskExpInner_spec hδ.le).1
  have hθ_in : IsInnerMultiplier (fLinf (n + 1 : ℤ) * diskExpInner δ) := by
    rw [← Nat.cast_succ n]; exact (isInnerMultiplier_fourierLp_natCast (n + 1)).mul hφδ_in
  obtain ⟨g, hfg⟩ := (mem_modelSpace_iff_exists_ae_eq_conj_mul_inner hθ_in f₀).mp hf₀_K
  let c₀ := g.diskFunction 0; let h := (adjoint hardyShift ^ (n + 1)) g
  have hg_split : g = c₀ • hardyBasis 0 + (hardyShift ^ (n + 1)) h := eq_smul_add_shift_pow g n
    (propPoly_orth_coeff hδ.le (orthogonal_le le_sup_right hf₀_orth) hfg)
  have hh_mod : h ∈ modelSpace (diskExpInner δ) := (mem_modelSpace_iff _ _).mpr fun u ↦ by
    have he0_K : hardyBasis 0 ∈ K := (mem_modelSpace_iff _ _).mpr fun v ↦ by
      rw [← Nat.cast_succ n, toeplitz_mul_apply hφδ_in.mem_hardyMultiplierAlgebra,
        ← hardyShift_pow, pow_succ', mul_apply_eq_comp, ← adjoint_inner_right,
        adjoint_hardyShift_hardyBasis_zero, inner_zero_right]
    have hh_sh : (hardyShift ^ (n + 1)) h ∈ K := eq_sub_of_add_eq' hg_split.symm ▸
      K.sub_mem (ae_eq_conj_mul_inner_symm_and_mem_modelSpace hθ_in hfg).2.2 (K.smul_mem c₀ he0_K)
    let hiso : HardySpace →ₗᵢ[ℂ] HardySpace := ⟨(hardyShift ^ (n + 1)).toLinearMap, fun z ↦ by
      rw [ContinuousLinearMap.coe_coe, hardyShift_pow]
      exact (isometry_toeplitz_fourierLp_natCast (n + 1)).norm_map_of_map_zero (map_zero _) z⟩
    rw [← hiso.inner_map_map (toeplitz (diskExpInner δ) u) h]
    change ⟪(hardyShift ^ (n + 1)) (toeplitz (diskExpInner δ) u), (hardyShift ^ (n + 1)) h⟫_ℂ = 0
    rw [hardyShift_pow, ← toeplitz_mul_apply hφδ_in.mem_hardyMultiplierAlgebra, ← hardyShift_pow,
      Nat.cast_succ]; exact (mem_modelSpace_iff _ _).mp hh_sh u
  let y_rem := c₀ • hardyBasis 0 + hardyShift (toeplitz (diskCircleZeroProd w) h)
  have hθ_ae := ae_fLinf_mul_exp (n + 1) δ; rw [Nat.cast_succ] at hθ_ae
  have hg_ae : (g : L2T) =ᵐ[μT] fun t ↦ c₀ + tc t ^ (n + 1) * (h : L2T) t := by
    filter_upwards [coe_add_ae (c₀ • hardyBasis 0) ((hardyShift ^ (n + 1)) h),
      coe_smul_ae c₀ (hardyBasis 0), ae_hb0, coe_shift_pow_ae (n + 1) h] with _ ha hs hb0 hsh
    rw [hg_split, ha, hs, hb0, mul_one, hsh]
  have hy_ae : (y_rem : L2T) =ᵐ[μT]
      fun t ↦ c₀ + tc t * (∏ j : Fin n, (tc t + (w j : ℂ))) * (h : L2T) t := by
    filter_upwards [coe_add_ae (c₀ • hardyBasis 0) (hardyShift (toeplitz (diskCircleZeroProd w) h)),
      coe_smul_ae c₀ (hardyBasis 0), ae_hb0, coe_shift_ae _, coe_toeplitz_ae
      (diskCircleZeroProd_mem_hardyMultiplierAlgebra w) h, ae_diskCircleZeroProd w] with
      _ ha hs hb0 hsh htp hzp
    dsimp only [y_rem]; rw [ha, hs, hb0, mul_one, hsh, htp, hzp, mul_assoc]
  have hy_orth_A : y_rem ∈ (diskSpanA δ (hardyBasis 0))ᗮ := by
    rw [mem_orthogonal]; intro _ hx; refine inner_diskSpanA_eq_zero (fun μ hμ ↦ ?_) hx
    let lam : ℝ≥0 := ⟨δ - (μ : ℝ), sub_nonneg.mpr hμ⟩
    obtain ⟨u_prod, hu_orth, hu_ae⟩ := orthProdSubOne n w
    refine Eq.trans ?_ (inner_eq_zero_symm.mp ((mem_orthogonal _ f₀).mp hf₀_orth _
      (mem_sup_left (diskExpMul_mem_diskSpanA (t := lam) (sub_le_self δ μ.coe_nonneg)))))
    rw [← add_zero ⟪diskExpMul μ (hardyBasis 0), y_rem⟫_ℂ, ← (mem_orthogonal _ _).mp
      (smul_mem _ c₀ hu_orth) _ (diskExpMul μ (hardyBasis 0)).property, coe_inner,
      ← inner_add_right, L2.inner_def, coe_inner, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coe_expMul_one_ae μ, coe_expMul_ae lam (diskCirclePoly w), ae_diskCirclePoly w,
      Lp.coeFn_add (y_rem : L2T) (c₀ • u_prod), hy_ae, Lp.coeFn_smul c₀ u_prod, hu_ae, hfg, hθ_ae,
      hg_ae, Lp.coeFn_mul (diskExpInner (μ : ℝ)) (diskExpInner (lam : ℝ)),
      (diskExpInner_spec lam.coe_nonneg).1.ae_norm_eq_one] with
      t hμe hlamp hcp hyu hy hc0u huprod hft hθ hg hφmul hlam1
    have hst_φδ : star (diskExpInner δ t) * diskExpInner (lam : ℝ) t =
        star (diskExpInner (μ : ℝ) t) := by
      rw [(congrArg diskExpInner (add_sub_cancel (μ : ℝ) δ)).symm.trans
        (diskExpInner_add (μ : ℝ) (lam : ℝ)), hφmul, Pi.mul_apply, star_mul]
      linear_combination star (diskExpInner (μ : ℝ) t) * star_mul_one hlam1
    simp only [RCLike.inner_apply, starRingEnd_apply]; rw [hμe, hyu, Pi.add_apply, hy, hc0u,
      Pi.smul_apply, smul_eq_mul, huprod, hft, hθ, hg, hlamp, hcp]
    exact propPoly_pt_id (fun j ↦ (w j : ℂ)) (star_tc_self t) hst_φδ
  have : CompleteSpace
      ↥(LinearMap.range (toeplitz (fLinf 1 * diskExpInner δ) : HardySpace →ₗ[ℂ] HardySpace)) :=
    (isClosed_range_toeplitz_of_isInnerMultiplier
      ((isInnerMultiplier_fourierLp_natCast 1).mul hφδ_in)).completeSpace_coe
  rw [diskSpanA_hardyBasis_zero_eq_modelSpace hδ, modelSpace_def, orthogonal_orthogonal]
    at hy_orth_A
  obtain ⟨ψ, hψ_eq⟩ := hy_orth_A; change toeplitz (fLinf 1 * diskExpInner δ) ψ = y_rem at hψ_eq
  rw [toeplitz_mul_apply hφδ_in.mem_hardyMultiplierAlgebra, ← hardyShift_def] at hψ_eq
  have hc₀_zero : c₀ = 0 := by
    have h0 := congrArg (fun x : HardySpace ↦ x.diskFunction 0) hψ_eq
    rw [diskFunction_hardyShift _ (by norm_num), zero_mul] at h0; dsimp only [y_rem] at h0
    rw [HardySpace.diskFunction_add _ _ (by norm_num), HardySpace.diskFunction_smul,
      HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
      diskFunction_hardyShift _ (by norm_num), zero_mul, add_zero] at h0; exact h0.symm
  have hshift_eq : toeplitz (diskCircleZeroProd w) h = toeplitz (diskExpInner δ) ψ :=
    isometry_hardyShift.injective (by rw [hψ_eq]; simp [y_rem, hc₀_zero])
  have hh_zero : h = 0 := by
    cases n with
    | zero =>
      rw [diskCircleZeroProd_zero, ← (algebraMap ℂ LinfT).map_one, toeplitz_algebraMap,
        smul_apply, id_apply, one_smul] at hshift_eq
      exact inner_self_eq_zero.mp ((show ⟪h, h⟫_ℂ = ⟪toeplitz (diskExpInner δ) ψ, h⟫_ℂ by
        rw [hshift_eq]).trans ((mem_modelSpace_iff (diskExpInner δ) h).mp hh_mod ψ))
    | succ _ => exact eq_zero_circleProd_toeplitz w hδ.le hh_mod hshift_eq
  exact eq_zero_of_ae_conj_mul_zero hfg
    (by rw [hg_split, hc₀_zero, hh_zero, zero_smul, map_zero, add_zero])

/-- **Proposition 4.1** (`\label{prop poly}`, `\label{pN}`, `main.tex:419–422`):
for every $n \in \mathbb{N}$, $w : \mathrm{Fin}\,n \to \mathbb{T}$, and $\delta > 0$,
$$A(\widetilde{p}_n) \vee \phi^\delta K_{z^n} = K_{z^{n+1}\phi^\delta}.$$ -/
theorem diskSpanA_diskCirclePoly_sup_toeplitz_diskExpInner_modelSpace
    {n : ℕ} (w : Fin n → Circle) {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (diskCirclePoly w) ⊔
        Submodule.map (toeplitz (diskExpInner δ) : HardySpace →ₗ[ℂ] HardySpace)
          (modelSpace (fourierLp (T := 1) ∞ (n : ℤ))) =
      modelSpace (fourierLp (T := 1) ∞ (n + 1 : ℤ) * diskExpInner δ) := by
  let A := diskSpanA δ (diskCirclePoly w); let K := modelSpace (fLinf (n + 1 : ℤ) * diskExpInner δ)
  let B := Submodule.map (toeplitz (diskExpInner δ) : HardySpace →ₗ[ℂ] HardySpace)
    (modelSpace (fLinf (n : ℤ)))
  have hB_le : B ≤ K := by
    rintro _ ⟨x, hx, rfl⟩; change toeplitz (diskExpInner δ) x ∈ modelSpace _
    rw [show fLinf (n + 1 : ℤ) * diskExpInner δ = diskExpInner δ * fLinf ((n + 1 : ℕ) : ℤ) by
      rw [← Nat.cast_succ n, mul_comm], modelSpace_mul (diskExpInner_spec hδ.le).1
      (isInnerMultiplier_fourierLp_natCast (n + 1))]
    exact mem_sup_right ⟨x, modelSpace_mono (Nat.le_succ n) hx, rfl⟩
  have hle : A ⊔ B ≤ K := sup_le (diskSpanA_poly_le w δ) hB_le
  have := fd_modelSpace n; have : FiniteDimensional ℂ ↥B := .map _ _
  have : CompleteSpace ↥(A ⊔ B) :=
    (isClosed_sup_finiteDimensional A B (isClosed_diskSpanA δ _)).completeSpace_coe
  refine le_antisymm hle fun f hfK ↦ ?_
  have hsplit := starProjection_add_starProjection_orthogonal (K := A ⊔ B) f
  rw [← hsplit, propPoly_orth_eq_zero w hδ ((eq_sub_of_add_eq' hsplit).symm ▸ K.sub_mem hfK
    (hle (starProjection_apply_mem _ f))) (starProjection_apply_mem _ f), add_zero]
  exact starProjection_apply_mem _ f

end PropPoly
/-! ### Proposition 4.5: $A(z + 1) = K_{z^2\phi^\delta}$ and Codimension-One Failure -/
section PropZPlusW

/-- **Proposition 4.5 ($w = 1$ case)** (`\label{prop z+w}`, `main.tex:432`):
for every $\delta > 0$, $A(z + 1) = K_{z^2 \phi^\delta}$. -/
theorem diskSpanA_add_one_eq_modelSpace {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (diskCirclePoly ![1]) =
      modelSpace (fourierLp (T := 1) ∞ 2 * diskExpInner δ) := by
  have hf2 : fLinf 1 ^ 2 = fLinf 2 := Lp.ext <| by
    filter_upwards [Lp.coeFn_mul (fLinf 1) (fLinf 1), coeFn_fourierLp (T := 1) ∞ 1,
      coeFn_fourierLp (T := 1) ∞ 2] with _ hm h1 h2
    rw [sq, hm, Pi.mul_apply, h1, h2, ← fourier_add]; norm_num
  rw [show diskCirclePoly ![1] = diskOneAddPow 1 by simp [diskOneAddPow_succ],
    diskSpanA_diskOneAddPow_eq_modelSpace 1 hδ, hf2]
private lemma norm_exp_neg_mul_cayley (δ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane z)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, re_cayleyDiskToHalfPlane, hz]
private noncomputable def zPlusWConst (δ : ℝ) (w : Circle) : ℂ :=
  Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane (-(w : ℂ)))
private noncomputable def zPlusWOrthFn (δ : ℝ) (w : Circle) (t : UnitAddCircle) : ℂ :=
  if t = ((1 / 2 : ℝ) : UnitAddCircle) then 0 else (tc t ^ 2 * Complex.exp
    (-(δ : ℂ) * cayleyDiskToHalfPlane (tc t)) - (w : ℂ) ^ 2 * zPlusWConst δ w) / (tc t + (w : ℂ))
private lemma memLp_zPlusWOrthFn (δ : ℝ) {w : Circle} (hw : w ≠ 1) :
    MemLp (zPlusWOrthFn δ w) 2 μT := by
  let r := ‖(1 : ℂ) - (w : ℂ)‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr fun h ↦ hw (Circle.ext (sub_eq_zero.mp h).symm))
  let F : ℂ → ℂ := fun z ↦ z ^ 2 * Complex.exp (-(δ : ℂ) * ((1 - z) / (1 + z)))
  let F' : ℂ → ℂ := fun z ↦
    (2 * z + 2 * (δ : ℂ) * z ^ 2 / (1 + z) ^ 2) * Complex.exp (-(δ : ℂ) * ((1 - z) / (1 + z)))
  have hbnz z (hz : z ∈ closedBall (-(w : ℂ)) r) : 1 + z ≠ 0 := fun h0 ↦ by
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, show z + w = -(1 - w) by
      linear_combination h0, norm_neg] at hz; dsimp only [r] at hz hr; linarith
  have hFd z (hz : z ∈ closedBall (-(w : ℂ)) r) : HasDerivAt F (F' z) z :=
    (((hasDerivAt_id z).pow 2).mul (((((hasDerivAt_id z).const_sub 1).div ((hasDerivAt_id
      z).const_add 1) (hbnz z hz)).const_mul (-(δ : ℂ))).cexp)).congr_deriv (by
        simp only [F', Pi.pow_apply, Pi.div_apply, id_eq]; field_simp [hbnz z hz]; ring)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (-(w : ℂ)) r).exists_bound_of_continuousOn
    (by fun_prop (disch := exact fun z hz ↦ by simp [hbnz z hz]) : ContinuousOn F' _)
  have htc : Measurable tc := (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable
  refine (memLp_top_of_bound ((Measurable.ite (measurableSet_singleton _) measurable_const
      (by simp_rw [cayleyDiskToHalfPlane_def]; fun_prop)).aestronglyMeasurable) (max M₁ (2 / r))
      (Eventually.of_forall fun t ↦ ?_)).mono_exponent le_top
  split_ifs
  · simpa using le_max_of_le_right (div_nonneg zero_le_two hr.le)
  · set z := tc t
    rw [show (z ^ 2 * Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane z) - (w : ℂ) ^ 2 *
        zPlusWConst δ w) / (z + w) = (F z - F (-w)) / (z + w) by
      simp [F, zPlusWConst, cayleyDiskToHalfPlane_def], norm_div]
    by_cases hzb : z ∈ closedBall (-(w : ℂ)) r
    · refine (div_le_of_le_mul₀ (norm_nonneg _) ((norm_nonneg _).trans
        (hM₁ _ (mem_closedBall_self hr.le))) ?_).trans (le_max_left _ _)
      simpa [sub_neg_eq_add] using
        (convex_closedBall (-(w : ℂ)) r).norm_image_sub_le_of_norm_deriv_le
          (fun u hu ↦ (hFd u hu).differentiableAt) (fun u hu ↦ (hFd u hu).deriv.symm ▸ hM₁ u hu)
          (mem_closedBall_self hr.le) hzb
    · rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le] at hzb
      have hn {u : ℂ} (hu : ‖u‖ = 1) : ‖F u‖ = 1 := by
        simpa [F, cayleyDiskToHalfPlane_def, hu] using norm_exp_neg_mul_cayley δ hu
      exact (div_le_div₀ zero_le_two ((norm_sub_le _ _).trans_eq <| by
        rw [hn (Circle.norm_coe _), hn (by simp), one_add_one_eq_two]) hr hzb.le).trans
        (le_max_right _ _)
private lemma zPlusW_shift_eq_aux {δ : ℝ} (hδ : 0 ≤ δ) {w : Circle} (hw : w ≠ 1) :
    diskCircleZeroFactor (w : ℂ) • (memLp_zPlusWOrthFn δ hw).toLp (zPlusWOrthFn δ w) =
      (((hardyShift ^ 2) (diskExpMul ⟨δ, hδ⟩ (hardyBasis 0)) -
        ((w : ℂ) ^ 2 * zPlusWConst δ w) • hardyBasis 0 : HardySpace) : L2T) := Lp.ext <| by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (diskCircleZeroFactor (w : ℂ)) ((memLp_zPlusWOrthFn δ
    hw).toLp _), ae_diskCircleZeroFactor (w : ℂ), (memLp_zPlusWOrthFn δ hw).coeFn_toLp,
    ae_ne_half_haarAddCircle, ae_tc_add_ne w, ae_diskExpInner δ, Lp.coeFn_sub ((hardyShift ^ 2)
    (diskExpMul ⟨δ, hδ⟩ (hardyBasis 0)) : L2T) ((((w : ℂ) ^ 2 * zPlusWConst δ w) • hardyBasis 0 :
    HardySpace) : L2T), coe_shift_pow_ae 2 (diskExpMul ⟨δ, hδ⟩ (hardyBasis 0)), coe_expMul_one_ae
    ⟨δ, hδ⟩, coe_smul_ae ((w : ℂ) ^ 2 * zPlusWConst δ w) (hardyBasis 0), ae_hb0] with
    t hsm hfac hv hh hzw hφ hsub hsh2 hφ0 hcsm hb0
  rw [hsm, Pi.smul_apply', smul_eq_mul, hfac, hv, zPlusWOrthFn, ite_eq_right_iff.mpr
    (absurd · hh), mul_div_cancel₀ _ hzw, AddSubgroupClass.coe_sub, hsub, Pi.sub_apply, hsh2, hφ0,
    hcsm, hb0, mul_one]; congr 2; exact (hφ hh).symm
private lemma zPlusWOrthFn_mem_hardySubmodule {δ : ℝ} (hδ : 0 ≤ δ) {w : Circle} (hw : w ≠ 1) :
    (memLp_zPlusWOrthFn δ hw).toLp (zPlusWOrthFn δ w) ∈ hardySubmodule := by
  let vL2 := (memLp_zPlusWOrthFn δ hw).toLp (zPlusWOrthFn δ w)
  have ha_rec (m : ℕ) : fourierBasis.repr vL2 (-((m + 1 : ℕ) : ℤ) - 1) =
      -(w : ℂ) * fourierBasis.repr vL2 (-(m : ℤ) - 1) := by
    have h0 := inner_eq_zero_symm.mp ((mem_orthogonal _ _).mp
      (fourierBasis_mem_hardySubmodule_orthogonal m) _ ((hardyShift ^ 2) (diskExpMul ⟨δ, hδ⟩
        (hardyBasis 0)) - ((w : ℂ) ^ 2 * zPlusWConst δ w) • hardyBasis 0).2)
    rw [← zPlusW_shift_eq_aux hδ hw, diskCircleZeroFactor_def, ← Lp.multiplicationOperator_apply,
      Lp.multiplicationOperator_add, add_apply, Lp.multiplicationOperator_apply,
      ← Algebra.algebraMap_eq_smul_one, Lp.multiplicationOperator_algebraMap, smul_apply, id_apply,
      inner_add_right, inner_smul_right, ← Lp.multiplicationOperator_apply (fLinf 1) vL2,
      ← adjoint_inner_left, Lp.adjoint_multiplicationOperator, star_fourierLp,
      Lp.multiplicationOperator_apply, fourierLp_smul_fourierBasis, ← HilbertBasis.repr_apply_apply,
      ← HilbertBasis.repr_apply_apply, show (-1 : ℤ) + (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) - 1 by
        push_cast; ring] at h0; exact (eq_neg_of_add_eq_zero_left h0).trans (neg_mul _ _).symm
  have ha_norm (m : ℕ) : ‖fourierBasis.repr vL2 (-(m : ℤ) - 1)‖ ^ 2 =
      ‖fourierBasis.repr vL2 (-1 : ℤ)‖ ^ 2 := Nat.rec (by simp) (fun m ih ↦ by
    rw [ha_rec m, norm_mul, norm_neg, Circle.norm_coe, one_mul, ih]) m
  have hs_neg : Summable (fun _ : ℕ ↦ ‖fourierBasis.repr vL2 (-1 : ℤ)‖ ^ 2) := by
    simpa [Function.comp_def, Real.rpow_two, ha_norm] using ((lp.memℓp
      (fourierBasis.repr vL2)).summable (by norm_num) : Summable fun k : ℤ ↦
        ‖fourierBasis.repr vL2 k‖ ^ (2 : ℝ)).comp_injective
      fun (m₁ m₂ : ℕ) (h : -(m₁ : ℤ) - 1 = -(m₂ : ℤ) - 1) ↦ by omega
  rw [mem_hardySubmodule_iff]; intro k hk
  rw [← fourierBasis_repr, show k = -((((-k).toNat - 1 : ℕ) : ℤ)) - 1 by omega]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((ha_norm _).trans
    (tendsto_const_nhds_iff.mp hs_neg.tendsto_atTop_zero)))

/-- Explicit nonzero vector $v_w \in K_{z^2\phi^\delta} \cap A(z + w)^\perp$ for $w \in \mathbb{T}
\setminus \{1\}$, given by $v_w(z) = (z^2 \phi^\delta(z) - w^2 \phi^\delta(-w)) / (z + w)$
for $\delta \ge 0$ and $w \neq 1$ (and $0$ otherwise). -/
def diskCircleZPlusWOrthVec (δ : ℝ) (w : Circle) : HardySpace := by
  classical
  exact if h : 0 ≤ δ ∧ w ≠ 1 then
    ⟨(memLp_zPlusWOrthFn δ h.2).toLp (zPlusWOrthFn δ w), zPlusWOrthFn_mem_hardySubmodule h.1 h.2⟩
  else 0
private lemma coe_diskCircleZPlusWOrthVec {δ : ℝ} (hδ : 0 ≤ δ) {w : Circle} (hw : w ≠ 1) :
    (diskCircleZPlusWOrthVec δ w : L2T) = (memLp_zPlusWOrthFn δ hw).toLp (zPlusWOrthFn δ w) := by
  classical
  rw [diskCircleZPlusWOrthVec, dite_eq_left_of_eq_true (eq_true ⟨hδ, hw⟩)]

/-- Almost-everywhere boundary formula for `diskCircleZPlusWOrthVec δ w` when $\delta \ge 0$ and
$w \neq 1$. -/
theorem ae_diskCircleZPlusWOrthVec {δ : ℝ} (hδ : 0 ≤ δ) {w : Circle} (hw : w ≠ 1) :
    ((diskCircleZPlusWOrthVec δ w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] fun t : UnitAddCircle ↦
      ((AddCircle.toCircle t : ℂ) ^ 2 * diskExpInner δ t -
        (w : ℂ) ^ 2 * Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane (-(w : ℂ)))) /
        ((AddCircle.toCircle t : ℂ) + (w : ℂ)) := by
  filter_upwards [(memLp_zPlusWOrthFn δ hw).coeFn_toLp, ae_ne_half_haarAddCircle,
    ae_diskExpInner δ] with _ ht hh hφ
  rw [coe_diskCircleZPlusWOrthVec hδ hw, ht, zPlusWOrthFn, ite_eq_right_iff.mpr (absurd · hh),
    hφ hh]; rfl

/-- For $\delta \ge 0$ and $w \neq 1$, `diskCircleZPlusWOrthVec δ w` is nonzero (with
$(v_w)(0) = -w \phi^\delta(-w) \neq 0$). -/
theorem diskCircleZPlusWOrthVec_ne_zero {δ : ℝ} (hδ : 0 ≤ δ) {w : Circle} (hw : w ≠ 1) :
    diskCircleZPlusWOrthVec δ w ≠ 0 := fun hvz ↦ by
  have hsh : hardyShift (diskCircleZPlusWOrthVec δ w) + (w : ℂ) • diskCircleZPlusWOrthVec δ w =
      (hardyShift ^ 2) (diskExpMul ⟨δ, hδ⟩ (hardyBasis 0)) -
        ((w : ℂ) ^ 2 * zPlusWConst δ w) • hardyBasis 0 := by
    rw [← toeplitz_diskCircleZeroFactor_apply]; apply Subtype.ext
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
      (diskCircleZeroFactor_mem_hardyMultiplierAlgebra _), Lp.multiplicationOperator_apply,
      coe_diskCircleZPlusWOrthVec hδ hw, zPlusW_shift_eq_aux hδ hw]
  have h0 := congrArg (fun x : HardySpace ↦ x.diskFunction 0) hsh
  rw [hvz, map_zero, smul_zero, add_zero, HardySpace.diskFunction_zero, HardySpace.diskFunction_sub
    _ _ (by norm_num), HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis,
    diskFunction_hardyShift_pow _ _ (by norm_num), zero_pow two_ne_zero, zero_mul, pow_zero,
    mul_one, zero_sub] at h0
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (Circle.coe_ne_zero w))
    (Complex.exp_ne_zero _)) h0.symm

/-- For $\delta \ge 0$ and $w \neq 1$, `diskCircleZPlusWOrthVec δ w` belongs to
$K_{z^2 \phi^\delta}$. -/
theorem diskCircleZPlusWOrthVec_mem_modelSpace {δ : ℝ} (hδ : 0 ≤ δ) {w : Circle} (hw : w ≠ 1) :
    diskCircleZPlusWOrthVec δ w ∈ modelSpace (fourierLp (T := 1) ∞ 2 * diskExpInner δ) := by
  rw [mem_modelSpace_iff_exists_ae_eq_conj_mul_inner ((show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl) ▸
    (isInnerMultiplier_fourierLp_natCast 2).mul (diskExpInner_spec hδ).1)]
  let c_w := zPlusWConst δ w; refine ⟨-(star (w : ℂ) * star c_w) • diskCircleZPlusWOrthVec δ w, ?_⟩
  filter_upwards [ae_diskCircleZPlusWOrthVec hδ hw, ae_tc_add_ne w, coe_smul_ae
    (-(star (w : ℂ) * star c_w)) (diskCircleZPlusWOrthVec δ w), ae_fLinf_mul_exp 2 δ,
    (diskExpInner_spec hδ).1.ae_norm_eq_one] with t hv hzw hg2 hmul hφ1
  change ((fLinf (2 : ℤ) * diskExpInner δ : LinfT) : UnitAddCircle → ℂ) t = _ at hmul
  rw [hg2, hmul, hv, show Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane (-(w : ℂ))) = c_w from rfl]
  have hz := star_tc_self t; have hw1 := star_mul_one (Circle.norm_coe w)
  have hφ := star_mul_one hφ1; have hst : star (tc t) + star (w : ℂ) ≠ 0 := by
    rw [← star_add]; exact star_ne_zero.mpr hzw
  have hc : star c_w * c_w = 1 :=
    star_mul_one (norm_exp_neg_mul_cayley δ (z := -(w : ℂ)) (by rw [norm_neg, Circle.norm_coe]))
  have h1 : (tc t ^ 2 * diskExpInner δ t - (w : ℂ) ^ 2 * c_w) * (star (tc t) + star (w : ℂ)) =
      (star (w : ℂ) * tc t * diskExpInner δ t - (w : ℂ) * c_w * star (tc t)) * (tc t + (w : ℂ)) :=
    by linear_combination (tc t * diskExpInner δ t + (w : ℂ) * c_w) * (hz - hw1)
  simp only [star_mul, star_neg, star_star, star_div₀, star_sub, star_pow, star_add]
  field_simp; rw [h1]
  linear_combination (w : ℂ) * c_w * star (tc t) * (tc t + w) *
      ((star (tc t) * tc t + 1) * (star (diskExpInner δ t) * diskExpInner δ t) * hz + hφ) -
    tc t * diskExpInner δ t * (tc t + w) * (star (w : ℂ) * star c_w * c_w *
      (star (tc t) * tc t) * hw1 + star (w : ℂ) * (star (tc t) * tc t) * hc + star (w : ℂ) * hz)

/-- For $\delta \ge 0$ and $w \neq 1$, `diskCircleZPlusWOrthVec δ w` is orthogonal to every vector
in $A(z + w)$. -/
theorem inner_diskSpanA_diskCircleZPlusWOrthVec {δ : ℝ} (hδ : 0 ≤ δ) {w : Circle} (hw : w ≠ 1)
    {f : HardySpace} (hf : f ∈ diskSpanA δ (diskCirclePoly ![w])) :
    ⟪f, diskCircleZPlusWOrthVec δ w⟫_ℂ = 0 := by
  refine inner_diskSpanA_eq_zero (fun lam hlam ↦ ?_) hf
  let s : ℝ≥0 := ⟨δ - (lam : ℝ), sub_nonneg.mpr hlam⟩
  rw [show (0 : ℂ) = star (w : ℂ) * ⟪hardyBasis 0, hardyShift (diskExpMul s (hardyBasis 0))⟫_ℂ -
      (w : ℂ) * (zPlusWConst δ w * ⟪hardyShift (diskExpMul lam (hardyBasis 0)), hardyBasis 0⟫_ℂ)
    by rw [← adjoint_inner_left, adjoint_hardyShift_hardyBasis_zero, inner_zero_left,
      ← adjoint_inner_right, adjoint_hardyShift_hardyBasis_zero, inner_zero_right]; ring]
  simp only [Submodule.coe_inner, L2.inner_def, ← integral_const_mul]
  rw [← integral_sub ((L2.integrable_inner _ _).const_mul _) (((L2.integrable_inner _ _).const_mul
    _).const_mul _)]; refine integral_congr_ae ?_
  filter_upwards [coe_expMul_ae lam (diskCirclePoly ![w]), ae_diskCirclePoly ![w],
    ae_diskCircleZPlusWOrthVec hδ hw, ae_tc_add_ne w, (diskExpInner_spec
    lam.coe_nonneg).1.ae_norm_eq_one, Lp.coeFn_mul (diskExpInner (lam : ℝ)) (diskExpInner s),
    ae_hb0, coe_shift_ae (diskExpMul s (hardyBasis 0)), coe_expMul_one_ae s, coe_shift_ae
    (diskExpMul lam (hardyBasis 0)), coe_expMul_one_ae lam] with
    t hlp hcp hv hzw hlam1 hφmul hb0 hsh1 hds hsh2 hdl
  simp only [RCLike.inner_apply, starRingEnd_apply]
  rw [hlp, hcp, Fin.prod_univ_one, Matrix.cons_val_fin_one, hv, show Complex.exp (-(δ : ℂ) *
    cayleyDiskToHalfPlane (-(w : ℂ))) = zPlusWConst δ w from rfl, show diskExpInner δ =
    diskExpInner (lam : ℝ) * diskExpInner s by rw [← diskExpInner_add]; congr 1; exact
      (add_sub_cancel _ _).symm, hφmul, Pi.mul_apply, hb0, star_one, mul_one, one_mul, hsh1, hsh2,
    hds, hdl, star_mul, star_mul, star_add]; field_simp [hzw]
  linear_combination (tc t * diskExpInner s t * (star (diskExpInner lam t) * diskExpInner lam t) +
    (w : ℂ) * zPlusWConst δ w * star (diskExpInner lam t)) * star_tc_self t + (-tc t *
    diskExpInner s t - (w : ℂ) * zPlusWConst δ w * star (diskExpInner lam t)) * star_mul_one
    (Circle.norm_coe w) + (tc t * diskExpInner s t + tc t ^ 2 * star (w : ℂ) * diskExpInner s t) *
    star_mul_one hlam1

/-- For $\delta > 0$ and $w \neq 1$, $A(z + w) = (z + w) K_{z\phi^\delta}$. -/
theorem diskSpanA_add_circle_eq_toeplitz_modelSpace
    {δ : ℝ} (hδ : 0 < δ) {w : Circle} (hw : w ≠ 1) :
    diskSpanA δ (diskCirclePoly ![w]) =
      (modelSpace (fourierLp (T := 1) ∞ 1 * diskExpInner δ)).map
        (toeplitz (diskCircleZeroFactor (w : ℂ))).toLinearMap := by
  rw [diskCirclePoly_singleton, diskSpanA_toeplitz_eq_topologicalClosure_map
    (diskCircleZeroFactor_mem_hardyMultiplierAlgebra (w : ℂ)) δ (hardyBasis 0),
    diskSpanA_hardyBasis_zero_eq_modelSpace hδ]
  have hcl := isClosed_map_toeplitz_prod_circle_zero_modelSpace 1 hδ ![w] fun j ↦ by
    fin_cases j; exact hw
  simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_fin_one] at hcl
  exact hcl.submodule_topologicalClosure_eq
private lemma span_zPlusWOrthVec_eq_modelSpace_inf_orthogonal
    {δ : ℝ} (hδ : 0 < δ) {w : Circle} (hw : w ≠ 1) :
    Submodule.span ℂ {diskCircleZPlusWOrthVec δ w} =
      modelSpace (fLinf 2 * diskExpInner δ) ⊓ (diskSpanA δ (diskCirclePoly ![w]))ᗮ := by
  let A := diskSpanA δ (diskCirclePoly ![w]); let K₂ := modelSpace (fLinf 2 * diskExpInner δ)
  let B := Submodule.map (toeplitz (diskExpInner δ) : HardySpace →ₗ[ℂ] HardySpace)
    (modelSpace (fLinf 1))
  have hProp : A ⊔ B = K₂ := by
    simpa [A, B, K₂] using diskSpanA_diskCirclePoly_sup_toeplitz_diskExpInner_modelSpace ![w] hδ
  have : CompleteSpace ↥A := (isClosed_diskSpanA _ _).completeSpace_coe
  let P : HardySpace →ₗ[ℂ] HardySpace := Aᗮ.starProjection
  have h_proj_le : K₂ ⊓ Aᗮ ≤ B.map P := by
    rintro y ⟨hyK, hyA⟩; rcases Submodule.mem_sup.mp (hProp ▸ hyK) with ⟨a, ha, b, hb, rfl⟩
    have hsp := A.starProjection_add_starProjection_orthogonal a
    rw [starProjection_eq_self_iff.mpr ha, add_eq_left] at hsp
    exact ⟨b, hb, by rw [← starProjection_eq_self_iff.mpr hyA]; simp [P, map_add, hsp]⟩
  have := fd_modelSpace 1; have : FiniteDimensional ℂ ↥B := .map _ _
  have : FiniteDimensional ℂ ↥(B.map P) := .map _ _
  have := Submodule.finiteDimensional_of_le h_proj_le
  have hKA_le : Module.finrank ℂ ↥(K₂ ⊓ Aᗮ) ≤ 1 := (Submodule.finrank_mono h_proj_le).trans
    ((Submodule.finrank_map_le _ _).trans ((Submodule.finrank_map_le _ _).trans
      (by simpa using (finrank_modelSpace_fourierLp_natCast 1).le)))
  have hspan_le : Submodule.span ℂ {diskCircleZPlusWOrthVec δ w} ≤ K₂ ⊓ Aᗮ := span_le.mpr
    (singleton_subset_iff.mpr ⟨diskCircleZPlusWOrthVec_mem_modelSpace hδ.le hw,
      (mem_orthogonal A _).mpr fun _ hx ↦ inner_diskSpanA_diskCircleZPlusWOrthVec hδ.le hw hx⟩)
  have hspan_fin : Module.finrank ℂ ↥(Submodule.span ℂ {diskCircleZPlusWOrthVec δ w}) = 1 :=
    finrank_span_singleton (diskCircleZPlusWOrthVec_ne_zero hδ.le hw)
  exact Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_fin.trans (le_antisymm hKA_le
    (hspan_fin.symm.trans_le (Submodule.finrank_mono hspan_le))).symm)

/-- For $\delta > 0$ and $w \neq 1$, $K_{z^2\phi^\delta} \cap A(z + w)^\perp$ is $1$-dimensional
(spanned by `diskCircleZPlusWOrthVec δ w`). -/
theorem finrank_modelSpace_inf_orthogonal_diskSpanA_add_circle_eq_one
    {δ : ℝ} (hδ : 0 < δ) {w : Circle} (hw : w ≠ 1) :
    Module.finrank ℂ ↥(modelSpace (fourierLp (T := 1) ∞ 2 * diskExpInner δ) ⊓
        (diskSpanA δ (diskCirclePoly ![w]))ᗮ) = 1 := by
  rw [← span_zPlusWOrthVec_eq_modelSpace_inf_orthogonal hδ hw]
  exact finrank_span_singleton (diskCircleZPlusWOrthVec_ne_zero hδ.le hw)

/-- **Proposition 4.5 ($w \neq 1$ case)** (`\label{prop z+w}`, `main.tex:432–454`):
for every $\delta > 0$ and $w \in \mathbb{T} \setminus \{1\}$,
$$A(z + w) = K_{z^2 \phi^\delta} \ominus \mathbb{C} v_w.$$ -/
theorem diskSpanA_add_circle_eq_modelSpace_inf_orthogonal
    {δ : ℝ} (hδ : 0 < δ) {w : Circle} (hw : w ≠ 1) :
    diskSpanA δ (diskCirclePoly ![w]) =
      modelSpace (fourierLp (T := 1) ∞ 2 * diskExpInner δ) ⊓
        (Submodule.span ℂ {diskCircleZPlusWOrthVec δ w})ᗮ := by
  let A := diskSpanA δ (diskCirclePoly ![w]); let K₂ := modelSpace (fLinf 2 * diskExpInner δ)
  have hA_le : A ≤ K₂ := by
    simpa [A, K₂] using le_trans le_sup_left
      (diskSpanA_diskCirclePoly_sup_toeplitz_diskExpInner_modelSpace ![w] hδ).le
  have : CompleteSpace ↥A := (isClosed_diskSpanA _ _).completeSpace_coe
  rw [span_zPlusWOrthVec_eq_modelSpace_inf_orthogonal hδ hw]
  refine le_antisymm (le_inf hA_le ((le_orthogonal_orthogonal A).trans
    (orthogonal_le inf_le_right))) fun x ⟨hxK, hxV⟩ ↦ ?_
  have hsplit := A.starProjection_add_starProjection_orthogonal x
  have hy_eq : Aᗮ.starProjection x = x - A.starProjection x := eq_sub_of_add_eq' hsplit
  have hy_zero : Aᗮ.starProjection x = 0 := inner_self_eq_zero.mp ((mem_orthogonal (K₂ ⊓ Aᗮ)
    _).mp (hy_eq ▸ (K₂ ⊓ Aᗮ)ᗮ.sub_mem hxV ((le_orthogonal_orthogonal A).trans
      (orthogonal_le inf_le_right) (starProjection_apply_mem _ x))) _
    ⟨hy_eq ▸ K₂.sub_mem hxK (hA_le (starProjection_apply_mem _ x)), starProjection_apply_mem _ x⟩)
  rw [← hsplit, hy_zero, add_zero]; exact starProjection_apply_mem _ x

/-- **Erratum #4 witness:** for every $\delta > 0$ and $w \in \mathbb{T} \setminus \{1\}$,
$A(z + w) \neq K_{z^2 \phi^\delta}$. -/
theorem diskSpanA_add_circle_ne_modelSpace_of_ne_one
    {δ : ℝ} (hδ : 0 < δ) {w : Circle} (hw : w ≠ 1) :
    diskSpanA δ (diskCirclePoly ![w]) ≠
      modelSpace (fourierLp (T := 1) ∞ 2 * diskExpInner δ) := fun heq ↦
  diskCircleZPlusWOrthVec_ne_zero hδ.le hw (inner_self_eq_zero.mp
    (inner_diskSpanA_diskCircleZPlusWOrthVec hδ.le hw
      (heq ▸ diskCircleZPlusWOrthVec_mem_modelSpace hδ.le hw)))

/-- Concrete Erratum #4 witness at $\delta = 1$ and $w = -1$:
$A(z - 1) \neq K_{z^2 \phi^1}$. -/
theorem diskSpanA_add_neg_one_ne_modelSpace :
    diskSpanA 1 (diskCirclePoly ![(-1 : Circle)]) ≠
      modelSpace (fourierLp (T := 1) ∞ 2 * diskExpInner 1) :=
  diskSpanA_add_circle_ne_modelSpace_of_ne_one zero_lt_one fun h ↦
    absurd (congrArg (fun c : Circle ↦ (c : ℂ)) h) (by norm_num)

end PropZPlusW

end Papers.arxiv_2309_08306
