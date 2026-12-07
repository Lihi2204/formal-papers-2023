module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasha Almughrabi, "Bergman Kernels of Two
   Dimensional Monomial Polyhedra", arXiv:2303.14268, https://arxiv.org/abs/2303.14268. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.PuncturedPolydiscKernel
public import Papers.arxiv_2303_14268.Defs

import PaperLib.Analysis.SeveralComplexVariables.BergmanTransformation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bergman Kernel of the Generalized Hartogs Triangle

Explicit Bergman kernel of `ℋ(k₁, -k₂)` and the unified quotient model `quotientModelDomain k₁ k₂`
(covering `k₂ = 0` and `0 < k₂`) from Section 3 of Rasha Almughrabi, *Bergman Kernels of Two
Dimensional Monomial Polyhedra* (`arXiv:2303.14268v1`), proved under standard Lean axioms via
Bell's covering-quotient transformation law (`paperv3.tex`,
lines 454-651).
-/

public section

namespace Papers.arxiv_2303_14268

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate

/-! ### Quotient Model Domain, Map, and Branches -/

/-- Unified quotient model domain `{z ∈ ℂ² | ‖z 0‖^k₁ < ‖z 1‖^k₂ ∧ 0 < ‖z 1‖ < 1}`. -/
noncomputable def quotientModelDomain (k₁ k₂ : ℕ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | ‖z 0‖ ^ k₁ < ‖z 1‖ ^ k₂ ∧ 0 < ‖z 1‖ ∧ ‖z 1‖ < 1}

theorem quotientModelDomain_def (k₁ k₂ : ℕ) : quotientModelDomain k₁ k₂ =
    {z | ‖z 0‖ ^ k₁ < ‖z 1‖ ^ k₂ ∧ 0 < ‖z 1‖ ∧ ‖z 1‖ < 1} := by rw [quotientModelDomain]

@[simp] theorem mem_quotientModelDomain_iff (k₁ k₂ : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    z ∈ quotientModelDomain k₁ k₂ ↔ ‖z 0‖ ^ k₁ < ‖z 1‖ ^ k₂ ∧ 0 < ‖z 1‖ ∧ ‖z 1‖ < 1 := by
  rw [quotientModelDomain_def]; rfl

theorem isOpen_quotientModelDomain (k₁ k₂ : ℕ) : IsOpen (quotientModelDomain k₁ k₂) := by
  rw [quotientModelDomain_def]
  let n (i : Fin 2) : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ ‖z i‖
  have hc (i : Fin 2) : Continuous (n i) := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) i).norm
  exact (isOpen_lt ((hc 0).pow k₁) ((hc 1).pow k₂)).inter
    ((isOpen_lt continuous_const (hc 1)).inter (isOpen_lt (hc 1) continuous_const))

theorem isBounded_quotientModelDomain (k₁ k₂ : ℕ) :
    Bornology.IsBounded (quotientModelDomain k₁ k₂) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 2))]
  refine ⟨2, fun z hz ↦ ?_⟩; rw [mem_quotientModelDomain_iff] at hz; rw [mem_closedBall_zero_iff]
  have hz0 : ‖z 0‖ < 1 := by_contra fun hle ↦ by
    push Not at hle; have := one_le_pow₀ (n := k₁) hle
    have := pow_le_one₀ (n := k₂) (norm_nonneg (z 1)) hz.2.2.le; linarith [hz.1]
  have hsq : ‖z‖ ^ 2 < 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1), hz.2.2]
  exact ((sq_lt_sq₀ (norm_nonneg z) (by norm_num)).mp hsq).le

theorem quotientModelDomain_eq_generalizedHartogsTriangle (k₁ : ℕ) {k₂ : ℕ} (hk₂ : 0 < k₂) :
    quotientModelDomain k₁ k₂ = generalizedHartogsTriangle k₁ k₂ := by
  ext z; rw [mem_quotientModelDomain_iff, mem_generalizedHartogsTriangle_iff]
  refine ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, pow_lt_one₀ (norm_nonneg _) h2 hk₂.ne'⟩, fun ⟨h1, h2⟩ ↦ ⟨h1,
    by_contra fun hle ↦ by
      push Not at hle
      have : ‖z 1‖ ^ k₂ = 0 := by rw [le_antisymm hle (norm_nonneg _), zero_pow hk₂.ne']
      linarith [pow_nonneg (norm_nonneg (z 0)) k₁],
    by_contra fun hle ↦ by push Not at hle; exact not_le.mpr h2 (one_le_pow₀ hle)⟩⟩

theorem quotientModelDomain_zero_eq_puncturedPolydisc {k₁ : ℕ} (hk₁ : 0 < k₁) :
    quotientModelDomain k₁ 0 = Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) := by
  ext z; rw [mem_quotientModelDomain_iff, Complex.mem_piLpPuncturedPolydisc_iff]
  simp only [pow_zero, Fin.forall_fin_two, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun ⟨h0, h1p, h1l⟩ ↦ ⟨⟨by_contra fun hle ↦ by
      push Not at hle; exact not_le.mpr h0 (one_le_pow₀ hle), h1l⟩, norm_ne_zero_iff.mp h1p.ne'⟩,
    fun ⟨⟨h0, h1l⟩, hne⟩ ↦ ⟨pow_lt_one₀ (norm_nonneg _) h0 hk₁.ne', norm_pos_iff.mpr hne, h1l⟩⟩

/-- The quotient map `φ(p₁, p₂) = (p₁ * p₂ ^ k₂, p₂ ^ k₁)` from Eq. `\eqref{equ2}`. -/
def quotientModelMap (k₁ k₂ : ℕ) (p : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![p 0 * p 1 ^ k₂, p 1 ^ k₁]

theorem quotientModelMap_def (k₁ k₂ : ℕ) (p : EuclideanSpace ℂ (Fin 2)) :
    quotientModelMap k₁ k₂ p = WithLp.toLp 2 ![p 0 * p 1 ^ k₂, p 1 ^ k₁] := by rw [quotientModelMap]

@[simp] theorem quotientModelMap_apply (k₁ k₂ : ℕ) (p : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    quotientModelMap k₁ k₂ p i = ![p 0 * p 1 ^ k₂, p 1 ^ k₁] i := by rw [quotientModelMap_def]

/-- Global holomorphic branch `Φ_j(q₁, q₂) = (q₁ q₂^{-k₂/k₁} ζ^{-jk₂}, q₂^{1/k₁} ζ^j)` from
Eq. `\eqref{local}`, defined via the principal `k₁`-th root on the slit second coordinate. -/
noncomputable def quotientBranch (k₁ k₂ : ℕ) (j : Fin k₁)
    (q : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  let r : ℂ := Complex.exp ((1 / (k₁ : ℂ)) * Complex.log (q 1))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k₁ : ℂ))
  WithLp.toLp 2 ![q 0 * (r ^ k₂)⁻¹ * ((ζ ^ (j : ℕ)) ^ k₂)⁻¹, r * ζ ^ (j : ℕ)]

theorem quotientBranch_def (k₁ k₂ : ℕ) (j : Fin k₁) (q : EuclideanSpace ℂ (Fin 2)) :
    quotientBranch k₁ k₂ j q = let r : ℂ := Complex.exp ((1 / (k₁ : ℂ)) * Complex.log (q 1))
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k₁ : ℂ))
      WithLp.toLp 2 ![q 0 * (r ^ k₂)⁻¹ * ((ζ ^ (j : ℕ)) ^ k₂)⁻¹, r * ζ ^ (j : ℕ)] := by
  rw [quotientBranch]

@[simp] theorem quotientBranch_apply (k₁ k₂ : ℕ) (j : Fin k₁)
    (q : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    quotientBranch k₁ k₂ j q i = (let r : ℂ := Complex.exp ((1 / (k₁ : ℂ)) * Complex.log (q 1))
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k₁ : ℂ))
      ![q 0 * (r ^ k₂)⁻¹ * ((ζ ^ (j : ℕ)) ^ k₂)⁻¹, r * ζ ^ (j : ℕ)] i) := by
  rw [quotientBranch_def]

private lemma hasFDerivAt_skewProd {g h : ℂ → ℂ} {g' h' : ℂ} {p : EuclideanSpace ℂ (Fin 2)}
    (hg : HasDerivAt g g' (p 1)) (hh : HasDerivAt h h' (p 1)) :
    let π₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 0
    let π₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    HasFDerivAt (fun x ↦ WithLp.toLp 2 ![x 0 * g (x 1), h (x 1)])
      (((p 0 • (g' • π₁) + g (p 1) • π₀).smulRight e₀) + ((h' • π₁).smulRight e₁)) p := by
  intro π₀ π₁ e₀ e₁
  rw [show (fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![x 0 * g (x 1), h (x 1)]) =
      fun x ↦ (x 0 * g (x 1)) • e₀ + h (x 1) • e₁ from
    funext fun x ↦ by ext i; fin_cases i <;> simp [e₀, e₁]]
  exact ((π₀.hasFDerivAt.mul (hg.comp_hasFDerivAt p π₁.hasFDerivAt)).smul_const e₀).add
    ((hh.comp_hasFDerivAt p π₁.hasFDerivAt).smul_const e₁)

private lemma det_fderiv_skewProd {g h : ℂ → ℂ} {g' h' : ℂ} {p : EuclideanSpace ℂ (Fin 2)}
    (hg : HasDerivAt g g' (p 1)) (hh : HasDerivAt h h' (p 1)) :
    LinearMap.det (fderiv ℂ (fun x ↦ WithLp.toLp 2 ![x 0 * g (x 1), h (x 1)]) p).toLinearMap =
      g (p 1) * h' := by
  have hf := (hasFDerivAt_skewProd hg hh).fderiv
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hcol (k i : Fin 2) : LinearMap.toMatrix b b (fderiv ℂ
      (fun x ↦ WithLp.toLp 2 ![x 0 * g (x 1), h (x 1)]) p).toLinearMap i k =
      ![![g (p 1), p 0 * g'], ![0, h']] i k := by
    rw [LinearMap.toMatrix_apply]
    change (EuclideanSpace.basisFun (Fin 2) ℂ).repr
      (fderiv ℂ _ p (EuclideanSpace.basisFun (Fin 2) ℂ k)) i = _
    rw [EuclideanSpace.basisFun_repr, hf, EuclideanSpace.basisFun_apply]
    fin_cases k <;> fin_cases i <;> simp
  rw [hcol 0 0, hcol 0 1, hcol 1 0, hcol 1 1]; simp

theorem differentiable_quotientModelMap (k₁ k₂ : ℕ) :
    Differentiable ℂ (quotientModelMap k₁ k₂) := fun p ↦ by
  rw [show quotientModelMap k₁ k₂ = fun x ↦ WithLp.toLp 2 ![x 0 * x 1 ^ k₂, x 1 ^ k₁] from
    funext fun x ↦ quotientModelMap_def k₁ k₂ x]
  exact (hasFDerivAt_skewProd (hasDerivAt_pow k₂ (p 1)) (hasDerivAt_pow k₁ (p 1))).differentiableAt

theorem mapsTo_quotientModelMap {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) :
    MapsTo (quotientModelMap k₁ k₂) (Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)))
      (quotientModelDomain k₁ k₂) := fun p hp ↦ by
  rw [Complex.mem_piLpPuncturedPolydisc_iff] at hp; rw [mem_quotientModelDomain_iff]
  have hp1pos : 0 < ‖p 1‖ := norm_pos_iff.mpr (hp.2 1 (Set.mem_singleton 1))
  simp only [quotientModelMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_pow]
  refine ⟨?_, pow_pos hp1pos k₁, pow_lt_one₀ (norm_nonneg _) (hp.1 1) hk₁.ne'⟩
  rw [mul_pow, ← pow_mul, mul_comm k₂ k₁, pow_mul]
  simpa using mul_lt_mul_of_pos_right
    (pow_lt_one₀ (norm_nonneg _) (hp.1 0) hk₁.ne') (pow_pos (pow_pos hp1pos k₁) k₂)

/-- Complex Jacobian determinant of `quotientModelMap` (Eq. `\eqref{eq3}`). -/
theorem det_fderiv_quotientModelMap {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ)
    (p : EuclideanSpace ℂ (Fin 2)) :
    LinearMap.det (fderiv ℂ (quotientModelMap k₁ k₂) p).toLinearMap =
      (k₁ : ℂ) * p 1 ^ (k₁ + k₂ - 1) := by
  rw [show quotientModelMap k₁ k₂ = fun x ↦ WithLp.toLp 2 ![x 0 * x 1 ^ k₂, x 1 ^ k₁] from
    funext fun x ↦ quotientModelMap_def k₁ k₂ x,
    det_fderiv_skewProd (hasDerivAt_pow k₂ (p 1)) (hasDerivAt_pow k₁ (p 1)),
    show k₁ + k₂ - 1 = k₂ + (k₁ - 1) by omega, pow_add]; ring

/-! ### Roots, Slit Sector, and Covering-Quotient Transformation -/

private noncomputable def primRoot (k₁ : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (k₁ : ℂ))
private noncomputable def prinRoot (k₁ : ℕ) (w : ℂ) : ℂ :=
  Complex.exp ((1 / (k₁ : ℂ)) * Complex.log w)
private lemma primRoot_isPrimitiveRoot {k₁ : ℕ} (hk₁ : 0 < k₁) :
    IsPrimitiveRoot (primRoot k₁) k₁ := Complex.isPrimitiveRoot_exp k₁ hk₁.ne'
private lemma primRoot_pow_eq_one {k₁ : ℕ} (hk₁ : 0 < k₁) : primRoot k₁ ^ k₁ = 1 :=
  (primRoot_isPrimitiveRoot hk₁).pow_eq_one
private lemma primRoot_ne_zero (k₁ : ℕ) : primRoot k₁ ≠ 0 := Complex.exp_ne_zero _
private lemma prinRoot_ne_zero (k₁ : ℕ) (w : ℂ) : prinRoot k₁ w ≠ 0 := Complex.exp_ne_zero _

private lemma primRoot_norm (k₁ : ℕ) : ‖primRoot k₁‖ = 1 := by
  rw [primRoot, show 2 * (Real.pi : ℂ) * Complex.I / (k₁ : ℂ) =
    ((2 * Real.pi / (k₁ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma primRoot_conj (k₁ : ℕ) : starRingEnd ℂ (primRoot k₁) = (primRoot k₁)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, primRoot_norm, one_pow, Complex.ofReal_one]

private lemma exists_fin_primRoot_pow_eq {k₁ : ℕ} (hk₁ : 0 < k₁) {z : ℂ} (hz : z ^ k₁ = 1) :
    ∃ j : Fin k₁, z = primRoot k₁ ^ (j : ℕ) := by
  have : NeZero k₁ := ⟨hk₁.ne'⟩
  obtain ⟨j, hj, hpow⟩ := (primRoot_isPrimitiveRoot hk₁).eq_pow_of_pow_eq_one hz
  exact ⟨⟨j, hj⟩, hpow.symm⟩

private lemma prinRoot_pow {k₁ : ℕ} (hk₁ : 0 < k₁) {w : ℂ} (hw : w ≠ 0) :
    prinRoot k₁ w ^ k₁ = w := by
  have hkC : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
  rw [prinRoot, ← Complex.exp_nat_mul,
    show (k₁ : ℂ) * ((1 / (k₁ : ℂ)) * Complex.log w) = Complex.log w by field_simp [hkC],
    Complex.exp_log hw]

private lemma hasDerivAt_prinRoot {k₁ : ℕ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (prinRoot k₁) ((k₁ : ℂ)⁻¹ * prinRoot k₁ w * w⁻¹) w := by
  convert ((Complex.hasDerivAt_log hw).const_mul (1 / (k₁ : ℂ))).cexp using 1
  · rfl
  · rw [prinRoot]; ring

private lemma log_eq_norm_add_arg (w : ℂ) :
    Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
  rw [← Complex.log_re w, ← Complex.log_im w, Complex.re_add_im]

private noncomputable def slitSector (k₁ : ℕ) : Set ℂ :=
  {u : ℂ | u ∈ Complex.slitPlane ∧ -(Real.pi / k₁) < Complex.arg u ∧ Complex.arg u < Real.pi / k₁}

private lemma isOpen_slitSector (k₁ : ℕ) : IsOpen (slitSector k₁) := by
  rw [isOpen_iff_mem_nhds]
  exact fun u ⟨hus, hlo, hhi⟩ ↦ Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hus)
    ((Complex.continuousAt_arg hus).preimage_mem_nhds (Ioo_mem_nhds hlo hhi))

private lemma ofReal_mul_exp_mul_I_mem_slitPlane {r θ : ℝ} (hr : 0 < r)
    (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.exp_mul_I, Complex.mem_slitPlane_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · exact Or.inr (by nlinarith [Real.sin_neg_of_neg_of_neg_pi_lt hneg hlo])
  · exact Or.inl (by simp [hr])
  · exact Or.inr (by nlinarith [Real.sin_pos_of_pos_of_lt_pi hpos hhi])

private lemma slitSector_polar_pow {k₁ : ℕ} (hk₁ : 0 < k₁) {u : ℂ} (hu : u ∈ slitSector k₁) :
    u ^ k₁ = ((‖u‖ ^ k₁ : ℝ) : ℂ) *
      Complex.exp ((((k₁ : ℝ) * Complex.arg u : ℝ) : ℂ) * Complex.I) ∧
      -Real.pi < (k₁ : ℝ) * Complex.arg u ∧ (k₁ : ℝ) * Complex.arg u < Real.pi := by
  have hkpos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  · rw [show -Real.pi = (k₁ : ℝ) * -(Real.pi / (k₁ : ℝ)) by field_simp [hkpos.ne']]
    exact mul_lt_mul_of_pos_left hu.2.1 hkpos
  · rw [show Real.pi = (k₁ : ℝ) * (Real.pi / (k₁ : ℝ)) by field_simp [hkpos.ne']]
    exact mul_lt_mul_of_pos_left hu.2.2 hkpos

private lemma prinRoot_mem_slitSector {k₁ : ℕ} (hk₁ : 0 < k₁) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) : prinRoot k₁ w ∈ slitSector k₁ := by
  have hkpos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
  have harg_lt : Complex.arg w < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w)
    (Complex.arg_eq_pi_iff.not.mpr fun h ↦ by
      rcases hw with hre | him <;> [linarith [h.1]; exact him h.2])
  have hpr : prinRoot k₁ w = ((Real.exp (Real.log ‖w‖ / (k₁ : ℝ)) : ℝ) : ℂ) *
      Complex.exp (((Complex.arg w / (k₁ : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [prinRoot, log_eq_norm_add_arg, show (1 / (k₁ : ℂ)) * ((Real.log ‖w‖ : ℂ) +
      (Complex.arg w : ℂ) * Complex.I) = ((Real.log ‖w‖ / (k₁ : ℝ) : ℝ) : ℂ) +
        (((Complex.arg w / (k₁ : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.ofReal_exp]
  have hlo : -(Real.pi / (k₁ : ℝ)) < Complex.arg w / (k₁ : ℝ) := by
    rw [← neg_div]; exact div_lt_div_of_pos_right (Complex.neg_pi_lt_arg w) hkpos
  have hhi : Complex.arg w / (k₁ : ℝ) < Real.pi / (k₁ : ℝ) := div_lt_div_of_pos_right harg_lt hkpos
  have hpi_div : Real.pi / (k₁ : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr hk₁)
  have harg : Complex.arg (prinRoot k₁ w) = Complex.arg w / (k₁ : ℝ) := by
    rw [hpr, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos _) ⟨by linarith, by linarith⟩
  exact ⟨hpr ▸ ofReal_mul_exp_mul_I_mem_slitPlane (Real.exp_pos _) (by linarith) (by linarith),
    harg ▸ hlo, harg ▸ hhi⟩

private lemma pow_mem_slitPlane_of_mem_slitSector {k₁ : ℕ} (hk₁ : 0 < k₁) {u : ℂ}
    (hu : u ∈ slitSector k₁) : u ^ k₁ ∈ Complex.slitPlane := by
  obtain ⟨hpow, hlo, hhi⟩ := slitSector_polar_pow hk₁ hu
  exact hpow ▸ ofReal_mul_exp_mul_I_mem_slitPlane
    (pow_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hu.1)) k₁) hlo hhi

private lemma prinRoot_pow_eq_of_mem_slitSector {k₁ : ℕ} (hk₁ : 0 < k₁) {u : ℂ}
    (hu : u ∈ slitSector k₁) : prinRoot k₁ (u ^ k₁) = u := by
  have hune : u ≠ 0 := Complex.slitPlane_ne_zero hu.1
  obtain ⟨hpow, hlo, hhi⟩ := slitSector_polar_pow hk₁ hu
  have harg : Complex.arg (u ^ k₁) = (k₁ : ℝ) * Complex.arg u := by
    rw [hpow, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I (pow_pos (norm_pos_iff.mpr hune) k₁) ⟨hlo, hhi.le⟩
  have hkC : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
  rw [prinRoot, log_eq_norm_add_arg (u ^ k₁), norm_pow, Real.log_pow, harg,
    show (1 / (k₁ : ℂ)) * (((k₁ : ℕ) * Real.log ‖u‖ : ℝ) +
      ((k₁ : ℝ) * Complex.arg u : ℝ) * Complex.I) =
      (Real.log ‖u‖ : ℂ) + (Complex.arg u : ℂ) * Complex.I by push_cast; field_simp [hkC],
    ← log_eq_norm_add_arg u, Complex.exp_log hune]

private lemma branch_differentiableAt (k₁ k₂ : ℕ) (j : Fin k₁) {s : ℂ → ℂ} {s' : ℂ}
    {q : EuclideanSpace ℂ (Fin 2)} (hs : HasDerivAt s s' (q 1)) (hsne : s (q 1) ≠ 0) :
    DifferentiableAt ℂ (fun x : EuclideanSpace ℂ (Fin 2) ↦
      WithLp.toLp 2 ![x 0 * (s (x 1) ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹,
        s (x 1) * primRoot k₁ ^ (j : ℕ)]) q := by
  let g : ℂ → ℂ := fun w ↦ (s w ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹
  let h : ℂ → ℂ := fun w ↦ s w * primRoot k₁ ^ (j : ℕ)
  have hg : DifferentiableAt ℂ g (q 1) :=
    ((hs.differentiableAt.pow k₂).inv (pow_ne_zero k₂ hsne)).mul (differentiableAt_const _)
  have hh : DifferentiableAt ℂ h (q 1) := hs.differentiableAt.mul (differentiableAt_const _)
  rw [show (fun x : EuclideanSpace ℂ (Fin 2) ↦
      WithLp.toLp 2 ![x 0 * (s (x 1) ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹,
        s (x 1) * primRoot k₁ ^ (j : ℕ)]) = fun x ↦ WithLp.toLp 2 ![x 0 * g (x 1), h (x 1)] from
    funext fun x ↦ by dsimp only [g, h]; simp [mul_assoc]]
  exact (hasFDerivAt_skewProd hg.hasDerivAt hh.hasDerivAt).differentiableAt

/-- Complex Jacobian determinant of `quotientBranch k₁ k₂ j` (Eq. `\eqref{eq4}`). -/
theorem det_fderiv_quotientBranch {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) (j : Fin k₁)
    {q : EuclideanSpace ℂ (Fin 2)} (hq : q 1 ∈ Complex.slitPlane) :
    let r : ℂ := Complex.exp ((1 / (k₁ : ℂ)) * Complex.log (q 1))
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k₁ : ℂ))
    LinearMap.det (fderiv ℂ (quotientBranch k₁ k₂ j) q).toLinearMap =
      ((k₁ : ℂ)⁻¹) * r ^ (1 - (k₁ : ℤ) - (k₂ : ℤ)) * ζ ^ ((j : ℤ) * (1 - (k₂ : ℤ))) := by
  intro r ζ
  let g : ℂ → ℂ := fun w ↦ (prinRoot k₁ w ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹
  let h : ℂ → ℂ := fun w ↦ prinRoot k₁ w * primRoot k₁ ^ (j : ℕ)
  have hpr := hasDerivAt_prinRoot (k₁ := k₁) hq
  have hg : DifferentiableAt ℂ g (q 1) :=
    ((hpr.differentiableAt.pow k₂).inv
      (pow_ne_zero k₂ (prinRoot_ne_zero k₁ _))).mul (differentiableAt_const _)
  rw [show quotientBranch k₁ k₂ j = fun x ↦ WithLp.toLp 2 ![x 0 * g (x 1), h (x 1)] from
    funext fun x ↦ by
      rw [quotientBranch_def]; dsimp only [g, h, prinRoot, primRoot]; simp [mul_assoc],
    det_fderiv_skewProd hg.hasDerivAt (hpr.mul_const _)]
  have hq1_pow : q 1 = r ^ k₁ := (prinRoot_pow hk₁ (Complex.slitPlane_ne_zero hq)).symm
  have hr_ne : r ≠ 0 := Complex.exp_ne_zero _; have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  change (r ^ k₂)⁻¹ * ((ζ ^ (j : ℕ)) ^ k₂)⁻¹ * ((k₁ : ℂ)⁻¹ * r * (q 1)⁻¹ * ζ ^ (j : ℕ)) = _
  rw [hq1_pow, ← zpow_natCast r k₁, ← zpow_natCast r k₂, ← zpow_natCast ζ (j : ℕ),
    ← zpow_natCast (ζ ^ ((j : ℕ) : ℤ)) k₂, ← zpow_mul ζ (j : ℕ) k₂,
    ← zpow_neg r (k₁ : ℤ), ← zpow_neg r (k₂ : ℤ), ← zpow_neg ζ ((j : ℕ) * k₂ : ℤ)]
  have h1 : r ^ (-(k₂ : ℤ)) * r * r ^ (-(k₁ : ℤ)) = r ^ (1 - (k₁ : ℤ) - (k₂ : ℤ)) := by
    calc r ^ (-(k₂ : ℤ)) * r * r ^ (-(k₁ : ℤ))
        = r ^ (-(k₂ : ℤ)) * r ^ (1 : ℤ) * r ^ (-(k₁ : ℤ)) := by rw [zpow_one]
      _ = r ^ (-(k₂ : ℤ) + 1 + -(k₁ : ℤ)) := by rw [← zpow_add₀ hr_ne, ← zpow_add₀ hr_ne]
      _ = r ^ (1 - (k₁ : ℤ) - (k₂ : ℤ)) := by congr 1; ring
  have h2 : ζ ^ (-((j : ℕ) * k₂ : ℤ)) * ζ ^ ((j : ℕ) : ℤ) = ζ ^ ((j : ℤ) * (1 - (k₂ : ℤ))) := by
    rw [← zpow_add₀ hζ_ne]; congr 1; ring
  linear_combination (k₁ : ℂ)⁻¹ * ζ ^ ((j : ℤ) * (1 - (k₂ : ℤ))) * h1 +
    (k₁ : ℂ)⁻¹ * (r ^ (-(k₂ : ℤ)) * r * r ^ (-(k₁ : ℤ))) * h2

theorem differentiableOn_quotientBranch (k₁ k₂ : ℕ) (j : Fin k₁) :
    DifferentiableOn ℂ (quotientBranch k₁ k₂ j)
      {q : EuclideanSpace ℂ (Fin 2) | q 1 ∈ Complex.slitPlane} := fun q hq ↦ by
  rw [show quotientBranch k₁ k₂ j = fun x ↦ WithLp.toLp 2 ![x 0 * (prinRoot k₁ (x 1) ^ k₂)⁻¹ *
      ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹, prinRoot k₁ (x 1) * primRoot k₁ ^ (j : ℕ)] from
    funext fun x ↦ quotientBranch_def k₁ k₂ j x]
  exact (branch_differentiableAt k₁ k₂ j (hasDerivAt_prinRoot hq)
    (prinRoot_ne_zero k₁ _)).differentiableWithinAt

private lemma branch_mem_puncturedPolydisc {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) (j : Fin k₁)
    {q : EuclideanSpace ℂ (Fin 2)} (hq : q ∈ quotientModelDomain k₁ k₂) {s : ℂ}
    (hs : s ^ k₁ = q 1) :
    WithLp.toLp 2 ![q 0 * (s ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹,
      s * primRoot k₁ ^ (j : ℕ)] ∈ Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) := by
  rw [mem_quotientModelDomain_iff] at hq
  have hs_ne : s ≠ 0 := fun h0 ↦ hq.2.1.ne' (by rw [← hs, h0, zero_pow hk₁.ne', norm_zero])
  have hs_pow : ‖s‖ ^ k₁ = ‖q 1‖ := by rw [← norm_pow, hs]
  have hn1 : ‖s * primRoot k₁ ^ (j : ℕ)‖ < 1 := by
    rw [norm_mul, norm_pow, primRoot_norm, one_pow, mul_one]
    by_contra hle; push Not at hle; linarith [hs_pow ▸ one_le_pow₀ hle, hq.2.2]
  have hn0 : ‖q 0 * (s ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹‖ < 1 := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, norm_pow, primRoot_norm,
      one_pow, one_pow, inv_one, mul_one]
    have hlt : (‖q 0‖ * (‖s‖ ^ k₂)⁻¹) ^ k₁ < 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm k₂ k₁, pow_mul, hs_pow]
      exact (mul_inv_lt_iff₀ (pow_pos hq.2.1 k₂)).mpr (by simpa using hq.1)
    by_contra hle; push Not at hle; exact not_le.mpr hlt (one_le_pow₀ hle)
  rw [Complex.mem_piLpPuncturedPolydisc_iff]
  refine ⟨fun i ↦ by fin_cases i <;> [exact hn0; exact hn1], fun i hi ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hi]; exact mul_ne_zero hs_ne (pow_ne_zero _ (primRoot_ne_zero k₁))

private lemma quotientModelMap_branch_eq {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) (j : Fin k₁)
    {q : EuclideanSpace ℂ (Fin 2)} (hq1 : q 1 ≠ 0) {s : ℂ} (hs : s ^ k₁ = q 1) :
    quotientModelMap k₁ k₂ (WithLp.toLp 2
      ![q 0 * (s ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹,
        s * primRoot k₁ ^ (j : ℕ)]) = q := by
  have hs_ne : s ≠ 0 := fun h0 ↦ hq1 (by rw [← hs, h0, zero_pow hk₁.ne'])
  have hc0 : quotientModelMap k₁ k₂ (WithLp.toLp 2 ![q 0 * (s ^ k₂)⁻¹ *
      ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹, s * primRoot k₁ ^ (j : ℕ)]) 0 = q 0 := by
    simp only [quotientModelMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    field_simp [pow_ne_zero k₂ hs_ne, pow_ne_zero k₂ (pow_ne_zero _ (primRoot_ne_zero k₁))]
  have hc1 : quotientModelMap k₁ k₂ (WithLp.toLp 2 ![q 0 * (s ^ k₂)⁻¹ *
      ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹, s * primRoot k₁ ^ (j : ℕ)]) 1 = q 1 := by
    simp only [quotientModelMap_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_pow]
    rw [← pow_mul, mul_comm (j : ℕ) k₁, pow_mul, primRoot_pow_eq_one hk₁, one_pow, mul_one, hs]
  ext i; fin_cases i <;> [exact hc0; exact hc1]

private lemma quotientModelDomain_sdiff_slit_null (k₁ k₂ : ℕ) :
    piLpMeasure2 (quotientModelDomain k₁ k₂ \
      (quotientModelDomain k₁ k₂ ∩ {q | q 1 ∈ Complex.slitPlane})) = 0 := by
  have : FiniteDimensional ℝ ℂ := Module.Finite.trans ℂ ℂ
  have him : (volume : Measure ℂ) {w : ℂ | w.im = 0} = 0 := by
    rw [show {w : ℂ | w.im = 0} = (LinearMap.ker Complex.imCLM.toLinearMap : Set ℂ) from by
      ext; simp]
    exact Measure.addHaar_submodule volume _ fun h ↦ by
      have hm : (Complex.I : ℂ) ∈ LinearMap.ker Complex.imCLM.toLinearMap := h ▸ Submodule.mem_top
      simp at hm
  rw [piLpMeasure2_def]; exact measure_mono_null (fun q hq ↦ by
    have hns : q 1 ∉ Complex.slitPlane := fun hs ↦ hq.2 ⟨hq.1, hs⟩
    rw [Complex.mem_slitPlane_iff, not_or, not_not] at hns; exact hns.2)
    (Complex.piLpMeasure_coord_mem_eq_zero (fun _ : Fin 2 ↦ (volume : Measure ℂ)) 1 him)

private lemma puncturedPolydisc_sdiff_preimage_slit_null {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) :
    piLpMeasure2 (Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) \
      (Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) ∩ quotientModelMap k₁ k₂ ⁻¹'
        (quotientModelDomain k₁ k₂ ∩ {q | q 1 ∈ Complex.slitPlane}))) = 0 := by
  have : FiniteDimensional ℝ ℂ := Module.Finite.trans ℂ ℂ
  let rot (m : Fin k₁) : ℂ := Complex.exp (-(Complex.I * Real.pi * (2 * (m : ℂ) + 1) / (k₁ : ℂ)))
  let L (m : Fin k₁) : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ (w * rot m).im, map_add' := fun x y ↦ by simp [add_mul]
      map_smul' := fun r x ↦ by simp [smul_eq_mul, mul_assoc] }
  have hL_null (m : Fin k₁) : (volume : Measure ℂ) (LinearMap.ker (L m) : Set ℂ) = 0 :=
    Measure.addHaar_submodule volume _ fun h ↦ by
      have hm : (Complex.I * (rot m)⁻¹ : ℂ) ∈ LinearMap.ker (L m) := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hm; change ((Complex.I * (rot m)⁻¹) * rot m).im = 0 at hm
      rw [mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one, Complex.I_im] at hm
      exact one_ne_zero hm
  have hsub : Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) \
      (Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) ∩ quotientModelMap k₁ k₂ ⁻¹'
        (quotientModelDomain k₁ k₂ ∩ {q | q 1 ∈ Complex.slitPlane})) ⊆
      ⋃ m : Fin k₁, {p : EuclideanSpace ℂ (Fin 2) | p 1 ∈ (LinearMap.ker (L m) : Set ℂ)} := by
    intro p hp
    have hp1_ne : p 1 ≠ 0 :=
      ((Complex.mem_piLpPuncturedPolydisc_iff {1}).mp hp.1).2 1 (Set.mem_singleton 1)
    have hns : p 1 ^ k₁ ∉ Complex.slitPlane := fun hs ↦
      hp.2 ⟨hp.1, mapsTo_quotientModelMap hk₁ k₂ hp.1, by simpa [quotientModelMap_apply] using hs⟩
    rw [Complex.mem_slitPlane_iff, not_or, not_not] at hns
    have hpow_neg : p 1 ^ k₁ = ((-‖p 1‖ ^ k₁ : ℝ) : ℂ) := by
      have hnorm : ‖p 1 ^ k₁‖ = -(p 1 ^ k₁).re := by
        rw [Complex.norm_def, Complex.normSq_apply, hns.2, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_le_of_ne (not_lt.mp hns.1) fun h0 ↦
            pow_ne_zero k₁ hp1_ne (Complex.ext h0 hns.2))]
      exact Complex.ext (by rw [Complex.ofReal_re, ← norm_pow, hnorm]; ring)
        (by rw [hns.2, Complex.ofReal_im])
    have hexp_eq : Complex.exp ((((k₁ : ℝ) * Complex.arg (p 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      have hpolar : p 1 ^ k₁ = ((‖p 1‖ ^ k₁ : ℝ) : ℂ) *
          Complex.exp ((((k₁ : ℝ) * Complex.arg (p 1) : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (p 1)]
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
      rw [hpow_neg] at hpolar; rw [Complex.exp_pi_mul_I]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero k₁
        (norm_ne_zero_iff.mpr hp1_ne))) (by push_cast at hpolar ⊢; linear_combination -hpolar)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hk_pos : (0 : ℤ) < k₁ := Int.natCast_pos.mpr hk₁
    let r : ℕ := (m % (k₁ : ℤ)).toNat
    have hr_lt : r < k₁ := by
      have := Int.emod_nonneg m hk_pos.ne'; have := Int.emod_lt_of_pos m hk_pos; omega
    refine Set.mem_iUnion.mpr ⟨⟨r, hr_lt⟩, ?_⟩; change (p 1 * rot ⟨r, hr_lt⟩).im = 0
    have hm_real : (k₁ : ℝ) * Complex.arg (p 1) = (2 * (m : ℝ) + 1) * Real.pi := by
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat,
        Complex.im_ofNat] at him; linarith
    let qint : ℤ := m / (k₁ : ℤ)
    have hq : m = qint * k₁ + r := by
      have := Int.ediv_mul_add_emod m (k₁ : ℤ)
      have := Int.toNat_of_nonneg (Int.emod_nonneg m hk_pos.ne'); linarith
    have hkR : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
    have hkC : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
    have hprod_eq : p 1 * rot ⟨r, hr_lt⟩ = (‖p 1‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (p 1)]
      rw [mul_assoc, ← Complex.exp_add, show ((Complex.arg (p 1) : ℂ) * Complex.I +
          -(Complex.I * Real.pi * (2 * ((r : ℕ) : ℂ) + 1) / (k₁ : ℂ))) =
          (qint : ℂ) * (2 * Real.pi * Complex.I) by
        rw [show Complex.arg (p 1) = (2 * (m : ℝ) + 1) * Real.pi / (k₁ : ℝ) by
          field_simp [hkR]; linarith, hq]; push_cast; field_simp [hkC]; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hprod_eq, Complex.ofReal_im]
  rw [piLpMeasure2_def]; exact measure_mono_null hsub (measure_iUnion_null fun m ↦
    Complex.piLpMeasure_coord_mem_eq_zero (fun _ : Fin 2 ↦ (volume : Measure ℂ)) 1 (hL_null m))

private lemma branch_range_eq {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) {q : EuclideanSpace ℂ (Fin 2)}
    (hq1 : q 1 ≠ 0) {u₁ : ℂ} (hu1 : u₁ ^ k₁ = q 1) :
    Set.range (fun j : Fin k₁ ↦ WithLp.toLp 2 ![q 0 * (u₁ ^ k₂)⁻¹ *
        ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹, u₁ * primRoot k₁ ^ (j : ℕ)]) =
      {p : EuclideanSpace ℂ (Fin 2) | quotientModelMap k₁ k₂ p = q} := by
  have hu1_ne : u₁ ≠ 0 := fun h0 ↦ hq1 (by rw [← hu1, h0, zero_pow hk₁.ne'])
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ quotientModelMap_branch_eq hk₁ k₂ j hq1 hu1, fun hpq ↦ ?_⟩
  have hp0 : p 0 * p 1 ^ k₂ = q 0 := by
    simpa [quotientModelMap_apply] using congr_fun (congrArg WithLp.ofLp hpq) 0
  have hp1 : p 1 ^ k₁ = q 1 := by
    simpa [quotientModelMap_apply] using congr_fun (congrArg WithLp.ofLp hpq) 1
  have hdiv : (p 1 / u₁) ^ k₁ = 1 := by rw [div_pow, hp1, hu1, div_self hq1]
  obtain ⟨j, hj⟩ := exists_fin_primRoot_pow_eq hk₁ hdiv
  have hp1_eq : p 1 = u₁ * primRoot k₁ ^ (j : ℕ) := by rw [(div_eq_iff hu1_ne).mp hj, mul_comm]
  have hc0 : q 0 * (u₁ ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹ = p 0 := by
    rw [← hp0, hp1_eq, mul_pow]
    field_simp [pow_ne_zero k₂ hu1_ne, pow_ne_zero k₂ (pow_ne_zero _ (primRoot_ne_zero k₁))]
  refine ⟨j, ?_⟩; ext i; fin_cases i <;> [exact hc0; exact hp1_eq.symm]

private lemma bergmanKernel_quotientModelDomain_slit {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ)
    {p q : EuclideanSpace ℂ (Fin 2)}
    (hp : p ∈ Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)))
    (hq : q ∈ quotientModelDomain k₁ k₂ ∩ {q | q 1 ∈ Complex.slitPlane}) :
    LinearMap.det (fderiv ℂ (quotientModelMap k₁ k₂) p).toLinearMap *
        Complex.bergmanKernel piLpMeasure2 (quotientModelDomain k₁ k₂)
          (quotientModelMap k₁ k₂ p) q =
      ∑ j : Fin k₁,
        Complex.bergmanKernel piLpMeasure2 (Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2))) p
          (quotientBranch k₁ k₂ j q) *
        starRingEnd ℂ (LinearMap.det (fderiv ℂ (quotientBranch k₁ k₂ j) q).toLinearMap) := by
  let U := Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2))
  let V := quotientModelDomain k₁ k₂; let V' := V ∩ {q | q 1 ∈ Complex.slitPlane}
  let φ := quotientModelMap k₁ k₂; let Φ := quotientBranch k₁ k₂
  let U_j (j : Fin k₁) := {x ∈ U | x 1 * (primRoot k₁ ^ (j : ℕ))⁻¹ ∈ slitSector k₁}
  have hU := Complex.isOpen_piLpPuncturedPolydisc ({1} : Set (Fin 2))
  have hV := isOpen_quotientModelDomain k₁ k₂
  have hV' := hV.inter (Complex.isOpen_slitPlane.preimage (PiLp.continuous_apply 2 _ 1))
  have hφd : DifferentiableOn ℂ φ U := (differentiable_quotientModelMap k₁ k₂).differentiableOn
  have hφm : MapsTo φ U V := mapsTo_quotientModelMap hk₁ k₂
  have hU_j (j : Fin k₁) : IsOpen (U_j j) := hU.inter ((isOpen_slitSector k₁).preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).mul continuous_const))
  have hΦ_inv (j : Fin k₁) (x : EuclideanSpace ℂ (Fin 2)) (hx : x ∈ V') : φ (Φ j x) = x :=
    quotientModelMap_branch_eq hk₁ k₂ j (Complex.slitPlane_ne_zero hx.2)
      (prinRoot_pow hk₁ (Complex.slitPlane_ne_zero hx.2))
  have hΦ_maps (j : Fin k₁) : MapsTo (Φ j) V' (U_j j) := fun x hx ↦ by
    refine ⟨branch_mem_puncturedPolydisc hk₁ k₂ j hx.1
      (prinRoot_pow hk₁ (Complex.slitPlane_ne_zero hx.2)), ?_⟩
    change (prinRoot k₁ (x 1) * primRoot k₁ ^ (j : ℕ)) * (primRoot k₁ ^ (j : ℕ))⁻¹ ∈ slitSector k₁
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (primRoot_ne_zero k₁)), mul_one]
    exact prinRoot_mem_slitSector hk₁ hx.2
  have hφ1_pow (j : Fin k₁) (x : EuclideanSpace ℂ (Fin 2)) :
      (φ x) 1 = (x 1 * (primRoot k₁ ^ (j : ℕ))⁻¹) ^ k₁ := by
    simp only [φ, quotientModelMap_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm (j : ℕ) k₁, pow_mul, primRoot_pow_eq_one hk₁,
      one_pow, inv_one, mul_one]
  have hΦ (j : Fin k₁) : Complex.IsBiholomorphicOn (Φ j) V' (U_j j) := by
    refine Complex.IsBiholomorphicOn.of_inv
      ((differentiableOn_quotientBranch k₁ k₂ j).mono fun _ hx ↦ hx.2)
      (hφd.mono fun _ hx ↦ hx.1) (hΦ_maps j) (fun x hx ↦ ⟨hφm hx.1, by
        change (φ x) 1 ∈ Complex.slitPlane
        rw [hφ1_pow j x]; exact pow_mem_slitPlane_of_mem_slitSector hk₁ hx.2⟩)
      (hΦ_inv j) (fun x hx ↦ ?_)
    have hr_eq : prinRoot k₁ ((φ x) 1) = x 1 * (primRoot k₁ ^ (j : ℕ))⁻¹ :=
      (hφ1_pow j x) ▸ prinRoot_pow_eq_of_mem_slitSector hk₁ hx.2
    have hx1 : x 1 ≠ 0 := ((Complex.mem_piLpPuncturedPolydisc_iff {1}).mp hx.1).2 1
      (Set.mem_singleton 1)
    have hζ : primRoot k₁ ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (primRoot_ne_zero k₁)
    have h0 : Φ j (φ x) 0 = x 0 := by
      change (φ x) 0 * (prinRoot k₁ ((φ x) 1) ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹ = x 0
      rw [hr_eq]; simp only [φ, quotientModelMap_apply, Matrix.cons_val_zero]
      rw [mul_pow, inv_pow]; field_simp [pow_ne_zero k₂ hx1, pow_ne_zero k₂ hζ]
    have h1 : Φ j (φ x) 1 = x 1 := by
      change prinRoot k₁ ((φ x) 1) * primRoot k₁ ^ (j : ℕ) = x 1
      rw [hr_eq, mul_assoc, inv_mul_cancel₀ hζ, mul_one]
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hdisj : Pairwise fun i j ↦ Disjoint (U_j i) (U_j j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hx1 : x 1 ≠ 0 := ((Complex.mem_piLpPuncturedPolydisc_iff {1}).mp hxi.1).2 1
        (Set.mem_singleton 1)
      have hp_pow (m : Fin k₁) : (x 1 * (primRoot k₁ ^ (m : ℕ))⁻¹) ^ k₁ = x 1 ^ k₁ := by
        rw [← hφ1_pow m x]; simp [φ, quotientModelMap_apply]
      have heq := (prinRoot_pow_eq_of_mem_slitSector hk₁ hxi.2).symm.trans
        (by rw [hp_pow i, ← hp_pow j, prinRoot_pow_eq_of_mem_slitSector hk₁ hxj.2])
      exact hij (Fin.ext ((primRoot_isPrimitiveRoot hk₁).pow_inj i.isLt j.isLt
        (inv_inj.mp (mul_left_cancel₀ hx1 heq))))
  have hcover : (⋃ j : Fin k₁, U_j j) = U ∩ φ ⁻¹' V' := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨j, hxj⟩ ↦ ⟨hxj.1, hφm hxj.1, ?_⟩, fun ⟨hxU, _, hxV'⟩ ↦ ?_⟩
    · change (φ x) 1 ∈ Complex.slitPlane
      rw [hφ1_pow j x]; exact pow_mem_slitPlane_of_mem_slitSector hk₁ hxj.2
    · have hx1 : x 1 ≠ 0 := ((Complex.mem_piLpPuncturedPolydisc_iff {1}).mp hxU).2 1
        (Set.mem_singleton 1)
      have hpow_slit : x 1 ^ k₁ ∈ Complex.slitPlane := by
        simpa [φ, quotientModelMap_apply] using hxV'
      let r₀ := prinRoot k₁ (x 1 ^ k₁)
      have hdiv : (x 1 / r₀) ^ k₁ = 1 := by
        rw [div_pow, prinRoot_pow hk₁ (pow_ne_zero k₁ hx1), div_self (pow_ne_zero k₁ hx1)]
      obtain ⟨j, hj⟩ := exists_fin_primRoot_pow_eq hk₁ hdiv
      refine ⟨j, hxU, ?_⟩
      rw [show x 1 * (primRoot k₁ ^ (j : ℕ))⁻¹ = r₀ by
        rw [(div_eq_iff (prinRoot_ne_zero k₁ _)).mp hj, mul_comm _ r₀, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ (primRoot_ne_zero k₁)), mul_one]]
      exact prinRoot_mem_slitSector hk₁ hpow_slit
  have hlocal : ∀ q₀ ∈ V, ∃ W : Set (EuclideanSpace ℂ (Fin 2)), IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V ∧
      ∃ ψ : Fin k₁ → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        (∀ j, DifferentiableOn ℂ (ψ j) W) ∧ (∀ j, MapsTo (ψ j) W U) ∧
        (∀ j, ∀ q ∈ W, φ (ψ j q) = q) ∧
        (∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q)) := by
    intro q₀ hq₀
    let W := V ∩ {q | q 1 / q₀ 1 ∈ Complex.slitPlane}
    have hq₀1 : q₀ 1 ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_quotientModelDomain_iff k₁ k₂ q₀).mp hq₀).2.1.ne'
    let s₂ (w : ℂ) := prinRoot k₁ (q₀ 1) * prinRoot k₁ (w / q₀ 1)
    let ψ (j : Fin k₁) (q : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![q 0 * (s₂ (q 1) ^ k₂)⁻¹ * ((primRoot k₁ ^ (j : ℕ)) ^ k₂)⁻¹,
        s₂ (q 1) * primRoot k₁ ^ (j : ℕ)]
    have hs2_pow (q : EuclideanSpace ℂ (Fin 2)) (hqW : q ∈ W) : s₂ (q 1) ^ k₁ = q 1 := by
      dsimp only [s₂]; rw [mul_pow, prinRoot_pow hk₁ hq₀1,
        prinRoot_pow hk₁ (Complex.slitPlane_ne_zero hqW.2), mul_div_cancel₀ _ hq₀1]
    refine ⟨W, hV.inter (Complex.isOpen_slitPlane.preimage
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).div_const (q₀ 1))),
      ⟨hq₀, by simp [div_self hq₀1]⟩, inter_subset_left, ψ, fun j q hqW ↦ ?_,
      fun j q hqW ↦ branch_mem_puncturedPolydisc hk₁ k₂ j hqW.1 (hs2_pow q hqW),
      fun j q hqW ↦ quotientModelMap_branch_eq hk₁ k₂ j
        (norm_ne_zero_iff.mp ((mem_quotientModelDomain_iff k₁ k₂ q).mp hqW.1).2.1.ne')
        (hs2_pow q hqW),
      fun q hqWV ↦ (branch_range_eq hk₁ k₂ (Complex.slitPlane_ne_zero hqWV.2.2)
        (hs2_pow q hqWV.1)).trans (branch_range_eq hk₁ k₂ (Complex.slitPlane_ne_zero hqWV.2.2)
          (prinRoot_pow hk₁ (Complex.slitPlane_ne_zero hqWV.2.2))).symm⟩
    have hs2_deriv : HasDerivAt s₂ (prinRoot k₁ (q₀ 1) * ((k₁ : ℂ)⁻¹ *
        prinRoot k₁ (q 1 / q₀ 1) * (q 1 / q₀ 1)⁻¹ * (1 / q₀ 1))) (q 1) :=
      ((hasDerivAt_prinRoot hqW.2).comp (q 1)
        ((hasDerivAt_id (q 1)).div_const (q₀ 1))).const_mul (prinRoot k₁ (q₀ 1))
    exact (branch_differentiableAt k₁ k₂ j hs2_deriv
      (mul_ne_zero (prinRoot_ne_zero k₁ _) (prinRoot_ne_zero k₁ _))).differentiableWithinAt
  have hhaar : piLpMeasure2.IsAddHaarMeasure := by rw [piLpMeasure2_def]; infer_instance
  exact Complex.bergmanKernel_of_coveringQuotient hU hV hV' inter_subset_left
    (quotientModelDomain_sdiff_slit_null k₁ k₂) hφd hφm
    (puncturedPolydisc_sdiff_preimage_slit_null hk₁ k₂) hU_j hΦ hΦ_inv hdisj hcover hlocal hp hq

/-! ### Explicit Kernel Evaluation (`\label{prop2}` and Unified Model) -/

/-- Nonvanishing of the Bergman kernel denominator on `quotientModelDomain k₁ k₂`. -/
theorem denom_quotientModelDomain_ne_zero (k₁ k₂ : ℕ) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ quotientModelDomain k₁ k₂) (hw : w ∈ quotientModelDomain k₁ k₂) :
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    (t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2 ≠ 0 := by
  intro t; rw [mem_quotientModelDomain_iff] at hz hw
  have ht (j : Fin 2) : ‖t j‖ = ‖z j‖ * ‖w j‖ := by
    change ‖z j * star (w j)‖ = ‖z j‖ * ‖w j‖; rw [norm_mul, norm_star]
  have hdiff1 : t 1 ^ k₂ - t 0 ^ k₁ ≠ 0 := fun heq ↦ by
    have hmul : ‖t 0‖ ^ k₁ < ‖t 1‖ ^ k₂ := by
      rw [ht 0, ht 1, mul_pow, mul_pow]
      exact mul_lt_mul'' hz.1 hw.1 (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    have hnorm := congrArg norm (sub_eq_zero.mp heq); simp only [norm_pow] at hnorm; linarith
  have hdiff2 : 1 - t 1 ≠ 0 := fun heq ↦ by
    have hnorm : ‖t 1‖ < 1 := by
      rw [ht 1]; nlinarith [norm_nonneg (z 1), norm_nonneg (w 1), hz.2.2, hw.2.2]
    have h1 := congrArg norm (sub_eq_zero.mp heq); rw [norm_one] at h1; linarith
  exact mul_ne_zero (pow_ne_zero 2 hdiff1) (pow_ne_zero 2 hdiff2)

/-- Support bounds (`\label{nbeta1}`, lines 468 & 646-649) for the
numerator coefficients of `quotientModelDomain k₁ k₂`. -/
theorem support_bounds_quotientModelDomain {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) {β₀ β₁ : ℤ}
    (h : polyDegCoeff k₁ β₀ *
      polyDegCoeff k₁ ((k₁ : ℤ) * β₁ + β₀ * k₂ + k₁ + k₂ - 1 - 2 * k₁ * k₂) ≠ 0) :
    (0 ≤ β₀ ∧ β₀ ≤ 2 * (k₁ : ℤ) - 2) ∧ (0 ≤ β₁ ∧ β₁ ≤ 2 * (k₂ : ℤ)) := by
  have h0 := left_ne_zero_of_mul h; have h1 := right_ne_zero_of_mul h
  have hβ₀_ge : 0 ≤ β₀ := by_contra fun hlt ↦ h0 (polyDegCoeff_eq_zero_of_lt (not_le.mp hlt))
  have hβ₀_le : β₀ ≤ 2 * (k₁ : ℤ) - 2 :=
    by_contra fun hgt ↦ h0 (polyDegCoeff_eq_zero_of_gt (not_le.mp hgt))
  have hη_ge : 0 ≤ (k₁ : ℤ) * β₁ + β₀ * k₂ + k₁ + k₂ - 1 - 2 * k₁ * k₂ :=
    by_contra fun hlt ↦ h1 (polyDegCoeff_eq_zero_of_lt (not_le.mp hlt))
  have hη_le : (k₁ : ℤ) * β₁ + β₀ * k₂ + k₁ + k₂ - 1 - 2 * k₁ * k₂ ≤ 2 * (k₁ : ℤ) - 2 :=
    by_contra fun hgt ↦ h1 (polyDegCoeff_eq_zero_of_gt (not_le.mp hgt))
  have hk₁_pos : (0 : ℤ) < k₁ := Int.natCast_pos.mpr hk₁
  have hk₂_nn : (0 : ℤ) ≤ k₂ := Int.natCast_nonneg k₂
  have hlo : -(k₁ : ℤ) < (k₁ : ℤ) * β₁ := by nlinarith
  have hhi : (k₁ : ℤ) * β₁ < (k₁ : ℤ) * (2 * (k₂ : ℤ) + 1) := by nlinarith
  exact ⟨⟨hβ₀_ge, hβ₀_le⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma prod_one_sub_mul_primRoot {k₁ : ℕ} (hk₁ : 0 < k₁) (A : ℂ) :
    ∏ j : Fin k₁, (1 - A * primRoot k₁ ^ (j : ℕ)) = 1 - A ^ k₁ := by
  by_cases hA : A = 0; · subst hA; simp [hk₁.ne']
  have hprim := primRoot_isPrimitiveRoot hk₁
  let p : Polynomial ℂ := Polynomial.X ^ k₁ - Polynomial.C 1
  have hcard : Multiset.card p.roots = p.natDegree := by
    rw [show p.roots = Polynomial.nthRoots k₁ (1 : ℂ) from rfl, hprim.card_nthRoots_one]
    exact (Polynomial.natDegree_X_pow_sub_C 1).symm
  have heval := congrArg (Polynomial.eval A⁻¹)
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (Polynomial.monic_X_pow_sub_C 1 hk₁.ne') hcard)
  rw [show p.roots = Polynomial.nthRoots k₁ (1 : ℂ) from rfl, hprim.nthRoots_eq (one_pow k₁),
    Polynomial.eval_multiset_prod, Multiset.map_map] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Function.comp_def, mul_one] at heval
  have hprod_rng : ∏ j ∈ Finset.range k₁, (A⁻¹ - primRoot k₁ ^ j) = A⁻¹ ^ k₁ - 1 := by
    simpa [Finset.prod_eq_multiset_prod] using heval
  have hprod_fin : ∏ j : Fin k₁, (1 - A * primRoot k₁ ^ (j : ℕ)) =
      A ^ k₁ * ∏ j ∈ Finset.range k₁, (A⁻¹ - primRoot k₁ ^ j) := by
    rw [← Fin.prod_univ_eq_prod_range, show A ^ k₁ = ∏ _ : Fin k₁, A by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_sub, mul_inv_cancel₀ hA]
  rw [hprod_fin, hprod_rng, mul_sub, inv_pow, mul_inv_cancel₀ (pow_ne_zero k₁ hA), mul_one]

private lemma prod_one_sub_mul_primRoot_coprime {k₁ k₂ : ℕ} (hk₁ : 0 < k₁)
    (hgcd : Nat.gcd k₁ k₂ = 1) (A : ℂ) :
    ∏ j : Fin k₁, (1 - A * (primRoot k₁ ^ (j : ℕ)) ^ k₂) = 1 - A ^ k₁ := by
  rcases k₁ with _ | n; · omega
  let u : (ZMod (n + 1))ˣ :=
    ZMod.unitOfCoprime k₂ (Nat.coprime_iff_gcd_eq_one.mpr (Nat.gcd_comm (n + 1) k₂ ▸ hgcd))
  have hcongr (x : ZMod (n + 1)) :
      1 - A * (primRoot (n + 1) ^ x.val) ^ k₂ =
        1 - A * primRoot (n + 1) ^ ((u : ZMod (n + 1)) * x).val := by
    have hpow_mod (a b : ℕ) (hab : a % (n + 1) = b % (n + 1)) :
        primRoot (n + 1) ^ a = primRoot (n + 1) ^ b := by
      rw [← Nat.div_add_mod a (n + 1), ← Nat.div_add_mod b (n + 1), pow_add, pow_add, pow_mul,
        pow_mul, primRoot_pow_eq_one (Nat.succ_pos n), one_pow, one_pow, one_mul, one_mul, hab]
    have hmod : (x.val * k₂) % (n + 1) = ((u : ZMod (n + 1)) * x).val % (n + 1) := by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_mul, ZMod.val_natCast,
        Nat.mod_mod_of_dvd _ dvd_rfl]; simp [Nat.mul_mod, mul_comm]
    rw [← pow_mul, hpow_mod _ _ hmod]
  change ∏ j : ZMod (n + 1), (1 - A * (primRoot (n + 1) ^ j.val) ^ k₂) = _
  rw [Fintype.prod_congr _ _ hcongr, Fintype.prod_bijective _ u.mulLeft_bijective _
    (fun y : ZMod (n + 1) ↦ 1 - A * primRoot (n + 1) ^ y.val) (fun _ ↦ rfl)]
  exact prod_one_sub_mul_primRoot (Nat.succ_pos n) A

private lemma prod_one_sub_mul_primRoot_inv {k₁ : ℕ} (hk₁ : 0 < k₁) (B : ℂ) :
    ∏ j : Fin k₁, (1 - B * (primRoot k₁ ^ (j : ℕ))⁻¹) = 1 - B ^ k₁ := by
  rcases k₁ with _ | n; · omega
  have hcongr (x : ZMod (n + 1)) :
      1 - B * (primRoot (n + 1) ^ x.val)⁻¹ = 1 - B * primRoot (n + 1) ^ (-x).val := by
    obtain ⟨q, hq⟩ : (n + 1) ∣ ((-x).val + x.val) := by rw [← ZMod.natCast_eq_zero_iff]; simp
    have hmul : primRoot (n + 1) ^ (-x).val * primRoot (n + 1) ^ x.val = 1 := by
      rw [← pow_add, hq, pow_mul, primRoot_pow_eq_one (Nat.succ_pos n), one_pow]
    rw [eq_inv_of_mul_eq_one_left hmul]
  change ∏ j : ZMod (n + 1), (1 - B * (primRoot (n + 1) ^ j.val)⁻¹) = _
  rw [Fintype.prod_congr _ _ hcongr, Fintype.prod_bijective Neg.neg neg_involutive.bijective _
    (fun y : ZMod (n + 1) ↦ 1 - B * primRoot (n + 1) ^ y.val) (fun _ ↦ rfl)]
  exact prod_one_sub_mul_primRoot (Nat.succ_pos n) B

private lemma sum_primRoot_zpow_pow {k₁ : ℕ} (hk₁ : 0 < k₁) (m : ℤ) :
    ∑ j : Fin k₁, (primRoot k₁ ^ m) ^ (j : ℕ) = if (k₁ : ℤ) ∣ m then (k₁ : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range]; split_ifs with hdvd
  · rw [(primRoot_isPrimitiveRoot hk₁).zpow_eq_one_iff_dvd m |>.mpr hdvd]; simp
  · have hne : primRoot k₁ ^ m ≠ 1 :=
      fun h1 ↦ hdvd ((primRoot_isPrimitiveRoot hk₁).zpow_eq_one_iff_dvd m |>.mp h1)
    have hpow : (primRoot k₁ ^ m) ^ k₁ = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        primRoot_pow_eq_one hk₁, one_zpow]
    have hmul : (∑ j ∈ Finset.range k₁, (primRoot k₁ ^ m) ^ j) * (1 - primRoot k₁ ^ m) = 0 := by
      rw [geom_sum_mul_neg, hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne.symm)

private lemma sigma_spec {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ β₀ α₁ : ℕ) (hβ₀ : β₀ < 2 * k₁ - 1)
    (hα₁ : α₁ < 2 * k₁ - 1)
    (hdvd : (k₁ : ℤ) ∣ ((k₂ : ℤ) * (β₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1)) :
    let σ : ℤ := ((α₁ : ℤ) - (k₂ : ℤ) * (β₀ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1 +
      2 * (k₁ : ℤ) * (k₂ : ℤ)) / (k₁ : ℤ)
    0 ≤ σ ∧ σ < 2 * (k₂ : ℤ) + 1 ∧
      (k₁ : ℤ) * (σ.toNat : ℤ) + (β₀ : ℤ) * (k₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ) - 1 -
        2 * (k₁ : ℤ) * (k₂ : ℤ) = (α₁ : ℤ) := by
  intro σ
  have hk₁_pos : (0 : ℤ) < k₁ := Int.natCast_pos.mpr hk₁
  have hk₂_nn : (0 : ℤ) ≤ k₂ := Int.natCast_nonneg k₂
  have hm_dvd : (k₁ : ℤ) ∣ ((α₁ : ℤ) - (k₂ : ℤ) * (β₀ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1 +
      2 * (k₁ : ℤ) * (k₂ : ℤ)) := by
    rw [show (α₁ : ℤ) - (k₂ : ℤ) * (β₀ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1 + 2 * (k₁ : ℤ) * (k₂ : ℤ) =
        -((k₂ : ℤ) * (β₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1) + (k₁ : ℤ) * (2 * (k₂ : ℤ) - 1) by ring]
    exact dvd_add (dvd_neg.mpr hdvd) (dvd_mul_right _ _)
  have hmul := Int.mul_ediv_cancel' hm_dvd
  have hβ₀_le : (β₀ : ℤ) ≤ 2 * (k₁ : ℤ) - 2 := by omega
  have hα₁_le : (α₁ : ℤ) ≤ 2 * (k₁ : ℤ) - 2 := by omega
  have hlo : -(k₁ : ℤ) < (k₁ : ℤ) * σ := by nlinarith
  have hnonneg : 0 ≤ σ := by nlinarith
  have hhi : (k₁ : ℤ) * σ < (k₁ : ℤ) * (2 * (k₂ : ℤ) + 1) := by nlinarith
  exact ⟨hnonneg, by nlinarith, by rw [Int.toNat_of_nonneg hnonneg]; linarith⟩

private lemma quotientModelDomain_kernel_sum_bij {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ)
    (β₀ : ℕ) (hβ₀ : β₀ < 2 * k₁ - 1) (t₀ t₁ : ℂ) :
    ∑ α₁ ∈ Finset.range (2 * k₁ - 1),
      (if (k₁ : ℤ) ∣ ((k₂ : ℤ) * (β₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1) then
        (polyDegCoeff k₁ α₁ : ℂ) * t₀ ^ β₀ *
          t₁ ^ (((((α₁ : ℤ) - (k₂ : ℤ) * (β₀ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1 +
            2 * (k₁ : ℤ) * (k₂ : ℤ)) / (k₁ : ℤ))).toNat)
      else 0) =
    ∑ β₁ ∈ Finset.range (2 * k₂ + 1),
      (polyDegCoeff k₁ ((k₁ : ℤ) * (β₁ : ℤ) + (β₀ : ℤ) * (k₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ) -
        1 - 2 * (k₁ : ℤ) * (k₂ : ℤ)) : ℂ) * (t₀ ^ β₀ * t₁ ^ β₁) := by
  let η (β₁ : ℕ) : ℤ :=
    (k₁ : ℤ) * (β₁ : ℤ) + (β₀ : ℤ) * (k₂ : ℤ) + (k₁ : ℤ) + (k₂ : ℤ) - 1 - 2 * (k₁ : ℤ) * (k₂ : ℤ)
  let σ (α₁ : ℕ) : ℤ :=
    ((α₁ : ℤ) - (k₂ : ℤ) * (β₀ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1 + 2 * (k₁ : ℤ) * (k₂ : ℤ)) / (k₁ : ℤ)
  let s₁ : Finset ℕ := (Finset.range (2 * k₁ - 1)).filter
    (fun α₁ ↦ (k₁ : ℤ) ∣ ((k₂ : ℤ) * (β₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1))
  let s₂ : Finset ℕ := (Finset.range (2 * k₂ + 1)).filter
    (fun β₁ ↦ 0 ≤ η β₁ ∧ η β₁ ≤ 2 * (k₁ : ℤ) - 2)
  have hs₁ : ∑ α₁ ∈ Finset.range (2 * k₁ - 1),
      (if (k₁ : ℤ) ∣ ((k₂ : ℤ) * (β₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1) then
        (polyDegCoeff k₁ α₁ : ℂ) * t₀ ^ β₀ * t₁ ^ (σ α₁).toNat else 0) =
      ∑ α₁ ∈ s₁, (polyDegCoeff k₁ α₁ : ℂ) * t₀ ^ β₀ * t₁ ^ (σ α₁).toNat :=
    (Finset.sum_filter _ _).symm
  have hs₂ : ∑ β₁ ∈ Finset.range (2 * k₂ + 1),
      (polyDegCoeff k₁ (η β₁) : ℂ) * (t₀ ^ β₀ * t₁ ^ β₁) =
      ∑ β₁ ∈ s₂, (polyDegCoeff k₁ (η β₁) : ℂ) * (t₀ ^ β₀ * t₁ ^ β₁) := by
    symm; refine Finset.sum_filter_of_ne fun β₁ _ hne ↦ by_contra fun hbad ↦ hne ?_
    rcases not_and_or.mp hbad with hlt | hgt
    · rw [polyDegCoeff_eq_zero_of_lt (not_le.mp hlt)]; simp
    · rw [polyDegCoeff_eq_zero_of_gt (not_le.mp hgt)]; simp
  rw [hs₁, hs₂]; have hk₁_pos : (0 : ℤ) < k₁ := Int.natCast_pos.mpr hk₁
  refine Finset.sum_nbij' (fun α₁ ↦ (σ α₁).toNat) (fun β₁ ↦ (η β₁).toNat) ?_ ?_ ?_ ?_ ?_
  · intro α₁ hα₁; simp only [Finset.mem_filter, Finset.mem_range, s₁, s₂] at hα₁ ⊢
    obtain ⟨h0, hlt, hη⟩ := sigma_spec hk₁ k₂ β₀ α₁ hβ₀ hα₁.1 hα₁.2
    refine ⟨(Int.toNat_lt h0).mpr hlt, ?_, ?_⟩ <;> [dsimp only [η, σ]; dsimp only [η, σ]] <;>
      [rw [hη]; rw [hη]] <;> omega
  · intro β₁ hβ₁; simp only [Finset.mem_filter, Finset.mem_range, s₁, s₂] at hβ₁ ⊢
    refine ⟨by have := hβ₁.2.1; have := hβ₁.2.2; omega, ?_⟩
    rw [show (k₂ : ℤ) * (β₀ : ℤ) - ((η β₁).toNat : ℤ) + (k₂ : ℤ) - 1 =
        (k₁ : ℤ) * (2 * (k₂ : ℤ) - 1 - (β₁ : ℤ)) by
      rw [Int.toNat_of_nonneg hβ₁.2.1]; dsimp only [η]; ring]
    exact dvd_mul_right _ _
  · intro α₁ hα₁; simp only [Finset.mem_filter, Finset.mem_range, s₁] at hα₁
    obtain ⟨_, _, hη⟩ := sigma_spec hk₁ k₂ β₀ α₁ hβ₀ hα₁.1 hα₁.2
    dsimp only [η, σ]; rw [hη]; exact Int.toNat_natCast α₁
  · intro β₁ hβ₁; simp only [Finset.mem_filter, Finset.mem_range, s₂] at hβ₁
    have hσ_eq : σ (η β₁).toNat = (β₁ : ℤ) := by
      dsimp only [σ]; rw [Int.toNat_of_nonneg hβ₁.2.1, show η β₁ - (k₂ : ℤ) * (β₀ : ℤ) -
        (k₁ : ℤ) - (k₂ : ℤ) + 1 + 2 * (k₁ : ℤ) * (k₂ : ℤ) = (β₁ : ℤ) * (k₁ : ℤ) by
        dsimp only [η]; ring, Int.mul_ediv_cancel _ hk₁_pos.ne']
    change (σ (η β₁).toNat).toNat = β₁; rw [hσ_eq]; exact Int.toNat_natCast β₁
  · intro α₁ hα₁; simp only [Finset.mem_filter, Finset.mem_range, s₁] at hα₁
    obtain ⟨_, _, hη⟩ := sigma_spec hk₁ k₂ β₀ α₁ hβ₀ hα₁.1 hα₁.2
    have hη' : η (σ α₁).toNat = (α₁ : ℤ) := by dsimp only [η, σ]; exact hη
    rw [hη']; ring

private lemma bergmanKernel_quotientModelDomain_of_slit {k₁ k₂ : ℕ} (hk₁ : 0 < k₁)
    (hgcd : Nat.gcd k₁ k₂ = 1) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ quotientModelDomain k₁ k₂)
    (hw : w ∈ quotientModelDomain k₁ k₂ ∩ {q | q 1 ∈ Complex.slitPlane}) :
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    Complex.bergmanKernel piLpMeasure2 (quotientModelDomain k₁ k₂) z w =
      (∑ β₀ ∈ Finset.range (2 * k₁ - 1), ∑ β₁ ∈ Finset.range (2 * k₂ + 1), ((polyDegCoeff k₁ β₀ *
        polyDegCoeff k₁ ((k₁ : ℤ) * β₁ + β₀ * k₂ + k₁ + k₂ - 1 - 2 * k₁ * k₂) : ℤ) : ℂ) *
        (t 0 ^ β₀ * t 1 ^ β₁)) /
        ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) * (t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2) := by
  intro t
  have hz1_ne : z 1 ≠ 0 := norm_ne_zero_iff.mp ((mem_quotientModelDomain_iff k₁ k₂ z).mp hz).2.1.ne'
  let p : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![z 0 * (prinRoot k₁ (z 1) ^ k₂)⁻¹ * ((primRoot k₁ ^ 0) ^ k₂)⁻¹,
      prinRoot k₁ (z 1) * primRoot k₁ ^ 0]
  have hpU : p ∈ Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) :=
    branch_mem_puncturedPolydisc hk₁ k₂ ⟨0, hk₁⟩ hz (prinRoot_pow hk₁ hz1_ne)
  have hp_eq : quotientModelMap k₁ k₂ p = z :=
    quotientModelMap_branch_eq hk₁ k₂ ⟨0, hk₁⟩ hz1_ne (prinRoot_pow hk₁ hz1_ne)
  rw [← hp_eq]
  have hbell := bergmanKernel_quotientModelDomain_slit hk₁ k₂ hpU hw
  have hp_mem := (Complex.mem_piLpPuncturedPolydisc_iff {1}).mp hpU
  have hp1_ne : p 1 ≠ 0 := hp_mem.2 1 (Set.mem_singleton 1)
  have hkC : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdetφ := det_fderiv_quotientModelMap hk₁ k₂ p
  have hdetφ_ne : LinearMap.det (fderiv ℂ (quotientModelMap k₁ k₂) p).toLinearMap ≠ 0 :=
    hdetφ ▸ mul_ne_zero hkC (pow_ne_zero _ hp1_ne)
  let r₂q := prinRoot k₁ (w 1); let r := starRingEnd ℂ r₂q; let ζ := primRoot k₁
  have hw1_ne : w 1 ≠ 0 := Complex.slitPlane_ne_zero hw.2
  have hr₂_pow : r₂q ^ k₁ = w 1 := prinRoot_pow hk₁ hw1_ne
  have hr_pow : r ^ k₁ = starRingEnd ℂ (w 1) := by rw [← map_pow, hr₂_pow]
  have hr_ne : r ≠ 0 := star_ne_zero.mpr (prinRoot_ne_zero k₁ (w 1))
  let A : ℂ := p 0 * starRingEnd ℂ (w 0) * (r ^ k₂)⁻¹; let B : ℂ := p 1 * r
  have hB_ne : B ≠ 0 := mul_ne_zero hp1_ne hr_ne
  have hB_pow : B ^ k₁ = t 1 := by
    dsimp only [B, t]; rw [← hp_eq, mul_pow, hr_pow, quotientModelMap_apply]; simp
  have hAB_rel : A * B ^ k₂ = t 0 := by
    dsimp only [A, B, t]; rw [← hp_eq, mul_pow, quotientModelMap_apply]
    simp only [Matrix.cons_val_zero]; field_simp [pow_ne_zero k₂ hr_ne]
  have hr_norm : ‖r‖ ^ k₁ = ‖w 1‖ := by rw [← norm_pow, hr_pow, Complex.norm_conj]
  have hwV := (mem_quotientModelDomain_iff k₁ k₂ w).mp hw.1
  have hB_norm : ‖B‖ < 1 := by
    have hr_lt : ‖r‖ < 1 := by_contra fun hle ↦ by
      push Not at hle; linarith [hr_norm ▸ one_le_pow₀ hle, hwV.2.2]
    rw [norm_mul]; nlinarith [hp_mem.1 1, norm_nonneg (p 1), norm_nonneg r]
  have hA_norm : ‖A‖ < 1 := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_conj, norm_pow]
    have hq_lt : ‖w 0‖ * (‖r‖ ^ k₂)⁻¹ < 1 := by_contra fun hle ↦ by
      push Not at hle
      have hpow : (‖w 0‖ * (‖r‖ ^ k₂)⁻¹) ^ k₁ < 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm k₂ k₁, pow_mul, hr_norm]
        exact (mul_inv_lt_iff₀ (pow_pos hwV.2.1 k₂)).mpr (by simpa using hwV.1)
      exact not_le.mpr hpow (one_le_pow₀ hle)
    nlinarith [hp_mem.1 0, norm_nonneg (p 0), norm_nonneg (w 0),
      inv_nonneg.mpr (pow_nonneg (norm_nonneg r) k₂)]
  have hne1 {u : ℂ} (hu : ‖u‖ < 1) : u ≠ 1 := fun h ↦ by linarith [h ▸ norm_one (α := ℂ)]
  have hζ_norm : ‖ζ‖ = 1 := primRoot_norm k₁
  have hA_ne1 (j : Fin k₁) := hne1 (u := A * (ζ ^ (j : ℕ)) ^ k₂)
    (by simpa [norm_mul, norm_pow, hζ_norm] using hA_norm)
  have hB_ne1 (j : Fin k₁) := hne1 (u := B * (ζ ^ (j : ℕ))⁻¹)
    (by simpa [norm_mul, norm_inv, norm_pow, hζ_norm] using hB_norm)
  have hAk_ne1 : 1 - A ^ k₁ ≠ 0 := by
    rw [← prod_one_sub_mul_primRoot_coprime hk₁ hgcd A]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hA_ne1 j).symm
  have hBk_ne1 : 1 - B ^ k₁ ≠ 0 := by
    rw [← prod_one_sub_mul_primRoot_inv hk₁ B]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hB_ne1 j).symm
  have hterm (j : Fin k₁) :
      Complex.bergmanKernel piLpMeasure2 (Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2))) p
        (quotientBranch k₁ k₂ j w) *
      starRingEnd ℂ (LinearMap.det (fderiv ℂ (quotientBranch k₁ k₂ j) w).toLinearMap) =
      ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ))⁻¹ * r ^ (1 - (k₁ : ℤ) - (k₂ : ℤ)) *
        (ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1)) /
          ((1 - A * (ζ ^ (j : ℕ)) ^ k₂) ^ 2 * (1 - B * (ζ ^ (j : ℕ))⁻¹) ^ 2)) := by
    have hΦw : quotientBranch k₁ k₂ j w ∈ Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) := by
      rw [quotientBranch_def]; exact branch_mem_puncturedPolydisc hk₁ k₂ j hw.1 hr₂_pow
    rw [piLpMeasure2_def, Complex.bergmanKernel_piLpPuncturedPolydisc {1} hpU hΦw,
      Fin.prod_univ_two]
    have hc0 : p 0 * starRingEnd ℂ (quotientBranch k₁ k₂ j w 0) = A * (ζ ^ (j : ℕ)) ^ k₂ := by
      simp only [quotientBranch_apply, Matrix.cons_val_zero, map_mul, map_inv₀, map_pow]
      change p 0 * (starRingEnd ℂ (w 0) * (r ^ k₂)⁻¹ * ((starRingEnd ℂ ζ ^ (j : ℕ)) ^ k₂)⁻¹) = _
      rw [primRoot_conj, inv_pow, inv_pow, inv_inv]; dsimp only [A]; ring
    have hc1 : p 1 * starRingEnd ℂ (quotientBranch k₁ k₂ j w 1) = B * (ζ ^ (j : ℕ))⁻¹ := by
      simp only [quotientBranch_apply, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_pow]
      change p 1 * (r * starRingEnd ℂ ζ ^ (j : ℕ)) = _; rw [primRoot_conj, inv_pow]
      dsimp only [B]; ring
    have hconj_det : starRingEnd ℂ ((k₁ : ℂ)⁻¹ * prinRoot k₁ (w 1) ^ (1 - (k₁ : ℤ) - (k₂ : ℤ)) *
          primRoot k₁ ^ ((j : ℤ) * (1 - (k₂ : ℤ)))) =
        (k₁ : ℂ)⁻¹ * r ^ (1 - (k₁ : ℤ) - (k₂ : ℤ)) * ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1)) := by
      simp only [map_mul, map_inv₀, map_natCast, map_zpow₀]
      rw [show (starRingEnd ℂ (primRoot k₁)) ^ ((j : ℤ) * (1 - (k₂ : ℤ))) =
        ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1)) by
        rw [primRoot_conj, inv_zpow, ← zpow_neg]; congr 1; ring]
    rw [hc0, hc1, det_fderiv_quotientBranch hk₁ k₂ j hw.2]
    change _ * _ * starRingEnd ℂ ((k₁ : ℂ)⁻¹ * prinRoot k₁ (w 1) ^ _ * primRoot k₁ ^ _) = _
    rw [hconj_det]
    field_simp [hpi_ne, hkC, sub_ne_zero.mpr (hA_ne1 j).symm, sub_ne_zero.mpr (hB_ne1 j).symm]
  simp_rw [hterm] at hbell; rw [← Finset.mul_sum] at hbell
  have hker_eq : Complex.bergmanKernel piLpMeasure2 (quotientModelDomain k₁ k₂)
      (quotientModelMap k₁ k₂ p) w =
      ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) ^ 2)⁻¹ * B ^ (-(k₁ + k₂ - 1 : ℤ)) *
        ∑ j : Fin k₁, ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1)) /
          ((1 - A * (ζ ^ (j : ℕ)) ^ k₂) ^ 2 * (1 - B * (ζ ^ (j : ℕ))⁻¹) ^ 2) := by
    have hr1 : r ^ (1 - (k₁ : ℤ) - (k₂ : ℤ)) = (r ^ (k₁ + k₂ - 1))⁻¹ := by
      rw [show 1 - (k₁ : ℤ) - (k₂ : ℤ) = -((k₁ + k₂ - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hB1 : (B ^ (k₁ + k₂ - 1))⁻¹ = B ^ (-(k₁ + k₂ - 1 : ℤ)) := by
      rw [← zpow_natCast, ← zpow_neg]; congr 1; omega
    have hpref : (LinearMap.det (fderiv ℂ (quotientModelMap k₁ k₂) p).toLinearMap)⁻¹ *
        (((Real.pi : ℂ) ^ 2 * (k₁ : ℂ))⁻¹ * r ^ (1 - (k₁ : ℤ) - (k₂ : ℤ))) =
        ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) ^ 2)⁻¹ * B ^ (-(k₁ + k₂ - 1 : ℤ)) := by
      rw [hdetφ, show p 1 = B * r⁻¹ by dsimp only [B]; field_simp [hr_ne],
        mul_pow, inv_pow, hr1, ← hB1]
      field_simp [hkC, hpi_ne, pow_ne_zero _ hB_ne, pow_ne_zero _ hr_ne]
    have hsolve := congrArg
      ((LinearMap.det (fderiv ℂ (quotientModelMap k₁ k₂) p).toLinearMap)⁻¹ * ·) hbell
    rwa [← mul_assoc, inv_mul_cancel₀ hdetφ_ne, one_mul, ← mul_assoc, hpref] at hsolve
  let term (α₀ α₁ : ℕ) : ℂ :=
    if (k₁ : ℤ) ∣ ((k₂ : ℤ) * (α₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1) then
      (polyDegCoeff k₁ α₀ : ℂ) * (polyDegCoeff k₁ α₁ : ℂ) * A ^ α₀ * B ^ α₁ else 0
  let S : ℂ := ∑ α₀ ∈ Finset.range (2 * k₁ - 1), ∑ α₁ ∈ Finset.range (2 * k₁ - 1), term α₀ α₁
  have hsum_rewr : ∑ j : Fin k₁, ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1)) /
        ((1 - A * (ζ ^ (j : ℕ)) ^ k₂) ^ 2 * (1 - B * (ζ ^ (j : ℕ))⁻¹) ^ 2) =
      (∑ j : Fin k₁, ((1 - A ^ k₁) / (1 - A * (ζ ^ (j : ℕ)) ^ k₂)) ^ 2 *
          ((1 - B ^ k₁) / (1 - B * (ζ ^ (j : ℕ))⁻¹)) ^ 2 * ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1))) /
        ((1 - A ^ k₁) ^ 2 * (1 - B ^ k₁) ^ 2) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [sub_ne_zero.mpr (hA_ne1 j).symm, sub_ne_zero.mpr (hB_ne1 j).symm, hAk_ne1, hBk_ne1]
  have hnum_exp : ∑ j : Fin k₁, ((1 - A ^ k₁) / (1 - A * (ζ ^ (j : ℕ)) ^ k₂)) ^ 2 *
        ((1 - B ^ k₁) / (1 - B * (ζ ^ (j : ℕ))⁻¹)) ^ 2 * ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1)) =
      (k₁ : ℂ) * S := by
    have hexp_j (j : Fin k₁) :
        ((1 - A ^ k₁) / (1 - A * (ζ ^ (j : ℕ)) ^ k₂)) ^ 2 *
          ((1 - B ^ k₁) / (1 - B * (ζ ^ (j : ℕ))⁻¹)) ^ 2 * ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1)) =
        ∑ α₀ ∈ Finset.range (2 * k₁ - 1), ∑ α₁ ∈ Finset.range (2 * k₁ - 1),
          (polyDegCoeff k₁ α₀ : ℂ) * (polyDegCoeff k₁ α₁ : ℂ) * A ^ α₀ * B ^ α₁ *
            (ζ ^ ((k₂ : ℤ) * (α₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1)) ^ (j : ℕ) := by
      have h1 := lemma1_event k₁ hk₁ (hA_ne1 j); have h2 := lemma1_event k₁ hk₁ (hB_ne1 j)
      rw [show (A * (ζ ^ (j : ℕ)) ^ k₂) ^ k₁ = A ^ k₁ by
        rw [mul_pow, ← pow_mul, ← pow_mul, show (j : ℕ) * (k₂ * k₁) = k₁ * ((j : ℕ) * k₂) by ring,
          pow_mul, primRoot_pow_eq_one hk₁, one_pow, mul_one]] at h1
      rw [show (B * (ζ ^ (j : ℕ))⁻¹) ^ k₁ = B ^ k₁ by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm (j : ℕ) k₁, pow_mul,
          primRoot_pow_eq_one hk₁, one_pow, inv_one, mul_one]] at h2
      rw [h1, h2, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      have hζ_comb : ((ζ ^ (j : ℕ)) ^ k₂) ^ α₀ * ((ζ ^ (j : ℕ))⁻¹) ^ α₁ *
          ζ ^ ((j : ℤ) * ((k₂ : ℤ) - 1)) =
          (ζ ^ ((k₂ : ℤ) * (α₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1)) ^ (j : ℕ) := by
        have hζ_ne := primRoot_ne_zero k₁
        rw [← zpow_natCast ζ (j : ℕ), ← zpow_natCast _ k₂, ← zpow_natCast _ α₀,
          ← zpow_natCast _ α₁, ← zpow_natCast (ζ ^ _), ← zpow_mul, ← zpow_mul, inv_zpow,
          ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hζ_ne, ← zpow_add₀ hζ_ne]
        congr 1; ring
      rw [mul_pow, mul_pow, inv_pow]
      linear_combination (polyDegCoeff k₁ α₀ : ℂ) * A ^ α₀ * (polyDegCoeff k₁ α₁ : ℂ) * B ^ α₁ *
        hζ_comb
    simp_rw [hexp_j]; rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ)]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    rw [← Finset.mul_sum, sum_primRoot_zpow_pow hk₁]; dsimp only [term]; split_ifs <;> ring
  have hden_rewr : (1 - A ^ k₁) ^ 2 * (1 - B ^ k₁) ^ 2 =
      ((t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2) * B ^ (-(2 * k₁ * k₂ : ℤ)) := by
    have ht1_ne : t 1 ≠ 0 := hB_pow ▸ pow_ne_zero k₁ hB_ne
    have ht1k_ne : t 1 ^ k₂ ≠ 0 := pow_ne_zero k₂ ht1_ne
    have hAk_eq : A ^ k₁ = t 0 ^ k₁ * (t 1 ^ k₂)⁻¹ := (eq_mul_inv_iff_mul_eq₀ ht1k_ne).mpr (by
      rw [← hB_pow, ← pow_mul, mul_comm k₁ k₂, pow_mul, ← mul_pow, hAB_rel])
    have hB_pow2 : B ^ (-(2 * k₁ * k₂ : ℤ)) = (t 1 ^ (2 * k₂))⁻¹ := by
      rw [zpow_neg, show (2 * (k₁ : ℤ) * (k₂ : ℤ)) = ((k₁ * (2 * k₂) : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast, pow_mul, hB_pow]
    rw [hAk_eq, hB_pow, hB_pow2]; field_simp [ht1k_ne, ht1_ne]; rw [← pow_mul, mul_comm k₂ 2]; ring
  rw [hsum_rewr, hnum_exp, hden_rewr] at hker_eq; rw [hker_eq]
  have hden_ne : (t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2 ≠ 0 :=
    denom_quotientModelDomain_ne_zero k₁ k₂ (hp_eq ▸ hz) hw.1
  have hB_shift : B ^ (-(k₁ + k₂ - 1 : ℤ)) / B ^ (-(2 * k₁ * k₂ : ℤ)) =
      B ^ (2 * (k₁ : ℤ) * (k₂ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1) := by
    rw [← zpow_sub₀ hB_ne]; congr 1; omega
  have hpref_simp : ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) ^ 2)⁻¹ * B ^ (-(k₁ + k₂ - 1 : ℤ)) *
      ((k₁ : ℂ) * S / (((t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2) * B ^ (-(2 * k₁ * k₂ : ℤ)))) =
      (∑ α₀ ∈ Finset.range (2 * k₁ - 1), ∑ α₁ ∈ Finset.range (2 * k₁ - 1),
        term α₀ α₁ * B ^ (2 * (k₁ : ℤ) * (k₂ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1)) /
        ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) * (t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2) := by
    have hsplit : ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) ^ 2)⁻¹ * B ^ (-(k₁ + k₂ - 1 : ℤ)) *
        ((k₁ : ℂ) * S /
          (((t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2) * B ^ (-(2 * k₁ * k₂ : ℤ)))) =
        (S * (B ^ (-(k₁ + k₂ - 1 : ℤ)) / B ^ (-(2 * k₁ * k₂ : ℤ)))) /
          ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) * (t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2) := by
      field_simp [hpi_ne, hkC, hden_ne, zpow_ne_zero _ hB_ne]
    rw [hsplit, hB_shift]; congr 1; dsimp only [S]; simp only [Finset.sum_mul]
  rw [hpref_simp]; congr 1; refine Finset.sum_congr rfl fun β₀ hβ₀ ↦ ?_
  have hterm_eq (α₁ : ℕ) (hα₁ : α₁ ∈ Finset.range (2 * k₁ - 1)) :
      term β₀ α₁ * B ^ (2 * (k₁ : ℤ) * (k₂ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1) =
      (polyDegCoeff k₁ β₀ : ℂ) *
        (if (k₁ : ℤ) ∣ ((k₂ : ℤ) * (β₀ : ℤ) - (α₁ : ℤ) + (k₂ : ℤ) - 1) then
          (polyDegCoeff k₁ α₁ : ℂ) * t 0 ^ β₀ *
            t 1 ^ (((((α₁ : ℤ) - (k₂ : ℤ) * (β₀ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1 +
              2 * (k₁ : ℤ) * (k₂ : ℤ)) / (k₁ : ℤ))).toNat)
        else 0) := by
    dsimp only [term]; split_ifs with hdvd
    · have hA_eq : A = t 0 * B ^ (-(k₂ : ℤ)) := by
        rw [← hAB_rel, mul_assoc, ← zpow_natCast B k₂, zpow_neg,
          mul_inv_cancel₀ (zpow_ne_zero _ hB_ne), mul_one]
      obtain ⟨_, _, hη⟩ := sigma_spec hk₁ k₂ β₀ α₁
        (Finset.mem_range.mp hβ₀) (Finset.mem_range.mp hα₁) hdvd
      set σ := ((α₁ : ℤ) - (k₂ : ℤ) * (β₀ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1 +
        2 * (k₁ : ℤ) * (k₂ : ℤ)) / (k₁ : ℤ)
      have hB_pow_eq : B ^ (-((β₀ : ℤ) * (k₂ : ℤ)) + (α₁ : ℤ) +
          (2 * (k₁ : ℤ) * (k₂ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1)) = t 1 ^ σ.toNat := by
        rw [show -((β₀ : ℤ) * (k₂ : ℤ)) + (α₁ : ℤ) +
            (2 * (k₁ : ℤ) * (k₂ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1) = (k₁ : ℤ) * (σ.toNat : ℤ) by
          linarith [hη], zpow_mul, zpow_natCast, zpow_natCast, hB_pow]
      rw [hA_eq, mul_pow, ← zpow_natCast (B ^ _), ← zpow_mul, ← zpow_natCast B α₁, mul_assoc,
        mul_assoc, mul_assoc (t 0 ^ β₀), ← zpow_add₀ hB_ne, ← zpow_add₀ hB_ne,
        show -(k₂ : ℤ) * (β₀ : ℤ) + ((α₁ : ℤ) +
          (2 * (k₁ : ℤ) * (k₂ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1)) =
          -((β₀ : ℤ) * (k₂ : ℤ)) + (α₁ : ℤ) +
            (2 * (k₁ : ℤ) * (k₂ : ℤ) - (k₁ : ℤ) - (k₂ : ℤ) + 1) by ring, hB_pow_eq]; ring
    · ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum,
    quotientModelDomain_kernel_sum_bij hk₁ k₂ β₀ (Finset.mem_range.mp hβ₀) (t 0) (t 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₁ _ ↦ ?_; simp only [Int.cast_mul]; ring

private lemma continuous_finset_sum_apply {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Unified Proposition 2: explicit Bergman kernel formula on
`quotientModelDomain k₁ k₂` for all `0 < k₁`, `k₂ : ℕ` with `Nat.gcd k₁ k₂ = 1`. -/
theorem bergmanKernel_quotientModelDomain {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hgcd : Nat.gcd k₁ k₂ = 1)
    {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ quotientModelDomain k₁ k₂) (hw : w ∈ quotientModelDomain k₁ k₂) :
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    Complex.bergmanKernel piLpMeasure2 (quotientModelDomain k₁ k₂) z w =
      (∑ β₀ ∈ Finset.range (2 * k₁ - 1), ∑ β₁ ∈ Finset.range (2 * k₂ + 1), ((polyDegCoeff k₁ β₀ *
        polyDegCoeff k₁ ((k₁ : ℤ) * β₁ + β₀ * k₂ + k₁ + k₂ - 1 - 2 * k₁ * k₂) : ℤ) : ℂ) *
        (t 0 ^ β₀ * t 1 ^ β₁)) /
        ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) * (t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2) := by
  intro t; let V := quotientModelDomain k₁ k₂
  let c (β₀ β₁ : ℕ) : ℂ := ((polyDegCoeff k₁ β₀ *
    polyDegCoeff k₁ ((k₁ : ℤ) * β₁ + β₀ * k₂ + k₁ + k₂ - 1 - 2 * k₁ * k₂) : ℤ) : ℂ)
  let s (q : EuclideanSpace ℂ (Fin 2)) (j : Fin 2) : ℂ := z j * starRingEnd ℂ (q j)
  let num (q : EuclideanSpace ℂ (Fin 2)) : ℂ := ∑ β₀ ∈ Finset.range (2 * k₁ - 1),
    ∑ β₁ ∈ Finset.range (2 * k₂ + 1), c β₀ β₁ * (s q 0 ^ β₀ * s q 1 ^ β₁)
  let den (q : EuclideanSpace ℂ (Fin 2)) : ℂ :=
    (Real.pi : ℂ) ^ 2 * (k₁ : ℂ) * (s q 1 ^ k₂ - s q 0 ^ k₁) ^ 2 * (1 - s q 1) ^ 2
  let f₁ (q : EuclideanSpace ℂ (Fin 2)) : ℂ := Complex.bergmanKernel piLpMeasure2 V z q
  let f₂ (q : EuclideanSpace ℂ (Fin 2)) : ℂ := num q / den q
  have hhaar : piLpMeasure2.IsAddHaarMeasure := by rw [piLpMeasure2_def]; infer_instance
  have hV := isOpen_quotientModelDomain k₁ k₂
  have hf₁_cont : ContinuousOn f₁ V := by
    rw [show f₁ = fun q ↦ starRingEnd ℂ (Complex.bergmanKernel piLpMeasure2 V q z) from
      funext fun q ↦ Complex.bergmanKernel_conj_symm piLpMeasure2 V q z]
    exact Complex.continuous_conj.comp_continuousOn
      (Complex.differentiableOn_bergmanKernel_left hV hz).continuousOn
  have hf₂_cont : ContinuousOn f₂ V := by
    have hs (j : Fin 2) : Continuous (fun q ↦ s q j) :=
      continuous_const.mul (Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ j))
    have hnum : Continuous num := continuous_finset_sum_apply _
      (fun β₀ q ↦ ∑ β₁ ∈ Finset.range (2 * k₂ + 1), c β₀ β₁ * (s q 0 ^ β₀ * s q 1 ^ β₁))
      fun β₀ _ ↦ continuous_finset_sum_apply _ (fun β₁ q ↦ c β₀ β₁ * (s q 0 ^ β₀ * s q 1 ^ β₁))
        fun β₁ _ ↦ continuous_const.mul (((hs 0).pow β₀).mul ((hs 1).pow β₁))
    have hden : Continuous den :=
      (continuous_const.mul (((hs 1).pow k₂).sub ((hs 0).pow k₁) |>.pow 2)).mul
        ((continuous_const.sub (hs 1)).pow 2)
    refine hnum.continuousOn.div hden.continuousOn fun q hq ↦ ?_
    rw [show den q = ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ)) *
        ((s q 1 ^ k₂ - s q 0 ^ k₁) ^ 2 * (1 - s q 1) ^ 2) by dsimp only [den]; ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Nat.cast_ne_zero.mpr hk₁.ne')) (denom_quotientModelDomain_ne_zero k₁ k₂ hz hq)
  have hae : f₁ =ᵐ[piLpMeasure2.restrict V] f₂ := by
    have hnot := compl_mem_ae_iff.mpr (quotientModelDomain_sdiff_slit_null k₁ k₂)
    filter_upwards [ae_restrict_mem hV.measurableSet, ae_mono Measure.restrict_le_self hnot]
      with q hqV hq_not
    exact bergmanKernel_quotientModelDomain_of_slit hk₁ hgcd hz
      ⟨hqV, by_contra fun hqS ↦ hq_not ⟨hqV, fun h ↦ hqS h.2⟩⟩
  exact Measure.eqOn_open_of_ae_eq hae hV hf₁_cont hf₂_cont hw

/-- Proposition 2 (`\label{prop2}`, lines 462-469): explicit Bergman kernel formula on the
generalized Hartogs triangle `generalizedHartogsTriangle k₁ k₂` for all positive integers `k₁`,
`k₂` with `Nat.gcd k₁ k₂ = 1`. -/
theorem bergmanKernel_generalizedHartogsTriangle {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hgcd : Nat.gcd k₁ k₂ = 1) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ generalizedHartogsTriangle k₁ k₂) (hw : w ∈ generalizedHartogsTriangle k₁ k₂) :
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    Complex.bergmanKernel piLpMeasure2 (generalizedHartogsTriangle k₁ k₂) z w =
      (∑ β₀ ∈ Finset.range (2 * k₁ - 1), ∑ β₁ ∈ Finset.range (2 * k₂ + 1), ((polyDegCoeff k₁ β₀ *
        polyDegCoeff k₁ ((k₁ : ℤ) * β₁ + β₀ * k₂ + k₁ + k₂ - 1 - 2 * k₁ * k₂) : ℤ) : ℂ) *
        (t 0 ^ β₀ * t 1 ^ β₁)) /
        ((Real.pi : ℂ) ^ 2 * (k₁ : ℂ) * (t 1 ^ k₂ - t 0 ^ k₁) ^ 2 * (1 - t 1) ^ 2) := by
  rw [← quotientModelDomain_eq_generalizedHartogsTriangle k₁ hk₂] at hz hw ⊢
  exact bergmanKernel_quotientModelDomain hk₁ hgcd hz hw

end Papers.arxiv_2303_14268
