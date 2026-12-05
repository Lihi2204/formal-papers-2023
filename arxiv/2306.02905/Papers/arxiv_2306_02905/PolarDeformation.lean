module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_02905.NonDegeneracy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Polar Face Rescaling, $r$-Parameter Deformations, and Root Parametrizations

This module formalizes the polar face rescaling $g_P(u, \bar{u}, e^{it})$, the $r$-parameter
deformation $f_P^{\mathrm{def}}(u, \bar{u}, r, t)$ from Araújo–Bode–Sánchez `[Lemma 4.2]`, the
smooth integer-power lift via $r = s^{p_2}$, the radial Euler identity, coordinate-axis face
transport across extreme weight slopes, and the one- and two-dimensional Implicit Function Theorem
root-parametrization lemmas (`[Proposition 4.5]` and `[Theorem 4.6]` of Araújo–Bode–Sánchez) used
in Section 4, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02905».polarFaceMap`, `Papers.«arxiv-2306.02905».polarFaceMapU`,
  `Papers.«arxiv-2306.02905».polarFaceMap_eq_rescaled`: polar face maps (`\eqref{resc}`).
- `Papers.«arxiv-2306.02905».polarDeformMap`,
  `Papers.«arxiv-2306.02905».evalMixed_eq_polarDeformMap`: `\eqref{decomp}`.
- `Papers.«arxiv-2306.02905».polarPolyLift`, `Papers.«arxiv-2306.02905».polarPolyLiftU`,
  `Papers.«arxiv-2306.02905».contDiff_polarPolyLift`: smooth polynomial lifts.
- `Papers.«arxiv-2306.02905».radial_euler_faceFunction`,
  `Papers.«arxiv-2306.02905».mem_singularSet_faceFunction_of_pderivU_eq_zero`: radial Euler formula.
- `Papers.«arxiv-2306.02905».exists_polarPolyLift_root_of_isUSemiholomorphic`,
  `Papers.«arxiv-2306.02905».exists_polarPolyLift_root_surface`,
  `Papers.«arxiv-2306.02905».exists_polarPolyLiftU_root_surface`: IFT root parametrizations.
- `Papers.«arxiv-2306.02905».faceFunction_eq_restrictUZero_faceFunction_of_slope_gt`,
  `Papers.«arxiv-2306.02905».faceFunction_eq_restrictVZero_faceFunction_of_slope_lt`: transport.
- `Papers.«arxiv-2306.02905».swapPoly`, `Papers.«arxiv-2306.02905».swapWeight`,
  `Papers.«arxiv-2306.02905».effectiveOneFaceWeights`,
  `Papers.«arxiv-2306.02905».torusC2_polar_decomp`: swap symmetry and torus decompositions.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`), Section 4, lines 1084–1101, 1182–1188, 1269–1276, and 1328–1371.

## Formalization notes

None.
-/

public section

open scoped Topology ComplexConjugate ContDiff

namespace Papers.arxiv_2306_02905

/-! ### Polar face map $g_P$ and radial rescaling (`\eqref{resc}`) -/

private noncomputable def unitCircle (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem conj_unitCircle (t : ℝ) :
    conj (unitCircle t) = Complex.exp (-((t : ℂ) * Complex.I)) := by
  rw [unitCircle, ← Complex.exp_conj]; simp

private theorem unitCircle_pow_mul_conj_pow (m₂ m₃ : ℕ) (t : ℝ) :
    unitCircle t ^ m₂ * conj (unitCircle t) ^ m₃ =
      Complex.exp ((((m₂ : ℤ) - (m₃ : ℤ)) * t : ℝ) * Complex.I) := by
  rw [conj_unitCircle, unitCircle, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem sum_monomial_support (f : MixedPolynomial) :
    ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) = f := by
  ext m; rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' f.support m f.coeff]
  by_cases hm : m ∈ f.support
  · simp [hm]
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

/-- The polar face function $g_P(u, \bar{u}, e^{it}) = f_P(u, e^{it})$ (`\eqref{resc}`). -/
noncomputable def polarFaceMap (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (t : ℝ) : ℂ :=
  evalMixed (faceFunction P f) (mkC2 u (Complex.exp ((t : ℂ) * Complex.I)))

/-- Symmetric $u$-polar face function $f_P(e^{it}, v)$ at unit $|u| = 1$. -/
noncomputable def polarFaceMapU (P : WeightVec) (f : MixedPolynomial) (t : ℝ) (v : ℂ) : ℂ :=
  evalMixed (faceFunction P f) (mkC2 (Complex.exp ((t : ℂ) * Complex.I)) v)

theorem polarFaceMap_def (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (t : ℝ) :
    polarFaceMap P f u t =
      evalMixed (faceFunction P f) (mkC2 u (Complex.exp ((t : ℂ) * Complex.I))) := by rfl
theorem polarFaceMapU_def (P : WeightVec) (f : MixedPolynomial) (t : ℝ) (v : ℂ) :
    polarFaceMapU P f t v =
      evalMixed (faceFunction P f) (mkC2 (Complex.exp ((t : ℂ) * Complex.I)) v) := by rfl
@[simp, grind =] theorem polarFaceMap_zero (P : WeightVec) (u : ℂ) (t : ℝ) :
    polarFaceMap P 0 u t = 0 := by simp [polarFaceMap_def]
@[simp, grind =] theorem polarFaceMapU_zero (P : WeightVec) (t : ℝ) (v : ℂ) :
    polarFaceMapU P 0 t v = 0 := by simp [polarFaceMapU_def]

theorem polarFaceMap_eq_of_slope_eq {P Q : WeightVec} (h : P.slope = Q.slope)
    (f : MixedPolynomial) (u : ℂ) (t : ℝ) : polarFaceMap P f u t = polarFaceMap Q f u t := by
  simp [polarFaceMap_def, faceFunction_eq_of_slope_eq h]
@[simp, grind =] theorem polarFaceMap_toPrim (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (t : ℝ) :
    polarFaceMap P.toPrim f u t = polarFaceMap P f u t :=
  polarFaceMap_eq_of_slope_eq P.slope_toPrim f u t
@[simp, grind =] theorem polarFaceMap_newtonPrincipalPart (P : WeightVec) (f : MixedPolynomial)
    (u : ℂ) (t : ℝ) : polarFaceMap P (newtonPrincipalPart f) u t = polarFaceMap P f u t := by
  simp [polarFaceMap_def]

/-- Forward polar scaling of $f_P$ (`r > 0`). -/
theorem evalMixed_faceFunction_polar_rescaled (P : WeightVec) (f : MixedPolynomial) {r : ℝ}
    (hr : 0 < r) (u : ℂ) (t : ℝ) :
    evalMixed (faceFunction P f)
        (mkC2 (((r ^ ((P.p1 : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) * u)
          ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
      ((r ^ ((minRadialDegNat P f : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) * polarFaceMap P f u t := by
  have hp2_ne : (P.p2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.hp2).ne'
  set s : ℝ := r ^ ((1 : ℝ) / (P.p2 : ℝ))
  have hs_p1 : ((s : ℂ) ^ P.p1) = ((r ^ ((P.p1 : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 2; ring
  have hs_p2 : ((s : ℂ) ^ P.p2) = (r : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      one_div_mul_cancel hp2_ne, Real.rpow_one]
  have hs_d : ((s : ℂ) ^ minRadialDegNat P f) =
      ((r ^ ((minRadialDegNat P f : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 2; ring
  rw [← hs_p1, ← hs_p2, evalMixed_faceFunction_scale, hs_d, polarFaceMap_def]

/-- Polar face rescaling identity (`\eqref{resc}`, Section 4, line 1087). -/
theorem polarFaceMap_eq_rescaled (P : WeightVec) (f : MixedPolynomial) {r : ℝ} (hr : 0 < r)
    (u : ℂ) (t : ℝ) :
    ((r ^ (-(minRadialDegNat P f : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) *
        evalMixed (faceFunction P f)
          (mkC2 (((r ^ ((P.p1 : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) * u)
            ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) = polarFaceMap P f u t := by
  rw [evalMixed_faceFunction_polar_rescaled P f hr u t, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add hr]
  have hzero : -(minRadialDegNat P f : ℝ) / (P.p2 : ℝ) +
      (minRadialDegNat P f : ℝ) / (P.p2 : ℝ) = 0 := by ring
  rw [hzero, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-! ### $r$-parameter deformation `polarDeformMap` and smooth lift `polarPolyLift` -/

/-- The $r$-parameter polar deformation $f_i(u, \bar{u}, r, t)$ of $g_i$ associated with a weight
vector $P$ and mixed polynomial $f$ (`\eqref{decomp}`, `[Lemma 4.2, AraujoBodeSanchez]`). -/
noncomputable def polarDeformMap (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (r t : ℝ) : ℂ :=
  ∑ m ∈ f.support,
    f.coeff m * u ^ (m 0) * conj u ^ (m 1) *
      Complex.exp ((((m 2 : ℤ) - (m 3 : ℤ)) * t : ℝ) * Complex.I) *
      ((r ^ (((monomialRadialDeg P m : ℝ) - (minRadialDegNat P f : ℝ)) / (P.p2 : ℝ)) : ℝ) : ℂ)

theorem polarDeformMap_def (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (r t : ℝ) :
    polarDeformMap P f u r t =
      ∑ m ∈ f.support,
        f.coeff m * u ^ (m 0) * conj u ^ (m 1) *
          Complex.exp ((((m 2 : ℤ) - (m 3 : ℤ)) * t : ℝ) * Complex.I) *
          ((r ^ (((monomialRadialDeg P m : ℝ) -
            (minRadialDegNat P f : ℝ)) / (P.p2 : ℝ)) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem polarDeformMap_zero_poly (P : WeightVec) (u : ℂ) (r t : ℝ) :
    polarDeformMap P 0 u r t = 0 := by simp [polarDeformMap_def]

private theorem polarFaceMap_eq_sum_support (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (t : ℝ) :
    polarFaceMap P f u t =
      ∑ m ∈ f.support,
        if monomialRadialDeg P m = minRadialDegNat P f then
          f.coeff m * u ^ (m 0) * conj u ^ (m 1) *
            Complex.exp ((((m 2 : ℤ) - (m 3 : ℤ)) * t : ℝ) * Complex.I)
        else 0 := by
  rw [polarFaceMap_def, ← sum_monomial_support (faceFunction P f), evalMixed_sum]
  have hsub : (faceFunction P f).support ⊆ f.support := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_faceFunction] at hm
    split_ifs at hm with hd
    · exact MvPolynomial.mem_support_iff.mpr hm
    · exact absurd rfl hm
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by
    rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm])]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [coeff_faceFunction]
  split_ifs with hd
  · rw [evalMixed_monomial]; simp only [mkC2_zero, mkC2_one]
    rw [show Complex.exp ((t : ℂ) * Complex.I) = unitCircle t from rfl,
      mul_assoc (f.coeff m * _ * _), unitCircle_pow_mul_conj_pow]
  · simp

/-- At $r = 0$, `polarDeformMap` coincides identically with `polarFaceMap`. -/
@[simp, grind =] theorem polarDeformMap_zero_eq_polarFaceMap (P : WeightVec) (f : MixedPolynomial)
    (u : ℂ) (t : ℝ) : polarDeformMap P f u 0 t = polarFaceMap P f u t := by
  rw [polarDeformMap_def, polarFaceMap_eq_sum_support]
  have hp2_pos : (0 : ℝ) < P.p2 := Nat.cast_pos.mpr P.hp2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : minRadialDegNat P f ≤ monomialRadialDeg P m :=
    (monomialRadialDeg_def P m).symm ▸
      minRadialDegNat_le_of_mem_radialSupport (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
  split_ifs with hd
  · simp [hd]
  · have hlt : (minRadialDegNat P f : ℝ) < (monomialRadialDeg P m : ℝ) := by
      exact_mod_cast lt_of_le_of_ne hle (Ne.symm hd)
    rw [Real.zero_rpow (div_pos (sub_pos.mpr hlt) hp2_pos).ne']; simp

/-- Smooth polynomial lift of `polarDeformMap` under $r = s^{p_2}$, replacing fractional powers of
$r$ by exact natural-number powers $s^{\mathrm{rdeg}_P(m) - d(P; f)}$ smooth across $s = 0$. -/
noncomputable def polarPolyLift (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (s t : ℝ) : ℂ :=
  ∑ m ∈ f.support,
    f.coeff m * u ^ (m 0) * conj u ^ (m 1) *
      Complex.exp ((((m 2 : ℤ) - (m 3 : ℤ)) * t : ℝ) * Complex.I) *
      (s : ℂ) ^ (monomialRadialDeg P m - minRadialDegNat P f)

/-- Symmetric $u$-polar smooth polynomial lift under $|u| = s^{p_1}$, $v \mapsto s^{p_2} v$. -/
noncomputable def polarPolyLiftU (P : WeightVec) (f : MixedPolynomial) (t s : ℝ) (v : ℂ) : ℂ :=
  ∑ m ∈ f.support,
    f.coeff m * Complex.exp ((((m 0 : ℤ) - (m 1 : ℤ)) * t : ℝ) * Complex.I) *
      v ^ (m 2) * conj v ^ (m 3) *
      (s : ℂ) ^ (monomialRadialDeg P m - minRadialDegNat P f)

@[simp, grind =] theorem polarPolyLift_zero (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (t : ℝ) :
    polarPolyLift P f u 0 t = polarFaceMap P f u t := by
  rw [polarPolyLift, polarFaceMap_eq_sum_support]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : minRadialDegNat P f ≤ monomialRadialDeg P m :=
    (monomialRadialDeg_def P m).symm ▸
      minRadialDegNat_le_of_mem_radialSupport (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
  split_ifs with hd
  · simp [hd]
  · simp [zero_pow (by omega : monomialRadialDeg P m - minRadialDegNat P f ≠ 0)]

/-- For $s \ge 0$, `polarPolyLift P f u s t` equals `polarDeformMap P f u (s ^ P.p2) t`. -/
theorem polarPolyLift_eq_polarDeformMap (P : WeightVec) (f : MixedPolynomial) (u : ℂ) {s : ℝ}
    (hs : 0 ≤ s) (t : ℝ) : polarPolyLift P f u s t = polarDeformMap P f u (s ^ P.p2) t := by
  have hp2_ne : (P.p2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.hp2).ne'
  rw [polarPolyLift, polarDeformMap_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  congr 1
  have hle : minRadialDegNat P f ≤ monomialRadialDeg P m :=
    (monomialRadialDeg_def P m).symm ▸
      minRadialDegNat_le_of_mem_radialSupport (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
  rw [← Complex.ofReal_pow]; congr 1
  rw [← Real.rpow_natCast s, ← Real.rpow_natCast s P.p2, ← Real.rpow_mul hs, Nat.cast_sub hle]
  congr 1; field_simp [hp2_ne]

/-- Exact polynomial scaling identity holding for all $s \in \mathbb{R}$:
$f(s^{p_1} u, s^{p_2} e^{it}) = s^{d(P; f)} \mathrm{polarPolyLift}_P(f)(u, s, t)$. -/
theorem evalMixed_scale_eq_polarPolyLift (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (s t : ℝ) :
    evalMixed f (mkC2 ((s : ℂ) ^ P.p1 * u) ((s : ℂ) ^ P.p2 * Complex.exp ((t : ℂ) * Complex.I))) =
      (s : ℂ) ^ minRadialDegNat P f * polarPolyLift P f u s t := by
  conv_lhs => rw [← sum_monomial_support f]
  rw [evalMixed_sum, polarPolyLift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : minRadialDegNat P f ≤ monomialRadialDeg P m :=
    (monomialRadialDeg_def P m).symm ▸
      minRadialDegNat_le_of_mem_radialSupport (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
  have hdeg : P.p1 * m 0 + P.p1 * m 1 + P.p2 * m 2 + P.p2 * m 3 =
      minRadialDegNat P f + (monomialRadialDeg P m - minRadialDegNat P f) := by
    have hm_deg : monomialRadialDeg P m = P.p1 * m 0 + P.p1 * m 1 + P.p2 * m 2 + P.p2 * m 3 := by
      simp only [monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd]; ring
    omega
  rw [evalMixed_monomial]; simp only [mkC2_zero, mkC2_one, map_mul, map_pow, Complex.conj_ofReal]
  rw [show Complex.exp ((t : ℂ) * Complex.I) = unitCircle t from rfl]
  calc
    f.coeff m * ((s : ℂ) ^ P.p1 * u) ^ m 0 * ((s : ℂ) ^ P.p1 * conj u) ^ m 1 *
        ((s : ℂ) ^ P.p2 * unitCircle t) ^ m 2 * ((s : ℂ) ^ P.p2 * conj (unitCircle t)) ^ m 3
      = f.coeff m * u ^ m 0 * conj u ^ m 1 * (unitCircle t ^ m 2 * conj (unitCircle t) ^ m 3) *
          ((s : ℂ) ^ (P.p1 * m 0) * (s : ℂ) ^ (P.p1 * m 1) *
            (s : ℂ) ^ (P.p2 * m 2) * (s : ℂ) ^ (P.p2 * m 3)) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ = (s : ℂ) ^ minRadialDegNat P f *
          (f.coeff m * u ^ m 0 * conj u ^ m 1 *
            Complex.exp ((((m 2 : ℤ) - (m 3 : ℤ)) * t : ℝ) * Complex.I) *
            (s : ℂ) ^ (monomialRadialDeg P m - minRadialDegNat P f)) := by
        rw [unitCircle_pow_mul_conj_pow, ← pow_add, ← pow_add, ← pow_add, hdeg, pow_add]; ring

/-- Rescaled evaluation identity for `polarDeformMap` (`r > 0`):
$f(r^{p_1 / p_2} u, r e^{it}) = r^{d(P; f) / p_2} f_P^{\mathrm{def}}(u, \bar{u}, r, t)$. -/
theorem evalMixed_rescaled_eq_polarDeformMap (P : WeightVec) (f : MixedPolynomial) {r : ℝ}
    (hr : 0 < r) (u : ℂ) (t : ℝ) :
    evalMixed f
        (mkC2 (((r ^ ((P.p1 : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) * u)
          ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
      ((r ^ ((minRadialDegNat P f : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) * polarDeformMap P f u r t := by
  have hp2_ne : (P.p2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.hp2).ne'
  set s : ℝ := r ^ ((1 : ℝ) / (P.p2 : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hr _
  have hs_p1 : ((s : ℂ) ^ P.p1) = ((r ^ ((P.p1 : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 2; ring
  have hs_pow : s ^ P.p2 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, one_div_mul_cancel hp2_ne, Real.rpow_one]
  have hs_d : ((s : ℂ) ^ minRadialDegNat P f) =
      ((r ^ ((minRadialDegNat P f : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 2; ring
  rw [← hs_p1, show (r : ℂ) = (s : ℂ) ^ P.p2 by rw [← Complex.ofReal_pow, hs_pow],
    evalMixed_scale_eq_polarPolyLift, hs_d, polarPolyLift_eq_polarDeformMap P f u hs_pos.le t,
    hs_pow]

/-- Polar decomposition identity (`\eqref{decomp}`, `[Lemma 4.2, AraujoBodeSanchez]`, line 1098):
for every $r > 0$,
$f(u, r e^{it}) = r^{d(P; f) / p_2} f_P^{\mathrm{def}}(r^{-p_1 / p_2} u, r, t)$. -/
theorem evalMixed_eq_polarDeformMap (P : WeightVec) (f : MixedPolynomial) {r : ℝ} (hr : 0 < r)
    (u : ℂ) (t : ℝ) :
    evalMixed f (mkC2 u ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
      ((r ^ ((minRadialDegNat P f : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) *
        polarDeformMap P f (((r ^ (-(P.p1 : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) * u) r t := by
  have hcancel : (((r ^ ((P.p1 : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) *
      (((r ^ (-(P.p1 : ℝ) / (P.p2 : ℝ)) : ℝ) : ℂ) * u)) = u := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hr]
    rw [show (P.p1 : ℝ) / (P.p2 : ℝ) + -(P.p1 : ℝ) / (P.p2 : ℝ) = 0 by ring, Real.rpow_zero,
      Complex.ofReal_one, one_mul]
  rw [← evalMixed_rescaled_eq_polarDeformMap P f hr, hcancel]

/-- Joint continuity of `(u, r, t) ↦ polarDeformMap P f u r t` on $\mathbb{C} \times \mathbb{R}
\times \mathbb{R}$. -/
theorem continuous_polarDeformMap (P : WeightVec) (f : MixedPolynomial) :
    Continuous (fun p : ℂ × ℝ × ℝ ↦ polarDeformMap P f p.1 p.2.1 p.2.2) := by
  let term (m : Fin 4 →₀ ℕ) (p : ℂ × ℝ × ℝ) : ℂ :=
    f.coeff m * p.1 ^ (m 0) * conj p.1 ^ (m 1) *
      Complex.exp ((((m 2 : ℤ) - (m 3 : ℤ)) * p.2.2 : ℝ) * Complex.I) *
      ((p.2.1 ^ (((monomialRadialDeg P m : ℝ) -
        (minRadialDegNat P f : ℝ)) / (P.p2 : ℝ)) : ℝ) : ℂ)
  rw [show (fun p : ℂ × ℝ × ℝ ↦ polarDeformMap P f p.1 p.2.1 p.2.2) =
    fun p ↦ ∑ m ∈ f.support, term m p by funext p; exact polarDeformMap_def P f p.1 p.2.1 p.2.2]
  have hp2_pos : (0 : ℝ) < P.p2 := Nat.cast_pos.mpr P.hp2
  have hterm : ∀ m ∈ f.support, Continuous (term m) := fun m hm ↦ by
    have hle : (minRadialDegNat P f : ℝ) ≤ (monomialRadialDeg P m : ℝ) := by
      rw [monomialRadialDeg_def]
      exact_mod_cast minRadialDegNat_le_of_mem_radialSupport
        (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
    have hexp_nonneg : 0 ≤ ((monomialRadialDeg P m : ℝ) - (minRadialDegNat P f : ℝ)) / (P.p2 : ℝ) :=
      div_nonneg (sub_nonneg.mpr hle) hp2_pos.le
    have ht_lin : Continuous fun p : ℂ × ℝ × ℝ ↦ (((m 2 : ℤ) - (m 3 : ℤ)) : ℝ) * p.2.2 :=
      continuous_const.mul (continuous_snd.comp continuous_snd)
    have hexp : Continuous fun p : ℂ × ℝ × ℝ ↦
        Complex.exp (((((m 2 : ℤ) - (m 3 : ℤ)) * p.2.2 : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ht_lin).mul continuous_const)
    have hr : Continuous fun p : ℂ × ℝ × ℝ ↦
        ((p.2.1 ^ (((monomialRadialDeg P m : ℝ) -
          (minRadialDegNat P f : ℝ)) / (P.p2 : ℝ)) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((Real.continuous_rpow_const hexp_nonneg).comp (continuous_fst.comp continuous_snd))
    exact (((continuous_const.mul (continuous_fst.pow (m 0))).mul
      ((Complex.continuous_conj.comp continuous_fst).pow (m 1))).mul hexp).mul hr
  suffices ∀ s : Finset (Fin 4 →₀ ℕ), (∀ m ∈ s, m ∈ f.support) →
      Continuous fun p : ℂ × ℝ × ℝ ↦ ∑ m ∈ s, term m p from this f.support fun _ h ↦ h
  intro s hs; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun p ↦ ∑ m ∈ insert a s, term m p) = fun p ↦ term a p + ∑ m ∈ s, term m p from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hterm a (hs a (Finset.mem_insert_self a s))).add
      (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))

/-- As $r \to 0^+$, `polarDeformMap P f u r t` converges to `polarFaceMap P f u t` (`[Lemma 4.2]`,
line 1100). -/
theorem tendsto_polarDeformMap_nhdsGT_zero (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (t : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ polarDeformMap P f u r t) (𝓝[>] 0) (𝓝 (polarFaceMap P f u t)) := by
  rw [← polarDeformMap_zero_eq_polarFaceMap P f u t]
  exact (((continuous_polarDeformMap P f).comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousAt.tendsto
      ).mono_left nhdsWithin_le_nhds

/-- If $f$ is radially weighted homogeneous with respect to $P$ (`faceFunction P f = f`), then
`polarDeformMap P f u r t` is independent of $r$ and equals `polarFaceMap P f u t` (line 1100). -/
theorem polarDeformMap_eq_polarFaceMap_of_faceFunction_eq {P : WeightVec} {f : MixedPolynomial}
    (hf : faceFunction P f = f) (u : ℂ) (r t : ℝ) :
    polarDeformMap P f u r t = polarFaceMap P f u t := by
  rw [polarDeformMap_def, polarFaceMap_eq_sum_support]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_ff : m ∈ (faceFunction P f).support := by rwa [hf]
  rw [faceFunction_eq_homogPart, mem_support_homogPart_iff] at hm_ff; simp [hm_ff.2]

/-- Smoothness (`ContDiff ℝ ⊤`) of `polarPolyLift` on $\mathbb{C} \times \mathbb{R} \times
\mathbb{R}$. -/
theorem contDiff_polarPolyLift {n : WithTop ℕ∞} (P : WeightVec) (f : MixedPolynomial) :
    ContDiff ℝ n (fun p : ℂ × ℝ × ℝ ↦ polarPolyLift P f p.1 p.2.1 p.2.2) := by
  rw [funext fun p : ℂ × ℝ × ℝ ↦ (rfl : polarPolyLift P f p.1 p.2.1 p.2.2 = ∑ m ∈ f.support, _)]
  refine ContDiff.sum fun m _ ↦ ?_
  have hexp : ContDiff ℝ n fun p : ℂ × ℝ × ℝ ↦
      Complex.exp (((((m 2 : ℤ) - (m 3 : ℤ)) * p.2.2 : ℝ) : ℂ) * Complex.I) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).mul contDiff_const)
  have hs : ContDiff ℝ n fun p : ℂ × ℝ × ℝ ↦
      (p.2.1 : ℂ) ^ (monomialRadialDeg P m - minRadialDegNat P f) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).pow _
  exact (((contDiff_const.mul (contDiff_fst.pow (m 0))).mul
    ((Complex.conjCLE.contDiff.comp contDiff_fst).pow (m 1))).mul hexp).mul hs

/-! ### Coordinate-swapped mixed polynomials, negation symmetry, and polar decomposition -/

private def swapPerm : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Variable-swapped mixed polynomial $f^{\mathrm{swap}}(u, \bar{u}, v, \bar{v}) =
f(v, \bar{v}, u, \bar{u})$. -/
noncomputable def swapPoly (f : MixedPolynomial) : MixedPolynomial := MvPolynomial.rename swapPerm f

theorem slope_swapWeight_lt_iff {P Q : WeightVec} :
    (swapWeight P).slope < (swapWeight Q).slope ↔ Q.slope < P.slope :=
  swapWeight_slope_lt_iff

theorem slope_swapWeight_le_iff {P Q : WeightVec} :
    (swapWeight P).slope ≤ (swapWeight Q).slope ↔ Q.slope ≤ P.slope :=
  swapWeight_slope_le_iff

theorem evalMixed_swapPoly (f : MixedPolynomial) (u v : ℂ) :
    evalMixed (swapPoly f) (mkC2 u v) = evalMixed f (mkC2 v u) := by
  rw [swapPoly, evalMixed_def, evalMixed_def, MvPolynomial.eval_rename]
  rw [show evalAssign (mkC2 u v) ∘ swapPerm = evalAssign (mkC2 v u) by
    ext i; fin_cases i <;> simp [swapPerm]]

@[simp, grind =] theorem swapPoly_zero : swapPoly 0 = 0 := by simp [swapPoly]
@[simp, grind =] theorem swapPoly_neg (f : MixedPolynomial) : swapPoly (-f) = -swapPoly f := by
  simp [swapPoly]

@[simp, grind =] theorem swapPoly_swapPoly (f : MixedPolynomial) : swapPoly (swapPoly f) = f := by
  apply evalMixed_injective; funext z; rw [← mkC2_eta z, evalMixed_swapPoly, evalMixed_swapPoly]

@[simp, grind =] theorem swapPoly_eq_zero_iff {f : MixedPolynomial} : swapPoly f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by simpa using congrArg swapPoly h, fun h ↦ by simp [h]⟩

theorem pderivU_swapPoly (f : MixedPolynomial) : pderivU (swapPoly f) = swapPoly (pderivV f) := by
  simpa [pderivU_def, pderivV_def, swapPoly, swapPerm] using
    MvPolynomial.pderiv_rename swapPerm.injective (2 : Fin 4) f

theorem pderivUbar_swapPoly (f : MixedPolynomial) :
    pderivUbar (swapPoly f) = swapPoly (pderivVbar f) := by
  simpa [pderivUbar_def, pderivVbar_def, swapPoly, swapPerm] using
    MvPolynomial.pderiv_rename swapPerm.injective (3 : Fin 4) f

theorem pderivV_swapPoly (f : MixedPolynomial) : pderivV (swapPoly f) = swapPoly (pderivU f) := by
  simpa [pderivU_def, pderivV_def, swapPoly, swapPerm] using
    MvPolynomial.pderiv_rename swapPerm.injective (0 : Fin 4) f

theorem pderivVbar_swapPoly (f : MixedPolynomial) :
    pderivVbar (swapPoly f) = swapPoly (pderivUbar f) := by
  simpa [pderivUbar_def, pderivVbar_def, swapPoly, swapPerm] using
    MvPolynomial.pderiv_rename swapPerm.injective (1 : Fin 4) f

theorem s1_swapPoly (f : MixedPolynomial) : s1 (swapPoly f) = -swapPoly (s1 f) := by
  apply evalMixed_injective; funext z
  rw [← mkC2_eta z, evalMixed_neg, evalMixed_swapPoly, evalMixed_s1, evalMixed_s1, pderivU_swapPoly,
    pderivUbar_swapPoly, pderivV_swapPoly, pderivVbar_swapPoly, evalMixed_swapPoly,
    evalMixed_swapPoly, evalMixed_swapPoly, evalMixed_swapPoly]
  ring

theorem s2_swapPoly (f : MixedPolynomial) : s2 (swapPoly f) = swapPoly (s3 f) := by
  apply evalMixed_injective; funext z
  rw [← mkC2_eta z, evalMixed_swapPoly, evalMixed_s2, evalMixed_s3, pderivU_swapPoly,
    pderivUbar_swapPoly, evalMixed_swapPoly, evalMixed_swapPoly]

theorem s3_swapPoly (f : MixedPolynomial) : s3 (swapPoly f) = swapPoly (s2 f) := by
  have h := congrArg swapPoly (s2_swapPoly (swapPoly f))
  rw [swapPoly_swapPoly, swapPoly_swapPoly] at h; exact h.symm

theorem restrictUZero_swapPoly (f : MixedPolynomial) :
    restrictUZero (swapPoly f) = swapPoly (restrictVZero f) := by
  apply evalMixed_injective; funext z
  rw [← mkC2_eta z, evalMixed_restrictUZero, evalMixed_swapPoly, evalMixed_swapPoly,
    evalMixed_restrictVZero]; simp

theorem restrictVZero_swapPoly (f : MixedPolynomial) :
    restrictVZero (swapPoly f) = swapPoly (restrictUZero f) := by
  have h := congrArg swapPoly (restrictUZero_swapPoly (swapPoly f))
  rw [swapPoly_swapPoly, swapPoly_swapPoly] at h; exact h.symm

private theorem embDomain_swapPerm_apply (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    m.embDomain swapPerm.toEmbedding i = m (swapPerm i) := by
  conv_lhs => rw [← swapPerm.left_inv i]
  exact Finsupp.embDomain_apply_self swapPerm.toEmbedding m (swapPerm i)

private theorem embDomain_swapPerm_involutive (m : Fin 4 →₀ ℕ) :
    (m.embDomain swapPerm.toEmbedding).embDomain swapPerm.toEmbedding = m := by
  ext i; rw [embDomain_swapPerm_apply, embDomain_swapPerm_apply]
  exact congrArg m (swapPerm.left_inv i)

private theorem coeff_swapPoly (f : MixedPolynomial) (m : Fin 4 →₀ ℕ) :
    (swapPoly f).coeff m = f.coeff (m.embDomain swapPerm.toEmbedding) := by
  rw [swapPoly]; conv_lhs => rw [← embDomain_swapPerm_involutive m]
  exact MvPolynomial.coeff_rename_embDomain swapPerm.toEmbedding f
    (m.embDomain swapPerm.toEmbedding)

private theorem radialExp_emb_swapPerm (m : Fin 4 →₀ ℕ) :
    radialExp (m.embDomain swapPerm.toEmbedding) = ((radialExp m).2, (radialExp m).1) := by
  rw [radialExp_def, embDomain_swapPerm_apply, embDomain_swapPerm_apply, embDomain_swapPerm_apply,
    embDomain_swapPerm_apply, radialExp_fst, radialExp_snd]; rfl

theorem radialSupport_swapPoly (f : MixedPolynomial) :
    radialSupport (swapPoly f) = (radialSupport f).image Prod.swap := by
  ext w; simp only [mem_radialSupport_iff, Finset.mem_image, MvPolynomial.mem_support_iff]
  refine ⟨fun ⟨m, hm, hw⟩ ↦ ?_, fun ⟨w₀, ⟨m, hm, hw₀⟩, hswap⟩ ↦ ?_⟩
  · subst hw; rw [coeff_swapPoly] at hm
    exact ⟨radialExp (m.embDomain swapPerm.toEmbedding), ⟨_, hm, rfl⟩, by
      rw [radialExp_emb_swapPerm]; rfl⟩
  · subst hw₀; subst hswap
    let m' := m.embDomain swapPerm.toEmbedding
    have hm'' : m'.embDomain swapPerm.toEmbedding = m := embDomain_swapPerm_involutive m
    refine ⟨m', by rwa [coeff_swapPoly, hm''], ?_⟩
    have hr := radialExp_emb_swapPerm m'; rw [hm''] at hr
    exact Prod.ext (congrArg Prod.snd hr).symm (congrArg Prod.fst hr).symm

theorem minRadialDegNat_swapPoly (P : WeightVec) (f : MixedPolynomial) :
    minRadialDegNat (swapWeight P) (swapPoly f) = minRadialDegNat P f := by
  by_cases hf : f = 0
  · subst hf; simp
  · apply le_antisymm
    · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hf (P := P)
      have hle := minRadialDegNat_le_of_mem_radialSupport (P := swapWeight P)
        ((radialSupport_swapPoly f).symm ▸ Finset.mem_image_of_mem _ hw)
      rwa [show radialWeight (swapWeight P) w.swap = radialWeight P w by
        simp [radialWeight_def, add_comm], heq] at hle
    · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat
        (swapPoly_eq_zero_iff.not.mpr hf) (P := swapWeight P)
      rw [radialSupport_swapPoly, Finset.mem_image] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      have hle := minRadialDegNat_le_of_mem_radialSupport (P := P) hw₀
      rwa [← show radialWeight (swapWeight P) w₀.swap = radialWeight P w₀ by
        simp [radialWeight_def, add_comm], heq] at hle

theorem faceFunction_swapPoly (P : WeightVec) (f : MixedPolynomial) :
    faceFunction (swapWeight P) (swapPoly f) = swapPoly (faceFunction P f) := by
  ext m
  rw [coeff_faceFunction, coeff_swapPoly, coeff_swapPoly, coeff_faceFunction,
    minRadialDegNat_swapPoly, show monomialRadialDeg (swapWeight P) m =
      monomialRadialDeg P (m.embDomain swapPerm.toEmbedding) by
        simp [monomialRadialDeg_def, radialExp_emb_swapPerm, radialWeight_def, add_comm]]

theorem faceSupport_swapPoly (P : WeightVec) (f : MixedPolynomial) :
    faceSupport (swapWeight P) (swapPoly f) = (faceSupport P f).image Prod.swap := by
  rw [← radialSupport_faceFunction, faceFunction_swapPoly, radialSupport_swapPoly,
    radialSupport_faceFunction]

theorem vertexPoly_swapPoly (w : ℕ × ℕ) (f : MixedPolynomial) :
    vertexPoly w.swap (swapPoly f) = swapPoly (vertexPoly w f) := by
  ext m
  rw [coeff_vertexPoly, coeff_swapPoly, coeff_swapPoly, coeff_vertexPoly, radialExp_emb_swapPerm]
  simp only [show (radialExp m = w.swap ↔ ((radialExp m).2, (radialExp m).1) = w) from
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [← h]; rfl⟩]

theorem polarFaceMap_swapPoly (P : WeightVec) (f : MixedPolynomial) (v : ℂ) (t : ℝ) :
    polarFaceMap (swapWeight P) (swapPoly f) v t = polarFaceMapU P f t v := by
  rw [polarFaceMap_def, faceFunction_swapPoly, evalMixed_swapPoly, polarFaceMapU_def]

theorem polarFaceMapU_swapPoly (P : WeightVec) (f : MixedPolynomial) (t : ℝ) (u : ℂ) :
    polarFaceMapU (swapWeight P) (swapPoly f) t u = polarFaceMap P f u t := by
  rw [← polarFaceMap_swapPoly, swapWeight_swapWeight, swapPoly_swapPoly]

theorem polarPolyLift_swapPoly (P : WeightVec) (f : MixedPolynomial) (v : ℂ) (s t : ℝ) :
    polarPolyLift (swapWeight P) (swapPoly f) v s t = polarPolyLiftU P f t s v := by
  rw [polarPolyLift, polarPolyLiftU, minRadialDegNat_swapPoly]
  let e : (Fin 4 →₀ ℕ) ≃ (Fin 4 →₀ ℕ) :=
    { toFun := fun m ↦ m.embDomain swapPerm.toEmbedding
      invFun := fun m ↦ m.embDomain swapPerm.toEmbedding
      left_inv := embDomain_swapPerm_involutive
      right_inv := embDomain_swapPerm_involutive }
  have he (x : Fin 4 →₀ ℕ) : e x = x.embDomain swapPerm.toEmbedding := rfl
  refine Finset.sum_bij (fun m _ ↦ e m)
    (fun m hm ↦ MvPolynomial.mem_support_iff.mpr (coeff_swapPoly f m ▸
      MvPolynomial.mem_support_iff.mp hm))
    (fun _ _ _ _ h ↦ e.injective h)
    (fun m hm ↦ ⟨e.symm m, MvPolynomial.mem_support_iff.mpr <| by
      rw [coeff_swapPoly]; change f.coeff (e (e.symm m)) ≠ 0
      rw [e.apply_symm_apply]; exact MvPolynomial.mem_support_iff.mp hm, e.apply_symm_apply m⟩)
    fun m _ ↦ ?_
  rw [coeff_swapPoly, he, embDomain_swapPerm_apply m 0, embDomain_swapPerm_apply m 1,
    embDomain_swapPerm_apply m 2, embDomain_swapPerm_apply m 3,
    show swapPerm 0 = 2 from rfl, show swapPerm 1 = 3 from rfl,
    show swapPerm 2 = 0 from rfl, show swapPerm 3 = 1 from rfl,
    show monomialRadialDeg (swapWeight P) m =
      monomialRadialDeg P (m.embDomain swapPerm.toEmbedding) by
        simp [monomialRadialDeg_def, radialExp_emb_swapPerm, radialWeight_def, add_comm]]
  ring

theorem polarPolyLiftU_swapPoly (P : WeightVec) (f : MixedPolynomial) (t s : ℝ) (u : ℂ) :
    polarPolyLiftU (swapWeight P) (swapPoly f) t s u = polarPolyLift P f u s t := by
  rw [← polarPolyLift_swapPoly, swapWeight_swapWeight, swapPoly_swapPoly]

@[simp, grind =] theorem polarFaceMap_neg (P : WeightVec) (f : MixedPolynomial) (u : ℂ) (t : ℝ) :
    polarFaceMap P (-f) u t = -polarFaceMap P f u t := by simp [polarFaceMap_def]
@[simp, grind =] theorem polarFaceMapU_neg (P : WeightVec) (f : MixedPolynomial) (t : ℝ) (v : ℂ) :
    polarFaceMapU P (-f) t v = -polarFaceMapU P f t v := by simp [polarFaceMapU_def]

@[simp, grind =] theorem polarPolyLift_neg (P : WeightVec) (f : MixedPolynomial)
    (u : ℂ) (s t : ℝ) : polarPolyLift P (-f) u s t = -polarPolyLift P f u s t := by
  have hsupp : (-f).support = f.support := by ext m; simp [MvPolynomial.mem_support_iff]
  simp [polarPolyLift, hsupp, Finset.sum_neg_distrib]

@[simp, grind =] theorem polarPolyLiftU_neg (P : WeightVec) (f : MixedPolynomial)
    (t s : ℝ) (v : ℂ) : polarPolyLiftU P (-f) t s v = -polarPolyLiftU P f t s v := by
  rw [← polarPolyLift_swapPoly, swapPoly_neg, polarPolyLift_neg, polarPolyLift_swapPoly]

theorem mem_singularSet_swapPoly_iff {f : MixedPolynomial} {u v : ℂ} :
    mkC2 u v ∈ singularSet (swapPoly f) ↔ mkC2 v u ∈ singularSet f := by
  simp only [mem_singularSet_iff, s1_swapPoly, s2_swapPoly, s3_swapPoly, evalMixed_neg,
    evalMixed_swapPoly, neg_eq_zero]; tauto

@[simp, grind =] theorem singularSet_neg (f : MixedPolynomial) :
    singularSet (-f) = singularSet f := by ext z; simp
@[simp, grind =] theorem zeroSet_neg (f : MixedPolynomial) : zeroSet (-f) = zeroSet f := by
  ext z; simp [mem_zeroSet_iff]
@[simp, grind =] theorem faceSupport_neg (P : WeightVec) (f : MixedPolynomial) :
    faceSupport P (-f) = faceSupport P f := by simp [faceSupport_def]
@[simp, grind =] theorem vertexPoly_neg (w : ℕ × ℕ) (f : MixedPolynomial) :
    vertexPoly w (-f) = -vertexPoly w f := by ext m; simp [coeff_vertexPoly]; split_ifs <;> simp

private theorem eq_of_pairwise_slopeGt {l₁ l₂ : List WeightVec}
    (hp₁ : List.Pairwise WeightVec.SlopeGt l₁) (hp₂ : List.Pairwise WeightVec.SlopeGt l₂)
    (hmem : ∀ P, P ∈ l₁ ↔ P ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    exact (List.eq_nil_iff_forall_not_mem.mpr fun P hP ↦
      List.not_mem_nil ((hmem P).mpr hP)).symm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b t₂ =>
      obtain ⟨ha, hpt₁⟩ := List.pairwise_cons.mp hp₁
      obtain ⟨hb, hpt₂⟩ := List.pairwise_cons.mp hp₂
      have hab : a = b := by
        by_contra hne
        have ha_t₂ := (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
        have hb_t₁ :=
          (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
        exact lt_irrefl _ (lt_trans ((WeightVec.slopeGt_def b a).mp (hb a ha_t₂))
          ((WeightVec.slopeGt_def a b).mp (ha b hb_t₁)))
      subst hab; congr 1
      refine ih hpt₁ hpt₂ fun P ↦ ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
      · refine (List.mem_cons.mp ((hmem P).mp (List.mem_cons_of_mem a hP))).resolve_left ?_
        rintro rfl; exact lt_irrefl _ ((WeightVec.slopeGt_def P P).mp (ha P hP))
      · refine (List.mem_cons.mp ((hmem P).mpr (List.mem_cons_of_mem a hP))).resolve_left ?_
        rintro rfl; exact lt_irrefl _ ((WeightVec.slopeGt_def P P).mp (hb P hP))

@[simp, grind =] theorem oneFaceWeights_neg (f : MixedPolynomial) :
    oneFaceWeights (-f) = oneFaceWeights f :=
  eq_of_pairwise_slopeGt (pairwise_slopeGt_oneFaceWeights _) (pairwise_slopeGt_oneFaceWeights _)
    fun P ↦ by simp [mem_oneFaceWeights_iff, isOneFaceWeight_def]

@[simp, grind =] theorem firstWeight_neg (f : MixedPolynomial) :
    firstWeight (-f) = firstWeight f := by
  by_cases h : oneFaceWeights f = []
  · rw [firstWeight_of_nil (by simpa using h), firstWeight_of_nil h]
  · rw [firstWeight_eq_head (by simpa using h), firstWeight_eq_head h]; simp [oneFaceWeights_neg]

@[simp, grind =] theorem lastWeight_neg (f : MixedPolynomial) :
    lastWeight (-f) = lastWeight f := by
  by_cases h : oneFaceWeights f = []
  · rw [lastWeight_of_nil (by simpa using h), lastWeight_of_nil h]
  · rw [lastWeight_eq_getLast (by simpa using h), lastWeight_eq_getLast h]
    simp [oneFaceWeights_neg]

@[simp, grind =] theorem isFaceND_neg_iff {g : MixedPolynomial} : IsFaceND (-g) ↔ IsFaceND g := by
  simp [isFaceND_def]
@[simp, grind =] theorem isIND_neg_iff {f : MixedPolynomial} : IsIND (-f) ↔ IsIND f := by
  simp [isIND_iff_effectiveWeights]
@[simp, grind =] theorem isNice_neg_iff {f : MixedPolynomial} : IsNice (-f) ↔ IsNice f := by
  simp [isNice_def, isNonExtremeVertex_def]

theorem mem_oneFaceWeights_swapPoly_iff {P : WeightVec} {f : MixedPolynomial} :
    swapWeight P ∈ oneFaceWeights (swapPoly f) ↔ P ∈ oneFaceWeights f := by
  rw [mem_oneFaceWeights_iff, mem_oneFaceWeights_iff, isOneFaceWeight_def, isOneFaceWeight_def,
    isPrimitive_swapWeight_iff, faceSupport_swapPoly,
    Finset.card_image_of_injective _ Prod.swap_injective]

theorem oneFaceWeights_swapPoly_eq_nil_iff {f : MixedPolynomial} :
    oneFaceWeights (swapPoly f) = [] ↔ oneFaceWeights f = [] := by
  simp only [List.eq_nil_iff_forall_not_mem]
  exact ⟨fun h P hP ↦ h (swapWeight P) (mem_oneFaceWeights_swapPoly_iff.mpr hP),
    fun h P hP ↦ h (swapWeight P)
      (by rwa [← mem_oneFaceWeights_swapPoly_iff, swapWeight_swapWeight])⟩

theorem firstWeight_swapPoly (f : MixedPolynomial) :
    firstWeight (swapPoly f) = swapWeight (lastWeight f) := by
  by_cases h : oneFaceWeights f = []
  · rw [firstWeight_of_nil (oneFaceWeights_swapPoly_eq_nil_iff.mpr h), lastWeight_of_nil h]
    ext <;> simp
  · have hm1 := firstWeight_mem_of_ne_nil (oneFaceWeights_swapPoly_eq_nil_iff.not.mpr h)
    have hm2 := lastWeight_mem_of_ne_nil h
    refine WeightVec.eq_of_isPrimitive_of_slope_eq (isOneFaceWeight_def _ _ |>.mp
      (mem_oneFaceWeights_iff.mp hm1)).1 (isPrimitive_swapWeight_iff.mpr
        (isOneFaceWeight_def _ _ |>.mp (mem_oneFaceWeights_iff.mp hm2)).1) (le_antisymm ?_ ?_)
    · have hm1' : swapWeight (firstWeight (swapPoly f)) ∈ oneFaceWeights f := by
        rwa [← mem_oneFaceWeights_swapPoly_iff, swapWeight_swapWeight]
      rw [← slope_swapWeight_le_iff, swapWeight_swapWeight]
      exact lastWeight_slope_le_of_mem hm1'
    · exact slope_le_firstWeight_of_mem (mem_oneFaceWeights_swapPoly_iff.mpr hm2)

theorem lastWeight_swapPoly (f : MixedPolynomial) :
    lastWeight (swapPoly f) = swapWeight (firstWeight f) := by
  rw [← swapWeight_swapWeight (lastWeight (swapPoly f)), ← firstWeight_swapPoly, swapPoly_swapPoly]

theorem extremeVertexLeft_swapPoly (f : MixedPolynomial) :
    extremeVertexLeft (swapPoly f) = (extremeVertexRight f).swap := by
  by_cases hf : f = 0
  · subst hf; simp
  · let Q := firstWeight (swapPoly f)
    let P := mkWeightVec (Q.p1 + 1) Q.p2 (Nat.succ_pos _) Q.hp2
    have hgt : Q.slope < P.slope := by
      rw [WeightVec.slope_lt_iff]; simp only [P, mkWeightVec_p1, mkWeightVec_p2]
      have hp2 := Q.hp2; nlinarith
    have hlt : (swapWeight P).slope < (lastWeight f).slope := by
      rw [← slope_swapWeight_lt_iff, swapWeight_swapWeight, ← firstWeight_swapPoly]; exact hgt
    have h1 := faceSupport_eq_extremeVertexLeft_of_slope_gt (swapPoly_eq_zero_iff.not.mpr hf) hgt
    have h2 : faceSupport P (swapPoly f) = {(extremeVertexRight f).swap} := by
      rw [← swapWeight_swapWeight P, faceSupport_swapPoly,
        faceSupport_eq_extremeVertexRight_of_slope_lt hf hlt, Finset.image_singleton]
    exact Finset.singleton_injective (h1.symm.trans h2)

theorem extremeVertexRight_swapPoly (f : MixedPolynomial) :
    extremeVertexRight (swapPoly f) = (extremeVertexLeft f).swap := by
  simpa using congrArg Prod.swap (extremeVertexLeft_swapPoly (swapPoly f)).symm

theorem isFaceND_swapPoly_iff {g : MixedPolynomial} : IsFaceND (swapPoly g) ↔ IsFaceND g := by
  have hsymm : ∀ h : MixedPolynomial, IsFaceND h → IsFaceND (swapPoly h) := fun h hh ↦ by
    rw [isFaceND_def, Set.eq_empty_iff_forall_notMem] at hh ⊢
    rintro z ⟨⟨hzZ, hzS⟩, hzT⟩
    rw [← mkC2_eta z] at hzZ hzS hzT
    rw [mem_zeroSet_iff, evalMixed_swapPoly, ← mem_zeroSet_iff] at hzZ
    rw [mem_singularSet_swapPoly_iff] at hzS
    obtain ⟨hu, hv⟩ := mkC2_mem_torusC2_iff.mp hzT
    exact hh (mkC2 (z 1) (z 0)) ⟨⟨hzZ, hzS⟩, mkC2_mem_torusC2_iff.mpr ⟨hv, hu⟩⟩
  exact ⟨fun h ↦ by simpa using hsymm (swapPoly g) h, hsymm g⟩

theorem isIND_swapPoly_iff {f : MixedPolynomial} : IsIND (swapPoly f) ↔ IsIND f := by
  have hsymm : ∀ h : MixedPolynomial, IsIND h → IsIND (swapPoly h) := fun h hh ↦ by
    obtain ⟨h1, h2, h3⟩ := isIND_iff_effectiveWeights.mp hh
    rw [isIND_iff_effectiveWeights, firstWeight_swapPoly, lastWeight_swapPoly,
      faceFunction_swapPoly, faceFunction_swapPoly]
    refine ⟨?_, ?_, fun P hlo hhi ↦ ?_⟩
    · rw [Set.eq_empty_iff_forall_notMem] at h2 ⊢
      rintro z ⟨⟨hzZ, hzS⟩, hz1⟩; rw [← mkC2_eta z] at hzZ hzS
      rw [mem_zeroSet_iff, evalMixed_swapPoly, ← mem_zeroSet_iff] at hzZ
      exact h2 (mkC2 (z 1) (z 0)) ⟨⟨hzZ, mem_singularSet_swapPoly_iff.mp hzS⟩, by simpa using hz1⟩
    · rw [Set.eq_empty_iff_forall_notMem] at h1 ⊢
      rintro z ⟨⟨hzZ, hzS⟩, hz0⟩; rw [← mkC2_eta z] at hzZ hzS
      rw [mem_zeroSet_iff, evalMixed_swapPoly, ← mem_zeroSet_iff] at hzZ
      exact h1 (mkC2 (z 1) (z 0)) ⟨⟨hzZ, mem_singularSet_swapPoly_iff.mp hzS⟩, by simpa using hz0⟩
    · rw [← swapWeight_swapWeight P, faceFunction_swapPoly, isFaceND_swapPoly_iff]
      exact h3 (swapWeight P)
        (slope_swapWeight_le_iff.mp (by rwa [swapWeight_swapWeight]))
        (slope_swapWeight_le_iff.mp (by rwa [swapWeight_swapWeight]))
  exact ⟨fun h ↦ by simpa using hsymm (swapPoly f) h, hsymm f⟩

theorem isNice_swapPoly_iff {f : MixedPolynomial} : IsNice (swapPoly f) ↔ IsNice f := by
  have hne_v : ∀ h : MixedPolynomial, ∀ w, IsNonExtremeVertex (swapPoly h) w →
      IsNonExtremeVertex h w.swap := fun h w hw ↦ by
    obtain ⟨P, Q, hP, hQ, hPQ, hwP, hwQ⟩ := (isNonExtremeVertex_def _ _).mp hw
    refine (isNonExtremeVertex_def _ _).mpr ⟨swapWeight P, swapWeight Q,
      by rwa [← mem_oneFaceWeights_swapPoly_iff, swapWeight_swapWeight],
      by rwa [← mem_oneFaceWeights_swapPoly_iff, swapWeight_swapWeight],
      fun he ↦ hPQ (by simpa using congrArg swapWeight he), ?_, ?_⟩
    · rw [← swapWeight_swapWeight P, faceSupport_swapPoly, Finset.mem_image] at hwP
      obtain ⟨w₀, hw₀, rfl⟩ := hwP; simpa using hw₀
    · rw [← swapWeight_swapWeight Q, faceSupport_swapPoly, Finset.mem_image] at hwQ
      obtain ⟨w₀, hw₀, rfl⟩ := hwQ; simpa using hw₀
  have hsymm : ∀ h : MixedPolynomial, IsNice h → IsNice (swapPoly h) := fun h hh ↦
    (isNice_def _).mpr fun w hw ↦ by
      have h0 := (isNice_def _).mp hh w.swap (hne_v h w hw)
      rw [Set.eq_empty_iff_forall_notMem] at h0 ⊢
      rintro z ⟨hzZ, hzT⟩; rw [← mkC2_eta z] at hzZ hzT
      rw [show w = w.swap.swap from rfl, vertexPoly_swapPoly, mem_zeroSet_iff, evalMixed_swapPoly,
        ← mem_zeroSet_iff] at hzZ
      obtain ⟨hu, hv⟩ := mkC2_mem_torusC2_iff.mp hzT
      exact h0 (mkC2 (z 1) (z 0)) ⟨hzZ, mkC2_mem_torusC2_iff.mpr ⟨hv, hu⟩⟩
  exact ⟨fun h ↦ by simpa using hsymm (swapPoly f) h, hsymm f⟩

/-- Effective list of $1$-face weight vectors of a mixed polynomial $g$: coincides with
`oneFaceWeights g` whenever $\Gamma_g$ has at least one compact $1$-face, and defaults to
`[mkWeightVec 1 1]` when $\Gamma_g$ consists of a single vertex ($N = 0$). -/
noncomputable def effectiveOneFaceWeights (g : MixedPolynomial) : List WeightVec :=
  if oneFaceWeights g = [] then [mkWeightVec 1 1] else oneFaceWeights g

theorem effectiveOneFaceWeights_def (g : MixedPolynomial) :
    effectiveOneFaceWeights g =
      if oneFaceWeights g = [] then [mkWeightVec 1 1] else oneFaceWeights g := by rfl
theorem effectiveOneFaceWeights_of_ne_nil {g : MixedPolynomial} (h : oneFaceWeights g ≠ []) :
    effectiveOneFaceWeights g = oneFaceWeights g := by simp [effectiveOneFaceWeights_def, h]
theorem effectiveOneFaceWeights_of_eq_nil {g : MixedPolynomial} (h : oneFaceWeights g = []) :
    effectiveOneFaceWeights g = [mkWeightVec 1 1] := by simp [effectiveOneFaceWeights_def, h]
@[simp, grind =] theorem effectiveOneFaceWeights_neg (g : MixedPolynomial) :
    effectiveOneFaceWeights (-g) = effectiveOneFaceWeights g := by
  simp [effectiveOneFaceWeights_def]

theorem firstWeight_mem_effectiveOneFaceWeights (g : MixedPolynomial) :
    firstWeight g ∈ effectiveOneFaceWeights g := by
  by_cases h : oneFaceWeights g = []
  · rw [effectiveOneFaceWeights_of_eq_nil h, firstWeight_of_nil h]; simp
  · rw [effectiveOneFaceWeights_of_ne_nil h]; exact firstWeight_mem_of_ne_nil h

theorem lastWeight_mem_effectiveOneFaceWeights (g : MixedPolynomial) :
    lastWeight g ∈ effectiveOneFaceWeights g := by
  by_cases h : oneFaceWeights g = []
  · rw [effectiveOneFaceWeights_of_eq_nil h, lastWeight_of_nil h]; simp
  · rw [effectiveOneFaceWeights_of_ne_nil h]; exact lastWeight_mem_of_ne_nil h

theorem slope_between_of_mem_effectiveOneFaceWeights {g : MixedPolynomial} {P : WeightVec}
    (hP : P ∈ effectiveOneFaceWeights g) :
    (lastWeight g).slope ≤ P.slope ∧ P.slope ≤ (firstWeight g).slope := by
  by_cases h : oneFaceWeights g = []
  · rw [effectiveOneFaceWeights_of_eq_nil h, List.mem_singleton] at hP
    rw [hP, firstWeight_of_nil h, lastWeight_of_nil h]; exact ⟨le_rfl, le_rfl⟩
  · rw [effectiveOneFaceWeights_of_ne_nil h] at hP
    exact ⟨lastWeight_slope_le_of_mem hP, slope_le_firstWeight_of_mem hP⟩

theorem mem_effectiveOneFaceWeights_swapPoly_iff {P : WeightVec} {g : MixedPolynomial} :
    swapWeight P ∈ effectiveOneFaceWeights (swapPoly g) ↔ P ∈ effectiveOneFaceWeights g := by
  by_cases h : oneFaceWeights g = []
  · rw [effectiveOneFaceWeights_of_eq_nil (oneFaceWeights_swapPoly_eq_nil_iff.mpr h),
      effectiveOneFaceWeights_of_eq_nil h, List.mem_singleton, List.mem_singleton]
    refine ⟨fun he ↦ ?_, fun he ↦ by subst he; ext <;> simp⟩
    ext
    · simpa using congrArg WeightVec.p2 he
    · simpa using congrArg WeightVec.p1 he
  · rw [effectiveOneFaceWeights_of_ne_nil (oneFaceWeights_swapPoly_eq_nil_iff.not.mpr h),
      effectiveOneFaceWeights_of_ne_nil h]
    exact mem_oneFaceWeights_swapPoly_iff

theorem exists_unit_exp (w : ℂ) :
    ∃ t : ℝ, w = (‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
  ⟨Complex.arg w, by simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I w).symm⟩

/-- Polar decomposition of any torus point $z \in (\mathbb{C}^*)^2$ with respect to $P$:
$z = (s^{p_1} u_0, s^{p_2} e^{it_0})$ with $s > 0$, $u_0 \neq 0$, reducing $h_P(z) = 0$ to
`polarFaceMap P h u₀ t₀ = 0`. -/
theorem torusC2_polar_decomp (P : WeightVec) {z : C2} (hz : z ∈ torusC2) :
    ∃ (s : ℝ) (u₀ : ℂ) (t₀ : ℝ), 0 < s ∧ u₀ ≠ 0 ∧
      z = mkC2 ((s : ℂ) ^ P.p1 * u₀) ((s : ℂ) ^ P.p2 * Complex.exp ((t₀ : ℂ) * Complex.I)) ∧
      ∀ h : MixedPolynomial, evalMixed (faceFunction P h) z = 0 ↔ polarFaceMap P h u₀ t₀ = 0 := by
  obtain ⟨hz0, hz1⟩ := mem_torusC2_iff.mp hz
  obtain ⟨t₀, ht₀⟩ := exists_unit_exp (z 1)
  have hr_pos : 0 < ‖z 1‖ := norm_pos_iff.mpr hz1
  set s : ℝ := ‖z 1‖ ^ ((1 : ℝ) / (P.p2 : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hr_pos _
  have hs_pow : s ^ P.p2 = ‖z 1‖ := by
    rw [← Real.rpow_natCast s P.p2, ← Real.rpow_mul hr_pos.le,
      one_div_mul_cancel (Nat.cast_pos.mpr P.hp2).ne', Real.rpow_one]
  have hsc_ne : (s : ℂ) ^ P.p1 ≠ 0 := pow_ne_zero P.p1 (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  set u₀ : ℂ := ((s : ℂ) ^ P.p1)⁻¹ * z 0
  have hz_eq : z = mkC2 ((s : ℂ) ^ P.p1 * u₀)
      ((s : ℂ) ^ P.p2 * Complex.exp ((t₀ : ℂ) * Complex.I)) :=
    ext_C2 (by simp [u₀, mul_inv_cancel_left₀ hsc_ne])
      (by simp only [mkC2_one]; rw [← Complex.ofReal_pow, hs_pow, ← ht₀])
  refine ⟨s, u₀, t₀, hs_pos, mul_ne_zero (inv_ne_zero hsc_ne) hz0, hz_eq, fun h ↦ ?_⟩
  rw [hz_eq, faceFunction_eq_homogPart, evalMixed_homogPart_scale, ← faceFunction_eq_homogPart,
    ← polarFaceMap_def]
  have hsd_ne : (s : ℂ) ^ minRadialDegNat P h ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  exact ⟨fun he ↦ (mul_eq_zero.mp he).resolve_left hsd_ne, fun he ↦ by rw [he, mul_zero]⟩

/-- Symmetric $u$-polar decomposition of $z \in (\mathbb{C}^*)^2$:
$z = (s^{p_1} e^{it_0}, s^{p_2} v_0)$ with $s > 0$, $v_0 \neq 0$, reducing $h_P(z) = 0$ to
`polarFaceMapU P h t₀ v₀ = 0`. -/
theorem torusC2_polar_decompU (P : WeightVec) {z : C2} (hz : z ∈ torusC2) :
    ∃ (s : ℝ) (t₀ : ℝ) (v₀ : ℂ), 0 < s ∧ v₀ ≠ 0 ∧
      z = mkC2 ((s : ℂ) ^ P.p1 * Complex.exp ((t₀ : ℂ) * Complex.I)) ((s : ℂ) ^ P.p2 * v₀) ∧
      ∀ h : MixedPolynomial, evalMixed (faceFunction P h) z = 0 ↔ polarFaceMapU P h t₀ v₀ = 0 := by
  obtain ⟨hz0, hz1⟩ := mem_torusC2_iff.mp hz
  obtain ⟨s, v₀, t₀, hs, hv₀, hz', hiff⟩ :=
    torusC2_polar_decomp (swapWeight P) (mkC2_mem_torusC2_iff.mpr ⟨hz1, hz0⟩)
  have hz_eq : z = mkC2 ((s : ℂ) ^ P.p1 * Complex.exp ((t₀ : ℂ) * Complex.I))
      ((s : ℂ) ^ P.p2 * v₀) :=
    ext_C2 (by simpa using (congrArg (fun w : C2 ↦ w 1) hz'))
      (by simpa using (congrArg (fun w : C2 ↦ w 0) hz'))
  refine ⟨s, t₀, v₀, hs, hv₀, hz_eq, fun h ↦ ?_⟩
  simpa [hz_eq, faceFunction_swapPoly, evalMixed_swapPoly, polarFaceMap_swapPoly] using
    hiff (swapPoly h)

@[simp, grind =] theorem polarPolyLiftU_zero (P : WeightVec) (f : MixedPolynomial) (t : ℝ) (v : ℂ) :
    polarPolyLiftU P f t 0 v = polarFaceMapU P f t v := by
  rw [← polarPolyLift_swapPoly, polarPolyLift_zero, polarFaceMap_swapPoly]

/-- Exact polynomial scaling identity for `polarPolyLiftU`:
$f(s^{p_1} e^{it}, s^{p_2} v) = s^{d(P; f)} \mathrm{polarPolyLiftU}_P(f)(t, s, v)$. -/
theorem evalMixed_scale_eq_polarPolyLiftU (P : WeightVec) (f : MixedPolynomial) (t s : ℝ) (v : ℂ) :
    evalMixed f (mkC2 ((s : ℂ) ^ P.p1 * Complex.exp ((t : ℂ) * Complex.I)) ((s : ℂ) ^ P.p2 * v)) =
      (s : ℂ) ^ minRadialDegNat P f * polarPolyLiftU P f t s v := by
  rw [← polarPolyLift_swapPoly, ← minRadialDegNat_swapPoly P f, ← evalMixed_swapPoly]
  have h := evalMixed_scale_eq_polarPolyLift (swapWeight P) (swapPoly f) v s t
  simpa only [swapWeight_p1, swapWeight_p2] using h

/-- Smoothness (`ContDiff ℝ n`) of `polarPolyLiftU` on $\mathbb{R} \times \mathbb{R} \times
\mathbb{C}$. -/
theorem contDiff_polarPolyLiftU {n : WithTop ℕ∞} (P : WeightVec) (f : MixedPolynomial) :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℂ ↦ polarPolyLiftU P f p.1 p.2.1 p.2.2) := by
  rw [show (fun p : ℝ × ℝ × ℂ ↦ polarPolyLiftU P f p.1 p.2.1 p.2.2) =
      (fun q : ℂ × ℝ × ℝ ↦ polarPolyLift (swapWeight P) (swapPoly f) q.1 q.2.1 q.2.2) ∘
        fun p : ℝ × ℝ × ℂ ↦ (p.2.2, p.2.1, p.1) by funext p; simp [polarPolyLift_swapPoly]]
  exact (contDiff_polarPolyLift (swapWeight P) (swapPoly f)).comp
    ((contDiff_snd.comp contDiff_snd).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst))

/-! ### Radial Euler identity and singularity criterion on face functions -/

/-- Continuous $\mathbb{R}$-linear coordinate assembly $(u, v) \mapsto (u, v) \in \mathbb{C}^2$. -/
noncomputable def mkC2CLM : ℂ × ℂ →L[ℝ] C2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ mkC2 p.1 p.2
      map_add' := fun p q ↦ ext_C2 (by simp) (by simp)
      map_smul' := fun r p ↦ ext_C2 (by simp) (by simp) }

@[simp, grind =] theorem mkC2CLM_apply (p : ℂ × ℂ) : mkC2CLM p = mkC2 p.1 p.2 := by rfl

private theorem hasDerivAt_ofReal_pow (n : ℕ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ n) (n : ℂ) 1 := by
  have heq : (fun r : ℝ ↦ (r : ℂ) ^ n) = fun r : ℝ ↦ ((r ^ n : ℝ) : ℂ) :=
    funext fun r ↦ (Complex.ofReal_pow r n).symm
  rw [heq]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 (hasDerivAt_pow n (1 : ℝ))).congr_deriv
    (by simp)

private theorem hasDerivAt_scaleC2 (P : WeightVec) (z : C2) :
    HasDerivAt (fun r : ℝ ↦ mkC2 ((r : ℂ) ^ P.p1 * z 0) ((r : ℂ) ^ P.p2 * z 1))
      (mkC2 ((P.p1 : ℝ) • z 0) ((P.p2 : ℝ) • z 1)) 1 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ P.p1 * z 0) ((P.p1 : ℝ) • z 0) 1 := by
    simpa [Complex.real_smul] using (hasDerivAt_ofReal_pow P.p1).mul_const (z 0)
  have h2 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ P.p2 * z 1) ((P.p2 : ℝ) • z 1) 1 := by
    simpa [Complex.real_smul] using (hasDerivAt_ofReal_pow P.p2).mul_const (z 1)
  have hprod : HasDerivAt (fun r : ℝ ↦ ((r : ℂ) ^ P.p1 * z 0, (r : ℂ) ^ P.p2 * z 1))
      (((P.p1 : ℝ) • z 0), ((P.p2 : ℝ) • z 1)) 1 := by
    simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
  simpa only [Function.comp_def, mkC2CLM_apply] using mkC2CLM.hasFDerivAt.comp_hasDerivAt 1 hprod

/-- Radial Euler identity for any radially weighted homogeneous component $f_{(d, P)}$. -/
theorem radial_euler_homogPart (P : WeightVec) (d : ℕ) (f : MixedPolynomial) (z : C2) :
    fderiv ℝ (evalMixed (homogPart P d f)) z (mkC2 ((P.p1 : ℝ) • z 0) ((P.p2 : ℝ) • z 1)) =
      (d : ℂ) * evalMixed (homogPart P d f) z := by
  have hz1 : mkC2 (((1 : ℝ) : ℂ) ^ P.p1 * z 0) (((1 : ℝ) : ℂ) ^ P.p2 * z 1) = z := by simp
  let dVec := mkC2 ((P.p1 : ℝ) • z 0) ((P.p2 : ℝ) • z 1)
  have hlhs : HasDerivAt
      (fun r : ℝ ↦ evalMixed (homogPart P d f) (mkC2 ((r : ℂ) ^ P.p1 * z 0) ((r : ℂ) ^ P.p2 * z 1)))
      (fderiv ℝ (evalMixed (homogPart P d f)) z dVec) 1 := by
    have hf : HasFDerivAt (evalMixed (homogPart P d f))
        (fderiv ℝ (evalMixed (homogPart P d f)) z)
        (mkC2 (((1 : ℝ) : ℂ) ^ P.p1 * z 0) (((1 : ℝ) : ℂ) ^ P.p2 * z 1)) := by
      rw [hz1]
      exact (differentiable_evalMixed (homogPart P d f) z).hasFDerivAt
    exact hf.comp_hasDerivAt 1 (hasDerivAt_scaleC2 P z)
  have hrhs : HasDerivAt
      (fun r : ℝ ↦ (r : ℂ) ^ d * evalMixed (homogPart P d f) z)
      ((d : ℂ) * evalMixed (homogPart P d f) z) 1 := by
    simpa using (hasDerivAt_ofReal_pow d).mul_const (evalMixed (homogPart P d f) z)
  have heq : (fun r : ℝ ↦ evalMixed (homogPart P d f)
      (mkC2 ((r : ℂ) ^ P.p1 * z 0) ((r : ℂ) ^ P.p2 * z 1))) =
      fun r : ℝ ↦ (r : ℂ) ^ d * evalMixed (homogPart P d f) z :=
    funext fun r ↦ by rw [evalMixed_homogPart_scale, mkC2_eta]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

/-- Radial Euler identity on face functions $f_P$. -/
theorem radial_euler_faceFunction (P : WeightVec) (f : MixedPolynomial) (z : C2) :
    fderiv ℝ (evalMixed (faceFunction P f)) z (mkC2 ((P.p1 : ℝ) • z 0) ((P.p2 : ℝ) • z 1)) =
      (minRadialDegNat P f : ℂ) * evalMixed (faceFunction P f) z := by
  rw [faceFunction_eq_homogPart]
  exact radial_euler_homogPart P (minRadialDegNat P f) f z

/-- If $g$ is $u$-semiholomorphic and $z = (u_0, v_0)$ with $v_0 \neq 0$ satisfies $g_P(z) = 0$ and
$(g_P)_u(z) = 0$, then $z \in \Sigma_{g_P}$. -/
theorem mem_singularSet_faceFunction_of_pderivU_eq_zero {P : WeightVec} {g : MixedPolynomial}
    (hg : IsUSemiholomorphic g) {z : C2} (hz1 : z 1 ≠ 0)
    (hval : evalMixed (faceFunction P g) z = 0)
    (hdu : evalMixed (pderivU (faceFunction P g)) z = 0) :
    z ∈ singularSet (faceFunction P g) := by
  have hgP : IsUSemiholomorphic (faceFunction P g) := by
    rw [isUSemiholomorphic_def, pderivUbar_def, faceFunction_eq_homogPart, pderiv_homogPart]
    rw [isUSemiholomorphic_def, pderivUbar_def] at hg
    simp [hg]
  rw [mem_singularSet_of_isUSemiholomorphic hgP]
  refine ⟨hdu, ?_⟩
  have hdub : evalMixed (pderivUbar (faceFunction P g)) z = 0 := by
    rw [(isUSemiholomorphic_def _).mp hgP]; simp
  have heuler := radial_euler_faceFunction P g z
  rw [hval, mul_zero, fderiv_evalMixed_apply, hdu, hdub] at heuler
  simp only [mkC2_zero, mkC2_one, zero_mul, add_zero, zero_add, Complex.real_smul, map_mul,
    Complex.conj_ofReal] at heuler
  have hp2_ne : ((P.p2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast P.p2_ne_zero
  have hsum : evalMixed (pderivV (faceFunction P g)) z * z 1 +
      evalMixed (pderivVbar (faceFunction P g)) z * conj (z 1) = 0 := by
    have hfac : ((P.p2 : ℝ) : ℂ) * (evalMixed (pderivV (faceFunction P g)) z * z 1 +
        evalMixed (pderivVbar (faceFunction P g)) z * conj (z 1)) = 0 := by
      linear_combination heuler
    exact (mul_eq_zero.mp hfac).resolve_left hp2_ne
  have heq_neg : evalMixed (pderivV (faceFunction P g)) z * z 1 =
      -(evalMixed (pderivVbar (faceFunction P g)) z * conj (z 1)) :=
    eq_neg_of_add_eq_zero_left hsum
  have hnorm := congrArg norm heq_neg
  simp only [norm_mul, norm_neg, RCLike.norm_conj] at hnorm
  have hnorm_eq : ‖evalMixed (pderivV (faceFunction P g)) z‖ =
      ‖evalMixed (pderivVbar (faceFunction P g)) z‖ :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hz1) hnorm
  rw [evalMixed_s3, hnorm_eq, sub_self, Complex.ofReal_zero]

/-! ### Implicit Function Theorem root-parametrization lemmas (`[Prop 4.5, Thm 4.6]`) -/

private theorem mem_ball_prod_of_Ioo {s₀ t₀ r s t : ℝ}
    (hs : s ∈ Set.Ioo (s₀ - r) (s₀ + r)) (ht : t ∈ Set.Ioo (t₀ - r) (t₀ + r)) :
    (s, t) ∈ Metric.ball (s₀, t₀) r := by
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- One-dimensional Implicit Function Theorem root parametrization (`[Prop 4.5,
AraujoBodeSanchez]`): for a $u$-semiholomorphic polynomial $g$ and simple root $(u_0, e^{it_0})$ of
$g_P$, `polarPolyLift` admits a smooth local root parametrization $U(s, t)$ on
$(-\delta, \delta) \times (t_0 - \varepsilon, t_0 + \varepsilon)$ with $U(0, t_0) = u_0$. -/
theorem exists_polarPolyLift_root_of_isUSemiholomorphic {P : WeightVec} {g : MixedPolynomial}
    (hg : IsUSemiholomorphic g) {u₀ : ℂ} {t₀ : ℝ} (hroot : polarFaceMap P g u₀ t₀ = 0)
    (hdu : evalMixed (pderivU (faceFunction P g))
      (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) ≠ 0) :
    ∃ δ > 0, ∃ ε > 0, ∃ U : ℝ → ℝ → ℂ,
      U 0 t₀ = u₀ ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Ioo (t₀ - ε) (t₀ + ε)) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        polarPolyLift P g (U s t) s t = 0 := by
  set a := evalMixed (pderivU (faceFunction P g)) (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I)))
  have hgP : IsUSemiholomorphic (faceFunction P g) := by
    rw [isUSemiholomorphic_def, pderivUbar_def, faceFunction_eq_homogPart, pderiv_homogPart]
    rw [isUSemiholomorphic_def, pderivUbar_def] at hg; simp [hg]
  let F : (ℝ × ℝ) × ℂ → ℂ := fun q ↦ polarPolyLift P g q.2 q.1.1 q.1.2
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞ω) F Set.univ :=
    contDiffOn_univ.mpr ((contDiff_polarPolyLift P g).comp
      (contDiff_snd.prodMk ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_fst))))
  let embU : ℂ →L[ℝ] C2 := mkC2CLM.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)
  have hemb_apply (u : ℂ) : embU u = mkC2 u 0 := rfl
  have hslice_fderiv : HasFDerivAt (fun u : ℂ ↦ F ((0, t₀), u))
      (ContinuousLinearMap.mul ℝ ℂ a) u₀ := by
    rw [show (fun u : ℂ ↦ F ((0, t₀), u)) =
      fun u : ℂ ↦ evalMixed (faceFunction P g) (mkC2 u (Complex.exp ((t₀ : ℂ) * Complex.I))) by
        funext u; simp [F, polarFaceMap_def]]
    have hemb_deriv : HasFDerivAt (fun u : ℂ ↦ mkC2 u (Complex.exp ((t₀ : ℂ) * Complex.I)))
        embU u₀ := by
      rw [show (fun u : ℂ ↦ mkC2 u (Complex.exp ((t₀ : ℂ) * Complex.I))) =
        fun u ↦ embU u + mkC2 0 (Complex.exp ((t₀ : ℂ) * Complex.I)) by
          funext u; rw [hemb_apply]; apply ext_C2 <;> simp]
      exact embU.hasFDerivAt.add_const _
    refine ((differentiable_evalMixed (faceFunction P g) _).hasFDerivAt.comp u₀
      hemb_deriv).congr_fderiv ?_
    ext du
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, fderiv_evalMixed_apply,
      ContinuousLinearMap.mul_apply', hemb_apply, mkC2_zero, mkC2_one]
    rw [show evalMixed (pderivUbar (faceFunction P g))
      (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0 by
        rw [(isUSemiholomorphic_def _).mp hgP]; simp]; simp [a]
  have hfderiv_inr : fderiv ℝ F ((0, t₀), u₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ =
      ContinuousLinearMap.mul ℝ ℂ a := by
    have hdiffF :=
      ((contDiffOn_univ.mp hF_smooth).contDiffAt (x := ((0, t₀), u₀))).differentiableAt (by simp)
    exact (hdiffF.hasFDerivAt.comp u₀ ((hasFDerivAt_const (0, t₀) u₀).prodMk
      (hasFDerivAt_id u₀))).unique hslice_fderiv
  let mulEquiv : ℂ ≃L[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun x ↦ a * x, invFun := fun x ↦ a⁻¹ * x
          left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hdu, one_mul]
          right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hdu, one_mul]
          map_add' := fun x y ↦ mul_add a x y
          map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_left_comm] }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hinv : (fderiv ℝ F ((0, t₀), u₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ).IsInvertible := by
    rw [hfderiv_inr]; exact ⟨mulEquiv, by ext x; rfl⟩
  have hn : (⊤ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨W, hW_open, hW_mem, hW_smooth⟩ :=
    hF_smooth.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (Set.mem_univ ((0, t₀), u₀))
      hn hinv
  let hFu := hF_smooth.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ ((0, t₀), u₀)))
  let ψ := hFu.implicitFunction hn hinv
  have hev : ∀ᶠ x in 𝓝 ((0 : ℝ), t₀), F (x, ψ x) = 0 := by
    filter_upwards [hFu.eventually_apply_implicitFunction hn hinv] with x hx
    exact hx.trans (by simpa [F] using hroot)
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hW_open.mem_nhds hW_mem) hev)
  refine ⟨r, hr_pos, r, hr_pos, fun s t ↦ ψ (s, t), hFu.implicitFunction_apply_self hn hinv,
    hW_smooth.continuousOn.mono fun p hp ↦
      (hball (mem_ball_prod_of_Ioo (by simpa using hp.1) hp.2)).1,
    fun s hs t ht ↦ (hball (mem_ball_prod_of_Ioo (by simpa using hs) ht)).2⟩

private theorem surjective_fderiv_polarFaceMap {P : WeightVec} {h : MixedPolynomial}
    {u₀ : ℂ} {t₀ : ℝ} (hroot : polarFaceMap P h u₀ t₀ = 0)
    (hreg : mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I)) ∉ singularSet (faceFunction P h)) :
    Function.Surjective (fderiv ℝ (fun p : ℂ × ℝ ↦ polarFaceMap P h p.1 p.2) (u₀, t₀)) := by
  set z₀ := mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))
  have hsurj_H : Function.Surjective (fderiv ℝ (evalMixed (faceFunction P h)) z₀) := by
    by_contra hns; exact hreg (mem_singularSet_iff_not_surjective_fderiv.mpr hns)
  have heuler : fderiv ℝ (evalMixed (faceFunction P h)) z₀
      (mkC2 ((P.p1 : ℝ) • z₀ 0) ((P.p2 : ℝ) • z₀ 1)) = 0 := by
    rw [radial_euler_faceFunction, show evalMixed (faceFunction P h) z₀ = 0 from hroot, mul_zero]
  let Φ : ℂ × ℝ → C2 := fun p ↦ mkC2 p.1 (Complex.exp ((p.2 : ℂ) * Complex.I))
  let DΦ : (ℂ × ℝ) →L[ℝ] C2 :=
    mkC2CLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (Complex.exp ((t₀ : ℂ) * Complex.I) * Complex.I)).comp (ContinuousLinearMap.snd ℝ ℂ ℝ)))
  have hΦ_fderiv : HasFDerivAt Φ DΦ (u₀, t₀) := by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((t₀ : ℂ) * Complex.I) * Complex.I) t₀ := by
      rw [show (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ ↑(Real.cos t) + ↑(Real.sin t) * Complex.I by
          funext t; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]]
      refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ (Real.hasDerivAt_cos t₀)).add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ (Real.hasDerivAt_sin t₀)).mul_const
          Complex.I)).congr_deriv ?_
      rw [Complex.exp_mul_I]; simp only [Complex.ofRealCLM_apply, Complex.ofReal_neg,
        Complex.ofReal_sin, Complex.ofReal_cos]
      ring_nf; rw [Complex.I_sq]; ring
    exact mkC2CLM.hasFDerivAt.comp (u₀, t₀) <|
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.prodMk
        (hexp_d.hasFDerivAt.comp (u₀, t₀) (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt)
  change Function.Surjective (fderiv ℝ (evalMixed (faceFunction P h) ∘ Φ) (u₀, t₀))
  rw [((differentiable_evalMixed (faceFunction P h) z₀).hasFDerivAt.comp (u₀, t₀) hΦ_fderiv).fderiv]
  intro y; obtain ⟨w, hw⟩ := hsurj_H y
  set e₀ := Complex.exp ((t₀ : ℂ) * Complex.I)
  have he₀ : e₀ ≠ 0 := Complex.exp_ne_zero _
  set q := w 1 * e₀⁻¹; set dρ : ℝ := q.re / (P.p2 : ℝ); set dt : ℝ := q.im
  set du : ℂ := w 0 - ((P.p1 : ℝ) * dρ) • u₀
  have hp2_ne : (P.p2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.hp2).ne'
  have hw_decomp : w = DΦ (du, dt) + dρ • mkC2 ((P.p1 : ℝ) • z₀ 0) ((P.p2 : ℝ) • z₀ 1) := by
    change w = mkC2 du (dt • (e₀ * Complex.I)) + dρ • mkC2 ((P.p1 : ℝ) • z₀ 0) ((P.p2 : ℝ) • z₀ 1)
    apply ext_C2
    · simp only [mkC2_add, mkC2_smul_real, mkC2_zero, du, z₀, Complex.real_smul]; push_cast; ring
    · simp only [mkC2_add, mkC2_smul_real, mkC2_one, z₀, Complex.real_smul]
      have hq : (q.re : ℂ) + (q.im : ℂ) * Complex.I = w 1 * e₀⁻¹ := Complex.re_add_im q
      have hp2_dρ : ((P.p2 : ℝ) : ℂ) * (dρ : ℂ) = (q.re : ℂ) := by
        norm_cast; simp [dρ, mul_div_cancel₀ _ hp2_ne]
      calc
        w 1 = (w 1 * e₀⁻¹) * e₀ := by rw [mul_assoc, inv_mul_cancel₀ he₀, mul_one]
        _ = ((q.re : ℂ) + (dt : ℂ) * Complex.I) * e₀ := by rw [← hq]
        _ = (dt : ℂ) * (e₀ * Complex.I) + (dρ : ℂ) * (((P.p2 : ℝ) : ℂ) * e₀) := by
            rw [← hp2_dρ]; ring
  refine ⟨(du, dt), ?_⟩
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  have hadd := map_add (fderiv ℝ (evalMixed (faceFunction P h)) z₀) (DΦ (du, dt))
    (dρ • mkC2 ((P.p1 : ℝ) • z₀ 0) ((P.p2 : ℝ) • z₀ 1))
  rw [← hw_decomp, map_smul, heuler, smul_zero, add_zero] at hadd
  exact hadd.symm.trans hw

private def cross3 (v₁ v₂ : ℂ × ℝ) : ℂ × ℝ :=
  ((⟨v₁.1.im * v₂.2 - v₁.2 * v₂.1.im, v₁.2 * v₂.1.re - v₁.1.re * v₂.2⟩ : ℂ),
    v₁.1.re * v₂.1.im - v₁.1.im * v₂.1.re)
private def dot3 (a b : ℂ × ℝ) : ℝ := a.1.re * b.1.re + a.1.im * b.1.im + a.2 * b.2
private theorem dot3_cross3_left (v₁ v₂ : ℂ × ℝ) : dot3 (cross3 v₁ v₂) v₁ = 0 := by
  simp only [dot3, cross3]; ring
private theorem dot3_cross3_right (v₁ v₂ : ℂ × ℝ) : dot3 (cross3 v₁ v₂) v₂ = 0 := by
  simp only [dot3, cross3]; ring

private theorem dot3_self_eq_zero_iff {w : ℂ × ℝ} : dot3 w w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [dot3]⟩
  simp only [dot3] at h
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    (simp only [Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im]; nlinarith)

private theorem cross3_ne_zero_of_linIndep {v₁ v₂ : ℂ × ℝ}
    (hind : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) : cross3 v₁ v₂ ≠ 0 := by
  intro hc
  have hlagrange : dot3 (cross3 v₁ v₂) (cross3 v₁ v₂) =
      dot3 v₁ v₁ * dot3 v₂ v₂ - (dot3 v₁ v₂) ^ 2 := by simp only [dot3, cross3]; ring
  rw [dot3_self_eq_zero_iff.mpr hc] at hlagrange
  by_cases hv1 : v₁ = 0
  · exact absurd (hind 1 0 (by simp [hv1])).1 one_ne_zero
  · have hv1_pos : 0 < dot3 v₁ v₁ := lt_of_le_of_ne
      (by simp only [dot3]; nlinarith) (Ne.symm (dot3_self_eq_zero_iff.not.mpr hv1))
    set w := dot3 v₁ v₁ • v₂ - dot3 v₁ v₂ • v₁
    have hw0 : dot3 w w = 0 := by
      dsimp only [w, dot3] at hlagrange ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linear_combination -(v₁.1.re * v₁.1.re + v₁.1.im * v₁.1.im + v₁.2 * v₁.2) * hlagrange
    exact hv1_pos.ne' (hind (-dot3 v₁ v₂) (dot3 v₁ v₁)
      (by simpa [w, sub_eq_add_neg, add_comm] using dot3_self_eq_zero_iff.mp hw0)).2

/-- Two-dimensional Implicit Function Theorem root-surface parametrization (`[Theorem 4.6,
AraujoBodeSanchez]`): if $(u_0, e^{it_0})$ is a non-singular root of $h_P$, then `polarPolyLift`
admits a local root surface $(U(s, \tau), T(s, \tau))$ on $(-\delta, \delta) \times (-\varepsilon,
\varepsilon)$ with $(U(0, 0), T(0, 0)) = (u_0, t_0)$ and nontrivial tangent along $\tau$ at $s = 0$.
-/
theorem exists_polarPolyLift_root_surface {P : WeightVec} {h : MixedPolynomial}
    {u₀ : ℂ} {t₀ : ℝ} (hroot : polarFaceMap P h u₀ t₀ = 0)
    (hreg : mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I)) ∉ singularSet (faceFunction P h)) :
    ∃ δ > 0, ∃ ε > 0, ∃ U : ℝ → ℝ → ℂ, ∃ T : ℝ → ℝ → ℝ,
      U 0 0 = u₀ ∧ T 0 0 = t₀ ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-ε) ε) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-ε) ε) ∧
      ContDiffOn ℝ 1 (U 0) (Set.Ioo (-ε) ε) ∧
      ContDiffOn ℝ 1 (T 0) (Set.Ioo (-ε) ε) ∧
      (∀ τ ∈ Set.Ioo (-ε) ε, deriv (U 0) τ ≠ 0 ∨ deriv (T 0) τ ≠ 0) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ τ ∈ Set.Ioo (-ε) ε, polarPolyLift P h (U s τ) s (T s τ) = 0 := by
  set L := fderiv ℝ (fun p : ℂ × ℝ ↦ polarFaceMap P h p.1 p.2) (u₀, t₀)
  have hsurj : Function.Surjective L := surjective_fderiv_polarFaceMap hroot hreg
  obtain ⟨v₁, hv₁⟩ := hsurj 1; obtain ⟨v₂, hv₂⟩ := hsurj Complex.I
  have hind : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have hL := congrArg L hab
    rw [map_add, map_smul, map_smul, hv₁, hv₂, map_zero, Complex.real_smul, Complex.real_smul,
      mul_one] at hL
    exact ⟨by simpa using congrArg Complex.re hL, by simpa using congrArg Complex.im hL⟩
  set w' := cross3 v₁ v₂; have hw'_ne : w' ≠ 0 := cross3_ne_zero_of_linIndep hind
  set w₀ : ℂ × ℝ := w' - (L w').re • v₁ - (L w').im • v₂
  let A : (ℝ × ℝ) × ℂ → ℂ × ℝ × ℝ := fun q ↦
    (u₀ + q.1.2 • w₀.1 + q.2.re • v₁.1 + q.2.im • v₂.1, q.1.1,
      t₀ + q.1.2 * w₀.2 + q.2.re * v₁.2 + q.2.im * v₂.2)
  let F : (ℝ × ℝ) × ℂ → ℂ := (fun p : ℂ × ℝ × ℝ ↦ polarPolyLift P h p.1 p.2.1 p.2.2) ∘ A
  have hA_smooth : ContDiff ℝ (⊤ : ℕ∞ω) A := by
    have hre : ContDiff ℝ (⊤ : ℕ∞ω) fun q : (ℝ × ℝ) × ℂ ↦ q.2.re :=
      Complex.reCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ (⊤ : ℕ∞ω) fun q : (ℝ × ℝ) × ℂ ↦ q.2.im :=
      Complex.imCLM.contDiff.comp contDiff_snd
    have hτ : ContDiff ℝ (⊤ : ℕ∞ω) fun q : (ℝ × ℝ) × ℂ ↦ q.1.2 := contDiff_snd.comp contDiff_fst
    have hs : ContDiff ℝ (⊤ : ℕ∞ω) fun q : (ℝ × ℝ) × ℂ ↦ q.1.1 := contDiff_fst.comp contDiff_fst
    exact (((contDiff_const.add (hτ.smul contDiff_const)).add (hre.smul contDiff_const)).add
      (him.smul contDiff_const)).prodMk <| hs.prodMk <|
      (((contDiff_const.add (hτ.mul contDiff_const)).add (hre.mul contDiff_const)).add
        (him.mul contDiff_const))
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞ω) F Set.univ :=
    contDiffOn_univ.mpr ((contDiff_polarPolyLift P h).comp hA_smooth)
  let B : ℂ →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.smulRight Complex.reCLM v₁.1 +
      ContinuousLinearMap.smulRight Complex.imCLM v₂.1).prod
    (ContinuousLinearMap.smulRight Complex.reCLM v₁.2 +
      ContinuousLinearMap.smulRight Complex.imCLM v₂.2)
  have hB_apply (c : ℂ) : B c = c.re • v₁ + c.im • v₂ := by ext <;> simp [B, add_comm]
  have hslice_fderiv : HasFDerivAt (fun c : ℂ ↦ F ((0, 0), c)) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    rw [show (fun c : ℂ ↦ F ((0, 0), c)) = (fun p : ℂ × ℝ ↦ polarFaceMap P h p.1 p.2) ∘
      fun c : ℂ ↦ (u₀ + c.re • v₁.1 + c.im • v₂.1, t₀ + c.re * v₁.2 + c.im * v₂.2) by
        funext c; simp [F, A]]
    have haff : HasFDerivAt
        (fun c : ℂ ↦ (u₀ + c.re • v₁.1 + c.im • v₂.1, t₀ + c.re * v₁.2 + c.im * v₂.2)) B 0 := by
      rw [show (fun c : ℂ ↦ (u₀ + c.re • v₁.1 + c.im • v₂.1, t₀ + c.re * v₁.2 + c.im * v₂.2)) =
        fun c : ℂ ↦ (u₀, t₀) + B c by funext c; ext <;> simp [B, add_assoc]]
      exact ((hasFDerivAt_const (u₀, t₀) (0 : ℂ)).add B.hasFDerivAt).congr_fderiv (zero_add B)
    have hdiff_pf : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ polarFaceMap P h p.1 p.2) (u₀, t₀) := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℂ × ℝ ↦ polarFaceMap P h p.1 p.2) := by
        rw [show (fun p : ℂ × ℝ ↦ polarFaceMap P h p.1 p.2) =
          fun p : ℂ × ℝ ↦ polarPolyLift P h p.1 0 p.2 by funext p; simp]
        exact (contDiff_polarPolyLift P h).comp
          (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
      exact hcd.contDiffAt.differentiableAt (by simp)
    have h0_pt : (u₀ + (0 : ℂ).re • v₁.1 + (0 : ℂ).im • v₂.1,
        t₀ + (0 : ℂ).re * v₁.2 + (0 : ℂ).im * v₂.2) = (u₀, t₀) := by simp
    rw [← h0_pt] at hdiff_pf
    refine (hdiff_pf.hasFDerivAt.comp 0 haff).congr_fderiv ?_
    ext c
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply]
    rw [h0_pt, hB_apply, map_add, map_smul, map_smul, hv₁, hv₂, Complex.real_smul,
      Complex.real_smul, mul_one, Complex.re_add_im]
  have hfderiv_inr : fderiv ℝ F ((0, 0), 0) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ =
      ContinuousLinearMap.id ℝ ℂ := by
    have hdiffF :=
      ((contDiffOn_univ.mp hF_smooth).contDiffAt (x := ((0, 0), 0))).differentiableAt (by simp)
    exact (hdiffF.hasFDerivAt.comp 0 ((hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) (0 : ℂ)).prodMk
      (hasFDerivAt_id 0))).unique hslice_fderiv
  have hinv : (fderiv ℝ F ((0, 0), 0) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℂ).IsInvertible := by
    rw [hfderiv_inr]; exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, rfl⟩
  have hn : (⊤ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨W, hW_open, hW_mem, hW_smooth⟩ := hF_smooth.exists_isOpen_contDiffOn_implicitFunction
    isOpen_univ (Set.mem_univ (((0 : ℝ), (0 : ℝ)), (0 : ℂ))) hn hinv
  let hFu :=
    hF_smooth.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (((0 : ℝ), (0 : ℝ)), (0 : ℂ))))
  let ψ := hFu.implicitFunction hn hinv
  have hψ_self : ψ (0, 0) = 0 := hFu.implicitFunction_apply_self hn hinv
  have hev : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), F (x, ψ x) = 0 := by
    filter_upwards [hFu.eventually_apply_implicitFunction hn hinv] with x hx
    exact hx.trans (by simpa [F, A] using hroot)
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hW_open.mem_nhds hW_mem) hev)
  let U : ℝ → ℝ → ℂ := fun s τ ↦ u₀ + τ • w₀.1 + (ψ (s, τ)).re • v₁.1 + (ψ (s, τ)).im • v₂.1
  let T : ℝ → ℝ → ℝ := fun s τ ↦ t₀ + τ * w₀.2 + (ψ (s, τ)).re * v₁.2 + (ψ (s, τ)).im * v₂.2
  have hsub_W : Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r ⊆ W := fun p hp ↦
    (hball (mem_ball_prod_of_Ioo (by simpa using hp.1) (by simpa using hp.2))).1
  have hψ_cont : ContinuousOn ψ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r) :=
    hW_smooth.continuousOn.mono hsub_W
  have hψ0_cd : ContDiffOn ℝ 1 (fun τ : ℝ ↦ ψ (0, τ)) (Set.Ioo (-r) r) :=
    (hW_smooth.of_le le_top).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hτ ↦ hsub_W ⟨⟨by linarith, hr_pos⟩, hτ⟩
  have hre_cd := Complex.reCLM.contDiff.comp_contDiffOn hψ0_cd
  have him_cd := Complex.imCLM.contDiff.comp_contDiffOn hψ0_cd
  have hU0_cd : ContDiffOn ℝ 1 (U 0) (Set.Ioo (-r) r) :=
    (((contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)).add
      (hre_cd.smul contDiffOn_const)).add (him_cd.smul contDiffOn_const))
  have hT0_cd : ContDiffOn ℝ 1 (T 0) (Set.Ioo (-r) r) :=
    (((contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)).add
      (hre_cd.mul contDiffOn_const)).add (him_cd.mul contDiffOn_const))
  have hderiv_ne : ∀ τ ∈ Set.Ioo (-r) r, deriv (U 0) τ ≠ 0 ∨ deriv (T 0) τ ≠ 0 := by
    intro τ hτ; by_contra hboth; push Not at hboth
    have hU_da : HasDerivAt (U 0) 0 τ := by
      simpa [hboth.1] using ((hU0_cd.contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt
        one_ne_zero).hasDerivAt
    have hT_da : HasDerivAt (T 0) 0 τ := by
      simpa [hboth.2] using ((hT0_cd.contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt
        one_ne_zero).hasDerivAt
    let g : ℝ → ℝ := fun x ↦
      w'.1.re * (U 0 x - u₀).re + w'.1.im * (U 0 x - u₀).im + w'.2 * (T 0 x - t₀)
    have hg_eq : g = fun x ↦ dot3 w' w' * x := by
      funext x
      have hv1 := dot3_cross3_left v₁ v₂; have hv2 := dot3_cross3_right v₁ v₂
      simp only [g, U, T, w₀, dot3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] at hv1 hv2 ⊢
      linear_combination (x * -(L w').re + (ψ (0, x)).re) * hv1 +
        (x * -(L w').im + (ψ (0, x)).im) * hv2
    have hre_da : HasDerivAt (fun x ↦ (U 0 x - u₀).re) 0 τ :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hU_da.sub_const u₀)).congr_deriv
        (map_zero Complex.reCLM)
    have him_da : HasDerivAt (fun x ↦ (U 0 x - u₀).im) 0 τ :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hU_da.sub_const u₀)).congr_deriv
        (map_zero Complex.imCLM)
    have hg_da0 : HasDerivAt g 0 τ :=
      (((hre_da.const_mul w'.1.re).add (him_da.const_mul w'.1.im)).add
        ((hT_da.sub_const t₀).const_mul w'.2)).congr_deriv (by ring)
    have hg_da1 : HasDerivAt g (dot3 w' w') τ := by
      rw [hg_eq]
      exact ((hasDerivAt_id τ).const_mul (dot3 w' w')).congr_deriv (mul_one _)
    exact hw'_ne (dot3_self_eq_zero_iff.mp (hg_da1.unique hg_da0))
  refine ⟨r, hr_pos, r, hr_pos, U, T, by simp [U, hψ_self], by simp [T, hψ_self], ?_, ?_,
    hU0_cd, hT0_cd, hderiv_ne, fun s hs τ hτ ↦
      (hball (mem_ball_prod_of_Ioo (by simpa using hs) (by simpa using hτ))).2⟩
  · exact (((continuousOn_const.add (continuousOn_snd.smul continuousOn_const)).add
      ((Complex.continuous_re.comp_continuousOn hψ_cont).smul continuousOn_const)).add
      ((Complex.continuous_im.comp_continuousOn hψ_cont).smul continuousOn_const))
  · exact (((continuousOn_const.add (continuousOn_snd.mul continuousOn_const)).add
      ((Complex.continuous_re.comp_continuousOn hψ_cont).mul continuousOn_const)).add
      ((Complex.continuous_im.comp_continuousOn hψ_cont).mul continuousOn_const))

/-- Symmetric $u$-polar two-dimensional Implicit Function Theorem root-surface parametrization: if
$(e^{it_0}, v_0)$ is a non-singular root of $h_P$, then `polarPolyLiftU` admits a local root
surface $(T(s, \tau), V(s, \tau))$ with $(T(0, 0), V(0, 0)) = (t_0, v_0)$, $C^1$ boundary curve,
and non-vanishing tangent along $\tau$ at $s = 0$. -/
theorem exists_polarPolyLiftU_root_surface {P : WeightVec} {h : MixedPolynomial}
    {t₀ : ℝ} {v₀ : ℂ} (hroot : polarFaceMapU P h t₀ v₀ = 0)
    (hreg : mkC2 (Complex.exp ((t₀ : ℂ) * Complex.I)) v₀ ∉ singularSet (faceFunction P h)) :
    ∃ δ > 0, ∃ ε > 0, ∃ T : ℝ → ℝ → ℝ, ∃ V : ℝ → ℝ → ℂ,
      T 0 0 = t₀ ∧ V 0 0 = v₀ ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-ε) ε) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-ε) ε) ∧
      ContDiffOn ℝ 1 (T 0) (Set.Ioo (-ε) ε) ∧
      ContDiffOn ℝ 1 (V 0) (Set.Ioo (-ε) ε) ∧
      (∀ τ ∈ Set.Ioo (-ε) ε, deriv (T 0) τ ≠ 0 ∨ deriv (V 0) τ ≠ 0) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ τ ∈ Set.Ioo (-ε) ε, polarPolyLiftU P h (T s τ) s (V s τ) = 0 := by
  have hroot' : polarFaceMap (swapWeight P) (swapPoly h) v₀ t₀ = 0 := by rwa [polarFaceMap_swapPoly]
  have hreg' : mkC2 v₀ (Complex.exp ((t₀ : ℂ) * Complex.I)) ∉
      singularSet (faceFunction (swapWeight P) (swapPoly h)) := by
    rwa [faceFunction_swapPoly, mem_singularSet_swapPoly_iff]
  obtain ⟨δ, hδ, ε, hε, V, T, hV0, hT0, hVc, hTc, hV0c, hT0c, hd, hsol⟩ :=
    exists_polarPolyLift_root_surface hroot' hreg'
  refine ⟨δ, hδ, ε, hε, T, V, hT0, hV0, hTc, hVc, hT0c, hV0c, fun τ hτ ↦ (hd τ hτ).symm,
    fun s hs τ hτ ↦ ?_⟩
  rw [← polarPolyLift_swapPoly]; exact hsol s hs τ hτ

/-! ### Coordinate-axis face transport across extreme weight slopes (`\eqref{equivtheoremeq5}`) -/

/-- Axis-transport lemma at $\{u = 0\}$ (`\eqref{equivtheoremeq5}`, line 1369): if
$h_{P_1}(0, v) \neq 0$ and $P_1.\mathrm{slope} < P.\mathrm{slope}$, then
$h_P = (h(0, v))_P = h_{P_1}(0, v)$. -/
theorem faceFunction_eq_restrictUZero_faceFunction_of_slope_gt {P₁ P : WeightVec}
    {h : MixedPolynomial} (hne : restrictUZero (faceFunction P₁ h) ≠ 0)
    (hgt : P₁.slope < P.slope) :
    faceFunction P (restrictUZero h) = restrictUZero (faceFunction P₁ h) ∧
      faceFunction P h = restrictUZero (faceFunction P₁ h) := by
  have h1 : faceFunction P (restrictUZero h) = restrictUZero (faceFunction P₁ h) :=
    (faceFunction_restrictUZero_eq P P₁ h).trans (restrictUZero_faceFunction_eq_of_ne_zero hne).symm
  obtain ⟨w₀, hw₀⟩ := radialSupport_nonempty_iff.mpr hne
  rw [radialSupport_restrictUZero, Finset.mem_filter, radialSupport_faceFunction] at hw₀
  obtain ⟨hw₀_fs, hw₀_1⟩ := hw₀
  have hfs_P : faceSupport P h = {w₀} := by
    ext w
    rw [mem_faceSupport_iff_forall_le, Finset.mem_singleton]
    have hsl : P₁.p1 * P.p2 < P.p1 * P₁.p2 := WeightVec.slope_lt_iff.mp hgt
    constructor
    · rintro ⟨hw, hle⟩
      have hle_P₁ := (mem_faceSupport_iff_forall_le.mp hw₀_fs).2 w hw
      have hle_P := hle w₀ (mem_faceSupport_iff.mp hw₀_fs).1
      simp only [radialWeight_def, hw₀_1, mul_zero, zero_add] at hle_P₁ hle_P
      by_cases hw1 : w.1 = 0
      · rw [hw1, mul_zero, zero_add] at hle_P₁ hle_P
        have hp2 := P.hp2; have hp2' := P₁.hp2
        exact Prod.ext (hw1.trans hw₀_1.symm) (by nlinarith)
      · exfalso
        have hw1_pos : 0 < w.1 := Nat.pos_of_ne_zero hw1
        zify at hle_P₁ hle_P hsl hw1_pos
        nlinarith
    · rintro rfl
      refine ⟨(mem_faceSupport_iff.mp hw₀_fs).1, fun w hw ↦ ?_⟩
      have hle_P₁ := (mem_faceSupport_iff_forall_le.mp hw₀_fs).2 w hw
      simp only [radialWeight_def, hw₀_1, mul_zero, zero_add] at hle_P₁ ⊢
      have hp2 := P₁.hp2
      zify at hle_P₁ hsl ⊢
      nlinarith
  have hvp : vertexPoly w₀ h = restrictUZero (faceFunction P₁ h) := by
    ext m
    rw [coeff_vertexPoly, coeff_restrictUZero, coeff_faceFunction]
    by_cases hm : m ∈ h.support
    · by_cases h0 : m 0 = 0 ∧ m 1 = 0
      · have hm1 : (radialExp m).1 = 0 := by simp [h0.1, h0.2]
        have hiff : radialExp m = w₀ ↔ monomialRadialDeg P₁ m = minRadialDegNat P₁ h := by
          rw [← (mem_faceSupport_iff.mp hw₀_fs).2, monomialRadialDeg_def, radialWeight_def,
            radialWeight_def, hm1, hw₀_1, mul_zero, zero_add]
          have hp2 := P₁.hp2
          exact ⟨fun he ↦ by rw [he]; simp, fun he ↦ Prod.ext (hm1.trans hw₀_1.symm) (by nlinarith)⟩
        simp [h0, hiff]
      · have hne_w : radialExp m ≠ w₀ := fun he ↦ h0 <| by
          have hs : m 0 + m 1 = 0 := by simpa [radialExp_fst, hw₀_1] using congrArg Prod.fst he
          omega
        simp [h0, hne_w]
    · have hc0 : h.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
      split_ifs <;> simp [hc0]
  exact ⟨h1, (faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs_P).trans hvp⟩

/-- Axis-transport lemma at $\{v = 0\}$: if $h_{P_N}(u, 0) \neq 0$ and
$P.\mathrm{slope} < P_N.\mathrm{slope}$, then $h_P = (h(u, 0))_P = h_{P_N}(u, 0)$. -/
theorem faceFunction_eq_restrictVZero_faceFunction_of_slope_lt {Pₙ P : WeightVec}
    {h : MixedPolynomial} (hne : restrictVZero (faceFunction Pₙ h) ≠ 0)
    (hlt : P.slope < Pₙ.slope) :
    faceFunction P (restrictVZero h) = restrictVZero (faceFunction Pₙ h) ∧
      faceFunction P h = restrictVZero (faceFunction Pₙ h) := by
  have hne' : restrictUZero (faceFunction (swapWeight Pₙ) (swapPoly h)) ≠ 0 := by
    rwa [faceFunction_swapPoly, restrictUZero_swapPoly, Ne, swapPoly_eq_zero_iff]
  obtain ⟨h1, h2⟩ := faceFunction_eq_restrictUZero_faceFunction_of_slope_gt hne'
    (slope_swapWeight_lt_iff.mpr hlt)
  rw [restrictUZero_swapPoly, faceFunction_swapPoly, faceFunction_swapPoly,
    restrictUZero_swapPoly] at h1
  rw [faceFunction_swapPoly, faceFunction_swapPoly, restrictUZero_swapPoly] at h2
  exact ⟨by simpa using congrArg swapPoly h1, by simpa using congrArg swapPoly h2⟩

end Papers.arxiv_2306_02905
