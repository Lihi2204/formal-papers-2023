module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Papers.arxiv_2312_12931.ComplexSphericalHarmonics
public import Papers.arxiv_2312_12931.ComplexZonalHarmonics

import PaperLib.Analysis.OrthogonalPolynomials.JacobiMaximum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Topology.Compactification.OnePoint.Antipode

/-!
# Real Spherical and Hyperbolic Zonal Shadows

Formalization of Section 6.3 (`l.1460–1539`, `\label{cor:zonalsphere}` and
`\label{cor:zonalpropertieshyp}`) of Annika Moucha, *Spectral synthesis of the invariant Laplacian
and complexified spherical harmonics* (`arXiv:2312.12931`), proved under standard Lean axioms:

* Bridge & Jacobi: `complexDot3_omegaToComplexSphere_coeProd`, `zonalSphere`, `zonalDisc`,
  `zonalSphere_eq_pfmZero_omegaTzw`, `zonalSphere_eq_jacobiPoly`, `zonalSphere_eq_jacobiPoly_inner`,
  `zonalDisc_eq_pfmZero_omegaTzw`, `complexDot3_omegaToComplexSphere_ellDisc`,
  `zonalDisc_eq_jacobiPoly`.
* `\label{cor:zonalsphere}` (a)–(h) and `\label{cor:zonalpropertieshyp}` (a)–(f): eigenspace
  membership and uniqueness (`existsUnique_smul_zonalSphereRight`,
  `existsUnique_smul_zonalDiscRight`), invariance (`zonalSphere_rigidMotion`, `zonalDisc_aut`),
  symmetry, diagonal value `2m + 1`, real-valuedness, reproducing property, `‖Z_m^S‖ ≤ 2m + 1`,
  and orthonormal-basis sum expansions (`zonalSphere_eq_sum_*`, `zonalDisc_eq_sum_*`).

Source discrepancies: `\label{eq:zonalonsphere}` (`l.1479`) and `l.1524` include an extra $(-1)^m$
before $P_m^{(0,0)}$; `\label{cor:zonalpropertieshyp}`(f) (`l.1535`) writes $\overline{e_j(u)}$
instead of $\overline{e_j(-u)}$. Both are corrected here.
-/

public section

open Filter Finset Function Matrix MeasureTheory Metric OnePoint Set TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold MatrixGroups Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

private lemma two_mul_nat_add_one_ne_zero (m : ℕ) : (2 * (m : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (by positivity : (2 * (m : ℝ) + 1) ≠ 0)

private lemma coe_finset_sum_holomorphic {ι : Type*} (f : ι → holomorphicFunctionsOmega)
    (s : Finset ι) : ((∑ i ∈ s, f i : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) =
      ∑ i ∈ s, (f i : C(OmegaDomain, ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a : C(OmegaDomain, ℂ)) + ·) ih

private lemma neg_one_pow_natAbs_eq_zpow (j : ℤ) : (-1 : ℂ) ^ j.natAbs = (-1 : ℂ) ^ j := by
  rcases Int.eq_nat_or_neg j with ⟨d, rfl | rfl⟩
  · simp
  · rw [Int.natAbs_neg, Int.natAbs_natCast, _root_.zpow_neg, zpow_natCast, ← inv_pow]; norm_num

private lemma neg_one_pow_sq (m : ℕ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← mul_pow, mul_neg_one, neg_neg, one_pow]

private lemma jacobiPoly_zero_zero_eval_ofReal (m : ℕ) (x : ℝ) :
    (Polynomial.jacobiPoly ℂ 0 0 m).eval (x : ℂ) =
      (((Polynomial.jacobiPoly ℝ 0 0 m).eval x : ℝ) : ℂ) := by
  rw [← show (Polynomial.jacobiPoly ℝ 0 0 m).map Complex.ofRealHom =
      Polynomial.jacobiPoly ℂ 0 0 m by simp, Polynomial.eval_map]
  exact Polynomial.eval₂_hom Complex.ofRealHom x

private lemma norm_one_sub_mul_conj_sq_sub (a b : ℂ) :
    ‖1 - a * conj b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp_rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-! ### 1. Cross-ratio / `complexDot3` bridge and Jacobi representations -/

/-- Nonvanishing of `1 - t` for the affine cross-ratio `t = ((u - z) * (v - w)) / ((1 - z * v) *
(1 - u * w))` when `z * w ≠ 1`, `u * v ≠ 1`, `z * v ≠ 1`, and `u * w ≠ 1`. -/
theorem one_sub_coeProd_crossRatio_ne_zero {z w u v : ℂ} (hzw : z * w ≠ 1) (huv : u * v ≠ 1)
    (hzv : z * v ≠ 1) (huw : u * w ≠ 1) :
    1 - ((u - z) * (v - w)) / ((1 - z * v) * (1 - u * w)) ≠ 0 := by
  have hden : (1 - z * v) * (1 - u * w) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hzv.symm) (sub_ne_zero.mpr huw.symm)
  rw [show 1 - ((u - z) * (v - w)) / ((1 - z * v) * (1 - u * w)) =
      ((1 - z * w) * (1 - u * v)) / ((1 - z * v) * (1 - u * w)) by field_simp [hden]; ring]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hzw.symm) (sub_ne_zero.mpr huv.symm)) hden

/-- Exact bridge (`l.1350–1356`) between the `ℂ³`-bilinear form `complexDot3` on
$\mathbb{S}_{\mathbb{C}}^2$ and the affine cross-ratio
`t = ((u - z) * (v - w)) / ((1 - z * v) * (1 - u * w))`:
$$\langle S(z, w), S(u, v) \rangle = \frac{1 + t}{1 - t}.$$ -/
theorem complexDot3_omegaToComplexSphere_coeProd {z w u v : ℂ} (hzw : z * w ≠ 1) (huv : u * v ≠ 1)
    (hzv : z * v ≠ 1) (huw : u * w ≠ 1) :
    let t := ((u - z) * (v - w)) / ((1 - z * v) * (1 - u * w))
    complexDot3 (omegaToComplexSphereCoords (coeProdOmega z w hzw))
      (omegaToComplexSphereCoords (coeProdOmega u v huv)) = (1 + t) / (1 - t) := by
  intro t
  have h1zw : 1 - z * w ≠ 0 := sub_ne_zero.mpr hzw.symm
  have h1uv : 1 - u * v ≠ 0 := sub_ne_zero.mpr huv.symm
  have hden : (1 - z * v) * (1 - u * w) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hzv.symm) (sub_ne_zero.mpr huw.symm)
  have ht : (1 + t) / (1 - t) = ((1 - z * v) * (1 - u * w) + (u - z) * (v - w)) /
      ((1 - z * w) * (1 - u * v)) := by
    have h1t : (1 - z * v) * (1 - u * w) - (u - z) * (v - w) ≠ 0 := by
      rw [show (1 - z * v) * (1 - u * w) - (u - z) * (v - w) = (1 - z * w) * (1 - u * v) by ring]
      exact mul_ne_zero h1zw h1uv
    dsimp only [t]; field_simp [hden, h1t]; ring
  rw [omegaToComplexSphereCoords_coeProdOmega, omegaToComplexSphereCoords_coeProdOmega,
    complexDot3_apply, ht]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [h1zw, h1uv]; ring_nf; rw [Complex.I_sq]; ring

/-- The spherical zonal harmonic $Z_m^{\widehat{\mathbb{C}}}(z, u) :=
Z_m(\ell_{\widehat{\mathbb{C}}}(z), \ell_{\widehat{\mathbb{C}}}(u))$ on
$\widehat{\mathbb{C}} \times \widehat{\mathbb{C}}$ (`\label{cor:zonalsphere}`, `l.1475`). -/
def zonalSphere (m : ℕ) (z u : OnePoint ℂ) : ℂ := complexZonalHarmonic m (ellHatC z) (ellHatC u)

theorem zonalSphere_def (m : ℕ) (z u : OnePoint ℂ) :
    zonalSphere m z u = complexZonalHarmonic m (ellHatC z) (ellHatC u) := by rw [zonalSphere]

/-- The hyperbolic zonal harmonic $Z_m^{\mathbb{D}}(z, u) :=
Z_m(\ell_{\mathbb{D}}(z), \ell_{\mathbb{D}}(u))$ on $\mathbb{D} \times \mathbb{D}$
(`\label{cor:zonalpropertieshyp}`, `l.1520`). -/
def zonalDisc (m : ℕ) (z u : Complex.UnitDisc) : ℂ :=
  complexZonalHarmonic m (ellDisc z) (ellDisc u)

theorem zonalDisc_def (m : ℕ) (z u : Complex.UnitDisc) :
    zonalDisc m z u = complexZonalHarmonic m (ellDisc z) (ellDisc u) := by rw [zonalDisc]

/-- Pullback representation (`l.1479`) of $Z_m^{\widehat{\mathbb{C}}}(z, u)$ for `u : ℂ`:
$Z_m^{\widehat{\mathbb{C}}}(z, u) =
(2m + 1) P_0^{-m}(T_{u, -\bar{u}}(\ell_{\widehat{\mathbb{C}}}(z)))$. -/
theorem zonalSphere_eq_pfmZero_omegaTzw (m : ℕ) (z : OnePoint ℂ) (u : ℂ) :
    zonalSphere m z (u : OnePoint ℂ) = (2 * (m : ℂ) + 1) *
      pfmFun m 0 (omegaTzw u (-conj u) (mul_neg_conj_ne_one u) (ellHatC z)) := by
  rw [zonalSphere_def, show ellHatC (u : OnePoint ℂ) =
    coeProdOmega u (-conj u) (mul_neg_conj_ne_one u) from
      OmegaDomain.ext (by simp [negConjOnePoint_coe])]
  exact complexZonalHarmonic_eq_pfmZero_omegaTzw m (ellHatC z) (mul_neg_conj_ne_one u)

/-- Pullback representation of $Z_m^{\widehat{\mathbb{C}}}(z, u)$ for nonzero `u : OnePoint ℂ`
(including `u = ∞`) via `omegaTzwTilde`. -/
theorem zonalSphere_eq_pfmZero_omegaTzwTilde (m : ℕ) (z : OnePoint ℂ) {u : OnePoint ℂ}
    (hu : u ≠ ((0 : ℂ) : OnePoint ℂ)) :
    zonalSphere m z u = (2 * (m : ℂ) + 1) * pfmFun m 0 (omegaTzwTilde u (negConjOnePoint u) hu
      (fun h ↦ hu (by simpa using congrArg negConjOnePoint h)) (ellHatC u).mem_omegaSet
      (ellHatC z)) := by
  rw [zonalSphere_def]
  have hu_pt : ellHatC u = OmegaDomain.mk (u, negConjOnePoint u) (ellHatC u).mem_omegaSet := rfl
  conv_lhs => rw [hu_pt]
  exact complexZonalHarmonic_eq_pfmZero_omegaTzwTilde m (ellHatC z) hu
    (fun h ↦ hu (by simpa using congrArg negConjOnePoint h)) (ellHatC u).mem_omegaSet

private lemma zonal_coeProd_eq_jacobiPoly {m : ℕ} {z w u v : ℂ} (hzw : z * w ≠ 1) (huv : u * v ≠ 1)
    (h1uz : 1 - v * z ≠ 0) (h1zu : 1 - u * w ≠ 0) :
    complexZonalHarmonic m (coeProdOmega z w hzw) (coeProdOmega u v huv) =
      (2 * (m : ℂ) + 1) * (Polynomial.jacobiPoly ℂ 0 0 m).eval
        (complexDot3 (omegaToComplexSphereCoords (coeProdOmega z w hzw))
          (omegaToComplexSphereCoords (coeProdOmega u v huv))) := by
  let a := (u - z) / (1 - v * z); let b := (v - w) / (1 - u * w)
  have hab : a * b ≠ 1 := fun h ↦
    mul_ne_zero (sub_ne_zero.mpr hzw.symm) (sub_ne_zero.mpr huv.symm) <| by
      have hm := congrArg (· * ((1 - v * z) * (1 - u * w))) h
      dsimp only [a, b] at hm; rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero h1uz h1zu),
        one_mul] at hm; linear_combination -hm
  rw [complexZonalHarmonic_eq_pfmZero_omegaTzw m _ huv,
    show omegaTzw u v huv (coeProdOmega z w hzw) = coeProdOmega a b hab from
      OmegaDomain.ext (omegaTzw_coeProd_of_ne u v huv hzw h1uz h1zu),
    pfmFun_coeProd_eq_jacobiPoly (Nat.zero_le m) hab]
  simp only [Int.natAbs_zero, pow_zero, div_one, Nat.cast_zero, Nat.sub_zero, le_refl, ↓reduceIte,
    mul_one]
  have htab : a * b = ((u - z) * (v - w)) / ((1 - z * v) * (1 - u * w)) := by
    dsimp only [a, b]; rw [div_mul_div_comm]; ring_nf
  have hdot := complexDot3_omegaToComplexSphere_coeProd hzw huv
    (fun h ↦ h1uz (by linear_combination -h)) (fun h ↦ h1zu (by linear_combination -h))
  dsimp only at hdot; rw [← htab] at hdot
  rw [show (a * b + 1) / (a * b - 1) = -((1 + a * b) / (1 - a * b)) by
      field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm]; ring,
    Polynomial.jacobiPoly_eval_neg, hdot, ← mul_assoc ((-1 : ℂ) ^ m) ((-1 : ℂ) ^ m),
    neg_one_pow_sq, one_mul]

private lemma zonalSphere_eq_jacobiPoly_of_coe_ne {m : ℕ} {z u : ℂ} (hzu : 1 + z * conj u ≠ 0) :
    zonalSphere m (z : OnePoint ℂ) (u : OnePoint ℂ) =
      (2 * (m : ℂ) + 1) * (Polynomial.jacobiPoly ℂ 0 0 m).eval
        (complexDot3 (omegaToComplexSphereCoords (ellHatC (z : OnePoint ℂ)))
          (omegaToComplexSphereCoords (ellHatC (u : OnePoint ℂ)))) := by
  have h1uz : 1 - (-conj u) * z ≠ 0 := by rw [neg_mul, sub_neg_eq_add, mul_comm]; exact hzu
  have h1zu : 1 - u * (-conj z) ≠ 0 := by
    have hc : conj (1 + z * conj u) ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hzu
    simp only [map_add, map_one, map_mul, Complex.conj_conj, mul_comm] at hc
    rwa [mul_neg, sub_neg_eq_add]
  rw [zonalSphere_def,
    show ellHatC (z : OnePoint ℂ) = coeProdOmega z (-conj z) (mul_neg_conj_ne_one z) from
      OmegaDomain.ext (by simp [negConjOnePoint_coe]),
    show ellHatC (u : OnePoint ℂ) = coeProdOmega u (-conj u) (mul_neg_conj_ne_one u) from
      OmegaDomain.ext (by simp [negConjOnePoint_coe])]
  exact zonal_coeProd_eq_jacobiPoly (mul_neg_conj_ne_one z) (mul_neg_conj_ne_one u) h1uz h1zu

private lemma continuous_zonalSphere_left (m : ℕ) (u : OnePoint ℂ) :
    Continuous (fun z : OnePoint ℂ ↦ zonalSphere m z u) := by
  rw [show (fun z : OnePoint ℂ ↦ zonalSphere m z u) = fun z ↦
    ((complexZonalRight m (ellHatC u) : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellHatC z)
    from funext fun z ↦ by rw [zonalSphere_def, coe_complexZonalRight_apply]]
  exact ((complexZonalRight m (ellHatC u) : holomorphicFunctionsOmega) :
    C(OmegaDomain, ℂ)).continuous.comp continuous_ellHatC

private lemma continuous_jacobiDot_left (m : ℕ) (u : OnePoint ℂ) :
    Continuous (fun z : OnePoint ℂ ↦ (2 * (m : ℂ) + 1) * (Polynomial.jacobiPoly ℂ 0 0 m).eval
      (complexDot3 (omegaToComplexSphereCoords (ellHatC z))
        (omegaToComplexSphereCoords (ellHatC u)))) := by
  have hcoord : Continuous (fun z : OnePoint ℂ ↦ omegaToComplexSphereCoords (ellHatC z)) := by
    simp_rw [← coe_omegaToComplexSphere]
    exact ComplexTwoSphere.continuous_val.comp
      (continuous_omegaToComplexSphere.comp continuous_ellHatC)
  refine continuous_const.mul ((Polynomial.jacobiPoly ℂ 0 0 m).continuous.comp ?_)
  simp_rw [complexDot3_apply]
  exact (((continuous_apply 0).comp hcoord).mul continuous_const |>.add
    (((continuous_apply 1).comp hcoord).mul continuous_const)).add
    (((continuous_apply 2).comp hcoord).mul continuous_const)

/-- **Global Jacobi representation of $Z_m^{\widehat{\mathbb{C}}}$ (`\label{eq:zonalonsphere}`,
`l.1479`, without the extraneous $(-1)^m$ factor)**:
$$Z_m^{\widehat{\mathbb{C}}}(z, u) = (2m + 1)\, P_m^{(0, 0)}\!\left(
  \langle S(\ell_{\widehat{\mathbb{C}}}(z)), S(\ell_{\widehat{\mathbb{C}}}(u))\rangle\right)$$
for all $z, u \in \widehat{\mathbb{C}}$. -/
theorem zonalSphere_eq_jacobiPoly (m : ℕ) (z u : OnePoint ℂ) :
    zonalSphere m z u = (2 * (m : ℂ) + 1) * (Polynomial.jacobiPoly ℂ 0 0 m).eval
      (complexDot3 (omegaToComplexSphereCoords (ellHatC z))
        (omegaToComplexSphereCoords (ellHatC u))) := by
  have hcoe : ∀ z₀ u₀ : ℂ, zonalSphere m (z₀ : OnePoint ℂ) (u₀ : OnePoint ℂ) =
      (2 * (m : ℂ) + 1) * (Polynomial.jacobiPoly ℂ 0 0 m).eval
        (complexDot3 (omegaToComplexSphereCoords (ellHatC (z₀ : OnePoint ℂ)))
          (omegaToComplexSphereCoords (ellHatC (u₀ : OnePoint ℂ)))) := fun z₀ u₀ ↦ by
    by_cases hzu : 1 + z₀ * conj u₀ ≠ 0
    · exact zonalSphere_eq_jacobiPoly_of_coe_ne hzu
    · push Not at hzu
      have hcu : conj u₀ ≠ 0 := fun h ↦ by rw [h, mul_zero, add_zero] at hzu; exact one_ne_zero hzu
      have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n : ℕ ↦ z₀ + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 z₀) := by
        simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hr)
      refine tendsto_nhds_unique
        (((continuous_zonalSphere_left m _).comp OnePoint.continuous_coe).tendsto z₀ |>.comp hlim)
        ((((continuous_jacobiDot_left m _).comp OnePoint.continuous_coe).tendsto z₀ |>.comp hlim
          ).congr fun n ↦ (zonalSphere_eq_jacobiPoly_of_coe_ne fun h ↦ by
            rw [show 1 + (z₀ + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) * conj u₀ = (1 + z₀ * conj u₀) +
                ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * conj u₀ by ring, hzu, zero_add] at h
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))) hcu h
            ).symm)
  have hleft : ∀ (z₁ : OnePoint ℂ) (u₀ : ℂ), zonalSphere m z₁ (u₀ : OnePoint ℂ) =
      (2 * (m : ℂ) + 1) * (Polynomial.jacobiPoly ℂ 0 0 m).eval
        (complexDot3 (omegaToComplexSphereCoords (ellHatC z₁))
          (omegaToComplexSphereCoords (ellHatC (u₀ : OnePoint ℂ)))) := fun z₁ u₀ ↦
    (isClosed_eq (continuous_zonalSphere_left m _) (continuous_jacobiDot_left m _)
      ).closure_subset_iff.mpr (by rintro _ ⟨w, rfl⟩; exact hcoe w u₀)
      (OnePoint.denseRange_coe z₁)
  have hcl_u : IsClosed {w : OnePoint ℂ | zonalSphere m z w = (2 * (m : ℂ) + 1) *
      (Polynomial.jacobiPoly ℂ 0 0 m).eval (complexDot3 (omegaToComplexSphereCoords (ellHatC z))
        (omegaToComplexSphereCoords (ellHatC w)))} := by
    simp_rw [show ∀ w : OnePoint ℂ, zonalSphere m z w = zonalSphere m w z from fun w ↦ by
        rw [zonalSphere_def, zonalSphere_def, complexZonalHarmonic_symm],
      show ∀ w : OnePoint ℂ, complexDot3 (omegaToComplexSphereCoords (ellHatC z))
          (omegaToComplexSphereCoords (ellHatC w)) =
        complexDot3 (omegaToComplexSphereCoords (ellHatC w))
          (omegaToComplexSphereCoords (ellHatC z)) from fun w ↦ complexDot3_comm _ _]
    exact isClosed_eq (continuous_zonalSphere_left m z) (continuous_jacobiDot_left m z)
  exact hcl_u.closure_subset_iff.mpr (by rintro _ ⟨u₀, rfl⟩; exact hleft z u₀)
    (OnePoint.denseRange_coe u)

/-- Real-sphere inner product formula (`\label{eq:zonalonsphere}`, `l.1479`, without the
extraneous $(-1)^m$ factor):
$$Z_m^{\widehat{\mathbb{C}}}(z, u) = (2m + 1)\, P_m^{(0, 0)}(\langle \mathbf{x}, \mathbf{y}
\rangle_{\mathbb{R}^3})$$
where $\mathbf{x} = \mathrm{sphereStereo}^{-1}(z)$ and $\mathbf{y} = \mathrm{sphereStereo}^{-1}(u)$
on $\mathbb{S}_{\mathbb{R}}^2$. -/
theorem zonalSphere_eq_jacobiPoly_inner (m : ℕ) (z u : OnePoint ℂ) :
    zonalSphere m z u = (2 * (m : ℂ) + 1) * (((Polynomial.jacobiPoly ℝ 0 0 m).eval
      ⟪(sphereStereo.symm z : EuclideanSpace ℝ (Fin 3)),
        (sphereStereo.symm u : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℝ) : ℂ) := by
  have hcoord : ∀ x : OnePoint ℂ, omegaToComplexSphereCoords (ellHatC x) =
      fun i ↦ (((sphereStereo.symm x : EuclideanSpace ℝ (Fin 3)) i : ℝ) : ℂ) := fun x ↦ by
    rw [← coe_omegaToComplexSphere, omegaToComplexSphere_ellHatC, realToComplexSphere_def]
  have hdot : complexDot3 (omegaToComplexSphereCoords (ellHatC z))
      (omegaToComplexSphereCoords (ellHatC u)) =
      ((⟪(sphereStereo.symm z : EuclideanSpace ℝ (Fin 3)),
          (sphereStereo.symm u : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℝ) : ℂ) := by
    rw [hcoord z, hcoord u, complexDot3_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [zonalSphere_eq_jacobiPoly, hdot, jacobiPoly_zero_zero_eval_ofReal]

/-- Pullback representation (`l.1524`) of $Z_m^{\mathbb{D}}(z, u)$:
$Z_m^{\mathbb{D}}(z, u) = (2m + 1)\, P_0^{-m}(T_{u, \bar{u}}(\ell_{\mathbb{D}}(z)))$. -/
theorem zonalDisc_eq_pfmZero_omegaTzw (m : ℕ) (z u : Complex.UnitDisc) :
    zonalDisc m z u = (2 * (m : ℂ) + 1) * pfmFun m 0
      (omegaTzw (u : ℂ) (conj (u : ℂ)) (unitDisc_mul_conj_ne_one u) (ellDisc z)) := by
  rw [zonalDisc_def, show ellDisc u = coeProdOmega (u : ℂ) (conj (u : ℂ))
    (unitDisc_mul_conj_ne_one u) from rfl]
  exact complexZonalHarmonic_eq_pfmZero_omegaTzw m (ellDisc z) (unitDisc_mul_conj_ne_one u)

private lemma one_sub_unitDisc_mul_conj_ne_zero (z u : Complex.UnitDisc) :
    1 - (z : ℂ) * conj (u : ℂ) ≠ 0 := fun h ↦ lt_irrefl (1 : ℝ) <| by
  have h1 : ‖(z : ℂ) * conj (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [z.norm_lt_one, u.norm_lt_one, norm_nonneg (z : ℂ), norm_nonneg (u : ℂ)]
  rwa [show (z : ℂ) * conj (u : ℂ) = 1 by linear_combination -h, norm_one] at h1

/-- Explicit real hyperboloid inner product formula on $\mathbb{D} \times \mathbb{D}$:
$$\langle S(\ell_{\mathbb{D}}(z)), S(\ell_{\mathbb{D}}(u))\rangle =
  1 + \frac{2 |z - u|^2}{(1 - |z|^2)(1 - |u|^2)}.$$ -/
theorem complexDot3_omegaToComplexSphere_ellDisc (z u : Complex.UnitDisc) :
    complexDot3 (omegaToComplexSphereCoords (ellDisc z))
      (omegaToComplexSphereCoords (ellDisc u)) = ((1 + 2 * ‖(z : ℂ) - (u : ℂ)‖ ^ 2 /
        ((1 - ‖(z : ℂ)‖ ^ 2) * (1 - ‖(u : ℂ)‖ ^ 2)) : ℝ) : ℂ) := by
  have hdot := complexDot3_omegaToComplexSphere_coeProd (unitDisc_mul_conj_ne_one z)
    (unitDisc_mul_conj_ne_one u) (fun h ↦ one_sub_unitDisc_mul_conj_ne_zero z u
      (by linear_combination -h)) (fun h ↦ one_sub_unitDisc_mul_conj_ne_zero u z
      (by linear_combination -h))
  dsimp only at hdot
  rw [show ellDisc z = coeProdOmega (z : ℂ) (conj (z : ℂ)) (unitDisc_mul_conj_ne_one z) from rfl,
    show ellDisc u = coeProdOmega (u : ℂ) (conj (u : ℂ)) (unitDisc_mul_conj_ne_one u) from rfl,
    hdot,
    show ((u : ℂ) - (z : ℂ)) * (conj (u : ℂ) - conj (z : ℂ)) =
        ((‖(z : ℂ) - (u : ℂ)‖ ^ 2 : ℝ) : ℂ) by
      rw [show ((u : ℂ) - (z : ℂ)) * (conj (u : ℂ) - conj (z : ℂ)) =
          ((z : ℂ) - (u : ℂ)) * conj ((z : ℂ) - (u : ℂ)) by rw [map_sub]; ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq],
    show (1 - (z : ℂ) * conj (u : ℂ)) * (1 - (u : ℂ) * conj (z : ℂ)) =
        ((‖1 - (z : ℂ) * conj (u : ℂ)‖ ^ 2 : ℝ) : ℂ) by
      rw [show (1 - (z : ℂ) * conj (u : ℂ)) * (1 - (u : ℂ) * conj (z : ℂ)) =
          (1 - (z : ℂ) * conj (u : ℂ)) * conj (1 - (z : ℂ) * conj (u : ℂ)) by simp [mul_comm],
        Complex.mul_conj, Complex.normSq_eq_norm_sq]]
  have hden0 : ‖1 - (z : ℂ) * conj (u : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_unitDisc_mul_conj_ne_zero z u)
  have hprod0 : (1 - ‖(z : ℂ)‖ ^ 2) * (1 - ‖(u : ℂ)‖ ^ 2) ≠ 0 :=
    mul_ne_zero (by nlinarith [z.norm_lt_one, norm_nonneg (z : ℂ)])
      (by nlinarith [u.norm_lt_one, norm_nonneg (u : ℂ)])
  have hsub := norm_one_sub_mul_conj_sq_sub (z : ℂ) (u : ℂ)
  norm_cast
  rw [one_add_div (pow_ne_zero 2 hden0), one_add_div hprod0,
    show 1 - ‖(z : ℂ) - (u : ℂ)‖ ^ 2 / ‖1 - (z : ℂ) * conj (u : ℂ)‖ ^ 2 =
      ((1 - ‖(z : ℂ)‖ ^ 2) * (1 - ‖(u : ℂ)‖ ^ 2)) / ‖1 - (z : ℂ) * conj (u : ℂ)‖ ^ 2 by
    rw [one_sub_div (pow_ne_zero 2 hden0), hsub],
    div_div_div_cancel_right₀ (pow_ne_zero 2 hden0)]
  congr 1; linear_combination hsub

/-- **Jacobi representation of $Z_m^{\mathbb{D}}$ (`l.1524`, without the extraneous $(-1)^m$
factor)**:
$$Z_m^{\mathbb{D}}(z, u) = (2m + 1)\, P_m^{(0, 0)}\!\left(
  \langle S(\ell_{\mathbb{D}}(z)), S(\ell_{\mathbb{D}}(u))\rangle\right).$$ -/
theorem zonalDisc_eq_jacobiPoly (m : ℕ) (z u : Complex.UnitDisc) :
    zonalDisc m z u = (2 * (m : ℂ) + 1) * (Polynomial.jacobiPoly ℂ 0 0 m).eval
      (complexDot3 (omegaToComplexSphereCoords (ellDisc z))
        (omegaToComplexSphereCoords (ellDisc u))) := by
  rw [zonalDisc_def,
    show ellDisc z = coeProdOmega (z : ℂ) (conj (z : ℂ)) (unitDisc_mul_conj_ne_one z) from rfl,
    show ellDisc u = coeProdOmega (u : ℂ) (conj (u : ℂ)) (unitDisc_mul_conj_ne_one u) from rfl]
  exact zonal_coeProd_eq_jacobiPoly (unitDisc_mul_conj_ne_one z) (unitDisc_mul_conj_ne_one u)
    (by rw [mul_comm]; exact one_sub_unitDisc_mul_conj_ne_zero z u)
    (one_sub_unitDisc_mul_conj_ne_zero u z)

/-! ### 2. Spherical zonal harmonics (`\label{cor:zonalsphere}`, `l.1472–1516`) -/

/-- Fixed-right spherical zonal function $Z_m^{\widehat{\mathbb{C}}}(\cdot, u) \in
C^\infty(\widehat{\mathbb{C}})$ (`\label{cor:zonalsphere}`(a)). -/
def zonalSphereRight (m : ℕ) (u : OnePoint ℂ) : smoothFunctionsSphere :=
  shadowSphereAlgHom (complexZonalRight m (ellHatC u))

theorem zonalSphereRight_def (m : ℕ) (u : OnePoint ℂ) :
    zonalSphereRight m u = shadowSphereAlgHom (complexZonalRight m (ellHatC u)) := by
  rw [zonalSphereRight]

@[simp] theorem coe_zonalSphereRight_apply (m : ℕ) (u z : OnePoint ℂ) :
    ((zonalSphereRight m u : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) z = zonalSphere m z u := by
  rw [zonalSphereRight_def, shadowSphereAlgHom_apply, shadowSphereFun_apply,
    coe_complexZonalRight_apply, zonalSphere_def]

/-- Fixed-left spherical zonal function $Z_m^{\widehat{\mathbb{C}}}(z, \cdot) \in
C^\infty(\widehat{\mathbb{C}})$ (`\label{cor:zonalsphere}`(a)). -/
def zonalSphereLeft (m : ℕ) (z : OnePoint ℂ) : smoothFunctionsSphere :=
  shadowSphereAlgHom (complexZonalRight m (ellHatC z))

theorem zonalSphereLeft_def (m : ℕ) (z : OnePoint ℂ) :
    zonalSphereLeft m z = shadowSphereAlgHom (complexZonalRight m (ellHatC z)) := by
  rw [zonalSphereLeft]

@[simp] theorem coe_zonalSphereLeft_apply (m : ℕ) (z u : OnePoint ℂ) :
    ((zonalSphereLeft m z : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) u = zonalSphere m z u := by
  rw [zonalSphereLeft_def, shadowSphereAlgHom_apply, shadowSphereFun_apply,
    coe_complexZonalRight_apply, complexZonalHarmonic_symm, zonalSphere_def]

/-- A biholomorphic automorphism `ψ : RiemannSphereAut` is a rigid motion of
$\widehat{\mathbb{C}}$ (`l.1462`, `l.1483`) iff it is induced by an element of $\mathrm{SU}(2)$. -/
def IsSphereRigidMotion (ψ : RiemannSphereAut) : Prop :=
  ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
    ∀ x : OnePoint ℂ, ψ x = Matrix.specialUnitaryGroup.toPSL U • x

theorem isSphereRigidMotion_def (ψ : RiemannSphereAut) :
    IsSphereRigidMotion ψ ↔ ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∀ x : OnePoint ℂ, ψ x = Matrix.specialUnitaryGroup.toPSL U • x := Iff.rfl

private lemma isSphereRigidMotion_scaleOnePointAut {γ : ℂˣ} (hγ : ‖(γ : ℂ)‖ = 1) :
    IsSphereRigidMotion (scaleOnePointAut γ) := by
  let a : ℂ := (γ : ℂ) ^ (1 / 2 : ℂ)
  have ha0 : a ≠ 0 := by
    dsimp [a]; rw [Complex.cpow_def_of_ne_zero γ.ne_zero]; exact Complex.exp_ne_zero _
  have ha_sq : a ^ 2 = (γ : ℂ) := by
    dsimp [a]; rw [Complex.cpow_def_of_ne_zero γ.ne_zero, sq, ← Complex.exp_add, ← mul_two,
      mul_assoc, div_mul_cancel₀ _ two_ne_zero, mul_one, Complex.exp_log γ.ne_zero]
  have ha_norm : ‖a‖ = 1 := by
    dsimp [a]; rw [Complex.cpow_def_of_ne_zero γ.ne_zero, Complex.norm_exp,
      show (Complex.log (γ : ℂ) * (1 / 2 : ℂ)).re = 0 by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re, hγ, Real.log_one, zero_mul],
      Real.exp_zero]
  have ha_conj : conj a = a⁻¹ := eq_inv_of_mul_eq_one_right <| by
    simpa [mul_comm] using (by rw [Complex.mul_conj', ha_norm]; norm_num : a * conj a = 1)
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, 0], ![0, a⁻¹]]
  have hunit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, ha_conj, inv_mul_cancel₀ ha0, mul_inv_cancel₀ ha0]
  let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨M, ⟨hunit, by simp [M, mul_inv_cancel₀ ha0]⟩⟩
  refine ⟨U, fun x ↦ ?_⟩
  have ha_eq : a = a⁻¹ * (γ : ℂ) := by rw [← ha_sq]; field_simp [ha0]
  have hgl : (Matrix.specialUnitaryGroup.toSL U : GL (Fin 2) ℂ) =
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 a⁻¹ (inv_ne_zero ha0)) *
        GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(γ : ℂ), 0], ![0, 1]])
          (by simp [γ.ne_zero]) := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [U, M, ha_eq.symm]
  rw [Matrix.specialUnitaryGroup.toPSL_apply, OnePoint.pslMk_smul, hgl, mul_smul,
    TauCeti.scalar_smul_onePoint_eq_self]
  induction x using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite] | coe z => simp [smul_some_eq_ite]

private lemma isSphereRigidMotion_mul {ψ₁ ψ₂ : RiemannSphereAut} (h1 : IsSphereRigidMotion ψ₁)
    (h2 : IsSphereRigidMotion ψ₂) : IsSphereRigidMotion (ψ₁ * ψ₂) := by
  rcases h1 with ⟨U₁, hU₁⟩; rcases h2 with ⟨U₂, hU₂⟩
  exact ⟨U₁ * U₂, fun x ↦ by rw [Diffeomorph.mul_apply, hU₂ x, hU₁, map_mul, mul_smul]⟩

private lemma inducedOmegaAut_ellHatC_of_rigidMotion {ψ : RiemannSphereAut}
    (hψ : IsSphereRigidMotion ψ) (x : OnePoint ℂ) :
    inducedOmegaAut ψ (ellHatC x) = ellHatC (ψ x) := by
  rcases hψ with ⟨U, hU⟩
  refine OmegaDomain.ext (Prod.ext (by simp) ?_)
  change (inducedOmegaAut ψ (ellHatC x)).snd = (ellHatC (ψ x)).snd
  rw [snd_inducedOmegaAut, snd_ellHatC, snd_ellHatC, invOnePoint_negConjOnePoint, hU, hU,
    Matrix.specialUnitaryGroup.toPSL_smul_antipode, invOnePoint_antipode]

/-- **Corollary `\label{cor:zonalsphere}`(a)**: $Z_m^{\widehat{\mathbb{C}}}(\cdot, u) \in
X_{4m(m+1)}(\widehat{\mathbb{C}})$. -/
theorem zonalSphereRight_mem_eigenspaceSphere (m : ℕ) (u : OnePoint ℂ) :
    zonalSphereRight m u ∈ eigenspaceSphere (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
  (shadowSphereAlgHom_mem_eigenspaceSphere (complexZonalRight_mem_eigenspaceOmega m (ellHatC u))).1

/-- **Corollary `\label{cor:zonalsphere}`(a)**: $Z_m^{\widehat{\mathbb{C}}}(z, \cdot) \in
X_{4m(m+1)}(\widehat{\mathbb{C}})$. -/
theorem zonalSphereLeft_mem_eigenspaceSphere (m : ℕ) (z : OnePoint ℂ) :
    zonalSphereLeft m z ∈ eigenspaceSphere (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
  (shadowSphereAlgHom_mem_eigenspaceSphere (complexZonalRight_mem_eigenspaceOmega m (ellHatC z))).1

/-- $Z_m^{\widehat{\mathbb{C}}}(\cdot, u)$ is nonzero in $C^\infty(\widehat{\mathbb{C}})$. -/
theorem zonalSphereRight_ne_zero (m : ℕ) (u : OnePoint ℂ) : zonalSphereRight m u ≠ 0 := fun h0 ↦
  two_mul_nat_add_one_ne_zero m <| by
    have hev := congrArg (fun f : smoothFunctionsSphere ↦ (f : C(OnePoint ℂ, ℂ)) u) h0
    rw [coe_zonalSphereRight_apply, zonalSphere_def, complexZonalHarmonic_self] at hev
    simpa using hev

/-- **Corollary `\label{cor:zonalsphere}`(b)**: $Z_m^{\widehat{\mathbb{C}}}(\psi(z), \psi(u)) =
Z_m^{\widehat{\mathbb{C}}}(z, u)$ for every rigid motion `ψ` of $\widehat{\mathbb{C}}$. -/
theorem zonalSphere_rigidMotion (m : ℕ) {ψ : RiemannSphereAut} (hψ : IsSphereRigidMotion ψ)
    (z u : OnePoint ℂ) : zonalSphere m (ψ z) (ψ u) = zonalSphere m z u := by
  rw [zonalSphere_def, zonalSphere_def, ← inducedOmegaAut_ellHatC_of_rigidMotion hψ z,
    ← inducedOmegaAut_ellHatC_of_rigidMotion hψ u]
  exact complexZonalHarmonic_moebius (inducedOmegaAut_mem_omegaMoebiusSubgroup ψ) m _ _

/-- Any rigid motion fixing `u` preserves `zonalSphereRight m u`. -/
theorem zonalSphereRight_comp_rigidMotion (m : ℕ) {ψ : RiemannSphereAut}
    (hψ : IsSphereRigidMotion ψ) {u : OnePoint ℂ} (hψu : ψ u = u) (x : OnePoint ℂ) :
    ((zonalSphereRight m u : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) (ψ x) =
      ((zonalSphereRight m u : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) x := by
  rw [coe_zonalSphereRight_apply, coe_zonalSphereRight_apply]; conv_lhs => rw [← hψu]
  exact zonalSphere_rigidMotion m hψ x u

private lemma eq_smul_pfmZero_of_unitCircle_inv {m : ℕ} {G : holomorphicFunctionsOmega}
    (hG : G ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (hfix : ∀ γ : ℂˣ, ‖(γ : ℂ)‖ = 1 → compOmegaAutCLM (omegaScale γ) G = G) :
    ∃ a : ℂ, G = a • pfmOmega m 0 := by
  refine eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_unitCircle (n := 0) hG fun ξ hξ p ↦ ?_
  have hp := congrArg (fun H : holomorphicFunctionsOmega ↦ (H : C(OmegaDomain, ℂ)) p)
    (hfix (Units.mk0 ξ (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))) hξ)
  rw [compOmegaAutCLM_apply] at hp; rw [hp, neg_zero, zpow_zero, one_mul]

/-- **Corollary `\label{cor:zonalsphere}`(a) (eigenspace uniqueness)**: every
$f \in X_{4m(m+1)}(\widehat{\mathbb{C}})$ invariant under all rigid motions fixing $u$ is a unique
scalar multiple of $Z_m^{\widehat{\mathbb{C}}}(\cdot, u)$. -/
theorem existsUnique_smul_zonalSphereRight (m : ℕ) (u : OnePoint ℂ) {f : smoothFunctionsSphere}
    (hf : f ∈ eigenspaceSphere (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (hinv : ∀ ψ : RiemannSphereAut, IsSphereRigidMotion ψ → ψ u = u →
      ∀ x : OnePoint ℂ, (f : C(OnePoint ℂ, ℂ)) (ψ x) = (f : C(OnePoint ℂ, ℂ)) x) :
    ∃! c : ℂ, f = c • zonalSphereRight m u := by
  obtain ⟨F, hF_eq, _⟩ := existsUnique_eigenspaceOmega_shadowSphere_eq _ hf
  have hc_exists : ∃ c : ℂ, f = c • zonalSphereRight m u := by
    induction u using OnePoint.rec with
    | infty =>
      obtain ⟨a, ha⟩ := eq_smul_pfmZero_of_unitCircle_inv F.2 fun γ hγ ↦
        shadowSphereAlgHom_injective <| by
          ext x; have hψ := isSphereRigidMotion_scaleOnePointAut hγ
          have hfx := hinv (scaleOnePointAut γ) hψ (by simp) x; rw [← hF_eq] at hfx
          simpa only [shadowSphereAlgHom_apply, shadowSphereFun_apply, compOmegaAutCLM_apply,
            ← omegaRho_eq_omegaScale, ← inducedOmegaAut_scaleOnePointAut,
            inducedOmegaAut_ellHatC_of_rigidMotion hψ] using hfx
      have hZinf : complexZonalRight m (ellHatC (∞ : OnePoint ℂ)) =
          ((-1 : ℂ) ^ m * (2 * (m : ℂ) + 1)) • pfmOmega m 0 := by
        rw [complexZonalRight_def, show ellHatC (∞ : OnePoint ℂ) = omegaFlip omegaOrigin by
          rw [omegaFlip_omegaOrigin, omegaInfty_def]; exact OmegaDomain.ext (by simp)]
        have hterm : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            (orthonormalPFMScale m j * (orthonormalPFMScale m (-j) *
              pfmFun m (-j) (omegaFlip omegaOrigin))) • pfmOmega m j =
            if j = 0 then ((-1 : ℂ) ^ m * (2 * (m : ℂ) + 1)) • pfmOmega m 0 else 0 := fun j _ ↦ by
          rw [pfmFun_omegaFlip, omegaOrigin_def, pfmFun_zero_zero]
          by_cases hj : j = 0
          · subst hj; have hsq : orthonormalPFMScale m 0 ^ 2 = 2 * (m : ℂ) + 1 := by
              simpa using orthonormalPFMScale_sq ⟨(m, 0), Nat.zero_le m⟩
            simp [← hsq]; ring_nf
          · simp [hj]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
      refine ⟨a * ((-1 : ℂ) ^ m * (2 * (m : ℂ) + 1))⁻¹, ?_⟩
      rw [← hF_eq, ha, zonalSphereRight_def, hZinf, _root_.map_smul, _root_.map_smul, smul_smul]
      congr 1; rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero m (by norm_num))
        (two_mul_nat_add_one_ne_zero m)), mul_one]
    | coe u₀ =>
      let ψ₀ := psiTzw u₀ (-conj u₀) (mul_neg_conj_ne_one u₀)
      let T₀ := omegaTzw u₀ (-conj u₀) (mul_neg_conj_ne_one u₀)
      have hψ₀ : IsSphereRigidMotion ψ₀ := psiTzw_neg_conj_mem_specialUnitary u₀
      obtain ⟨a, ha⟩ := eq_smul_pfmZero_of_unitCircle_inv (compOmegaAutCLM_mem_eigenspaceOmega
          (omegaTzw_mem_omegaMoebiusSubgroup u₀ (-conj u₀) (mul_neg_conj_ne_one u₀)) F.2)
        fun γ hγ ↦ shadowSphereAlgHom_injective <| by
          ext x; have hγr := isSphereRigidMotion_scaleOnePointAut hγ
          have hψu : (ψ₀ * scaleOnePointAut γ * ψ₀) (u₀ : OnePoint ℂ) = (u₀ : OnePoint ℂ) := by
            simp only [Diffeomorph.mul_apply, ψ₀, psiTzw_self, scaleOnePointAut_apply,
              scaleOnePoint_coe, mul_zero, psiTzw_zero]
          have hψ₀_sq : ψ₀ (ψ₀ x) = x := by
            rw [← Diffeomorph.mul_apply, psiTzw_neg_conj_mul_self u₀, Diffeomorph.one_apply]
          have hfx := hinv (ψ₀ * scaleOnePointAut γ * ψ₀)
            (isSphereRigidMotion_mul (isSphereRigidMotion_mul hψ₀ hγr) hψ₀) hψu (ψ₀ x)
          rw [show (ψ₀ * scaleOnePointAut γ * ψ₀) (ψ₀ x) = ψ₀ (scaleOnePointAut γ x) by
            simp only [Diffeomorph.mul_apply, hψ₀_sq], ← hF_eq] at hfx
          simp only [shadowSphereAlgHom_apply, shadowSphereFun_apply, compOmegaAutCLM_apply,
            ← omegaRho_eq_omegaScale, ← inducedOmegaAut_scaleOnePointAut,
            inducedOmegaAut_ellHatC_of_rigidMotion hγr] at hfx ⊢
          rw [omegaTzw_def, inducedOmegaAut_ellHatC_of_rigidMotion hψ₀,
            inducedOmegaAut_ellHatC_of_rigidMotion hψ₀]
          exact hfx
      have hT₀_pfm : compOmegaAutCLM T₀ (pfmOmega m 0) =
          (2 * (m : ℂ) + 1)⁻¹ • complexZonalRight m (ellHatC (u₀ : OnePoint ℂ)) := by
        ext1; ext1 p
        rw [compOmegaAutCLM_apply, coe_pfmOmega_apply, Subalgebra.coe_smul,
          ContinuousMap.smul_apply, smul_eq_mul, coe_complexZonalRight_apply,
          show ellHatC (u₀ : OnePoint ℂ) = coeProdOmega u₀ (-conj u₀) (mul_neg_conj_ne_one u₀) from
            OmegaDomain.ext (by simp [negConjOnePoint_coe]),
          complexZonalHarmonic_eq_pfmZero_omegaTzw m p (mul_neg_conj_ne_one u₀)]
        dsimp only [T₀]; field_simp [two_mul_nat_add_one_ne_zero m]
      refine ⟨a * (2 * (m : ℂ) + 1)⁻¹, ?_⟩
      have hF_eq_G : F.1 = a • compOmegaAutCLM T₀ (pfmOmega m 0) := by
        calc F.1 = compOmegaAutCLM (T₀ * T₀) F.1 := by rw [omegaTzw_mul_self, compOmegaAutCLM_one]
          _ = compOmegaAutCLM T₀ (compOmegaAutCLM T₀ F.1) := by rw [compOmegaAutCLM_mul]
          _ = a • compOmegaAutCLM T₀ (pfmOmega m 0) := by rw [ha, (compOmegaAutCLM T₀).map_smul]
      rw [← hF_eq, hF_eq_G, hT₀_pfm, smul_smul, _root_.map_smul, zonalSphereRight_def]
  obtain ⟨c, hc⟩ := hc_exists
  exact ⟨c, hc, fun c' hc' ↦
    smul_left_injective ℂ (zonalSphereRight_ne_zero m u) (hc'.symm.trans hc)⟩

/-- **Corollary `\label{cor:zonalsphere}`(c)**: $Z_m^{\widehat{\mathbb{C}}}(z, u) =
Z_m^{\widehat{\mathbb{C}}}(u, z)$ for all $z, u \in \widehat{\mathbb{C}}$. -/
theorem zonalSphere_symm (m : ℕ) (z u : OnePoint ℂ) : zonalSphere m z u = zonalSphere m u z := by
  rw [zonalSphere_def, zonalSphere_def, complexZonalHarmonic_symm]

/-- **Corollary `\label{cor:zonalsphere}`(d)**: $Z_m^{\widehat{\mathbb{C}}}(z, z) = 2m + 1$ for
all $z \in \widehat{\mathbb{C}}$. -/
theorem zonalSphere_self (m : ℕ) (z : OnePoint ℂ) : zonalSphere m z z = 2 * (m : ℂ) + 1 := by
  rw [zonalSphere_def, complexZonalHarmonic_self]

/-- **Corollary `\label{cor:zonalsphere}`(e)**: $Z_m^{\widehat{\mathbb{C}}}(z, u) \in \mathbb{R}$
for all $z, u \in \widehat{\mathbb{C}}$. -/
theorem zonalSphere_im_eq_zero (m : ℕ) (z u : OnePoint ℂ) : (zonalSphere m z u).im = 0 := by
  rw [zonalSphere_eq_jacobiPoly_inner,
    show (2 * (m : ℂ) + 1) = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_im]

theorem exists_real_eq_zonalSphere (m : ℕ) (z u : OnePoint ℂ) : ∃ r : ℝ, zonalSphere m z u = r :=
  ⟨(zonalSphere m z u).re, Complex.ext rfl (zonalSphere_im_eq_zero m z u)⟩

private lemma eigenspaceOmega_eq_sum_omegaBasis {m : ℕ}
    (F : Fin (2 * m + 1) → eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (horth : ∀ j k : Fin (2 * m + 1), omegaPairing (F j).1 (F k).1 = if j = k then 1 else 0)
    (G : holomorphicFunctionsOmega) (hG : G ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    G = ∑ j : Fin (2 * m + 1), omegaPairing G (F j).1 • (F j).1 := by
  have hli : LinearIndependent ℂ F := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hsub := congrArg (fun x : eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) ↦
      omegaPairing x.1 (F k).1) hc
    simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
      omegaPairing_zero_left, omegaPairing_sum_left, omegaPairing_smul_left, horth] at hsub
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hsub; simpa using hsub
  have hmem : (⟨G, hG⟩ : eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) ∈
      Submodule.span ℂ (Set.range F) := by
    rw [hli.span_eq_top_of_card_eq_finrank (by rw [finrank_eigenspaceOmega, Fintype.card_fin])]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem; rcases hmem with ⟨c, hc⟩
  have hGc : G = ∑ j : Fin (2 * m + 1), c j • (F j).1 := by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congrArg (fun x : eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) ↦ x.1) hc.symm
  conv_lhs => rw [hGc]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • (F k).1) ?_
  rw [hGc, omegaPairing_sum_left]; simp_rw [omegaPairing_smul_left, horth]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp

private lemma complexZonalRight_eq_sum_of_conj {m : ℕ}
    (F : Fin (2 * m + 1) → eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (horth : ∀ j k, omegaPairing (F j).1 (F k).1 = if j = k then 1 else 0) (p q : OmegaDomain)
    (hconj : ∀ η : ℂ, conj ((complexZonalRight m p : C(OmegaDomain, ℂ))
        (ellHatC (η : OnePoint ℂ))) = complexZonalHarmonic m (ellHatC (η : OnePoint ℂ)) q) :
    complexZonalRight m p =
      ∑ j : Fin (2 * m + 1), conj (((F j).1 : C(OmegaDomain, ℂ)) q) • (F j).1 := by
  rw [eigenspaceOmega_eq_sum_omegaBasis F horth _ (complexZonalRight_mem_eigenspaceOmega m p)]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • (F j).1) ?_
  rw [omegaPairing_conj_symm, omegaPairing_def,
    show (fun η : ℂ ↦ ((F j).1 : C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ)) *
        conj ((complexZonalRight m p : C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ))) *
        (OnePoint.fubiniStudyDensity η : ℂ)) = fun η : ℂ ↦ ((F j).1 : C(OmegaDomain, ℂ))
        (ellHatC (η : OnePoint ℂ)) * complexZonalHarmonic m (ellHatC (η : OnePoint ℂ)) q *
        (OnePoint.fubiniStudyDensity η : ℂ) from funext fun η ↦ by rw [hconj η],
    reproducing_complexZonalHarmonic_left (F j).2 q]

/-- **Corollary `\label{cor:zonalsphere}`(f)** (in terms of an `omegaPairing`-orthonormal family
$\{F_j\}$ in $X_{4m(m+1)}(\Omega)$ and shadows $e_j = F_j \circ \ell_{\widehat{\mathbb{C}}}$):
$$Z_m^{\widehat{\mathbb{C}}}(z, u) = \sum_{j = 1}^{2m + 1} \overline{e_j(u)}\, e_j(z).$$ -/
theorem zonalSphere_eq_sum_omegaBasis (m : ℕ)
    (F : Fin (2 * m + 1) → eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (horth : ∀ j k : Fin (2 * m + 1), omegaPairing (F j).1 (F k).1 = if j = k then 1 else 0)
    (z u : OnePoint ℂ) :
    let e : Fin (2 * m + 1) → smoothFunctionsSphere := fun j ↦ shadowSphereAlgHom (F j).1
    zonalSphere m z u = ∑ j : Fin (2 * m + 1),
      conj ((e j : C(OnePoint ℂ, ℂ)) u) * (e j : C(OnePoint ℂ, ℂ)) z := by
  intro e
  have hG := complexZonalRight_eq_sum_of_conj F horth (ellHatC u) (ellHatC u) fun η ↦ by
    rw [coe_complexZonalRight_apply, ← zonalSphere_def,
      Complex.conj_eq_iff_im.mpr (zonalSphere_im_eq_zero m _ _)]
  have hev := congrArg (fun H : holomorphicFunctionsOmega ↦ (H : C(OmegaDomain, ℂ)) (ellHatC z)) hG
  rw [coe_complexZonalRight_apply, ← zonalSphere_def, coe_finset_sum_holomorphic,
    ContinuousMap.coe_sum, Finset.sum_apply] at hev
  rw [hev]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [e, shadowSphereAlgHom_apply, shadowSphereFun_apply]

/-- **Corollary `\label{cor:zonalsphere}`(f)** (intrinsic `eigenspaceSphere` form): if
$\{e_j : j = 1, \dots, 2m+1\} \subset X_{4m(m+1)}(\widehat{\mathbb{C}})$ is orthonormal for the
Fubini–Study pairing, then
$$Z_m^{\widehat{\mathbb{C}}}(z, u) = \sum_{j = 1}^{2m + 1} \overline{e_j(u)}\, e_j(z).$$ -/
theorem zonalSphere_eq_sum_sphereBasis (m : ℕ)
    (e : Fin (2 * m + 1) → eigenspaceSphere (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (horth : ∀ j k : Fin (2 * m + 1),
      ∫ η : ℂ, ((e j).1 : C(OnePoint ℂ, ℂ)) (η : OnePoint ℂ) *
          conj (((e k).1 : C(OnePoint ℂ, ℂ)) (η : OnePoint ℂ)) *
          (OnePoint.fubiniStudyDensity η : ℂ) = if j = k then 1 else 0) (z u : OnePoint ℂ) :
    zonalSphere m z u = ∑ j : Fin (2 * m + 1),
      conj (((e j).1 : C(OnePoint ℂ, ℂ)) u) * ((e j).1 : C(OnePoint ℂ, ℂ)) z := by
  choose F hFe _ using fun j : Fin (2 * m + 1) ↦
    existsUnique_eigenspaceOmega_shadowSphere_eq _ (e j).2
  have hval : ∀ j (w : OnePoint ℂ),
      ((F j).1 : C(OmegaDomain, ℂ)) (ellHatC w) = ((e j).1 : C(OnePoint ℂ, ℂ)) w := fun j w ↦ by
    simpa [shadowSphereAlgHom_apply, shadowSphereFun_apply] using
      congrArg (fun g : smoothFunctionsSphere ↦ (g : C(OnePoint ℂ, ℂ)) w) (hFe j)
  have hz := zonalSphere_eq_sum_omegaBasis m F (fun j k ↦ by
    rw [omegaPairing_def, ← horth j k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [hval j, hval k]) z u
  dsimp only at hz; rw [hz]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hFe j]

/-- **Corollary `\label{cor:zonalsphere}`(f)** (in terms of a `sphereInner`-orthonormal family in
$\mathrm{CSH}(m)$): if $\{Q_j : j = 1, \dots, 2m+1\} \subset \mathrm{CSH}(m)$ is orthonormal with
respect to `sphereInner`, then
$$Z_m^{\widehat{\mathbb{C}}}(z, u) = \sum_{j = 1}^{2m + 1} \overline{e_j(u)}\, e_j(z)$$
for $e_j = Q_j \circ S \circ \ell_{\widehat{\mathbb{C}}}$. -/
theorem zonalSphere_eq_sum_complexSphericalHarmonicsBasis (m : ℕ)
    (Q : Fin (2 * m + 1) → complexSphericalHarmonicsDeg m)
    (horth : ∀ j k : Fin (2 * m + 1), sphereInner (Q j).1 (Q k).1 = if j = k then 1 else 0)
    (z u : OnePoint ℂ) :
    let e : Fin (2 * m + 1) → OnePoint ℂ → ℂ := fun j x ↦
      ((Q j).1 : C(ComplexTwoSphere, ℂ)) (omegaToComplexSphere (ellHatC x))
    zonalSphere m z u = ∑ j : Fin (2 * m + 1), conj (e j u) * e j z := by
  intro e
  let F : Fin (2 * m + 1) → eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := fun j ↦
    ⟨holomorphicOmegaEquivSphere.symm (Q j).1, mem_complexSphericalHarmonicsDeg_iff_symm.mp (Q j).2⟩
  have hz := zonalSphere_eq_sum_omegaBasis m F
    (fun j k ↦ by rw [← sphereInner_eq_omegaPairing]; exact horth j k) z u
  dsimp only at hz; rw [hz]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [e, F, shadowSphereAlgHom_apply, shadowSphereFun_apply,
      holomorphicOmegaEquivSphere_symm_apply]

/-- **Corollary `\label{cor:zonalsphere}`(g) (reproducing property)**: for every
$f \in X_{4m(m+1)}(\widehat{\mathbb{C}})$ and $z \in \widehat{\mathbb{C}}$,
$$\frac{i}{\pi} \int_{\widehat{\mathbb{C}}} f(\eta)\, Z_m^{\widehat{\mathbb{C}}}(z, \eta)\,
  \frac{d\eta\, d\overline{\eta}}{(1 + |\eta|^2)^2} = f(z).$$ -/
theorem reproducing_zonalSphere (m : ℕ) {f : smoothFunctionsSphere}
    (hf : f ∈ eigenspaceSphere (4 * (m : ℂ) * ((m : ℂ) + 1))) (z : OnePoint ℂ) :
    ∫ η : ℂ, (f : C(OnePoint ℂ, ℂ)) (η : OnePoint ℂ) * zonalSphere m z (η : OnePoint ℂ) *
        (OnePoint.fubiniStudyDensity η : ℂ) = (f : C(OnePoint ℂ, ℂ)) z := by
  obtain ⟨F, hF, _⟩ := existsUnique_eigenspaceOmega_shadowSphere_eq _ hf
  have hval : ∀ w : OnePoint ℂ,
      (f : C(OnePoint ℂ, ℂ)) w = (F.1 : C(OmegaDomain, ℂ)) (ellHatC w) := fun w ↦ by
    simpa [shadowSphereAlgHom_apply, shadowSphereFun_apply] using
      congrArg (fun g : smoothFunctionsSphere ↦ (g : C(OnePoint ℂ, ℂ)) w) hF.symm
  simp_rw [hval, zonalSphere_def]; exact reproducing_complexZonalHarmonic F.2 (ellHatC z)

/-- **Corollary `\label{cor:zonalsphere}`(h)**:
$|Z_m^{\widehat{\mathbb{C}}}(z, u)| \le 2m + 1$ for all $z, u \in \widehat{\mathbb{C}}$. -/
theorem norm_zonalSphere_le (m : ℕ) (z u : OnePoint ℂ) :
    ‖zonalSphere m z u‖ ≤ 2 * (m : ℝ) + 1 := by
  rw [zonalSphere_eq_jacobiPoly_inner]
  let x : EuclideanSpace ℝ (Fin 3) := sphereStereo.symm z
  let y : EuclideanSpace ℝ (Fin 3) := sphereStereo.symm u
  have hIcc : ⟪x, y⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| by
    have hle := abs_real_inner_le_norm x y
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereStereo.symm z).2
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereStereo.symm u).2
    rwa [hx1, hy1, mul_one] at hle
  have hjac := Polynomial.abs_eval_jacobiPoly_le_eval_one (α := (0 : ℝ)) (β := (0 : ℝ))
    (by norm_num) (by norm_num) le_rfl m hIcc
  rw [Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one] at hjac
  rw [show (2 * (m : ℂ) + 1) = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)]; nlinarith

/-! ### 3. Hyperbolic zonal harmonics (`\label{cor:zonalpropertieshyp}`, `l.1517–1539`) -/

/-- Fixed-right hyperbolic zonal function $Z_m^{\mathbb{D}}(\cdot, u) \in
C^\infty(\mathbb{D})$ (`\label{cor:zonalpropertieshyp}`(a)). -/
def zonalDiscRight (m : ℕ) (u : Complex.UnitDisc) : smoothFunctionsDisc :=
  shadowDiscAlgHom (complexZonalRight m (ellDisc u))

theorem zonalDiscRight_def (m : ℕ) (u : Complex.UnitDisc) :
    zonalDiscRight m u = shadowDiscAlgHom (complexZonalRight m (ellDisc u)) := by
  rw [zonalDiscRight]

@[simp] theorem coe_zonalDiscRight_apply (m : ℕ) (u z : Complex.UnitDisc) :
    ((zonalDiscRight m u : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) z = zonalDisc m z u := by
  rw [zonalDiscRight_def, shadowDiscAlgHom_apply, shadowDiscFun_apply,
    coe_complexZonalRight_apply, zonalDisc_def]

/-- Fixed-left hyperbolic zonal function $Z_m^{\mathbb{D}}(z, \cdot) \in
C^\infty(\mathbb{D})$ (`\label{cor:zonalpropertieshyp}`(a)). -/
def zonalDiscLeft (m : ℕ) (z : Complex.UnitDisc) : smoothFunctionsDisc :=
  shadowDiscAlgHom (complexZonalRight m (ellDisc z))

theorem zonalDiscLeft_def (m : ℕ) (z : Complex.UnitDisc) :
    zonalDiscLeft m z = shadowDiscAlgHom (complexZonalRight m (ellDisc z)) := by
  rw [zonalDiscLeft]

@[simp] theorem coe_zonalDiscLeft_apply (m : ℕ) (z u : Complex.UnitDisc) :
    ((zonalDiscLeft m z : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) u = zonalDisc m z u := by
  rw [zonalDiscLeft_def, shadowDiscAlgHom_apply, shadowDiscFun_apply,
    coe_complexZonalRight_apply, complexZonalHarmonic_symm, zonalDisc_def]

/-- Holomorphic disk automorphisms $\varphi \in \mathrm{Aut}(\mathbb{D})$:
$\varphi(z) = c \frac{a - z}{1 - \bar{a} z}$ with $|c| = 1$ and $a \in \mathbb{D}$. -/
def IsDiscAut (φ : Complex.UnitDisc → Complex.UnitDisc) : Prop :=
  ∃ (c : ℂ) (a : Complex.UnitDisc), ‖c‖ = 1 ∧ ∀ z : Complex.UnitDisc,
    (φ z : ℂ) = c * ((a : ℂ) - (z : ℂ)) / (1 - conj (a : ℂ) * (z : ℂ))

theorem isDiscAut_def (φ : Complex.UnitDisc → Complex.UnitDisc) :
    IsDiscAut φ ↔ ∃ (c : ℂ) (a : Complex.UnitDisc), ‖c‖ = 1 ∧ ∀ z : Complex.UnitDisc,
      (φ z : ℂ) = c * ((a : ℂ) - (z : ℂ)) / (1 - conj (a : ℂ) * (z : ℂ)) := Iff.rfl

private lemma isDiscAut_unitDiscSymmetry (u : Complex.UnitDisc) : IsDiscAut (unitDiscSymmetry u) :=
  ⟨1, u, norm_one, fun z ↦ by rw [coe_unitDiscSymmetry, one_mul]⟩

private lemma isDiscAut_circle_smul (c : Circle) : IsDiscAut (fun z : Complex.UnitDisc ↦ c • z) :=
  ⟨-(c : ℂ), 0, by rw [norm_neg, Circle.norm_coe], fun z ↦ by
    simp only [Complex.UnitDisc.coe_circle_smul, Complex.UnitDisc.coe_zero, zero_sub, map_zero,
      zero_mul, sub_zero, div_one]; ring⟩

private lemma isDiscAut_conj_circle_smul (u : Complex.UnitDisc) (c : Circle) :
    IsDiscAut (fun z : Complex.UnitDisc ↦ unitDiscSymmetry u (c • unitDiscSymmetry u z)) := by
  let r : ℂ := ((‖(u : ℂ)‖ ^ 2 : ℝ) : ℂ)
  have hur : (u : ℂ) * conj (u : ℂ) = r := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc1 : ‖(c : ℂ)‖ = 1 := Circle.norm_coe c
  have hc0 : (c : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hc1]; exact one_ne_zero)
  have hrc_ne : r - (c : ℂ) ≠ 0 := fun h0 ↦ (Complex.UnitDisc.sq_norm_lt_one u).ne <| by
    have hn := congrArg (‖·‖) (sub_eq_zero.mp h0)
    rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hc1] at hn
  have h1cr_ne : 1 - (c : ℂ) * r ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) <| by
    have hlt : ‖(c : ℂ) * r‖ < 1 := by simpa [hc1, r] using Complex.UnitDisc.sq_norm_lt_one u
    rwa [show (c : ℂ) * r = 1 by linear_combination -h0, norm_one] at hlt
  have hconj_c : conj (c : ℂ) = (c : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right <| by
    simpa [mul_comm] using (by rw [Complex.mul_conj', hc1]; norm_num : (c : ℂ) * conj (c : ℂ) = 1)
  have hnorm_eq : ‖r - (c : ℂ)‖ = ‖1 - (c : ℂ) * r‖ := by
    calc ‖r - (c : ℂ)‖ = ‖(c : ℂ) * (1 - conj (c : ℂ) * r)‖ := by
          rw [← norm_neg (r - (c : ℂ))]; congr 1
          rw [mul_sub, mul_one, ← mul_assoc, hconj_c, mul_inv_cancel₀ hc0, one_mul]; ring
      _ = ‖1 - (c : ℂ) * r‖ := by
          rw [norm_mul, hc1, one_mul, ← Complex.norm_conj (1 - (c : ℂ) * r)]
          simp [r, Complex.conj_ofReal]
  have hnorm_a : ‖(1 - (c : ℂ)) * (u : ℂ) / (r - (c : ℂ))‖ < 1 := by
    rw [norm_div, hnorm_eq, div_lt_one (norm_pos_iff.mpr h1cr_ne)]
    have hcsq : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc1, one_pow]
    have hsq_diff : ‖1 - (c : ℂ) * r‖ ^ 2 - ‖(1 - (c : ℂ)) * (u : ℂ)‖ ^ 2 =
        (1 - ‖(u : ℂ)‖ ^ 2) ^ 2 := by
      rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (1 - (c : ℂ) * r),
        ← Complex.normSq_eq_norm_sq (1 - (c : ℂ))]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, r, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (‖(u : ℂ)‖ ^ 4 - ‖(u : ℂ)‖ ^ 2) * hcsq
    have hpos := sq_pos_of_pos (sub_pos.mpr (Complex.UnitDisc.sq_norm_lt_one u))
    nlinarith [norm_nonneg ((1 - (c : ℂ)) * (u : ℂ)), norm_nonneg (1 - (c : ℂ) * r)]
  let a' : Complex.UnitDisc := Complex.UnitDisc.mk _ hnorm_a
  let c' : ℂ := (r - (c : ℂ)) / (1 - (c : ℂ) * r)
  have hconj_a' : conj (a' : ℂ) = (1 - (c : ℂ)) * conj (u : ℂ) / (1 - (c : ℂ) * r) := by
    have hrc_conj : conj (r - (c : ℂ)) ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hrc_ne
    dsimp only [a']; rw [Complex.UnitDisc.coe_mk, map_div₀, div_eq_div_iff hrc_conj h1cr_ne]
    simp only [map_mul, map_sub, map_one, r, Complex.conj_ofReal, hconj_c]; field_simp [hc0]; ring
  refine ⟨c', a', by dsimp only [c']; rw [norm_div, hnorm_eq,
    div_self (norm_ne_zero_iff.mpr h1cr_ne)], fun z ↦ ?_⟩
  rw [coe_unitDiscSymmetry, Complex.UnitDisc.coe_circle_smul, coe_unitDiscSymmetry]
  have h1zu := one_sub_unitDisc_mul_conj_ne_zero z u
  have h1uz : 1 - conj (u : ℂ) * (z : ℂ) ≠ 0 := by rw [mul_comm]; exact h1zu
  have h1uw : 1 - conj (u : ℂ) * ((c : ℂ) * (((u : ℂ) - (z : ℂ)) /
      (1 - conj (u : ℂ) * (z : ℂ)))) ≠ 0 := by
    simpa [mul_comm, Complex.UnitDisc.coe_circle_smul, coe_unitDiscSymmetry] using
      one_sub_unitDisc_mul_conj_ne_zero (c • unitDiscSymmetry u z) u
  let D : ℂ := (1 - (c : ℂ) * r) - (1 - (c : ℂ)) * conj (u : ℂ) * (z : ℂ)
  have hD : D ≠ 0 := by
    rw [← show (1 - conj (u : ℂ) * ((c : ℂ) * (((u : ℂ) - (z : ℂ)) /
        (1 - conj (u : ℂ) * (z : ℂ))))) * (1 - conj (u : ℂ) * (z : ℂ)) = D by
      field_simp [h1uz, h1zu]; dsimp only [D]; linear_combination -(c : ℂ) * hur]
    exact mul_ne_zero h1uw h1uz
  rw [show ((u : ℂ) - (c : ℂ) * (((u : ℂ) - (z : ℂ)) / (1 - conj (u : ℂ) * (z : ℂ)))) /
      (1 - conj (u : ℂ) * ((c : ℂ) * (((u : ℂ) - (z : ℂ)) / (1 - conj (u : ℂ) * (z : ℂ))))) =
      ((1 - (c : ℂ)) * (u : ℂ) - (r - (c : ℂ)) * (z : ℂ)) / D by
        rw [div_eq_div_iff h1uw hD]; field_simp [h1uz, h1zu]; dsimp only [D]; rw [← hur]; ring,
    show c' * ((a' : ℂ) - (z : ℂ)) = ((1 - (c : ℂ)) * (u : ℂ) - (r - (c : ℂ)) * (z : ℂ)) /
        (1 - (c : ℂ) * r) by dsimp only [c', a']; rw [Complex.UnitDisc.coe_mk]; field_simp [hrc_ne,
          h1cr_ne],
    show 1 - conj (a' : ℂ) * (z : ℂ) = D / (1 - (c : ℂ) * r) by
      rw [hconj_a']; dsimp only [D]; field_simp [h1cr_ne],
    div_div_div_cancel_right₀ h1cr_ne]

/-- **Corollary `\label{cor:zonalpropertieshyp}`(a)**: $Z_m^{\mathbb{D}}(\cdot, u) \in
X_{4m(m+1)}(\mathbb{D})$. -/
theorem zonalDiscRight_mem_eigenspaceDisc (m : ℕ) (u : Complex.UnitDisc) :
    zonalDiscRight m u ∈ eigenspaceDisc (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
  (shadowDiscAlgHom_mem_eigenspaceDisc (complexZonalRight_mem_eigenspaceOmega m (ellDisc u))).1

/-- **Corollary `\label{cor:zonalpropertieshyp}`(a)**: $Z_m^{\mathbb{D}}(z, \cdot) \in
X_{4m(m+1)}(\mathbb{D})$. -/
theorem zonalDiscLeft_mem_eigenspaceDisc (m : ℕ) (z : Complex.UnitDisc) :
    zonalDiscLeft m z ∈ eigenspaceDisc (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
  (shadowDiscAlgHom_mem_eigenspaceDisc (complexZonalRight_mem_eigenspaceOmega m (ellDisc z))).1

/-- $Z_m^{\mathbb{D}}(\cdot, u)$ is nonzero in $C^\infty(\mathbb{D})$. -/
theorem zonalDiscRight_ne_zero (m : ℕ) (u : Complex.UnitDisc) : zonalDiscRight m u ≠ 0 := fun h0 ↦
  two_mul_nat_add_one_ne_zero m <| by
    have hev := congrArg (fun f : smoothFunctionsDisc ↦ (f : C(Complex.UnitDisc, ℂ)) u) h0
    rw [coe_zonalDiscRight_apply, zonalDisc_def, complexZonalHarmonic_self] at hev
    simpa using hev

/-- **Corollary `\label{cor:zonalpropertieshyp}`(b)**: $Z_m^{\mathbb{D}}(z, u) =
Z_m^{\mathbb{D}}(u, z)$ for all $z, u \in \mathbb{D}$. -/
theorem zonalDisc_symm (m : ℕ) (z u : Complex.UnitDisc) : zonalDisc m z u = zonalDisc m u z := by
  rw [zonalDisc_def, zonalDisc_def, complexZonalHarmonic_symm]

/-- **Corollary `\label{cor:zonalpropertieshyp}`(c)**: $Z_m^{\mathbb{D}}(\varphi(z), \varphi(u)) =
Z_m^{\mathbb{D}}(z, u)$ for every $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem zonalDisc_aut (m : ℕ) {φ : Complex.UnitDisc → Complex.UnitDisc} (hφ : IsDiscAut φ)
    (z u : Complex.UnitDisc) : zonalDisc m (φ z) (φ u) = zonalDisc m z u := by
  rcases hφ with ⟨c, a, hc, hφeq⟩
  let γ : ℂˣ := Units.mk0 c (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero))
  have hγ_conj : conj c = (γ⁻¹ : ℂˣ) := eq_inv_of_mul_eq_one_right <| by
    simpa [mul_comm, γ] using (by rw [Complex.mul_conj', hc]; norm_num : c * conj c = 1)
  let T : OmegaAut := omegaRho γ * omegaTzw (a : ℂ) (conj (a : ℂ)) (unitDisc_mul_conj_ne_one a)
  have hell : ∀ w : Complex.UnitDisc, ellDisc (φ w) = T (ellDisc w) := fun w ↦ by
    have hφw : ((φ w : Complex.UnitDisc) : ℂ) = c * (unitDiscSymmetry a w : ℂ) := by
      rw [hφeq w, coe_unitDiscSymmetry, mul_div_assoc]
    refine OmegaDomain.ext (Prod.ext ?_ ?_)
    · change (((φ w : Complex.UnitDisc) : ℂ) : OnePoint ℂ) = (T (ellDisc w)).fst
      rw [hφw, Diffeomorph.mul_apply, omegaTzw_conj_ellDisc a w, fst_omegaRho, fst_ellDisc,
        scaleOnePoint_coe]; rfl
    · change ((conj ((φ w : Complex.UnitDisc) : ℂ) : ℂ) : OnePoint ℂ) = (T (ellDisc w)).snd
      rw [hφw, map_mul, hγ_conj, Diffeomorph.mul_apply, omegaTzw_conj_ellDisc a w, snd_omegaRho,
        snd_ellDisc, scaleOnePoint_coe]
  rw [zonalDisc_def, zonalDisc_def, hell z, hell u]
  exact complexZonalHarmonic_moebius (omegaMoebiusSubgroup.mul_mem
    (omegaRho_mem_omegaMoebiusSubgroup γ) (omegaTzw_mem_omegaMoebiusSubgroup _ _ _)) m _ _

/-- Any automorphism of $\mathbb{D}$ fixing `u` preserves `zonalDiscRight m u`. -/
theorem zonalDiscRight_comp_aut (m : ℕ) {φ : Complex.UnitDisc → Complex.UnitDisc} (hφ : IsDiscAut φ)
    {u : Complex.UnitDisc} (hφu : φ u = u) (z : Complex.UnitDisc) :
    ((zonalDiscRight m u : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) (φ z) =
      ((zonalDiscRight m u : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) z := by
  rw [coe_zonalDiscRight_apply, coe_zonalDiscRight_apply]; conv_lhs => rw [← hφu]
  exact zonalDisc_aut m hφ z u

/-- **Corollary `\label{cor:zonalpropertieshyp}`(d)**: $Z_m^{\mathbb{D}}(z, z) = 2m + 1$ for
all $z \in \mathbb{D}$. -/
theorem zonalDisc_self (m : ℕ) (z : Complex.UnitDisc) : zonalDisc m z z = 2 * (m : ℂ) + 1 := by
  rw [zonalDisc_def, complexZonalHarmonic_self]

/-- **Corollary `\label{cor:zonalpropertieshyp}`(e)**: $Z_m^{\mathbb{D}}(z, u) \in \mathbb{R}$
for all $z, u \in \mathbb{D}$. -/
theorem zonalDisc_im_eq_zero (m : ℕ) (z u : Complex.UnitDisc) : (zonalDisc m z u).im = 0 := by
  rw [zonalDisc_eq_jacobiPoly, complexDot3_omegaToComplexSphere_ellDisc,
    jacobiPoly_zero_zero_eval_ofReal,
    show (2 * (m : ℂ) + 1) = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_im]

theorem exists_real_eq_zonalDisc (m : ℕ) (z u : Complex.UnitDisc) :
    ∃ r : ℝ, zonalDisc m z u = r :=
  ⟨(zonalDisc m z u).re, Complex.ext rfl (zonalDisc_im_eq_zero m z u)⟩

/-! #### Holomorphic invariance of `hyperbolicLaplaceDisc` and radial ODE uniqueness -/

private lemma diffAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) {x : E} (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hs.mem_nhds hx)

private lemma contDiffOn_deriv_of_isOpen {f : ℝ → ℂ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) s :=
  ((hf.fderiv_of_isOpen hs (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    (contDiffOn_const (c := (1 : ℝ)))).congr fun _ _ ↦ fderiv_apply_one_eq_deriv

private lemma norm_ofReal_add_I_mul (r y : ℝ) :
    ‖(r : ℂ) + Complex.I * (y : ℂ)‖ = Real.sqrt (r ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma eq_zero_of_deriv_eq_zero_on_Ioo {f : ℝ → ℂ} (hf0 : f 0 = 0)
    (hcont : ContinuousAt f 0) (hder : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 r) :
    ∀ r ∈ Ioo (0 : ℝ) 1, f r = 0 := by
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hder r hr).differentiableAt.differentiableWithinAt) fun r hr ↦ (hder r hr).deriv
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hc0 : c = f 0 := tendsto_nhds_unique tendsto_const_nhds ((hcont.tendsto.comp hlim).congr
    fun n ↦ hc _ ⟨inv_pos.mpr (by positivity), by
      rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]⟩)
  intro r hr; rw [hc r hr, hc0, hf0]

private lemma wirtinger_eq_of_hasFDerivAt {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z A B : ℂ}
    (hf : HasFDerivAt f L z) (hL : ∀ v : ℂ, L v = A * v + B * conj v) :
    wirtingerZ f z = A ∧ wirtingerZBar f z = B := by
  have h1 : fderiv ℝ f z 1 = A + B := by simpa [hf.fderiv] using hL 1
  have hI : fderiv ℝ f z Complex.I = A * Complex.I - B * Complex.I := by
    simpa [hf.fderiv, sub_eq_add_neg] using hL Complex.I
  exact ⟨by rw [wirtingerZ_def, h1, hI]; linear_combination -(2 : ℂ)⁻¹ * (A - B) * Complex.I_sq,
    by rw [wirtingerZBar_def, h1, hI]; linear_combination (2 : ℂ)⁻¹ * (A - B) * Complex.I_sq⟩

private lemma wirtingerZZBar_comp_holo {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {g ψ ψ' : ℂ → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) (hmaps : Set.MapsTo ψ U V)
    (hψ : ∀ z ∈ U, HasDerivAt ψ (ψ' z) z) (hψ' : ∀ z ∈ U, DifferentiableAt ℂ ψ' z)
    {z : ℂ} (hz : z ∈ U) :
    wirtingerZZBar (g ∘ ψ) z = ((‖ψ' z‖ ^ 2 : ℝ) : ℂ) * wirtingerZZBar g (ψ z) := by
  have hev : wirtingerZBar (g ∘ ψ) =ᶠ[𝓝 z] fun w ↦ conj (ψ' w) * wirtingerZBar g (ψ w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (wirtinger_eq_of_hasFDerivAt ((diffAt_of_contDiffOn hV hg (hmaps hw)).hasFDerivAt.comp w
      ((hψ w hw).hasFDerivAt.restrictScalars ℝ))
      (A := ψ' w * wirtingerZ g (ψ w)) (B := conj (ψ' w) * wirtingerZBar g (ψ w)) fun v ↦ by
      simp [fderiv_real_eq_wirtinger]; ring).2
  rw [wirtingerZZBar_def, wirtingerZ_congr_of_eventuallyEq hev]
  have hZ := (wirtinger_eq_of_hasFDerivAt (((Complex.conjCLE.hasFDerivAt (x := ψ' z)).comp z
    ((hψ' z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ)).mul
    ((diffAt_of_contDiffOn hV (contDiffOn_wirtingerZBar hV hg) (hmaps hz)).hasFDerivAt.comp z
      ((hψ z hz).hasFDerivAt.restrictScalars ℝ)))
    (A := conj (ψ' z) * (ψ' z * wirtingerZZBar g (ψ z)))
    (B := conj (ψ' z) * (conj (ψ' z) * wirtingerZBar (wirtingerZBar g) (ψ z)) +
      wirtingerZBar g (ψ z) * conj (deriv ψ' z)) fun v ↦ by
    simp [fderiv_real_eq_wirtinger, wirtingerZZBar_def]; ring).1
  rw [show (fun w ↦ conj (ψ' w) * wirtingerZBar g (ψ w)) =
      (⇑Complex.conjCLE ∘ ψ') * (wirtingerZBar g ∘ ψ) from rfl, hZ, ← mul_assoc,
    mul_comm (conj (ψ' z)), Complex.mul_conj, Complex.normSq_eq_norm_sq]

private def discSymmetryMap (u : Complex.UnitDisc) (z : ℂ) : ℂ :=
  ((u : ℂ) - z) / (1 - conj (u : ℂ) * z)

private lemma one_sub_conj_ball_ne_zero (u : Complex.UnitDisc) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - conj (u : ℂ) * z ≠ 0 := by
  simpa [mul_comm, Complex.UnitDisc.coe_mk] using
    one_sub_unitDisc_mul_conj_ne_zero (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)) u

private def compUnitDiscSymmetry (u : Complex.UnitDisc) (f : smoothFunctionsDisc) :
    smoothFunctionsDisc :=
  ⟨(f : C(Complex.UnitDisc, ℂ)).comp ⟨unitDiscSymmetry u, by
    rw [Complex.UnitDisc.isEmbedding_coe.continuous_iff,
      show (((↑) : Complex.UnitDisc → ℂ) ∘ unitDiscSymmetry u) =
        fun z : Complex.UnitDisc ↦ ((u : ℂ) - (z : ℂ)) / (1 - conj (u : ℂ) * (z : ℂ)) from
      funext fun z ↦ coe_unitDiscSymmetry u z]
    exact (continuous_const.sub Complex.UnitDisc.continuous_coe).div
      (continuous_const.sub (continuous_const.mul Complex.UnitDisc.continuous_coe))
      fun z ↦ by rw [mul_comm]; exact one_sub_unitDisc_mul_conj_ne_zero z u⟩, by
    rw [mem_smoothFunctionsDisc_iff, isSmoothDisc_iff_exists_contDiffOn]
    refine ⟨discExtend (f : C(Complex.UnitDisc, ℂ)) ∘ discSymmetryMap u,
      ((isSmoothDisc_def _).mp (mem_smoothFunctionsDisc_iff.mp f.2)).comp
        (((contDiff_const.sub contDiff_id).contDiffOn.mul
          ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn.inv
            fun _ hz ↦ one_sub_conj_ball_ne_zero u hz)).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm)
        (fun z hz ↦ by simpa [mem_ball_zero_iff, discSymmetryMap, coe_unitDiscSymmetry] using
          (unitDiscSymmetry u (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))).norm_lt_one),
      fun z ↦ by
        change (f : C(Complex.UnitDisc, ℂ)) (unitDiscSymmetry u z) = _
        rw [← discExtend_coe (f : C(Complex.UnitDisc, ℂ)) (unitDiscSymmetry u z),
          coe_unitDiscSymmetry]; rfl⟩⟩

private lemma hyperbolicLaplaceDisc_comp_unitDiscSymmetry (u : Complex.UnitDisc)
    (f : smoothFunctionsDisc) (z : Complex.UnitDisc) :
    hyperbolicLaplaceDisc ((compUnitDiscSymmetry u f : smoothFunctionsDisc) :
        C(Complex.UnitDisc, ℂ)) z =
      hyperbolicLaplaceDisc (f : C(Complex.UnitDisc, ℂ)) (unitDiscSymmetry u z) := by
  have hf := (isSmoothDisc_def _).mp (mem_smoothFunctionsDisc_iff.mp f.2)
  have hz_ball : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr z.norm_lt_one
  let ψ' : ℂ → ℂ := fun w ↦ -((1 - ‖(u : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - conj (u : ℂ) * w) ^ 2
  have hψ : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (discSymmetryMap u) (ψ' w) w := fun w hw ↦ by
    have h1 : HasDerivAt (fun t : ℂ ↦ (u : ℂ) - t) (-1 : ℂ) w := by
      simpa using (hasDerivAt_id w).const_sub (u : ℂ)
    have h2 : HasDerivAt (fun t : ℂ ↦ 1 - conj (u : ℂ) * t) (-conj (u : ℂ)) w := by
      simpa using ((hasDerivAt_id w).const_mul (conj (u : ℂ))).const_sub (1 : ℂ)
    refine (h1.div h2 (one_sub_conj_ball_ne_zero u hw)).congr_deriv ?_
    have hur : (u : ℂ) * conj (u : ℂ) = ((‖(u : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show (-1 * (1 - conj (u : ℂ) * w) - ((u : ℂ) - w) * -conj (u : ℂ)) /
        (1 - conj (u : ℂ) * w) ^ 2 = -(1 - (u : ℂ) * conj (u : ℂ)) /
        (1 - conj (u : ℂ) * w) ^ 2 by ring, hur]; dsimp only [ψ']; push_cast; rfl
  have hψ' : ∀ w ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ ψ' w := fun w hw ↦
    (differentiableAt_const _).div
      (((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id)).pow 2)
      (pow_ne_zero 2 (one_sub_conj_ball_ne_zero u hw))
  have hcomp_eq : ∀ w : Complex.UnitDisc,
      ((compUnitDiscSymmetry u f : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) w =
        (discExtend (f : C(Complex.UnitDisc, ℂ)) ∘ discSymmetryMap u) (w : ℂ) := fun w ↦ by
    change (f : C(Complex.UnitDisc, ℂ)) (unitDiscSymmetry u w) = _
    rw [← discExtend_coe (f : C(Complex.UnitDisc, ℂ)) (unitDiscSymmetry u w),
      Function.comp_apply, discSymmetryMap, coe_unitDiscSymmetry]
  rw [hyperbolicLaplaceDisc_eq_of_eq _ hcomp_eq z, hyperbolicLaplaceChart_def,
    wirtingerZZBar_comp_holo Metric.isOpen_ball Metric.isOpen_ball hf (fun w hw ↦ by
      simpa [mem_ball_zero_iff, discSymmetryMap, coe_unitDiscSymmetry] using
        (unitDiscSymmetry u (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))).norm_lt_one)
      hψ hψ' hz_ball]
  have hnorm_C : ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ 2 * ((‖ψ' (z : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ((1 - ‖(unitDiscSymmetry u z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast show ((1 - ‖(z : ℂ)‖ ^ 2) ^ 2 : ℝ) * ‖ψ' (z : ℂ)‖ ^ 2 =
        (1 - ‖(unitDiscSymmetry u z : ℂ)‖ ^ 2) ^ 2 by
      have hdiff : ‖1 - conj (u : ℂ) * (z : ℂ)‖ ^ 2 - ‖(u : ℂ) - (z : ℂ)‖ ^ 2 =
          (1 - ‖(u : ℂ)‖ ^ 2) * (1 - ‖(z : ℂ)‖ ^ 2) := by
        rw [← Complex.norm_conj (1 - conj (u : ℂ) * (z : ℂ)), map_sub, map_one, map_mul,
          Complex.conj_conj]; exact norm_one_sub_mul_conj_sq_sub (u : ℂ) (z : ℂ)
      rw [coe_unitDiscSymmetry]; dsimp only [ψ']
      rw [norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith [u.norm_lt_one, norm_nonneg (u : ℂ)]), norm_pow, norm_div]
      field_simp [one_sub_conj_ball_ne_zero u hz_ball]; rw [hdiff]; ring
  rw [show discSymmetryMap u (z : ℂ) = (unitDiscSymmetry u z : ℂ) from
    by rw [discSymmetryMap, coe_unitDiscSymmetry],
    ← mul_assoc, mul_assoc 4, hnorm_C, ← hyperbolicLaplaceDisc_apply]

private lemma compUnitDiscSymmetry_mem_eigenspaceDisc {μ : ℂ} (u : Complex.UnitDisc)
    {f : smoothFunctionsDisc} (hf : f ∈ eigenspaceDisc μ) :
    compUnitDiscSymmetry u f ∈ eigenspaceDisc μ := by
  rw [mem_eigenspaceDisc_iff] at hf ⊢
  ext z; rw [hyperbolicLaplaceDisc_comp_unitDiscSymmetry]
  simpa [compUnitDiscSymmetry] using congrFun hf (unitDiscSymmetry u z)

private noncomputable def dx (k : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ k z 1
private noncomputable def dy (k : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ k z Complex.I

private lemma four_mul_wirtingerZZBar_eq_on {k : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) k U) {z : ℂ} (hz : z ∈ U) :
    4 * wirtingerZZBar k z = dx (dx k) z + dy (dy k) z := by
  have hk_f := hk.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)
  have hdz_bar : HasFDerivAt (wirtingerZBar k) ((2 : ℂ)⁻¹ •
      (fderiv ℝ (dx k) z + Complex.I • fderiv ℝ (dy k) z)) z :=
    (((diffAt_of_contDiffOn hU (hk_f.clm_apply (contDiffOn_const (c := (1 : ℂ))))
      hz).hasFDerivAt.add ((diffAt_of_contDiffOn hU (hk_f.clm_apply
      (contDiffOn_const (c := Complex.I))) hz).hasFDerivAt.const_smul Complex.I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by rw [wirtingerZBar_def]; rfl)
  have hxy : dx (dy k) z = dy (dx k) z := by
    have hk_fd := (diffAt_of_contDiffOn hU hk_f hz).hasFDerivAt
    have h1 : fderiv ℝ (dx k) z =
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ k) z) :=
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp z hk_fd).fderiv
    have h2 : fderiv ℝ (dy k) z =
        (ContinuousLinearMap.apply ℝ ℂ Complex.I).comp (fderiv ℝ (fderiv ℝ k) z) :=
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).hasFDerivAt.comp z hk_fd).fderiv
    change fderiv ℝ (dy k) z 1 = fderiv ℝ (dx k) z Complex.I
    rw [h2, h1]; exact (hk.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp) 1 Complex.I
  rw [wirtingerZZBar_def, wirtingerZ_def, hdz_bar.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  change 4 * ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (dx (dx k) z + Complex.I * dx (dy k) z) -
    Complex.I * ((2 : ℂ)⁻¹ * (dy (dx k) z + Complex.I * dy (dy k) z)))) = _
  rw [← hxy]; ring_nf; rw [Complex.I_sq]; ring

private lemma radial_eigenspaceDisc_ode {m : ℕ} {g : smoothFunctionsDisc}
    (hg : g ∈ eigenspaceDisc (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (hrot : ∀ (c : Circle) (z : Complex.UnitDisc),
      (g : C(Complex.UnitDisc, ℂ)) (c • z) = (g : C(Complex.UnitDisc, ℂ)) z) :
    let h : ℝ → ℂ := fun t ↦ discExtend (g : C(Complex.UnitDisc, ℂ)) (t : ℂ)
    ContDiffOn ℝ (⊤ : ℕ∞) h (Ioo (-1 : ℝ) 1) ∧
    (∀ z : Complex.UnitDisc, (g : C(Complex.UnitDisc, ℂ)) z = h ‖(z : ℂ)‖) ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) * deriv h t)
        ((4 * (m : ℂ) * ((m : ℂ) + 1) * (r : ℂ) / ((1 - (r : ℂ) ^ 2) ^ 2)) * h r) r := by
  intro h
  let G : ℂ → ℂ := discExtend (g : C(Complex.UnitDisc, ℂ))
  have hG_cd := (isSmoothDisc_def _).mp (mem_smoothFunctionsDisc_iff.mp g.2)
  have hmaps : Set.MapsTo (Complex.ofRealCLM : ℝ → ℂ) (Ioo (-1 : ℝ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun t ht ↦ by simpa [mem_ball_zero_iff, abs_lt] using ht
  have hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) h (Ioo (-1 : ℝ) 1) :=
    hG_cd.comp Complex.ofRealCLM.contDiff.contDiffOn hmaps
  have hG_rad : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = h ‖z‖ := fun z hz ↦ by
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    by_cases hz0 : z = 0
    · subst hz0; simp [h, G]
    · let c : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz0)])⟩
      let zr : Complex.UnitDisc := Complex.UnitDisc.mk (‖z‖ : ℂ) (by simpa using hz')
      have hcz : c • zr = Complex.UnitDisc.mk z hz' := by
        ext1
        rw [Complex.UnitDisc.coe_circle_smul, Complex.UnitDisc.coe_mk, Complex.UnitDisc.coe_mk]
        exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
      have hrot_z := hrot c zr
      rwa [hcz, ← discExtend_coe (g : C(Complex.UnitDisc, ℂ)) zr,
        ← discExtend_coe (g : C(Complex.UnitDisc, ℂ)) (Complex.UnitDisc.mk z hz')] at hrot_z
  refine ⟨hh_cd, fun z ↦ by
    rw [← discExtend_coe (g : C(Complex.UnitDisc, ℂ)) z]
    exact hG_rad (z : ℂ) (mem_ball_zero_iff.mpr z.norm_lt_one), fun r hr ↦ ?_⟩
  rcases Set.mem_Ioo.mp hr with ⟨hr0, hr1⟩; have hr_Ioo : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simpa using hmaps hr_Ioo
  have hderiv_cd := contDiffOn_deriv_of_isOpen isOpen_Ioo hh_cd
  have hG_fderiv := hG_cd.fderiv_of_isOpen Metric.isOpen_ball (m := (⊤ : ℕ∞)) (by simp)
  have hdxx : dx (dx G) (r : ℂ) = deriv (deriv h) r := by
    have hev : (fun t : ℝ ↦ dx G (t : ℂ)) =ᶠ[𝓝 r] deriv h := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact ((diffAt_of_contDiffOn Metric.isOpen_ball hG_cd
        (hmaps ⟨by linarith [ht.1], ht.2⟩)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id t).ofReal_comp).deriv.symm
    exact (((diffAt_of_contDiffOn Metric.isOpen_ball
      (hG_fderiv.clm_apply (contDiffOn_const (c := (1 : ℂ)))) hr_ball).hasFDerivAt.comp_hasDerivAt
      r (hasDerivAt_id r).ofReal_comp).congr_of_eventuallyEq hev.symm).deriv.symm
  let φ : ℝ → ℝ := fun y ↦ Real.sqrt (r ^ 2 + y ^ 2)
  have hφ_pos : ∀ y : ℝ, 0 < r ^ 2 + y ^ 2 := fun y ↦ by nlinarith [hr0, sq_nonneg y]
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (y / φ y) y := fun y ↦ by
    have hinner : HasDerivAt (fun t : ℝ ↦ r ^ 2 + t ^ 2) (2 * y) y := by
      simpa [mul_comm] using (hasDerivAt_pow 2 y).const_add (r ^ 2)
    refine ((Real.hasDerivAt_sqrt (hφ_pos y).ne').comp y hinner).congr_deriv ?_
    change 1 / (2 * φ y) * (2 * y) = y / φ y; field_simp [(Real.sqrt_pos.mpr (hφ_pos y)).ne']
  let δ : ℝ := Real.sqrt (1 - r ^ 2)
  have hball_y : ∀ y ∈ Ioo (-δ) δ, (r : ℂ) + Complex.I * (y : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    fun y hy ↦ by
      have hsq : y ^ 2 < δ ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y, abs_lt.mpr hy]
      rw [Real.sq_sqrt (by nlinarith)] at hsq
      rw [mem_ball_zero_iff, norm_ofReal_add_I_mul, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hline : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (r : ℂ) + Complex.I * (t : ℂ)) Complex.I y :=
    fun y ↦ by simpa using ((hasDerivAt_id y).ofReal_comp.const_mul Complex.I).const_add (r : ℂ)
  have hdyy : dy (dy G) (r : ℂ) = (r : ℂ)⁻¹ * deriv h r := by
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by nlinarith)
    have hev0 : (fun t : ℝ ↦ dy G ((r : ℂ) + Complex.I * (t : ℂ))) =ᶠ[𝓝 0]
        fun t : ℝ ↦ ((t / φ t : ℝ) : ℂ) * deriv h (φ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩] with t ht
      have hev_t : (fun s : ℝ ↦ G ((r : ℂ) + Complex.I * (s : ℂ))) =ᶠ[𝓝 t] fun s ↦ h (φ s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        rw [hG_rad _ (hball_y s hs), norm_ofReal_add_I_mul]
      have hφ_Ioo : φ t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [Real.sqrt_nonneg (r ^ 2 + t ^ 2)], by
        dsimp only [φ]; rw [← norm_ofReal_add_I_mul r t]; exact mem_ball_zero_iff.mp (hball_y t ht)⟩
      exact (((diffAt_of_contDiffOn Metric.isOpen_ball hG_cd (hball_y t ht)).hasFDerivAt
        |>.comp_hasDerivAt t (hline t)).congr_of_eventuallyEq hev_t.symm).deriv.symm.trans
        (((diffAt_of_contDiffOn isOpen_Ioo hh_cd hφ_Ioo).hasDerivAt.scomp t
          (hφ_deriv t)).congr_deriv (by rw [Complex.real_smul])).deriv
    have hφ0 : φ 0 = r := by simp [φ, Real.sqrt_sq hr0.le]
    have h1 := (((diffAt_of_contDiffOn Metric.isOpen_ball
      (hG_fderiv.clm_apply (contDiffOn_const (c := Complex.I))) (by simpa using hr_ball :
        (r : ℂ) + Complex.I * ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1)).hasFDerivAt.comp_hasDerivAt
        0 (hline 0)).congr_deriv (by rw [Complex.ofReal_zero, mul_zero, add_zero])
      ).congr_of_eventuallyEq hev0.symm
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / φ t) r⁻¹ 0 :=
      ((hasDerivAt_id (0 : ℝ)).div (hφ_deriv 0) (by rw [hφ0]; exact hr0.ne')).congr_deriv
        (by simp [hφ0]; field_simp [hr0.ne'])
    have h2 : HasDerivAt (fun t : ℝ ↦ ((t / φ t : ℝ) : ℂ) * deriv h (φ t))
        ((r : ℂ)⁻¹ * deriv h r) 0 :=
      ((by simpa using hdiv.ofReal_comp : HasDerivAt (fun t : ℝ ↦ ((t / φ t : ℝ) : ℂ))
        (r : ℂ)⁻¹ 0).mul (((by rw [hφ0]; exact (diffAt_of_contDiffOn isOpen_Ioo hderiv_cd
          hr_Ioo).hasDerivAt : HasDerivAt (deriv h) (deriv (deriv h) r) (φ 0)).scomp 0
          (hφ_deriv 0)).congr_deriv (by rw [zero_div, zero_smul]))).congr_deriv (by simp [hφ0])
    exact h1.deriv.symm.trans h2.deriv
  have heig := congrFun (mem_eigenspaceDisc_iff.mp hg)
    (Complex.UnitDisc.mk (r : ℂ) (by simpa [abs_of_pos hr0] using hr1))
  simp only [Pi.smul_apply, smul_eq_mul] at heig
  rw [hyperbolicLaplaceDisc_apply, Complex.UnitDisc.coe_mk,
    show (g : C(Complex.UnitDisc, ℂ)) (Complex.UnitDisc.mk (r : ℂ) (by
      simpa [abs_of_pos hr0] using hr1)) = h r by
      rw [← discExtend_coe (g : C(Complex.UnitDisc, ℂ)), Complex.UnitDisc.coe_mk],
    show ((1 - ‖(r : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (r : ℂ) ^ 2 by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; push_cast; ring] at heig
  have h4 := four_mul_wirtingerZZBar_eq_on Metric.isOpen_ball hG_cd hr_ball; rw [hdxx, hdyy] at h4
  have hW : ((1 - (r : ℂ) ^ 2) ^ 2) * (deriv (deriv h) r + (r : ℂ)⁻¹ * deriv h r) =
      4 * (m : ℂ) * ((m : ℂ) + 1) * h r := by
    calc _ = 4 * (1 - (r : ℂ) ^ 2) ^ 2 * wirtingerZZBar G (r : ℂ) := by rw [← h4]; ring
      _ = 4 * (m : ℂ) * ((m : ℂ) + 1) * h r := heig
  refine (((hasDerivAt_id r).ofReal_comp.mul
    ((diffAt_of_contDiffOn isOpen_Ioo hderiv_cd hr_Ioo).hasDerivAt)).congr_deriv ?_)
  simp only [Complex.ofReal_one, id_eq, one_mul]
  field_simp [(by exact_mod_cast (by nlinarith : (1 - r ^ 2 : ℝ) ≠ 0) : 1 - (r : ℂ) ^ 2 ≠ 0)]
  rw [← mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr0.ne') (deriv h r)]
  linear_combination (r : ℂ) * hW

private lemma zonalDisc_zero_radial_pos (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let h₀ := discExtend ((zonalDiscRight m 0 : smoothFunctionsDisc) :
      C(Complex.UnitDisc, ℂ)) (r : ℂ)
    h₀.im = 0 ∧ (2 * (m : ℝ) + 1) ≤ h₀.re := by
  intro h₀
  have hnorm : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  let zr : Complex.UnitDisc := Complex.UnitDisc.mk (r : ℂ) hnorm
  have heq : h₀ = zonalDisc m zr 0 := by
    dsimp only [h₀]
    rw [← Complex.UnitDisc.coe_mk (r : ℂ) hnorm, discExtend_coe, coe_zonalDiscRight_apply]
  have hpfm : h₀ = (2 * (m : ℂ) + 1) * pfmFun m 0 (ellDisc zr) := by
    rw [heq, zonalDisc_eq_pfmZero_omegaTzw]
    simp only [Complex.UnitDisc.coe_zero, map_zero, omegaTzw_zero_zero, omegaRho_eq_omegaScale,
      pfmFun_omegaScale, neg_zero, zpow_zero, one_mul]
  let f : ℕ → ℝ := fun k ↦ (m.choose k : ℝ) ^ 2 * (r ^ (2 * k) / (1 - r ^ 2) ^ m)
  have hS_cast : pfmFun m 0 (ellDisc zr) = ((∑ k ∈ Finset.range (m + 1), f k : ℝ) : ℂ) := by
    rw [show ellDisc zr = coeProdOmega (r : ℂ) (r : ℂ)
        (by exact_mod_cast (by nlinarith : (r * r : ℝ) ≠ 1)) from
        OmegaDomain.ext (by simp [zr, Complex.conj_ofReal]),
      pfmFun_coeProd, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonneg m 0 (Nat.zero_le m), pow_zero, one_mul, Nat.sub_zero]
    dsimp only [f]; push_cast; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_zero]; ring
  have hden_pos : 0 < (1 - r ^ 2) ^ m := pow_pos (by nlinarith) m
  have hS_ge : 1 ≤ ∑ k ∈ Finset.range (m + 1), f k := by
    have h0_ge : 1 ≤ f 0 := by
      simpa [f] using (one_le_inv₀ hden_pos).mpr (pow_le_one₀ (by nlinarith) (by nlinarith))
    have hsplit := Finset.add_sum_erase (Finset.range (m + 1)) f
      (Finset.mem_range.mpr (Nat.succ_pos m))
    have hrest : 0 ≤ ∑ k ∈ (Finset.range (m + 1)).erase 0, f k := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hr0 _) hden_pos.le)
    linarith
  rw [hpfm, hS_cast, show (2 * (m : ℂ) + 1) = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, by nlinarith⟩

/-- **Corollary `\label{cor:zonalpropertieshyp}`(a) (eigenspace uniqueness)**: every
$f \in X_{4m(m+1)}(\mathbb{D})$ invariant under all $\varphi \in \mathrm{Aut}(\mathbb{D})$ fixing
$u$ is a unique scalar multiple of $Z_m^{\mathbb{D}}(\cdot, u)$. -/
theorem existsUnique_smul_zonalDiscRight (m : ℕ) (u : Complex.UnitDisc) {f : smoothFunctionsDisc}
    (hf : f ∈ eigenspaceDisc (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (hinv : ∀ φ : Complex.UnitDisc → Complex.UnitDisc, IsDiscAut φ → φ u = u →
      ∀ z : Complex.UnitDisc, (f : C(Complex.UnitDisc, ℂ)) (φ z) =
        (f : C(Complex.UnitDisc, ℂ)) z) :
    ∃! a : ℂ, f = a • zonalDiscRight m u := by
  have hcircle0 : ∀ c : Circle, c • (0 : Complex.UnitDisc) = 0 := fun c ↦ by
    ext1; simp [Complex.UnitDisc.coe_circle_smul]
  let g : smoothFunctionsDisc := compUnitDiscSymmetry u f
  have hrot_g : ∀ (c : Circle) (z : Complex.UnitDisc),
      (g : C(Complex.UnitDisc, ℂ)) (c • z) = (g : C(Complex.UnitDisc, ℂ)) z := fun c z ↦ by
    have hφu : unitDiscSymmetry u (c • unitDiscSymmetry u u) = u := by
      rw [show unitDiscSymmetry u u = 0 by ext1; simp [coe_unitDiscSymmetry], hcircle0]
      ext1; simp [coe_unitDiscSymmetry]
    simpa [g, compUnitDiscSymmetry, unitDiscSymmetry_involutive u z] using
      hinv _ (isDiscAut_conj_circle_smul u c) hφu (unitDiscSymmetry u z)
  let z₀ : smoothFunctionsDisc := zonalDiscRight m 0
  let h : ℝ → ℂ := fun t ↦ discExtend (g : C(Complex.UnitDisc, ℂ)) (t : ℂ)
  let h₀ : ℝ → ℂ := fun t ↦ discExtend (z₀ : C(Complex.UnitDisc, ℂ)) (t : ℂ)
  obtain ⟨hh_cd, hg_rad, hh_ode⟩ :=
    radial_eigenspaceDisc_ode (compUnitDiscSymmetry_mem_eigenspaceDisc u hf) hrot_g
  obtain ⟨hh₀_cd, hz₀_rad, hh₀_ode⟩ := radial_eigenspaceDisc_ode
    (zonalDiscRight_mem_eigenspaceDisc m 0) fun c z ↦
      zonalDiscRight_comp_aut m (isDiscAut_circle_smul c) (hcircle0 c) z
  let a : ℂ := h 0 / (2 * (m : ℂ) + 1); let h₁ : ℝ → ℂ := fun t ↦ h t - a * h₀ t
  have hh₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) h₁ (Ioo (-1 : ℝ) 1) :=
    hh_cd.sub (contDiffOn_const.mul hh₀_cd)
  have hh₁_0 : h₁ 0 = 0 := by
    have h0_val : h₀ 0 = 2 * (m : ℂ) + 1 := by
      dsimp only [h₀, z₀]; rw [Complex.ofReal_zero, ← Complex.UnitDisc.coe_zero, discExtend_coe,
        coe_zonalDiscRight_apply, zonalDisc_self]
    dsimp only [h₁, a]; rw [h0_val, div_mul_cancel₀ _ (two_mul_nat_add_one_ne_zero m), sub_self]
  have hh₁_ode : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * deriv h₁ t)
      ((4 * (m : ℂ) * ((m : ℂ) + 1) * (r : ℂ) / ((1 - (r : ℂ) ^ 2) ^ 2)) * h₁ r) r := by
    intro r hr
    have hev : (fun t : ℝ ↦ (t : ℂ) * deriv h₁ t) =ᶠ[𝓝 r]
        (fun t : ℝ ↦ (t : ℂ) * deriv h t) - fun t : ℝ ↦ a * ((t : ℂ) * deriv h₀ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [hr.1], hr.2⟩ : r ∈ Ioo (-1 : ℝ) 1)]
        with t ht
      have hder : deriv h₁ t = deriv h t - a * deriv h₀ t :=
        ((diffAt_of_contDiffOn isOpen_Ioo hh_cd ht).hasDerivAt.sub
          ((diffAt_of_contDiffOn isOpen_Ioo hh₀_cd ht).hasDerivAt.const_mul a)).deriv
      change (t : ℂ) * deriv h₁ t = (t : ℂ) * deriv h t - a * ((t : ℂ) * deriv h₀ t)
      rw [hder]; ring
    exact (((hh_ode r hr).sub ((hh₀_ode r hr).const_mul a)).congr_of_eventuallyEq hev).congr_deriv
      (by dsimp only [h₁]; ring)
  let W : ℝ → ℂ := fun t ↦ (t : ℂ) * (h₀ t * deriv h₁ t - h₁ t * deriv h₀ t)
  have hW_zero : ∀ r ∈ Ioo (0 : ℝ) 1, W r = 0 := by
    refine eq_zero_of_deriv_eq_zero_on_Ioo (by simp [W])
      ((Complex.ofRealCLM.contDiff.contDiffOn.mul
        ((hh₀_cd.mul (contDiffOn_deriv_of_isOpen isOpen_Ioo hh₁_cd)).sub
          (hh₁_cd.mul (contDiffOn_deriv_of_isOpen isOpen_Ioo hh₀_cd)))).continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)) fun r hr ↦ ?_
    have hr_Ioo : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    rw [show W = fun t : ℝ ↦ h₀ t * ((t : ℂ) * deriv h₁ t) - h₁ t * ((t : ℂ) * deriv h₀ t) by
      ext t; dsimp only [W]; ring]
    exact (((diffAt_of_contDiffOn isOpen_Ioo hh₀_cd hr_Ioo).hasDerivAt.mul (hh₁_ode r hr)).sub
      ((diffAt_of_contDiffOn isOpen_Ioo hh₁_cd hr_Ioo).hasDerivAt.mul
        (hh₀_ode r hr))).congr_deriv (by ring)
  have hh₀_ne : ∀ {r : ℝ}, 0 ≤ r → r < 1 → h₀ r ≠ 0 := fun hr0 hr1 hz ↦ by
    have hpos := (zonalDisc_zero_radial_pos m hr0 hr1).2
    dsimp only [h₀, z₀] at hz; rw [hz, Complex.zero_re] at hpos; linarith
  have hquo_zero : ∀ r ∈ Ioo (0 : ℝ) 1, h₁ r / h₀ r = 0 := by
    refine eq_zero_of_deriv_eq_zero_on_Ioo (by simp [hh₁_0])
      ((hh₁_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)).div
        (hh₀_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩))
        (hh₀_ne le_rfl one_pos)) fun r hr ↦ ?_
    have hr_Ioo : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    refine (((diffAt_of_contDiffOn isOpen_Ioo hh₁_cd hr_Ioo).hasDerivAt).div
      ((diffAt_of_contDiffOn isOpen_Ioo hh₀_cd hr_Ioo).hasDerivAt)
      (hh₀_ne hr.1.le hr.2)).congr_deriv ?_
    have hsub0 := (mul_eq_zero.mp (hW_zero r hr)).resolve_left (Complex.ofReal_ne_zero.mpr hr.1.ne')
    rw [show deriv h₁ r * h₀ r - h₁ r * deriv h₀ r = 0 by linear_combination hsub0, zero_div]
  have hg_eq : g = a • z₀ := by
    ext z; rw [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul, hg_rad z, hz₀_rad z]
    refine sub_eq_zero.mp ?_
    rcases eq_or_lt_of_le (norm_nonneg (z : ℂ)) with hz0 | hzpos
    · rw [← hz0]; exact hh₁_0
    · exact (div_eq_zero_iff.mp (hquo_zero ‖(z : ℂ)‖ ⟨hzpos, z.norm_lt_one⟩)).resolve_right
        (hh₀_ne (norm_nonneg _) z.norm_lt_one)
  have hf_eq : f = a • zonalDiscRight m u := by
    ext z
    have hgz := congrArg (fun k : smoothFunctionsDisc ↦
      (k : C(Complex.UnitDisc, ℂ)) (unitDiscSymmetry u z)) hg_eq
    dsimp only [g, compUnitDiscSymmetry, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hgz
    rw [unitDiscSymmetry_involutive u z, Subalgebra.coe_smul, ContinuousMap.smul_apply,
      smul_eq_mul] at hgz
    rw [hgz, Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul]; congr 1
    dsimp only [z₀]; rw [coe_zonalDiscRight_apply, coe_zonalDiscRight_apply,
      ← show unitDiscSymmetry u u = 0 by ext1; simp [coe_unitDiscSymmetry]]
    exact zonalDisc_aut m (isDiscAut_unitDiscSymmetry u) z u
  exact ⟨a, hf_eq, fun a' ha' ↦
    smul_left_injective ℂ (zonalDiscRight_ne_zero m u) (ha'.symm.trans hf_eq)⟩

/-- Conjugation symmetry of orthonormal Poisson Fourier modes along $\mathrm{L}_{\mathbb{D}}$:
$\overline{Y_j^{-m}(\ell_{\mathbb{D}}(u))} = (-1)^{|j|} Y_{-j}^{-m}(\ell_{\mathbb{D}}(u)) =
Y_{-j}^{-m}(\ell_{\mathbb{D}}(-u))$. -/
theorem conj_orthonormalPFM_ellDisc (m : ℕ) (j : ℤ) (hj : j.natAbs ≤ m) (u : Complex.UnitDisc) :
    conj (((orthonormalPFM (⟨(m, j), hj⟩ : pfmIndex) : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellDisc u)) = (-1 : ℂ) ^ j.natAbs *
      ((orthonormalPFM (⟨(m, -j), by simpa using hj⟩ : pfmIndex) : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellDisc u) ∧
    conj (((orthonormalPFM (⟨(m, j), hj⟩ : pfmIndex) : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellDisc u)) =
      ((orthonormalPFM (⟨(m, -j), by simpa using hj⟩ : pfmIndex) : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellDisc (-u)) := by
  have hconj_p : conj (pfmFun m j (ellDisc u)) = pfmFun m (-j) (ellDisc u) := by
    rw [show ellDisc u = coeProdOmega (u : ℂ) (conj (u : ℂ)) (unitDisc_mul_conj_ne_one u) from rfl,
      pfmFun_coeProd, pfmFun_coeProd]
    have hden_real : conj ((1 - (u : ℂ) * conj (u : ℂ)) ^ m) =
        (1 - (u : ℂ) * conj (u : ℂ)) ^ m := by rw [map_pow]; congr 1; simp [mul_comm]
    rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩ <;> (
      have hkn : k ≤ m := by simpa using hj
      try rw [neg_neg]
      rw [pfmChart00_of_nonneg m k hkn, pfmChart00_of_nonpos m k hkn, map_mul, map_pow,
        map_neg, map_one, map_sum]; congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [map_mul, map_natCast, map_div₀, map_pow, Complex.conj_conj, hden_real]
        ring)
  let idx : pfmIndex := ⟨(m, j), hj⟩; let idx' : pfmIndex := ⟨(m, -j), by simpa using hj⟩
  have h1 : conj (((orthonormalPFM idx : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellDisc u)) = (-1 : ℂ) ^ j.natAbs *
      ((orthonormalPFM idx' : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellDisc u) := by
    rw [coe_orthonormalPFM_apply idx, coe_orthonormalPFM_apply idx', map_mul,
      conj_orthonormalPFMScale, orthonormalPFMScale_neg, hconj_p]; dsimp only [idx, idx']; ring
  have hscale : ((orthonormalPFM idx' : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellDisc (-u)) = (-1 : ℂ) ^ j.natAbs *
      ((orthonormalPFM idx' : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellDisc u) := by
    rw [coe_orthonormalPFM_apply idx', coe_orthonormalPFM_apply idx',
      show ellDisc (-u) = omegaScale (-1 : ℂˣ) (ellDisc u) from
        OmegaDomain.ext (by simp [Complex.UnitDisc.coe_neg, scaleOnePoint_coe]), pfmFun_omegaScale]
    dsimp only [idx']
    rw [Units.val_neg, Units.val_one, neg_neg, ← neg_one_pow_natAbs_eq_zpow]; ring
  exact ⟨h1, h1.trans hscale.symm⟩

/-- Conjugation symmetry between $\mathrm{L}_{\mathbb{D}}$ and $\mathrm{L}_{\widehat{\mathbb{C}}}$:
$\overline{Z_m(\ell_{\mathbb{D}}(u), \ell_{\widehat{\mathbb{C}}}(\eta))} =
Z_m(\ell_{\widehat{\mathbb{C}}}(\eta), \ell_{\mathbb{D}}(-u))$. -/
theorem conj_complexZonalHarmonic_ellDisc_ellHatC (m : ℕ) (u : Complex.UnitDisc)
    (η : OnePoint ℂ) : conj (complexZonalHarmonic m (ellDisc u) (ellHatC η)) =
      complexZonalHarmonic m (ellHatC η) (ellDisc (-u)) := by
  rw [complexZonalHarmonic_def, complexZonalHarmonic_def, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j.natAbs ≤ m := by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega
  have hj_neg : (-j).natAbs ≤ m := by simpa using hj_le
  let idx₁ : pfmIndex := ⟨(m, j), hj_le⟩; let idx₂ : pfmIndex := ⟨(m, -j), hj_neg⟩
  have h1 := (conj_orthonormalPFM_ellDisc m j hj_le u).2
  have h2 := conj_orthonormalPFM_ellHatC m (-j) hj_neg η
  rw [coe_orthonormalPFM_apply idx₁, coe_orthonormalPFM_apply idx₂] at h1
  rw [coe_orthonormalPFM_apply idx₂, coe_orthonormalPFM_apply (⟨(m, -(-j)), _⟩ : pfmIndex)] at h2
  simp only [idx₁, idx₂, neg_neg] at h1 h2; rw [map_mul, h1, h2, mul_comm]

/-- **Corollary `\label{cor:zonalpropertieshyp}`(f) (orthonormal PFM form)**:
$$Z_m^{\mathbb{D}}(z, u) = \sum_{|j| \le m} (-1)^{|j|}\, \overline{e_j(u)}\, e_j(z) =
\sum_{|j| \le m} \overline{e_j(-u)}\, e_j(z)$$
for $e_j = Y_j^{-m} \circ \ell_{\mathbb{D}}$. -/
theorem zonalDisc_eq_sum_orthonormalPFM (m : ℕ) (z u : Complex.UnitDisc) :
    zonalDisc m z u = ∑ j : {j : ℤ // j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)},
      let hj : j.1.natAbs ≤ m := by rcases Finset.mem_Icc.mp j.2 with ⟨h1, h2⟩; omega
      let e := shadowDiscAlgHom (orthonormalPFM (⟨(m, j.1), hj⟩ : pfmIndex))
      (-1 : ℂ) ^ j.1.natAbs * conj ((e : C(Complex.UnitDisc, ℂ)) u) *
        (e : C(Complex.UnitDisc, ℂ)) z := by
  rw [zonalDisc_def, complexZonalHarmonic_def, ← Finset.sum_coe_sort (Finset.Icc (-(m : ℤ)) m)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1.natAbs ≤ m := by rcases Finset.mem_Icc.mp j.2 with ⟨h1, h2⟩; omega
  let idx : pfmIndex := ⟨(m, j.1), hj⟩; let e := shadowDiscAlgHom (orthonormalPFM idx)
  have hconj := (conj_orthonormalPFM_ellDisc m j.1 hj u).1
  rw [coe_orthonormalPFM_apply idx, coe_orthonormalPFM_apply ⟨(m, -j.1), by simpa using hj⟩]
    at hconj
  have he : ∀ w : Complex.UnitDisc, ((e : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) w =
      orthonormalPFMScale m j.1 * pfmFun m j.1 (ellDisc w) := fun w ↦ by
    rw [shadowDiscAlgHom_apply, shadowDiscFun_apply, coe_orthonormalPFM_apply idx]
  change _ = (-1 : ℂ) ^ j.1.natAbs * conj (((e : smoothFunctionsDisc) :
    C(Complex.UnitDisc, ℂ)) u) * ((e : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) z
  rw [he u, he z, ← show (-1 : ℂ) ^ j.1.natAbs *
      conj (orthonormalPFMScale m j.1 * pfmFun m j.1 (ellDisc u)) =
      orthonormalPFMScale m (-j.1) * pfmFun m (-j.1) (ellDisc u) by
    rw [hconj, ← mul_assoc, neg_one_pow_sq, one_mul]]; ring

/-- **Corollary `\label{cor:zonalpropertieshyp}`(f) (repaired general basis form, `l.1535`)**:
for any `omegaPairing`-orthonormal family $\{F_j : j = 1, \dots, 2m+1\}$ in $X_{4m(m+1)}(\Omega)$
and disk shadows $e_j = F_j \circ \ell_{\mathbb{D}}$,
$$Z_m^{\mathbb{D}}(z, u) = \sum_{j = 1}^{2m + 1} \overline{e_j(-u)}\, e_j(z).$$ -/
theorem zonalDisc_eq_sum_omegaBasis (m : ℕ)
    (F : Fin (2 * m + 1) → eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (horth : ∀ j k : Fin (2 * m + 1), omegaPairing (F j).1 (F k).1 = if j = k then 1 else 0)
    (z u : Complex.UnitDisc) :
    let e : Fin (2 * m + 1) → smoothFunctionsDisc := fun j ↦ shadowDiscAlgHom (F j).1
    zonalDisc m z u = ∑ j : Fin (2 * m + 1),
      conj ((e j : C(Complex.UnitDisc, ℂ)) (-u)) * (e j : C(Complex.UnitDisc, ℂ)) z := by
  intro e
  have hG := complexZonalRight_eq_sum_of_conj F horth (ellDisc u) (ellDisc (-u)) fun η ↦ by
    rw [coe_complexZonalRight_apply, complexZonalHarmonic_symm,
      conj_complexZonalHarmonic_ellDisc_ellHatC]
  have hev := congrArg (fun H : holomorphicFunctionsOmega ↦ (H : C(OmegaDomain, ℂ)) (ellDisc z)) hG
  rw [coe_complexZonalRight_apply, ← zonalDisc_def, coe_finset_sum_holomorphic,
    ContinuousMap.coe_sum, Finset.sum_apply] at hev
  rw [hev]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [e, shadowDiscAlgHom_apply, shadowDiscFun_apply]

end

end Papers.arxiv_2312_12931

end
