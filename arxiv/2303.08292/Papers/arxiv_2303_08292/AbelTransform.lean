module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Breckling, Malena I. Español, Victoria
   Uribe, Chrisitan Bobmara, Jordan Pillow, Brandon Baldonado, "Box-Constrained $L_1/L_2$
   Minimization in Single-View Tomographic Reconstruction", arXiv:2303.08292,
   https://arxiv.org/abs/2303.08292v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.PlanarProjection
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Continuous Abel Transform, Synthetic Radial Kernels, and Single-View Projection Matrices

This module formalizes the continuous and discrete forward projection models from Sections 1, 2.1,
2.2, 3.1, and 3.2 of Breckling, Español, Uribe, Bobmara, Pillow, and Baldonado,
arXiv:2303.08292 (2023-03-14):
1. **Continuous Abel transform and synthetic kernels** (`abelHalfTransform`,
   `abelTransform`, `abelKernel₁`, `abelKernel₂`,
   `abelKernel₃`, `sphereCrossRadius`): half-ray and full-chord Abel
   transforms, evenness, linearity, bridge to `MeasureTheory.abelRadonProjection`, integrability
   and Table 1 closed forms, spherical cross-section radius identity, and factor-of-two witness.
2. **Cone-beam geometry and onion-peeling discretizations** (`ConeBeamGeometry`,
   `cylindricalAnnulus`, `coneBeamRaySpeed`,
   `coneBeamIntersectionLength`, `coneBeamMatrix`,
   `parallelOnionCoeff`, `parallelOnionMatrix`,
   `ker_parallelOnionMatrix_eq_bot`): magnification and SEALab parameters, 3D photon
   ray parametrization, focal-plane scaling at $t = \xi^{-1}$, cone-beam matrix bounds, and
   block-diagonal upper-triangular injectivity ($\ker A = \{0\}$) of the parallel-beam matrix.

## Main declarations

- `abelHalfTransform`, `abelTransform`,
  `abelTransform_comp_sq_eq_abelRadonProjection`: half-ray and full-chord Abel
  transforms and radial Radon projection equivalence.
- `abelKernel₁`, `abelKernel₂`, `abelKernel₃`,
  `abelTransform_abelKernel₁`, `abelTransform_abelKernel₂`,
  `abelTransform_abelKernel₃`, `abelHalfTransform_abelKernel₁_ne`: synthetic
  test kernels, Table 1 closed forms, and factor-of-two discrepancy witness.
- `sphereCrossRadius`, `sphereCrossRadius_eq_sqrt`: spherical cross-section
  radius identity $\nu \sin(\arccos(y / \nu)) = \sqrt{\nu^2 - y^2}$.
- `ConeBeamGeometry`, `ConeBeamGeometry.magnification`,
  `sealabGeometry`, `sealabGeometry_magnification`,
  `ConeBeamGeometry.photonRay`, `cylindricalAnnulus`,
  `coneBeamRaySpeed`, `coneBeamIntersectionLength`,
  `coneBeamMatrix`: cone-beam geometry, focal-plane magnification scaling, and ray-length
  matrix entries.
- `parallelOnionCoeff`, `parallelOnionMatrix`,
  `ker_parallelOnionMatrix_eq_bot`: parallel-beam onion-peeling matrix and trivial
  kernel theorem.

## Source correspondence

From `ex_article.tex`:
- `\label{eqn::integral_eqn}` (lines 70-73): `abelHalfTransform`,
  `abelHalfTransform_def`, `abelHalfTransform_apply`,
  `abelTransform`, `abelTransform_def`, `abelTransform_apply`,
  `abelHalfTransform_abelKernel₁_ne`.
- `\label{sec::abel}`, `\label{eqn::line_seg}` (lines 138-155): `ConeBeamGeometry`,
  `ConeBeamGeometry.magnification`, `ConeBeamGeometry.magnification_def`,
  `ConeBeamGeometry.photonRay`, `ConeBeamGeometry.photonRay_def`,
  `cylindricalAnnulus`, `cylindricalAnnulus_def`,
  `coneBeamRaySpeed`, `coneBeamRaySpeed_def`,
  `coneBeamIntersectionLength`, `coneBeamIntersectionLength_def`,
  `coneBeamMatrix`, `coneBeamMatrix_def`,
  `parallelOnionCoeff`, `parallelOnionCoeff_def`,
  `parallelOnionMatrix`, `parallelOnionMatrix_def`.
- Section 2.2 (line 198, $\mathrm{Null}(A) = \{0\}$): `ker_parallelOnionMatrix_eq_bot`.
- Section 3.1, `\label{tab:test_functions}` (lines 228-250): `sphereCrossRadius`,
  `sphereCrossRadius_def`, `sphereCrossRadius_eq_sqrt`,
  `abelKernel₁`, `abelKernel₁_def`, `abelKernel₁_of_le`,
  `abelKernel₁_of_gt`, `abelKernel₂`, `abelKernel₂_def`,
  `abelKernel₂_of_le`, `abelKernel₂_of_gt`, `abelKernel₃`,
  `abelKernel₃_def`, `abelKernel₃_of_le`, `abelKernel₃_of_gt`,
  `abelTransform_abelKernel₁`, `abelTransform_abelKernel₂`,
  `abelTransform_abelKernel₃`.
- Section 3.2 (line 319): `sealabGeometry`, `sealabGeometry_magnification`,
  `sealabGeometry_magnification_ne`, `sealabSDDGeometry`,
  `sealabSDDGeometry_magnification`.

## Formalization Notes

- **Missing factor of $2$ in `\eqref{eqn::integral_eqn}` (lines 70-72)**: the displayed integral
  $\int_{|a|}^\infty \frac{r u(r, y)}{\sqrt{r^2 - a^2}}\,dr$ omits the leading factor of $2$ for the
  two symmetric half-chords across $z = 0$, whereas Table 1 (`\label{tab:test_functions}`,
  lines 242-244) reports $2\sqrt{\delta^2 - x^2}$ for $f_1(r; \delta) = 1$. We formalize both
  `abelHalfTransform` (literal `\eqref{eqn::integral_eqn}`) and `abelTransform` ($2 \times$),
  together with the witness `abelHalfTransform_abelKernel₁_ne`.
- **Table 1 domain bound (line 240)**: `\label{tab:test_functions}` writes $x \le \delta$ for
  $A\{f_k\}(x; \delta)$, omitting $|x| \le \delta$ (assuming $x \ge 0$); for $x < -\delta$ the chord
  misses the disk and the transform vanishes. We state Table 1 identities for $|x| \le \delta$ and
  vanishing lemmas for $\delta < |x|$.
- **SEALab magnification arithmetic (line 319)**: Section 3.2 specifies origin-to-detector distance
  $|z_D| = 70.3\,\mathrm{cm}$ and origin-to-source distance $|z_S| = 59.2\,\mathrm{cm}$ and reports
  magnification $1.1875$. Under $\xi = (|z_D| + |z_S|) / |z_S|$ (line 141), `zSource = -59.2` and
  `zDetector = 70.3` give `2.1875` (`35 / 16`), whereas `1.1875` (`19 / 16`) equals $|z_D| / |z_S|$
  (or $\xi$ for source-to-detector distance $70.3\,\mathrm{cm}$, `zDetector = 11.1`). We prove
  `sealabGeometry_magnification` (`= 2.1875`), `sealabGeometry_magnification_ne`, and
  `sealabSDDGeometry_magnification` (`= 1.1875`).
-/

@[expose] public section

namespace Papers.arxiv_2303_08292

section ContinuousAbelTransform

open MeasureTheory Set
open scoped Real

/-- Half-ray Abel integral $\int_{|a|}^\infty \frac{r u(r)}{\sqrt{r^2 - a^2}}\,dr$ appearing
literally in the source integral equation. -/
noncomputable def abelHalfTransform (u : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ r in Ioi |a|, r * u r / Real.sqrt (r ^ 2 - a ^ 2)
/-- Function-level unfolding of `abelHalfTransform`. -/
lemma abelHalfTransform_def (u : ℝ → ℝ) :
    abelHalfTransform u = fun a : ℝ ↦ ∫ r in Ioi |a|, r * u r / Real.sqrt (r ^ 2 - a ^ 2) := rfl
@[simp, grind =] lemma abelHalfTransform_apply (u : ℝ → ℝ) (a : ℝ) :
    abelHalfTransform u a = ∫ r in Ioi |a|, r * u r / Real.sqrt (r ^ 2 - a ^ 2) := rfl

/-- Full chord Abel transform $A\{u\}(a) = 2 \int_{|a|}^\infty \frac{r u(r)}{\sqrt{r^2 - a^2}}\,dr$,
matching Table 1 and `MeasureTheory.abelRadonProjection`. -/
noncomputable def abelTransform (u : ℝ → ℝ) (a : ℝ) : ℝ := 2 * abelHalfTransform u a
/-- Function-level unfolding of `abelTransform`. -/
lemma abelTransform_def (u : ℝ → ℝ) :
    abelTransform u = fun a : ℝ ↦ 2 * abelHalfTransform u a := rfl
@[simp, grind =] lemma abelTransform_apply (u : ℝ → ℝ) (a : ℝ) :
    abelTransform u a = 2 * abelHalfTransform u a := rfl

/-- Evenness of `abelHalfTransform` in the detector offset $a$. -/
theorem abelHalfTransform_neg (u : ℝ → ℝ) (a : ℝ) :
    abelHalfTransform u (-a) = abelHalfTransform u a := by
  simp only [abelHalfTransform_apply, abs_neg, neg_sq]
/-- For every $u : \mathbb{R} \to \mathbb{R}$, `abelHalfTransform u` is even. -/
theorem even_abelHalfTransform (u : ℝ → ℝ) : Function.Even (abelHalfTransform u) :=
  abelHalfTransform_neg u
/-- Evenness of `abelTransform` in the detector offset $a$. -/
theorem abelTransform_neg (u : ℝ → ℝ) (a : ℝ) : abelTransform u (-a) = abelTransform u a := by
  simp only [abelTransform_apply, abelHalfTransform_neg]
/-- For every $u : \mathbb{R} \to \mathbb{R}$, `abelTransform u` is even. -/
theorem even_abelTransform (u : ℝ → ℝ) : Function.Even (abelTransform u) := abelTransform_neg u

/-- `abelHalfTransform` maps the zero profile to $0$. -/
theorem abelHalfTransform_zero (a : ℝ) : abelHalfTransform (fun _ : ℝ ↦ 0) a = 0 := by
  simp [abelHalfTransform_apply]
/-- `abelTransform` maps the zero profile to $0$. -/
theorem abelTransform_zero (a : ℝ) : abelTransform (fun _ : ℝ ↦ 0) a = 0 := by
  simp [abelTransform_apply]
/-- Scalar homogeneity of `abelHalfTransform`. -/
theorem abelHalfTransform_const_mul (c : ℝ) (u : ℝ → ℝ) (a : ℝ) :
    abelHalfTransform (fun r ↦ c * u r) a = c * abelHalfTransform u a := by
  simp only [abelHalfTransform_apply]
  have h : (fun r : ℝ ↦ r * (c * u r) / Real.sqrt (r ^ 2 - a ^ 2)) =
      fun r : ℝ ↦ c * (r * u r / Real.sqrt (r ^ 2 - a ^ 2)) := by ext r; ring
  rw [h, integral_const_mul]
/-- Scalar homogeneity of `abelTransform`. -/
theorem abelTransform_const_mul (c : ℝ) (u : ℝ → ℝ) (a : ℝ) :
    abelTransform (fun r ↦ c * u r) a = c * abelTransform u a := by
  simp only [abelTransform_apply, abelHalfTransform_const_mul]; ring
/-- Negation linearity of `abelHalfTransform`. -/
theorem abelHalfTransform_neg_fun (u : ℝ → ℝ) (a : ℝ) :
    abelHalfTransform (fun r ↦ -u r) a = -abelHalfTransform u a := by
  simp only [abelHalfTransform_apply]
  have h : (fun r : ℝ ↦ r * (-u r) / Real.sqrt (r ^ 2 - a ^ 2)) =
      fun r : ℝ ↦ -(r * u r / Real.sqrt (r ^ 2 - a ^ 2)) := by ext r; ring
  rw [h, integral_neg]
/-- Negation linearity of `abelTransform`. -/
theorem abelTransform_neg_fun (u : ℝ → ℝ) (a : ℝ) :
    abelTransform (fun r ↦ -u r) a = -abelTransform u a := by
  simp only [abelTransform_apply, abelHalfTransform_neg_fun]; ring
/-- Additivity of `abelHalfTransform` for integrable radial slices on $(|a|, \infty)$. -/
theorem abelHalfTransform_add {u₁ u₂ : ℝ → ℝ} (a : ℝ)
    (hu₁ : IntegrableOn (fun r : ℝ ↦ r * u₁ r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|))
    (hu₂ : IntegrableOn (fun r : ℝ ↦ r * u₂ r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|)) :
    abelHalfTransform (fun r ↦ u₁ r + u₂ r) a =
      abelHalfTransform u₁ a + abelHalfTransform u₂ a := by
  simp only [abelHalfTransform_apply]
  have h : (fun r : ℝ ↦ r * (u₁ r + u₂ r) / Real.sqrt (r ^ 2 - a ^ 2)) =
      fun r : ℝ ↦ r * u₁ r / Real.sqrt (r ^ 2 - a ^ 2) +
        r * u₂ r / Real.sqrt (r ^ 2 - a ^ 2) := by ext r; ring
  rw [h]; exact integral_add hu₁ hu₂
/-- Additivity of `abelTransform` for integrable radial slices on $(|a|, \infty)$. -/
theorem abelTransform_add {u₁ u₂ : ℝ → ℝ} (a : ℝ)
    (hu₁ : IntegrableOn (fun r : ℝ ↦ r * u₁ r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|))
    (hu₂ : IntegrableOn (fun r : ℝ ↦ r * u₂ r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|)) :
    abelTransform (fun r ↦ u₁ r + u₂ r) a = abelTransform u₁ a + abelTransform u₂ a := by
  simp only [abelTransform_apply, abelHalfTransform_add a hu₁ hu₂]; ring
/-- Subtraction linearity of `abelHalfTransform` on $(|a|, \infty)$. -/
theorem abelHalfTransform_sub {u₁ u₂ : ℝ → ℝ} (a : ℝ)
    (hu₁ : IntegrableOn (fun r : ℝ ↦ r * u₁ r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|))
    (hu₂ : IntegrableOn (fun r : ℝ ↦ r * u₂ r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|)) :
    abelHalfTransform (fun r ↦ u₁ r - u₂ r) a =
      abelHalfTransform u₁ a - abelHalfTransform u₂ a := by
  simp only [abelHalfTransform_apply]
  have h : (fun r : ℝ ↦ r * (u₁ r - u₂ r) / Real.sqrt (r ^ 2 - a ^ 2)) =
      fun r : ℝ ↦ r * u₁ r / Real.sqrt (r ^ 2 - a ^ 2) -
        r * u₂ r / Real.sqrt (r ^ 2 - a ^ 2) := by ext r; ring
  rw [h]; exact integral_sub hu₁ hu₂
/-- Subtraction linearity of `abelTransform` on $(|a|, \infty)$. -/
theorem abelTransform_sub {u₁ u₂ : ℝ → ℝ} (a : ℝ)
    (hu₁ : IntegrableOn (fun r : ℝ ↦ r * u₁ r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|))
    (hu₂ : IntegrableOn (fun r : ℝ ↦ r * u₂ r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|)) :
    abelTransform (fun r ↦ u₁ r - u₂ r) a = abelTransform u₁ a - abelTransform u₂ a := by
  simp only [abelTransform_apply, abelHalfTransform_sub a hu₁ hu₂]; ring
/-- Finite-sum linearity of `abelHalfTransform` on integrable radial slices. -/
theorem abelHalfTransform_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ) (a : ℝ)
    (hu : ∀ i ∈ s, IntegrableOn (fun r : ℝ ↦ r * u i r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|)) :
    abelHalfTransform (fun r ↦ ∑ i ∈ s, u i r) a = ∑ i ∈ s, abelHalfTransform (u i) a := by
  simp only [abelHalfTransform_apply]
  have h : (fun r : ℝ ↦ r * (∑ i ∈ s, u i r) / Real.sqrt (r ^ 2 - a ^ 2)) =
      fun r : ℝ ↦ ∑ i ∈ s, r * u i r / Real.sqrt (r ^ 2 - a ^ 2) := by
    ext r; rw [Finset.mul_sum, Finset.sum_div]
  rw [h]; exact integral_finsetSum s hu
/-- Finite-sum linearity of `abelTransform` on integrable radial slices. -/
theorem abelTransform_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ) (a : ℝ)
    (hu : ∀ i ∈ s, IntegrableOn (fun r : ℝ ↦ r * u i r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|)) :
    abelTransform (fun r ↦ ∑ i ∈ s, u i r) a = ∑ i ∈ s, abelTransform (u i) a := by
  simp only [abelTransform_apply, abelHalfTransform_finset_sum s u a hu, Finset.mul_sum]
private lemma image_sqrt_add_sq_Ioi (a : ℝ) :
    (fun s : ℝ ↦ Real.sqrt (a ^ 2 + s ^ 2)) '' Ioi (0 : ℝ) = Ioi |a| := by
  ext r; simp only [mem_image, mem_Ioi]; constructor
  · rintro ⟨s, _, rfl⟩; rw [← Real.sqrt_sq_eq_abs a]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith)
  · intro hr; have hr0 : 0 ≤ r := (abs_nonneg a).trans hr.le
    have hdiff : 0 < r ^ 2 - a ^ 2 := by
      have hsq : |a| ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) hr
      rw [sq_abs] at hsq; linarith
    refine ⟨Real.sqrt (r ^ 2 - a ^ 2), Real.sqrt_pos.mpr hdiff, ?_⟩
    rw [Real.sq_sqrt hdiff.le]; simpa [add_sub_cancel] using Real.sqrt_sq hr0
private lemma injOn_sqrt_add_sq_Ioi (a : ℝ) :
    InjOn (fun s : ℝ ↦ Real.sqrt (a ^ 2 + s ^ 2)) (Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hsq
  have h1 : 0 ≤ a ^ 2 + s₁ ^ 2 := by positivity
  have h2 : 0 ≤ a ^ 2 + s₂ ^ 2 := by positivity
  have hsq2 := congrArg (· ^ 2) hsq; dsimp only at hsq2
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq2
  exact (sq_eq_sq₀ hs₁.out.le hs₂.out.le).mp (by linarith)
private lemma hasDerivWithinAt_sqrt_add_sq (a s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 + t ^ 2))
      (s / Real.sqrt (a ^ 2 + s ^ 2)) (Ioi (0 : ℝ)) s := by
  have hpos : 0 < a ^ 2 + s ^ 2 := by have hs0 : 0 < s := hs; positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add (a ^ 2)
  refine (hinner.sqrt hpos.ne').hasDerivWithinAt.congr_deriv ?_
  have hsqne : Real.sqrt (a ^ 2 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
private lemma abs_deriv_mul_integrand (u : ℝ → ℝ) (a s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
    |s / Real.sqrt (a ^ 2 + s ^ 2)| •
        (Real.sqrt (a ^ 2 + s ^ 2) * u (Real.sqrt (a ^ 2 + s ^ 2)) /
          Real.sqrt ((Real.sqrt (a ^ 2 + s ^ 2)) ^ 2 - a ^ 2)) =
      u (Real.sqrt (a ^ 2 + s ^ 2)) := by
  have hs0 : 0 < s := hs; have hpos : 0 < a ^ 2 + s ^ 2 := by positivity
  have hrt : 0 < Real.sqrt (a ^ 2 + s ^ 2) := Real.sqrt_pos.mpr hpos
  rw [smul_eq_mul, abs_of_nonneg (div_nonneg hs0.le hrt.le), Real.sq_sqrt hpos.le,
    add_sub_cancel_left, Real.sqrt_sq hs0.le]; field_simp [hs0.ne', hrt.ne']
/-- Change of variables $r = \sqrt{a^2 + s^2}$ characterizing integrability of the Abel integrand on
$(|a|, \infty)$ in terms of $s \mapsto u(\sqrt{a^2 + s^2})$ on $(0, \infty)$. -/
theorem integrableOn_abelHalfTransform_iff (u : ℝ → ℝ) (a : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * u r / Real.sqrt (r ^ 2 - a ^ 2)) (Ioi |a|) ↔
      IntegrableOn (fun s : ℝ ↦ u (Real.sqrt (a ^ 2 + s ^ 2))) (Ioi (0 : ℝ)) := by
  rw [← image_sqrt_add_sq_Ioi a, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (hasDerivWithinAt_sqrt_add_sq a) (injOn_sqrt_add_sq_Ioi a)]
  exact integrableOn_congr_fun (fun s hs ↦ abs_deriv_mul_integrand u a s hs) measurableSet_Ioi
/-- Change of variables $r = \sqrt{a^2 + s^2}$ transforming `abelHalfTransform` into a
half-line Lebesgue integral $\int_{(0, \infty)} u(\sqrt{a^2 + s^2})\,ds$. -/
theorem abelHalfTransform_eq_integral_Ioi_sqrt (u : ℝ → ℝ) (a : ℝ) :
    abelHalfTransform u a = ∫ s in Ioi (0 : ℝ), u (Real.sqrt (a ^ 2 + s ^ 2)) := by
  rw [abelHalfTransform_apply, ← image_sqrt_add_sq_Ioi a,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (hasDerivWithinAt_sqrt_add_sq a) (injOn_sqrt_add_sq_Ioi a)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ abs_deriv_mul_integrand u a s hs)

/-- Equivalence between `abelTransform` on $r \mapsto g(r^2)$ and
`MeasureTheory.abelRadonProjection` when $s \mapsto g(p^2 + s^2)$ is integrable. -/
theorem abelTransform_comp_sq_eq_abelRadonProjection_of_integrable {g : ℝ → ℝ} (p : ℝ)
    (hg : Integrable (fun s : ℝ ↦ g (p ^ 2 + s ^ 2))) :
    abelTransform (fun r ↦ g (r ^ 2)) p = MeasureTheory.abelRadonProjection g p := by
  rw [abelTransform_apply, abelHalfTransform_eq_integral_Ioi_sqrt,
    MeasureTheory.abelRadonProjection_apply]
  have hsub : (fun s : ℝ ↦ g ((Real.sqrt (p ^ 2 + s ^ 2)) ^ 2)) =
      fun s : ℝ ↦ g (p ^ 2 + s ^ 2) := by ext s; rw [Real.sq_sqrt (by positivity)]
  rw [hsub]
  have hIio : (∫ s in Iio (0 : ℝ), g (p ^ 2 + s ^ 2)) =
      ∫ s in Ioi (0 : ℝ), g (p ^ 2 + s ^ 2) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s : ℝ ↦ g (p ^ 2 + s ^ 2)) (Ioi (0 : ℝ))
    have hpre : (fun s : ℝ ↦ -s) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext s; simp
    rw [hpre] at hcomp; simpa [neg_sq] using hcomp
  have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
    ext s; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    (Iio_disjoint_Ici (le_rfl : (0 : ℝ) ≤ 0)).mono_right Ioi_subset_Ici_self
  have hsplit : (∫ s in ({0} : Set ℝ)ᶜ, g (p ^ 2 + s ^ 2)) =
      (∫ s in Iio (0 : ℝ), g (p ^ 2 + s ^ 2)) + ∫ s in Ioi (0 : ℝ), g (p ^ 2 + s ^ 2) := by
    rw [← hunion]; exact setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn
  have hcompl : (∫ s in ({0} : Set ℝ)ᶜ, g (p ^ 2 + s ^ 2)) = ∫ s : ℝ, g (p ^ 2 + s ^ 2) :=
    (setIntegral_congr_set (by rw [ae_eq_univ]; simp)).trans setIntegral_univ
  rw [hcompl, hIio, ← two_mul] at hsplit; exact hsplit.symm

/-- For every compactly supported continuous profile $g : \mathbb{R} \to \mathbb{R}$,
`abelTransform (fun r ↦ g (r ^ 2))` agrees pointwise with
`MeasureTheory.abelRadonProjection g`. -/
theorem abelTransform_comp_sq_eq_abelRadonProjection {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) (p : ℝ) :
    abelTransform (fun r ↦ g (r ^ 2)) p = MeasureTheory.abelRadonProjection g p := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_right R 1)
  have hslice_supp : HasCompactSupport (fun s : ℝ ↦ g (p ^ 2 + s ^ 2)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) ?_
    intro s hs
    have hball : p ^ 2 + s ^ 2 ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g hs)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
    have hs_sq : s ^ 2 ≤ M ^ 2 := by
      have hsle : s ^ 2 ≤ R := by linarith [sq_nonneg p]
      have hRM : R ≤ M := le_max_left R 1
      have hM1 : 1 ≤ M := le_max_right R 1
      nlinarith
    exact mem_Icc.mpr (abs_le.mp ((sq_le_sq₀ (abs_nonneg s) hM0).mp
      (by simpa [sq_abs] using hs_sq)))
  have hint : Integrable (fun s : ℝ ↦ g (p ^ 2 + s ^ 2)) :=
    (hg.comp (by fun_prop)).integrable_of_hasCompactSupport hslice_supp
  exact abelTransform_comp_sq_eq_abelRadonProjection_of_integrable p hint

end ContinuousAbelTransform

section Table1SyntheticKernels

open MeasureTheory Set intervalIntegral
open scoped Real

/-- First synthetic radial kernel $f_1(r; \delta) = \mathbf{1}_{r \le \delta}$ from Table 1. -/
noncomputable def abelKernel₁ (δ r : ℝ) : ℝ := if r ≤ δ then 1 else 0
/-- Function-level unfolding of `abelKernel₁`. -/
lemma abelKernel₁_def (δ : ℝ) : abelKernel₁ δ = fun r : ℝ ↦ if r ≤ δ then 1 else 0 := rfl
@[simp, grind =] lemma abelKernel₁_apply (δ r : ℝ) :
    abelKernel₁ δ r = if r ≤ δ then 1 else 0 := rfl
/-- Evaluation of `abelKernel₁` for $r \le \delta$. -/
lemma abelKernel₁_of_le {δ r : ℝ} (hr : r ≤ δ) : abelKernel₁ δ r = 1 := ite_eq_left hr
/-- Vanishing of `abelKernel₁` for $\delta < r$. -/
lemma abelKernel₁_of_gt {δ r : ℝ} (hr : δ < r) : abelKernel₁ δ r = 0 := ite_eq_right hr.not_ge

/-- Second synthetic radial kernel $f_2(r; \delta) = \mathbf{1}_{r \le \delta}\sqrt{\delta^2 - r^2}$
from Table 1. -/
noncomputable def abelKernel₂ (δ r : ℝ) : ℝ := if r ≤ δ then Real.sqrt (δ ^ 2 - r ^ 2) else 0
/-- Function-level unfolding of `abelKernel₂`. -/
lemma abelKernel₂_def (δ : ℝ) :
    abelKernel₂ δ = fun r : ℝ ↦ if r ≤ δ then Real.sqrt (δ ^ 2 - r ^ 2) else 0 := rfl
@[simp, grind =] lemma abelKernel₂_apply (δ r : ℝ) :
    abelKernel₂ δ r = if r ≤ δ then Real.sqrt (δ ^ 2 - r ^ 2) else 0 := rfl
/-- Evaluation of `abelKernel₂` for $r \le \delta$. -/
lemma abelKernel₂_of_le {δ r : ℝ} (hr : r ≤ δ) :
    abelKernel₂ δ r = Real.sqrt (δ ^ 2 - r ^ 2) := ite_eq_left hr
/-- Vanishing of `abelKernel₂` for $\delta < r$. -/
lemma abelKernel₂_of_gt {δ r : ℝ} (hr : δ < r) : abelKernel₂ δ r = 0 := ite_eq_right hr.not_ge

/-- Third synthetic radial kernel $f_3(r; \delta) = \mathbf{1}_{r \le \delta}(\delta^2 - r^2)^{3/2}$
from Table 1. -/
noncomputable def abelKernel₃ (δ r : ℝ) : ℝ := if r ≤ δ then (δ ^ 2 - r ^ 2) ^ (3 / 2 : ℝ) else 0
/-- Function-level unfolding of `abelKernel₃`. -/
lemma abelKernel₃_def (δ : ℝ) :
    abelKernel₃ δ = fun r : ℝ ↦ if r ≤ δ then (δ ^ 2 - r ^ 2) ^ (3 / 2 : ℝ) else 0 := rfl
@[simp, grind =] lemma abelKernel₃_apply (δ r : ℝ) :
    abelKernel₃ δ r = if r ≤ δ then (δ ^ 2 - r ^ 2) ^ (3 / 2 : ℝ) else 0 := rfl
/-- Evaluation of `abelKernel₃` for $r \le \delta$. -/
lemma abelKernel₃_of_le {δ r : ℝ} (hr : r ≤ δ) :
    abelKernel₃ δ r = (δ ^ 2 - r ^ 2) ^ (3 / 2 : ℝ) := ite_eq_left hr
/-- Vanishing of `abelKernel₃` for $\delta < r$. -/
lemma abelKernel₃_of_gt {δ r : ℝ} (hr : δ < r) : abelKernel₃ δ r = 0 := ite_eq_right hr.not_ge

private lemma sq_le_sq_of_abs_le {δ x : ℝ} (hx : |x| ≤ δ) : x ^ 2 ≤ δ ^ 2 := by
  simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans hx)).mpr hx

private lemma sqrt_add_sq_le_iff {δ x s : ℝ} (hx : |x| ≤ δ) (hs : 0 < s) :
    Real.sqrt (x ^ 2 + s ^ 2) ≤ δ ↔ s ≤ Real.sqrt (δ ^ 2 - x ^ 2) := by
  have hδ : 0 ≤ δ := (abs_nonneg x).trans hx
  have hdiff : 0 ≤ δ ^ 2 - x ^ 2 := sub_nonneg.mpr (sq_le_sq_of_abs_le hx)
  have hA : 0 ≤ Real.sqrt (δ ^ 2 - x ^ 2) := Real.sqrt_nonneg _
  constructor
  · intro h
    have hsq : x ^ 2 + s ^ 2 ≤ δ ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + s ^ 2)]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hδ).mpr h
    have hs2 : s ^ 2 ≤ (Real.sqrt (δ ^ 2 - x ^ 2)) ^ 2 := by rw [Real.sq_sqrt hdiff]; linarith
    exact (sq_le_sq₀ hs.le hA).mp hs2
  · intro h
    have hs2 : s ^ 2 ≤ δ ^ 2 - x ^ 2 := by
      rw [← Real.sq_sqrt hdiff]; exact (sq_le_sq₀ hs.le hA).mpr h
    exact Real.sqrt_le_iff.mpr ⟨hδ, by linarith⟩
private lemma eqOn_Ioi_abelKernel_indicator_Ioc {u f : ℝ → ℝ} {δ x : ℝ} (hx : |x| ≤ δ)
    (hzero : ∀ r, δ < r → u r = 0)
    (heq : ∀ s : ℝ, 0 < s → s ≤ Real.sqrt (δ ^ 2 - x ^ 2) →
      u (Real.sqrt (x ^ 2 + s ^ 2)) = f s) :
    EqOn (fun s : ℝ ↦ u (Real.sqrt (x ^ 2 + s ^ 2)))
      ((Ioc (0 : ℝ) (Real.sqrt (δ ^ 2 - x ^ 2))).indicator f) (Ioi (0 : ℝ)) := by
  intro s hs; by_cases hsA : s ∈ Ioc (0 : ℝ) (Real.sqrt (δ ^ 2 - x ^ 2))
  · rw [indicator_of_mem hsA]; exact heq s hs hsA.2
  · rw [indicator_of_notMem hsA]; apply hzero; rw [← not_le]
    intro hle'; exact hsA ⟨hs, (sqrt_add_sq_le_iff hx hs).mp hle'⟩
private lemma integrableOn_abelKernel_of_continuous {u f : ℝ → ℝ} {δ x : ℝ}
    (hzero : ∀ r, δ < r → u r = 0) (hf : Continuous f)
    (heq : |x| ≤ δ → ∀ s : ℝ, 0 < s → s ≤ Real.sqrt (δ ^ 2 - x ^ 2) →
      u (Real.sqrt (x ^ 2 + s ^ 2)) = f s) :
    IntegrableOn (fun r : ℝ ↦ r * u r / Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) := by
  rw [integrableOn_abelHalfTransform_iff]
  rcases lt_or_ge δ |x| with hlt | hle
  · refine (integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioi
    have hlt_abs : |x| < Real.sqrt (x ^ 2 + s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs x]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith [hs.out])
    exact (hzero _ (hlt.trans hlt_abs)).symm
  · have hIoc : IntegrableOn f (Ioc (0 : ℝ) (Real.sqrt (δ ^ 2 - x ^ 2))) :=
      hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hind : IntegrableOn ((Ioc (0 : ℝ) (Real.sqrt (δ ^ 2 - x ^ 2))).indicator f) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr hIoc).integrableOn
    exact hind.congr_fun (eqOn_Ioi_abelKernel_indicator_Ioc hle hzero (heq hle)).symm
      measurableSet_Ioi
private lemma abelTransform_eq_intervalIntegral_sqrt {u f : ℝ → ℝ} {δ x : ℝ} (hx : |x| ≤ δ)
    (hzero : ∀ r, δ < r → u r = 0)
    (heq : ∀ s : ℝ, 0 < s → s ≤ Real.sqrt (δ ^ 2 - x ^ 2) →
      u (Real.sqrt (x ^ 2 + s ^ 2)) = f s) :
    abelTransform u x = 2 * ∫ s in (0 : ℝ)..Real.sqrt (δ ^ 2 - x ^ 2), f s := by
  rw [abelTransform_apply, abelHalfTransform_eq_integral_Ioi_sqrt,
    setIntegral_congr_fun measurableSet_Ioi (eqOn_Ioi_abelKernel_indicator_Ioc hx hzero heq),
    setIntegral_indicator measurableSet_Ioc]
  have hinter : Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) (Real.sqrt (δ ^ 2 - x ^ 2)) =
      Ioc (0 : ℝ) (Real.sqrt (δ ^ 2 - x ^ 2)) := by
    ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto
  rw [hinter, ← intervalIntegral.integral_of_le (Real.sqrt_nonneg _)]
private lemma abelTransform_of_lt_abs {u : ℝ → ℝ} {δ x : ℝ} (hδx : δ < |x|)
    (hzero : ∀ r, δ < r → u r = 0) : abelTransform u x = 0 := by
  rw [abelTransform_apply, abelHalfTransform_eq_integral_Ioi_sqrt]
  have hcongr : EqOn (fun s : ℝ ↦ u (Real.sqrt (x ^ 2 + s ^ 2))) (fun _ ↦ 0) (Ioi (0 : ℝ)) := by
    intro s hs
    have hlt : |x| < Real.sqrt (x ^ 2 + s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs x]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith [hs.out])
    exact hzero _ (hδx.trans hlt)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_zero, mul_zero]
/-- Integrability of the Abel integrand for `abelKernel₁` on $(|x|, \infty)$. -/
theorem integrableOn_abelKernel₁ (δ x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * abelKernel₁ δ r / Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) :=
  integrableOn_abelKernel_of_continuous (fun _ ↦ abelKernel₁_of_gt) continuous_const
    fun hx _s hs hsA ↦ abelKernel₁_of_le ((sqrt_add_sq_le_iff hx hs).mpr hsA)
/-- Integrability of the Abel integrand for `abelKernel₂` on $(|x|, \infty)$. -/
theorem integrableOn_abelKernel₂ (δ x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * abelKernel₂ δ r / Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) := by
  refine integrableOn_abelKernel_of_continuous (fun _ ↦ abelKernel₂_of_gt)
    (by fun_prop : Continuous fun s ↦ Real.sqrt (Real.sqrt (δ ^ 2 - x ^ 2) ^ 2 - s ^ 2))
    fun hx s hs hsA ↦ ?_
  rw [abelKernel₂_of_le ((sqrt_add_sq_le_iff hx hs).mpr hsA), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq_of_abs_le hx))]; congr 1; ring
/-- Integrability of the Abel integrand for `abelKernel₃` on $(|x|, \infty)$. -/
theorem integrableOn_abelKernel₃ (δ x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * abelKernel₃ δ r / Real.sqrt (r ^ 2 - x ^ 2)) (Ioi |x|) := by
  refine integrableOn_abelKernel_of_continuous (fun _ ↦ abelKernel₃_of_gt)
    (by fun_prop : Continuous fun s ↦ (Real.sqrt (δ ^ 2 - x ^ 2) ^ 2 - s ^ 2) ^ (3 / 2 : ℝ))
    fun hx s hs hsA ↦ ?_
  rw [abelKernel₃_of_le ((sqrt_add_sq_le_iff hx hs).mpr hsA), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq_of_abs_le hx))]; congr 1; ring
/-- Table 1 closed form for $f_1$: for $|x| \le \delta$,
`abelTransform (abelKernel₁ δ) x = 2 * Real.sqrt (δ ^ 2 - x ^ 2)`. -/
theorem abelTransform_abelKernel₁ {δ x : ℝ} (hx : |x| ≤ δ) :
    abelTransform (abelKernel₁ δ) x = 2 * Real.sqrt (δ ^ 2 - x ^ 2) := by
  rw [abelTransform_eq_intervalIntegral_sqrt (f := fun _ ↦ (1 : ℝ)) hx
    (fun _ ↦ abelKernel₁_of_gt)
    (fun _ hs hsA ↦ abelKernel₁_of_le ((sqrt_add_sq_le_iff hx hs).mpr hsA))]
  simp
/-- Vanishing of `abelTransform (abelKernel₁ δ) x` for $\delta < |x|$. -/
theorem abelTransform_abelKernel₁_of_lt {δ x : ℝ} (hδx : δ < |x|) :
    abelTransform (abelKernel₁ δ) x = 0 := abelTransform_of_lt_abs hδx (fun _ ↦ abelKernel₁_of_gt)
private lemma trig_sub_pi_div_two {A : ℝ} (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), g (A * Real.sin θ) * (A * Real.cos θ)) =
      ∫ s in (0 : ℝ)..A, g s := by
  have h := integral_comp_mul_deriv (a := 0) (b := Real.pi / 2)
    (f := fun θ : ℝ ↦ A * Real.sin θ) (f' := fun θ : ℝ ↦ A * Real.cos θ) (g := g)
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul A) (by fun_prop) hg
  simpa only [Function.comp_def, Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] using h
private lemma sq_sub_mul_sin_sq (A θ : ℝ) :
    A ^ 2 - (A * Real.sin θ) ^ 2 = (A * Real.cos θ) ^ 2 := by
  calc A ^ 2 - (A * Real.sin θ) ^ 2 = A ^ 2 * (1 - Real.sin θ ^ 2) := by ring
    _ = A ^ 2 * Real.cos θ ^ 2 := by rw [Real.cos_sq']
    _ = (A * Real.cos θ) ^ 2 := by ring
/-- Table 1 closed form for $f_2$: for $|x| \le \delta$,
`abelTransform (abelKernel₂ δ) x = (Real.pi / 2) * (δ ^ 2 - x ^ 2)`. -/
theorem abelTransform_abelKernel₂ {δ x : ℝ} (hx : |x| ≤ δ) :
    abelTransform (abelKernel₂ δ) x = (Real.pi / 2) * (δ ^ 2 - x ^ 2) := by
  have hdiff : 0 ≤ δ ^ 2 - x ^ 2 := sub_nonneg.mpr (sq_le_sq_of_abs_le hx)
  let A := Real.sqrt (δ ^ 2 - x ^ 2); have hA : 0 ≤ A := Real.sqrt_nonneg _
  have htrans := abelTransform_eq_intervalIntegral_sqrt
    (f := fun s ↦ Real.sqrt (A ^ 2 - s ^ 2)) hx (fun _ ↦ abelKernel₂_of_gt) fun s hs hsA ↦ by
      rw [abelKernel₂_of_le ((sqrt_add_sq_le_iff hx hs).mpr hsA), Real.sq_sqrt (by positivity),
        Real.sq_sqrt hdiff]; congr 1; ring
  have hint : (∫ s in (0 : ℝ)..A, Real.sqrt (A ^ 2 - s ^ 2)) = (Real.pi / 4) * A ^ 2 := by
    rw [← trig_sub_pi_div_two (fun s : ℝ ↦ Real.sqrt (A ^ 2 - s ^ 2)) (by fun_prop)]
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt (A ^ 2 - (A * Real.sin θ) ^ 2) * (A * Real.cos θ)) =
        A ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      rw [sq_sub_mul_sin_sq, Real.sqrt_sq (mul_nonneg hA hcos)]; ring
    rw [hcongr, integral_cos_sq]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, Real.sin_zero, sub_zero]; ring
  rw [htrans, hint, Real.sq_sqrt hdiff]; ring
/-- Vanishing of `abelTransform (abelKernel₂ δ) x` for $\delta < |x|$. -/
theorem abelTransform_abelKernel₂_of_lt {δ x : ℝ} (hδx : δ < |x|) :
    abelTransform (abelKernel₂ δ) x = 0 := abelTransform_of_lt_abs hδx (fun _ ↦ abelKernel₂_of_gt)
/-- Table 1 closed form for $f_3$: for $|x| \le \delta$,
`abelTransform (abelKernel₃ δ) x = (3 * Real.pi / 8) * (δ ^ 2 - x ^ 2) ^ 2`. -/
theorem abelTransform_abelKernel₃ {δ x : ℝ} (hx : |x| ≤ δ) :
    abelTransform (abelKernel₃ δ) x = (3 * Real.pi / 8) * (δ ^ 2 - x ^ 2) ^ 2 := by
  have hdiff : 0 ≤ δ ^ 2 - x ^ 2 := sub_nonneg.mpr (sq_le_sq_of_abs_le hx)
  let A := Real.sqrt (δ ^ 2 - x ^ 2); have hA : 0 ≤ A := Real.sqrt_nonneg _
  have htrans := abelTransform_eq_intervalIntegral_sqrt
    (f := fun s ↦ (A ^ 2 - s ^ 2) ^ (3 / 2 : ℝ)) hx (fun _ ↦ abelKernel₃_of_gt)
    fun s hs hsA ↦ by
      rw [abelKernel₃_of_le ((sqrt_add_sq_le_iff hx hs).mpr hsA), Real.sq_sqrt (by positivity),
        Real.sq_sqrt hdiff]; congr 1; ring
  have hint : (∫ s in (0 : ℝ)..A, (A ^ 2 - s ^ 2) ^ (3 / 2 : ℝ)) = (3 * Real.pi / 16) * A ^ 4 := by
    rw [← trig_sub_pi_div_two (fun s : ℝ ↦ (A ^ 2 - s ^ 2) ^ (3 / 2 : ℝ)) (by fun_prop)]
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (A ^ 2 - (A * Real.sin θ) ^ 2) ^ (3 / 2 : ℝ) * (A * Real.cos θ)) =
        A ^ 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 4 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hAcos : 0 ≤ A * Real.cos θ := mul_nonneg hA hcos
      rw [sq_sub_mul_sin_sq, ← Real.rpow_natCast (A * Real.cos θ) 2, ← Real.rpow_mul hAcos,
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hcos4 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 4) = 3 * Real.pi / 16 := by
      have hred := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) 2
      norm_num at hred; rw [hred]; ring
    rw [hcongr, hcos4]; ring
  rw [htrans, hint]
  have hA4 : A ^ 4 = (δ ^ 2 - x ^ 2) ^ 2 := by
    calc A ^ 4 = (A ^ 2) ^ 2 := by ring
      _ = (δ ^ 2 - x ^ 2) ^ 2 := by rw [Real.sq_sqrt hdiff]
  rw [hA4]; ring
/-- Vanishing of `abelTransform (abelKernel₃ δ) x` for $\delta < |x|$. -/
theorem abelTransform_abelKernel₃_of_lt {δ x : ℝ} (hδx : δ < |x|) :
    abelTransform (abelKernel₃ δ) x = 0 := abelTransform_of_lt_abs hδx (fun _ ↦ abelKernel₃_of_gt)

/-- Exact evaluation `abelHalfTransform (abelKernel₁ 1) 0 = 1`. -/
theorem abelHalfTransform_abelKernel₁_zero_one : abelHalfTransform (abelKernel₁ 1) 0 = 1 := by
  have h := abelTransform_abelKernel₁ (δ := 1) (x := 0) (by norm_num)
  rw [abelTransform_apply] at h
  have h2 : 2 * Real.sqrt ((1 : ℝ) ^ 2 - 0 ^ 2) = 2 := by norm_num
  linarith
/-- Counterexample witnessing the missing factor of $2$ in `\eqref{eqn::integral_eqn}`:
`abelHalfTransform (abelKernel₁ 1) 0 = 1 ≠ 2 = 2 * √(1² - 0²)`. -/
theorem abelHalfTransform_abelKernel₁_ne :
    abelHalfTransform (abelKernel₁ 1) 0 ≠ 2 * Real.sqrt (1 ^ 2 - 0 ^ 2) := by
  rw [abelHalfTransform_abelKernel₁_zero_one]; norm_num

/-- Spherical cross-section radius $\delta(y, \nu) = \nu \sin(\arccos(y / \nu))$ used to construct
spherically symmetric synthetic targets in cylindrical coordinates $(r, y)$. -/
noncomputable def sphereCrossRadius (y ν : ℝ) : ℝ := ν * Real.sin (Real.arccos (y / ν))
/-- Function-level unfolding of `sphereCrossRadius`. -/
lemma sphereCrossRadius_def (y : ℝ) :
    sphereCrossRadius y = fun ν : ℝ ↦ ν * Real.sin (Real.arccos (y / ν)) := rfl
@[simp, grind =] lemma sphereCrossRadius_apply (y ν : ℝ) :
    sphereCrossRadius y ν = ν * Real.sin (Real.arccos (y / ν)) := rfl
/-- Nonnegativity of `sphereCrossRadius` for $\nu \ge 0$. -/
theorem sphereCrossRadius_nonneg {y ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ sphereCrossRadius y ν := by
  rw [sphereCrossRadius_apply, Real.sin_arccos]; exact mul_nonneg hν (Real.sqrt_nonneg _)
/-- Algebraic simplification $\nu \sin(\arccos(y / \nu)) = \sqrt{\nu^2 - y^2}$ for $\nu > 0$ and
$|y| \le \nu$. -/
theorem sphereCrossRadius_eq_sqrt {y ν : ℝ} (hν : 0 < ν) (hy : |y| ≤ ν) :
    sphereCrossRadius y ν = Real.sqrt (ν ^ 2 - y ^ 2) := by
  rw [sphereCrossRadius_apply, Real.sin_arccos]
  have hdiff : 0 ≤ 1 - (y / ν) ^ 2 := by
    have hdiv : |y / ν| ≤ 1 := by rw [abs_div, abs_of_pos hν]; exact (div_le_one hν).mpr hy
    have hsq : (y / ν) ^ 2 ≤ 1 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (y / ν)) zero_le_one).mpr hdiv
    linarith
  calc ν * Real.sqrt (1 - (y / ν) ^ 2) =
      Real.sqrt (ν ^ 2) * Real.sqrt (1 - (y / ν) ^ 2) := by rw [Real.sqrt_sq hν.le]
    _ = Real.sqrt (ν ^ 2 * (1 - (y / ν) ^ 2)) := (Real.sqrt_mul (sq_nonneg ν) _).symm
    _ = Real.sqrt (ν ^ 2 - y ^ 2) := by congr 1; field_simp [hν.ne']

end Table1SyntheticKernels

section ConeBeamAndParallelDiscretization

open MeasureTheory Set

/-- Single-view cone-beam X-ray imaging geometry with source at $(0, 0, z_S)$ and flat detector
plane at $z = z_D$. -/
@[ext] structure ConeBeamGeometry where
  /-- Axial $z$-coordinate of the X-ray source $(0, 0, z_S)$. -/
  zSource : ℝ
  /-- Axial $z$-coordinate of the flat detector plane $z = z_D$. -/
  zDetector : ℝ
  /-- The X-ray source is strictly separated from the object center $z = 0$. -/
  zSource_ne_zero : zSource ≠ 0
  /-- The X-ray source and detector planes are distinct. -/
  zSource_ne_zDetector : zSource ≠ zDetector

/-- Apparent magnification $\xi = (|z_D| + |z_S|) / |z_S|$ of a cone-beam imaging geometry. -/
noncomputable def ConeBeamGeometry.magnification (g : ConeBeamGeometry) : ℝ :=
  (|g.zDetector| + |g.zSource|) / |g.zSource|
/-- Definitional unfolding of `ConeBeamGeometry.magnification`. -/
lemma ConeBeamGeometry.magnification_def (g : ConeBeamGeometry) :
    g.magnification = (|g.zDetector| + |g.zSource|) / |g.zSource| := rfl
@[simp, grind =] lemma ConeBeamGeometry.magnification_apply (g : ConeBeamGeometry) :
    g.magnification = (|g.zDetector| + |g.zSource|) / |g.zSource| := rfl
/-- Strict positivity of `ConeBeamGeometry.magnification`. -/
theorem ConeBeamGeometry.magnification_pos (g : ConeBeamGeometry) : 0 < g.magnification := by
  rw [ConeBeamGeometry.magnification_apply]
  have hz : 0 < |g.zSource| := abs_pos.mpr g.zSource_ne_zero
  positivity
/-- The apparent magnification $\xi = (|z_D| + |z_S|) / |z_S|$ satisfies $\xi \ge 1$. -/
theorem ConeBeamGeometry.one_le_magnification (g : ConeBeamGeometry) : 1 ≤ g.magnification := by
  rw [ConeBeamGeometry.magnification_apply, one_le_div (abs_pos.mpr g.zSource_ne_zero)]
  linarith [abs_nonneg g.zDetector]

/-- SEALab experimental cone-beam geometry from Section 3.2 with literal reported distances
$|z_S| = 59.2\,\mathrm{cm}$ ($z_S = -59.2$) and $|z_D| = 70.3\,\mathrm{cm}$ ($z_D = 70.3$). -/
noncomputable def sealabGeometry : ConeBeamGeometry where
  zSource := -59.2
  zDetector := 70.3
  zSource_ne_zero := by norm_num
  zSource_ne_zDetector := by norm_num
/-- Exact apparent magnification $2.1875$ ($35 / 16$) of `sealabGeometry`. -/
theorem sealabGeometry_magnification : sealabGeometry.magnification = 2.1875 := by
  rw [ConeBeamGeometry.magnification_apply]; simp only [sealabGeometry]; norm_num
/-- Witness that `sealabGeometry` does not yield $1.1875$ reported in Section 3.2. -/
theorem sealabGeometry_magnification_ne : sealabGeometry.magnification ≠ 1.1875 := by
  rw [sealabGeometry_magnification]; norm_num
/-- Alternative SEALab geometry interpreting $70.3\,\mathrm{cm}$ as source-to-detector distance
$|z_D - z_S|$ with $|z_S| = 59.2\,\mathrm{cm}$ ($z_S = -59.2$, $z_D = 11.1$). -/
noncomputable def sealabSDDGeometry : ConeBeamGeometry where
  zSource := -59.2
  zDetector := 11.1
  zSource_ne_zero := by norm_num
  zSource_ne_zDetector := by norm_num
/-- Exact apparent magnification $1.1875$ ($19 / 16$) of `sealabSDDGeometry`. -/
theorem sealabSDDGeometry_magnification : sealabSDDGeometry.magnification = 1.1875 := by
  rw [ConeBeamGeometry.magnification_apply]; simp only [sealabSDDGeometry]; norm_num

/-- Parameterized photon ray $L(x, y)(t) = (0, 0, z_S) + t(x, y, z_D - z_S)$ in $\mathbb{R}^3$
from the X-ray source $(0, 0, z_S)$ to the detector point $(x, y, z_D)$. -/
noncomputable def ConeBeamGeometry.photonRay (g : ConeBeamGeometry) (x y t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![t * x, t * y, g.zSource + t * (g.zDetector - g.zSource)]
/-- Function-level unfolding of `ConeBeamGeometry.photonRay`. -/
lemma ConeBeamGeometry.photonRay_def (g : ConeBeamGeometry) (x y : ℝ) :
    g.photonRay x y = fun t : ℝ ↦
      WithLp.toLp 2 ![t * x, t * y, g.zSource + t * (g.zDetector - g.zSource)] := rfl
@[simp, grind =] lemma ConeBeamGeometry.photonRay_apply (g : ConeBeamGeometry) (x y t : ℝ) :
    g.photonRay x y t =
      WithLp.toLp 2 ![t * x, t * y, g.zSource + t * (g.zDetector - g.zSource)] := rfl
/-- At $t = 0$, the photon ray starts at the X-ray source $(0, 0, z_S)$. -/
theorem ConeBeamGeometry.photonRay_at_zero (g : ConeBeamGeometry) (x y : ℝ) :
    g.photonRay x y 0 = WithLp.toLp 2 ![0, 0, g.zSource] := by
  ext i; fin_cases i <;> simp [ConeBeamGeometry.photonRay_apply]
/-- At $t = 1$, the photon ray hits the detector pixel $(x, y, z_D)$. -/
theorem ConeBeamGeometry.photonRay_at_one (g : ConeBeamGeometry) (x y : ℝ) :
    g.photonRay x y 1 = WithLp.toLp 2 ![x, y, g.zDetector] := by
  ext i; fin_cases i <;> simp [ConeBeamGeometry.photonRay_apply]
/-- Continuity of $t \mapsto g.\mathrm{photonRay}\,x\,y\,t$. -/
theorem ConeBeamGeometry.continuous_photonRay (g : ConeBeamGeometry) (x y : ℝ) :
    Continuous (g.photonRay x y) := by
  rw [ConeBeamGeometry.photonRay_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)

/-- Cylindrical annulus $\mathcal{R}_{r_0, r_1, y_0, y_1} = \{p \in \mathbb{R}^3 \mid
\sqrt{p_0^2 + p_2^2} \in [r_0, r_1],\, p_1 \in [y_0, y_1]\}$ symmetric about the $y$-axis. -/
noncomputable def cylindricalAnnulus (r₀ r₁ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | Real.sqrt (p 0 ^ 2 + p 2 ^ 2) ∈ Icc r₀ r₁ ∧ p 1 ∈ Icc y₀ y₁}
/-- Definitional unfolding of `cylindricalAnnulus`. -/
lemma cylindricalAnnulus_def (r₀ r₁ y₀ y₁ : ℝ) : cylindricalAnnulus r₀ r₁ y₀ y₁ =
    {p : EuclideanSpace ℝ (Fin 3) |
      Real.sqrt (p 0 ^ 2 + p 2 ^ 2) ∈ Icc r₀ r₁ ∧ p 1 ∈ Icc y₀ y₁} := rfl
@[simp, grind =] lemma mem_cylindricalAnnulus_iff {r₀ r₁ y₀ y₁ : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} : p ∈ cylindricalAnnulus r₀ r₁ y₀ y₁ ↔
      Real.sqrt (p 0 ^ 2 + p 2 ^ 2) ∈ Icc r₀ r₁ ∧ p 1 ∈ Icc y₀ y₁ := Iff.rfl
/-- `cylindricalAnnulus` is a closed subset of $\mathbb{R}^3$. -/
theorem isClosed_cylindricalAnnulus (r₀ r₁ y₀ y₁ : ℝ) :
    IsClosed (cylindricalAnnulus r₀ r₁ y₀ y₁) := by
  rw [cylindricalAnnulus_def]
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (p 0 ^ 2 + p 2 ^ 2)) := by
    fun_prop
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) := by fun_prop
  exact (isClosed_Icc.preimage h1).inter (isClosed_Icc.preimage h2)
/-- `cylindricalAnnulus` is Borel measurable in $\mathbb{R}^3$. -/
theorem measurableSet_cylindricalAnnulus (r₀ r₁ y₀ y₁ : ℝ) :
    MeasurableSet (cylindricalAnnulus r₀ r₁ y₀ y₁) :=
  (isClosed_cylindricalAnnulus r₀ r₁ y₀ y₁).measurableSet

/-- The inverse magnification $\xi^{-1}$ always lies in $[0, 1]$. -/
theorem ConeBeamGeometry.inv_magnification_mem_Icc (g : ConeBeamGeometry) :
    g.magnification⁻¹ ∈ Icc (0 : ℝ) 1 :=
  ⟨inv_nonneg.mpr g.magnification_pos.le, inv_le_one_iff₀.mpr (Or.inr g.one_le_magnification)⟩
/-- Focal-plane scaling: when $z_S < 0 < z_D$, evaluating the photon ray at $t = \xi^{-1}$ hits the
object plane $z = 0$ at the magnification-scaled coordinates $(x / \xi, y / \xi, 0)$. -/
theorem ConeBeamGeometry.photonRay_inv_magnification (g : ConeBeamGeometry)
    (hzS : g.zSource < 0) (hzD : 0 < g.zDetector) (x y : ℝ) :
    g.photonRay x y g.magnification⁻¹ =
      WithLp.toLp 2 ![x / g.magnification, y / g.magnification, 0] := by
  have hm : g.magnification = (g.zDetector - g.zSource) / (-g.zSource) := by
    rw [ConeBeamGeometry.magnification_apply, abs_of_pos hzD, abs_of_neg hzS]; ring
  have hinv : g.magnification⁻¹ = -g.zSource / (g.zDetector - g.zSource) := by rw [hm, inv_div]
  have hdiff : g.zDetector - g.zSource ≠ 0 := by linarith
  ext i; fin_cases i
  · simp [ConeBeamGeometry.photonRay_apply, div_eq_inv_mul]
  · simp [ConeBeamGeometry.photonRay_apply, div_eq_inv_mul]
  · change g.zSource + g.magnification⁻¹ * (g.zDetector - g.zSource) = 0
    rw [hinv]; field_simp; ring

/-- Euclidean speed $\sqrt{x^2 + y^2 + (z_D - z_S)^2}$ of the parameterized photon ray
$t \mapsto g.\mathrm{photonRay}\,x\,y\,t$ for $t \in [0, 1]$. -/
noncomputable def coneBeamRaySpeed (g : ConeBeamGeometry) (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2 + (g.zDetector - g.zSource) ^ 2)
/-- Function-level unfolding of `coneBeamRaySpeed`. -/
lemma coneBeamRaySpeed_def (g : ConeBeamGeometry) : coneBeamRaySpeed g =
    fun x y : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2 + (g.zDetector - g.zSource) ^ 2) := rfl
@[simp, grind =] lemma coneBeamRaySpeed_apply (g : ConeBeamGeometry) (x y : ℝ) :
    coneBeamRaySpeed g x y = Real.sqrt (x ^ 2 + y ^ 2 + (g.zDetector - g.zSource) ^ 2) := rfl
/-- Strict positivity of `coneBeamRaySpeed` since $z_S \ne z_D$. -/
theorem coneBeamRaySpeed_pos (g : ConeBeamGeometry) (x y : ℝ) : 0 < coneBeamRaySpeed g x y := by
  rw [coneBeamRaySpeed_apply, Real.sqrt_pos]
  have hne : g.zDetector - g.zSource ≠ 0 := sub_ne_zero.mpr g.zSource_ne_zDetector.symm
  have hsq : 0 < (g.zDetector - g.zSource) ^ 2 := sq_pos_iff.mpr hne
  linarith [sq_nonneg x, sq_nonneg y]
/-- `coneBeamRaySpeed` equals the Euclidean norm of $(x, y, z_D - z_S)$. -/
theorem coneBeamRaySpeed_eq_norm (g : ConeBeamGeometry) (x y : ℝ) :
    coneBeamRaySpeed g x y = ‖WithLp.toLp 2 ![x, y, g.zDetector - g.zSource]‖ := by
  rw [coneBeamRaySpeed_apply, EuclideanSpace.norm_eq]
  congr 1; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; rfl

/-- Euclidean arc length of $L(x, y)([0, 1]) \cap \mathcal{R}_{r_0, r_1, y_0, y_1}$. -/
noncomputable def coneBeamIntersectionLength (g : ConeBeamGeometry) (x y r₀ r₁ y₀ y₁ : ℝ) : ℝ :=
  coneBeamRaySpeed g x y *
    Measure.real volume (Icc (0 : ℝ) 1 ∩ g.photonRay x y ⁻¹' cylindricalAnnulus r₀ r₁ y₀ y₁)
/-- Definitional unfolding of `coneBeamIntersectionLength`. -/
lemma coneBeamIntersectionLength_def (g : ConeBeamGeometry) (x y r₀ r₁ y₀ y₁ : ℝ) :
    coneBeamIntersectionLength g x y r₀ r₁ y₀ y₁ = coneBeamRaySpeed g x y * Measure.real volume
      (Icc (0 : ℝ) 1 ∩ g.photonRay x y ⁻¹' cylindricalAnnulus r₀ r₁ y₀ y₁) := rfl
/-- Nonnegativity of `coneBeamIntersectionLength`. -/
theorem coneBeamIntersectionLength_nonneg (g : ConeBeamGeometry) (x y r₀ r₁ y₀ y₁ : ℝ) :
    0 ≤ coneBeamIntersectionLength g x y r₀ r₁ y₀ y₁ := by
  rw [coneBeamIntersectionLength_def]
  exact mul_nonneg (coneBeamRaySpeed_pos g x y).le measureReal_nonneg
/-- Upper bound `coneBeamIntersectionLength g x y r₀ r₁ y₀ y₁ ≤ coneBeamRaySpeed g x y`. -/
theorem coneBeamIntersectionLength_le_raySpeed (g : ConeBeamGeometry) (x y r₀ r₁ y₀ y₁ : ℝ) :
    coneBeamIntersectionLength g x y r₀ r₁ y₀ y₁ ≤ coneBeamRaySpeed g x y := by
  rw [coneBeamIntersectionLength_def]
  have hle : Measure.real volume
      (Icc (0 : ℝ) 1 ∩ g.photonRay x y ⁻¹' cylindricalAnnulus r₀ r₁ y₀ y₁) ≤ 1 := by
    calc Measure.real volume (Icc (0 : ℝ) 1 ∩ g.photonRay x y ⁻¹' cylindricalAnnulus r₀ r₁ y₀ y₁)
        ≤ Measure.real volume (Icc (0 : ℝ) 1) :=
          measureReal_mono inter_subset_left (measure_Icc_lt_top.ne)
      _ = 1 := by simp [Measure.real]
  calc
    coneBeamRaySpeed g x y *
        Measure.real volume (Icc (0 : ℝ) 1 ∩ g.photonRay x y ⁻¹' cylindricalAnnulus r₀ r₁ y₀ y₁)
        ≤ coneBeamRaySpeed g x y * 1 :=
          mul_le_mul_of_nonneg_left hle (coneBeamRaySpeed_pos g x y).le
    _ = coneBeamRaySpeed g x y := mul_one _

/-- Discretized cone-beam forward projection matrix $A_{(i,j),(i',j')}$ with entries given by the
intersection length of photon ray $(i, j)$ with the $(i', j')$-th cylindrical annulus. -/
noncomputable def coneBeamMatrix {n m k l : ℕ} (g : ConeBeamGeometry)
    (detX : Fin n → ℝ) (detY : Fin m → ℝ)
    (radGrid : Fin (k + 1) → ℝ) (yBarGrid : Fin (l + 1) → ℝ) :
    Matrix (Fin n × Fin m) (Fin k × Fin l) ℝ :=
  Matrix.of fun ij i'j' ↦
    coneBeamIntersectionLength g (detX ij.1) (detY ij.2)
      (radGrid i'j'.1.castSucc) (radGrid i'j'.1.succ)
      (yBarGrid i'j'.2.castSucc) (yBarGrid i'j'.2.succ)
/-- Function-level unfolding of `coneBeamMatrix`. -/
lemma coneBeamMatrix_def {n m k l : ℕ} (g : ConeBeamGeometry)
    (detX : Fin n → ℝ) (detY : Fin m → ℝ)
    (radGrid : Fin (k + 1) → ℝ) (yBarGrid : Fin (l + 1) → ℝ) :
    coneBeamMatrix g detX detY radGrid yBarGrid = Matrix.of fun ij i'j' ↦
      coneBeamIntersectionLength g (detX ij.1) (detY ij.2)
        (radGrid i'j'.1.castSucc) (radGrid i'j'.1.succ)
        (yBarGrid i'j'.2.castSucc) (yBarGrid i'j'.2.succ) := rfl
@[simp, grind =] lemma coneBeamMatrix_apply {n m k l : ℕ} (g : ConeBeamGeometry)
    (detX : Fin n → ℝ) (detY : Fin m → ℝ)
    (radGrid : Fin (k + 1) → ℝ) (yBarGrid : Fin (l + 1) → ℝ)
    (ij : Fin n × Fin m) (i'j' : Fin k × Fin l) :
    coneBeamMatrix g detX detY radGrid yBarGrid ij i'j' =
      coneBeamIntersectionLength g (detX ij.1) (detY ij.2)
        (radGrid i'j'.1.castSucc) (radGrid i'j'.1.succ)
        (yBarGrid i'j'.2.castSucc) (yBarGrid i'j'.2.succ) := rfl
/-- Nonnegativity of every entry of `coneBeamMatrix`. -/
theorem coneBeamMatrix_nonneg {n m k l : ℕ} (g : ConeBeamGeometry)
    (detX : Fin n → ℝ) (detY : Fin m → ℝ)
    (radGrid : Fin (k + 1) → ℝ) (yBarGrid : Fin (l + 1) → ℝ)
    (ij : Fin n × Fin m) (i'j' : Fin k × Fin l) :
    0 ≤ coneBeamMatrix g detX detY radGrid yBarGrid ij i'j' := by
  rw [coneBeamMatrix_apply]; exact coneBeamIntersectionLength_nonneg _ _ _ _ _ _ _
/-- Every entry of `coneBeamMatrix` is bounded above by the photon ray speed at the
corresponding detector pixel. -/
theorem coneBeamMatrix_le_raySpeed {n m k l : ℕ} (g : ConeBeamGeometry)
    (detX : Fin n → ℝ) (detY : Fin m → ℝ)
    (radGrid : Fin (k + 1) → ℝ) (yBarGrid : Fin (l + 1) → ℝ)
    (ij : Fin n × Fin m) (i'j' : Fin k × Fin l) :
    coneBeamMatrix g detX detY radGrid yBarGrid ij i'j' ≤
      coneBeamRaySpeed g (detX ij.1) (detY ij.2) := by
  rw [coneBeamMatrix_apply]; exact coneBeamIntersectionLength_le_raySpeed _ _ _ _ _ _ _

/-- Parallel-beam onion-peeling intersection coefficient for a horizontal ray at $(x, y)$ through
the cylindrical annulus $[r_0, r_1] \times [y_0, y_1)$. -/
noncomputable def parallelOnionCoeff (x y r₀ r₁ y₀ y₁ : ℝ) : ℝ :=
  if y ∈ Ico y₀ y₁ then 2 * (Real.sqrt (r₁ ^ 2 - x ^ 2) - Real.sqrt (r₀ ^ 2 - x ^ 2)) else 0
/-- Function-level unfolding of `parallelOnionCoeff`. -/
lemma parallelOnionCoeff_def (x y r₀ r₁ y₀ y₁ : ℝ) : parallelOnionCoeff x y r₀ r₁ y₀ y₁ =
    if y ∈ Ico y₀ y₁ then 2 * (Real.sqrt (r₁ ^ 2 - x ^ 2) - Real.sqrt (r₀ ^ 2 - x ^ 2))
    else 0 := rfl
@[simp, grind =] lemma parallelOnionCoeff_apply (x y r₀ r₁ y₀ y₁ : ℝ) :
    parallelOnionCoeff x y r₀ r₁ y₀ y₁ =
      if y ∈ Ico y₀ y₁ then 2 * (Real.sqrt (r₁ ^ 2 - x ^ 2) - Real.sqrt (r₀ ^ 2 - x ^ 2))
      else 0 := rfl

/-- For $0 \le r_0 \le r_1$ and $y \in [y_0, y_1)$, `parallelOnionCoeff` equals the
continuous Abel transform of the annular shell indicator $\mathbf{1}_{[r_0, r_1]}$. -/
theorem parallelOnionCoeff_eq_abelTransform {x y r₀ r₁ y₀ y₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hy : y ∈ Ico y₀ y₁) :
    parallelOnionCoeff x y r₀ r₁ y₀ y₁ =
      abelTransform (fun r : ℝ ↦ if r ∈ Icc r₀ r₁ then 1 else 0) x := by
  rw [parallelOnionCoeff_apply, ite_eq_left hy]
  have hr₁ : 0 ≤ r₁ := hr₀.trans hr
  have hsplit : (abelTransform (fun r : ℝ ↦ if r ∈ Icc r₀ r₁ then 1 else 0) x) =
      abelTransform (fun r : ℝ ↦ abelKernel₁ r₁ r - abelKernel₁ r₀ r) x := by
    rw [abelTransform_apply, abelTransform_apply]; congr 1
    rw [abelHalfTransform_apply, abelHalfTransform_apply]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hnot : ({r₀} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
    filter_upwards [hnot] with r hr_ne _
    have hne : r ≠ r₀ := hr_ne
    by_cases h1 : r ≤ r₁ <;> by_cases h0 : r ≤ r₀
    · have hlt : r < r₀ := lt_of_le_of_ne h0 hne
      simp [abelKernel₁_apply, h1, h0, hlt.not_ge]
    · simp [abelKernel₁_apply, h1, h0, (lt_of_not_ge h0).le]
    · exact absurd (h0.trans hr) h1
    · simp [abelKernel₁_apply, h1, h0]
  rw [hsplit, abelTransform_sub x (integrableOn_abelKernel₁ r₁ x) (integrableOn_abelKernel₁ r₀ x)]
  have eval₁ : ∀ {δ : ℝ}, 0 ≤ δ →
      abelTransform (abelKernel₁ δ) x = 2 * Real.sqrt (δ ^ 2 - x ^ 2) := by
    intro δ hδ; rcases le_or_gt |x| δ with hx | hx
    · exact abelTransform_abelKernel₁ hx
    · rw [abelTransform_abelKernel₁_of_lt hx]
      have hsq : δ ^ 2 < x ^ 2 := by
        simpa [sq_abs] using (sq_lt_sq₀ hδ (abs_nonneg x)).mpr hx
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]
  rw [eval₁ hr₁, eval₁ hr₀]; ring
/-- Nonnegativity of `parallelOnionCoeff` when $0 \le r_0 \le r_1$. -/
theorem parallelOnionCoeff_nonneg {x y r₀ r₁ y₀ y₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ r₁) :
    0 ≤ parallelOnionCoeff x y r₀ r₁ y₀ y₁ := by
  rw [parallelOnionCoeff_apply]; split_ifs
  · have hsq : r₀ ^ 2 ≤ r₁ ^ 2 := (sq_le_sq₀ hr₀ (hr₀.trans hr)).mpr hr
    have hrt : Real.sqrt (r₀ ^ 2 - x ^ 2) ≤ Real.sqrt (r₁ ^ 2 - x ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  · exact le_rfl

/-- Parallel-beam onion-peeling forward projection matrix indexed by detector pixels $(i, j)$ and
radial-vertical annuli $(i', j')$. -/
noncomputable def parallelOnionMatrix {n m : ℕ} (detX : Fin n → ℝ) (detY : Fin m → ℝ)
    (radGrid : Fin (n + 1) → ℝ) (yGrid : Fin (m + 1) → ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.of fun ij i'j' ↦
    parallelOnionCoeff (detX ij.1) (detY ij.2)
      (radGrid i'j'.1.castSucc) (radGrid i'j'.1.succ)
      (yGrid i'j'.2.castSucc) (yGrid i'j'.2.succ)
/-- Function-level unfolding of `parallelOnionMatrix`. -/
lemma parallelOnionMatrix_def {n m : ℕ} (detX : Fin n → ℝ) (detY : Fin m → ℝ)
    (radGrid : Fin (n + 1) → ℝ) (yGrid : Fin (m + 1) → ℝ) :
    parallelOnionMatrix detX detY radGrid yGrid = Matrix.of fun ij i'j' ↦
      parallelOnionCoeff (detX ij.1) (detY ij.2)
        (radGrid i'j'.1.castSucc) (radGrid i'j'.1.succ)
        (yGrid i'j'.2.castSucc) (yGrid i'j'.2.succ) := rfl
@[simp, grind =] lemma parallelOnionMatrix_apply {n m : ℕ} (detX : Fin n → ℝ) (detY : Fin m → ℝ)
    (radGrid : Fin (n + 1) → ℝ) (yGrid : Fin (m + 1) → ℝ)
    (ij i'j' : Fin n × Fin m) :
    parallelOnionMatrix detX detY radGrid yGrid ij i'j' =
      parallelOnionCoeff (detX ij.1) (detY ij.2)
        (radGrid i'j'.1.castSucc) (radGrid i'j'.1.succ)
        (yGrid i'j'.2.castSucc) (yGrid i'j'.2.succ) := rfl

/-- Block-diagonality across the axial coordinate $y$: off-block entries with $j \ne j'$ vanish
when `yGrid` is strictly increasing and `detY j ∈ [yGrid j.castSucc, yGrid j.succ)`. -/
theorem parallelOnionMatrix_eq_zero_of_snd_ne {n m : ℕ} {detX : Fin n → ℝ} {detY : Fin m → ℝ}
    {radGrid : Fin (n + 1) → ℝ} {yGrid : Fin (m + 1) → ℝ}
    (hy : StrictMono yGrid)
    (hdetY : ∀ j, detY j ∈ Ico (yGrid j.castSucc) (yGrid j.succ))
    {ij i'j' : Fin n × Fin m} (hne : ij.2 ≠ i'j'.2) :
    parallelOnionMatrix detX detY radGrid yGrid ij i'j' = 0 := by
  rw [parallelOnionMatrix_apply, parallelOnionCoeff_apply]
  have hnot : detY ij.2 ∉ Ico (yGrid i'j'.2.castSucc) (yGrid i'j'.2.succ) := by
    have hj := hdetY ij.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ij.2.succ ≤ i'j'.2.castSucc := Nat.succ_le_of_lt hlt
      intro hm; linarith [hj.2, hm.1, hy.monotone hle]
    · have hle : i'j'.2.succ ≤ ij.2.castSucc := Nat.succ_le_of_lt hgt
      intro hm; linarith [hj.1, hm.2, hy.monotone hle]
  exact ite_eq_right hnot

/-- Upper-triangularity in the radial coordinate $r$: entries with $i' < i$ vanish when
$0 \le \mathrm{radGrid}\,0$, `radGrid` is strictly increasing, and
`detX i ∈ [radGrid i.castSucc, radGrid i.succ)`. -/
theorem parallelOnionMatrix_eq_zero_of_fst_lt {n m : ℕ} {detX : Fin n → ℝ} {detY : Fin m → ℝ}
    {radGrid : Fin (n + 1) → ℝ} {yGrid : Fin (m + 1) → ℝ}
    (h0 : 0 ≤ radGrid 0) (hrad : StrictMono radGrid)
    (hx : ∀ i, detX i ∈ Ico (radGrid i.castSucc) (radGrid i.succ))
    {ij i'j' : Fin n × Fin m} (hlt : i'j'.1 < ij.1) :
    parallelOnionMatrix detX detY radGrid yGrid ij i'j' = 0 := by
  rw [parallelOnionMatrix_apply, parallelOnionCoeff_apply]
  split_ifs with hy
  · have hr0 : 0 ≤ radGrid i'j'.1.castSucc := h0.trans (hrad.monotone (Fin.zero_le _))
    have hr01 : radGrid i'j'.1.castSucc < radGrid i'j'.1.succ := hrad i'j'.1.castSucc_lt_succ
    have hr1x : radGrid i'j'.1.succ ≤ detX ij.1 :=
      (hrad.monotone (Nat.succ_le_of_lt hlt)).trans (hx ij.1).1
    have hr0x : radGrid i'j'.1.castSucc ≤ detX ij.1 := hr01.le.trans hr1x
    have hsq1 : radGrid i'j'.1.succ ^ 2 ≤ detX ij.1 ^ 2 :=
      (sq_le_sq₀ (hr0.trans hr01.le) (hr0.trans hr0x)).mpr hr1x
    have hsq0 : radGrid i'j'.1.castSucc ^ 2 ≤ detX ij.1 ^ 2 :=
      (sq_le_sq₀ hr0 (hr0.trans hr0x)).mpr hr0x
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.sqrt_eq_zero_of_nonpos (by linarith)]; ring
  · rfl
/-- Strict positivity of diagonal entries of `parallelOnionMatrix` under staggered radial
and axial detector grids. -/
theorem parallelOnionMatrix_diag_pos {n m : ℕ} {detX : Fin n → ℝ} {detY : Fin m → ℝ}
    {radGrid : Fin (n + 1) → ℝ} {yGrid : Fin (m + 1) → ℝ}
    (h0 : 0 ≤ radGrid 0) (hrad : StrictMono radGrid)
    (hx : ∀ i, detX i ∈ Ico (radGrid i.castSucc) (radGrid i.succ))
    (hdetY : ∀ j, detY j ∈ Ico (yGrid j.castSucc) (yGrid j.succ))
    (ij : Fin n × Fin m) :
    0 < parallelOnionMatrix detX detY radGrid yGrid ij ij := by
  rw [parallelOnionMatrix_apply, parallelOnionCoeff_apply, ite_eq_left (hdetY ij.2)]
  have hr0 : 0 ≤ radGrid ij.1.castSucc := h0.trans (hrad.monotone (Fin.zero_le _))
  have hxmem := hx ij.1; have hx0 : 0 ≤ detX ij.1 := hr0.trans hxmem.1
  have hr1_pos : 0 < radGrid ij.1.succ := hx0.trans_lt hxmem.2
  have hsq0 : radGrid ij.1.castSucc ^ 2 ≤ detX ij.1 ^ 2 := (sq_le_sq₀ hr0 hx0).mpr hxmem.1
  have hsq1 : detX ij.1 ^ 2 < radGrid ij.1.succ ^ 2 := (sq_lt_sq₀ hx0 hr1_pos.le).mpr hxmem.2
  rw [show Real.sqrt (radGrid ij.1.castSucc ^ 2 - detX ij.1 ^ 2) = 0 from
    Real.sqrt_eq_zero_of_nonpos (by linarith), sub_zero]
  exact mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
/-- Injectivity ($\ker A = \bot$) of the parallel-beam onion-peeling operator
`Matrix.toEuclideanLin (parallelOnionMatrix detX detY radGrid yGrid)` under staggered grids,
formalizing $\mathrm{Null}(A) = \{0\}$ in Section 2.2. -/
theorem ker_parallelOnionMatrix_eq_bot {n m : ℕ} {detX : Fin n → ℝ} {detY : Fin m → ℝ}
    {radGrid : Fin (n + 1) → ℝ} {yGrid : Fin (m + 1) → ℝ}
    (h0 : 0 ≤ radGrid 0) (hrad : StrictMono radGrid) (hy : StrictMono yGrid)
    (hx : ∀ i, detX i ∈ Ico (radGrid i.castSucc) (radGrid i.succ))
    (hdetY : ∀ j, detY j ∈ Ico (yGrid j.castSucc) (yGrid j.succ)) :
    LinearMap.ker (Matrix.toEuclideanLin (parallelOnionMatrix detX detY radGrid yGrid)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro v hv
  let A := parallelOnionMatrix detX detY radGrid yGrid
  have hrow : ∀ ij : Fin n × Fin m, ∑ i'j' : Fin n × Fin m, A ij i'j' * v i'j' = 0 := by
    intro ij; have hij := congrArg (fun w : EuclideanSpace ℝ (Fin n × Fin m) ↦ w ij) hv
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.zero_apply] using hij
  have hcoord : ∀ j : Fin m, ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.1 = d → v (i, j) = 0 := by
    intro j d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hd; have hsum := hrow (i, j)
      have hsplit : (∑ i'j' : Fin n × Fin m, A (i, j) i'j' * v i'j') =
          A (i, j) (i, j) * v (i, j) := by
        rw [Finset.sum_eq_single (i, j)]
        · intro i'j' _ hne; rcases ne_or_eq j i'j'.2 with hj | hj'
          · have hz := parallelOnionMatrix_eq_zero_of_snd_ne (detX := detX)
              (radGrid := radGrid) hy hdetY (ij := (i, j)) (i'j' := i'j') hj
            change parallelOnionMatrix detX detY radGrid yGrid (i, j) i'j' * v i'j' = 0
            rw [hz, zero_mul]
          · have hine : i'j'.1 ≠ i := fun hi ↦ hne (Prod.ext hi hj'.symm)
            rcases lt_or_gt_of_ne hine with hlt | hgt
            · have hz := parallelOnionMatrix_eq_zero_of_fst_lt (detY := detY)
                (yGrid := yGrid) h0 hrad hx (ij := (i, j)) (i'j' := i'j') hlt
              change parallelOnionMatrix detX detY radGrid yGrid (i, j) i'j' * v i'j' = 0
              rw [hz, zero_mul]
            · have hlt_d : n - 1 - i'j'.1.1 < d := by
                have := i.isLt; have := i'j'.1.isLt; have hval : i.1 < i'j'.1.1 := hgt; omega
              have hp : i'j' = (i'j'.1, j) := Prod.ext rfl hj'.symm
              rw [hp, ih (n - 1 - i'j'.1.1) hlt_d i'j'.1 rfl, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsplit] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left
        (parallelOnionMatrix_diag_pos h0 hrad hx hdetY (i, j)).ne'
  ext ⟨i, j⟩; exact hcoord j (n - 1 - i.1) i rfl

end ConeBeamAndParallelDiscretization

end Papers.arxiv_2303_08292
