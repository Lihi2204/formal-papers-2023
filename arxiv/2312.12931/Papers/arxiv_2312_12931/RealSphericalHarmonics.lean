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

public import Mathlib.Geometry.Manifold.Instances.Sphere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real Euclidean and Spherical Laplacians in $\mathbb{R}^d$

Formalization of Section 5.2 (`\label{sub:RSHtoCSH}`, `l.1060–1085`) of Annika Moucha,
*Spectral synthesis of the invariant Laplacian and complexified spherical harmonics*
(`arXiv:2312.12931`), proved under standard Lean axioms: the real Euclidean Laplacian
$\Delta_{\mathbb{R}^d}$, the spherical Laplacian $\Delta_{\mathbb{S}_{\mathbb{R}}^{d-1}}$ via
$0$-homogeneous radial extensions, and the harmonic-eigenfunction characterization
$\Delta_{\mathbb{R}^d} p = 0 \iff \Delta_{\mathbb{S}_{\mathbb{R}}^{d-1}} q = -m(m+d-2)q$.

## Main declarations

* `Papers.arxiv_2312_12931.realSecondPartial`, `realLaplacian`, `realEuclidNormSq`,
  `realEuclidNorm`.
* `Papers.arxiv_2312_12931.radialZeroExt`, `realSphericalLaplacian`, `radialHomogExt`.
* `Papers.arxiv_2312_12931.realLaplacian_radialHomogExt`,
  `Papers.arxiv_2312_12931.realLaplacian_radialHomogExt_eq_zero_iff`.

## Source correspondence

* `\label{eq:harmonic}`, and
  `\label{eq:realsphericalharmcharacterization}` (`l.1064–1085`).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Set TopologicalSpace
open scoped ContDiff Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-- Second coordinate derivative $\frac{\partial^2 f}{\partial x_k^2}(x)$ on `Fin d → ℝ`. -/
def realSecondPartial {d : ℕ} (k : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ (fun y : Fin d → ℝ ↦ fderiv ℝ f y (Pi.single k 1)) x (Pi.single k 1)

theorem realSecondPartial_def {d : ℕ} (k : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    realSecondPartial k f x =
      fderiv ℝ (fun y : Fin d → ℝ ↦ fderiv ℝ f y (Pi.single k 1)) x (Pi.single k 1) := by
  rw [realSecondPartial]

/-- Real Euclidean Laplacian $\Delta_{\mathbb{R}^d} f(x) = \sum_{k=1}^d \partial_k^2 f(x)$
(`\label{eq:harmonic}`, `l.1065`). -/
def realLaplacian {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ k : Fin d, realSecondPartial k f x

theorem realLaplacian_def {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    realLaplacian f x = ∑ k : Fin d, realSecondPartial k f x := by rw [realLaplacian]

/-- Squared Euclidean norm $\sum_{k=1}^d x_k^2$ on `Fin d → ℝ`. -/
def realEuclidNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ k : Fin d, x k ^ 2

theorem realEuclidNormSq_def {d : ℕ} (x : Fin d → ℝ) :
    realEuclidNormSq x = ∑ k : Fin d, x k ^ 2 := by rw [realEuclidNormSq]

theorem realEuclidNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ realEuclidNormSq x :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)

@[simp] theorem realEuclidNormSq_eq_zero_iff {d : ℕ} {x : Fin d → ℝ} :
    realEuclidNormSq x = 0 ↔ x = 0 := by
  rw [realEuclidNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (x k)]
  simp [funext_iff]

theorem realEuclidNormSq_pos_iff {d : ℕ} {x : Fin d → ℝ} : 0 < realEuclidNormSq x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, realEuclidNormSq_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨realEuclidNormSq_nonneg x, h⟩⟩

/-- Euclidean norm $\sqrt{\sum_{k=1}^d x_k^2}$ on `Fin d → ℝ`. -/
def realEuclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (realEuclidNormSq x)

theorem realEuclidNorm_def {d : ℕ} (x : Fin d → ℝ) :
    realEuclidNorm x = Real.sqrt (realEuclidNormSq x) := by rw [realEuclidNorm]

theorem realEuclidNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ realEuclidNorm x :=
  Real.sqrt_nonneg _

theorem realEuclidNorm_pos_iff {d : ℕ} {x : Fin d → ℝ} : 0 < realEuclidNorm x ↔ x ≠ 0 := by
  rw [realEuclidNorm_def, Real.sqrt_pos, realEuclidNormSq_pos_iff]

@[simp] theorem realEuclidNorm_sq {d : ℕ} (x : Fin d → ℝ) :
    realEuclidNorm x ^ 2 = realEuclidNormSq x := Real.sq_sqrt (realEuclidNormSq_nonneg x)

@[simp] theorem realEuclidNorm_smul_real {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    realEuclidNorm (r • x) = |r| * realEuclidNorm x := by
  rw [realEuclidNorm_def, realEuclidNorm_def, realEuclidNormSq_def, realEuclidNormSq_def]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

theorem realEuclidNorm_withLp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    realEuclidNorm (fun k ↦ x k) = ‖x‖ := by
  rw [realEuclidNorm_def, realEuclidNormSq_def, EuclideanSpace.norm_eq]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [Real.norm_eq_abs]

/-- $0$-homogeneous radial extension of $q : \mathbb{S}_{\mathbb{R}}^{d-1} \to \mathbb{C}$ to
$\mathbb{R}^d \setminus \{0\}$. -/
def radialZeroExt {d : ℕ} (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  if hx : x = 0 then 0 else
    q ⟨(realEuclidNorm x)⁻¹ • WithLp.toLp 2 x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
        Real.norm_of_nonneg (realEuclidNorm_nonneg x), ← realEuclidNorm_withLp (WithLp.toLp 2 x)]
      exact inv_mul_cancel₀ (realEuclidNorm_pos_iff.mpr hx).ne'⟩

theorem radialZeroExt_def {d : ℕ} (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    (x : Fin d → ℝ) :
    radialZeroExt q x =
      if hx : x = 0 then 0 else
        q ⟨(realEuclidNorm x)⁻¹ • WithLp.toLp 2 x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
            Real.norm_of_nonneg (realEuclidNorm_nonneg x),
            ← realEuclidNorm_withLp (WithLp.toLp 2 x)]
          exact inv_mul_cancel₀ (realEuclidNorm_pos_iff.mpr hx).ne'⟩ := by rw [radialZeroExt]

theorem radialZeroExt_of_pos_smul {d : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ) {r : ℝ} (hr : 0 < r)
    (x : Fin d → ℝ) : radialZeroExt q (r • x) = radialZeroExt q x := by
  by_cases hx : x = 0
  · subst hx; simp [radialZeroExt_def]
  · have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
    rw [radialZeroExt_def, radialZeroExt_def, dite_eq_right_of_eq_false (eq_false hrx),
      dite_eq_right_of_eq_false (eq_false hx)]
    congr 1; apply Subtype.ext; simp only [realEuclidNorm_smul_real, abs_of_pos hr]
    ext k; simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, mul_inv]
    calc r⁻¹ * (realEuclidNorm x)⁻¹ * (r * x k)
        = (r⁻¹ * r) * ((realEuclidNorm x)⁻¹ * x k) := by ring
      _ = (realEuclidNorm x)⁻¹ * x k := by rw [inv_mul_cancel₀ hr.ne', one_mul]

@[simp] theorem radialZeroExt_sphere {d : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    radialZeroExt q (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k) = q σ := by
  have hnorm : realEuclidNorm (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k) = 1 := by
    rw [realEuclidNorm_withLp, mem_sphere_zero_iff_norm.mp σ.2]
  have hne : (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k) ≠ 0 := fun h0 ↦ by
    rw [h0, show realEuclidNorm (0 : Fin d → ℝ) = 0 by simp [realEuclidNorm_def,
      realEuclidNormSq_def]] at hnorm
    exact one_ne_zero hnorm.symm
  rw [radialZeroExt_def, dite_eq_right_of_eq_false (eq_false hne)]
  congr 1; apply Subtype.ext; ext k; simp [hnorm]

/-- Spherical Laplacian $\Delta_{\mathbb{S}_{\mathbb{R}}^{d-1}} q(\sigma)$ defined as the
Euclidean Laplacian of the $0$-homogeneous radial extension of $q$ at $\sigma \in
\mathbb{S}_{\mathbb{R}}^{d-1}$. -/
def realSphericalLaplacian {d : ℕ} (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℂ :=
  realLaplacian (radialZeroExt q) (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k)

theorem realSphericalLaplacian_def {d : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    realSphericalLaplacian q σ =
      realLaplacian (radialZeroExt q) (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k) := by
  rw [realSphericalLaplacian]

/-- $m$-homogeneous radial extension $p(\mathbf{x}) = |\mathbf{x}|_{\mathbb{R}}^m q(\sigma)$
(`l.1080`). -/
def radialHomogExt {d : ℕ} (m : ℕ) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  (realEuclidNorm x : ℂ) ^ m * radialZeroExt q x

theorem radialHomogExt_def {d : ℕ} (m : ℕ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ) (x : Fin d → ℝ) :
    radialHomogExt m q x = (realEuclidNorm x : ℂ) ^ m * radialZeroExt q x := by
  rw [radialHomogExt]

private lemma hasFDerivAt_realEuclidNormSq {d : ℕ} (x : Fin d → ℝ) :
    HasFDerivAt realEuclidNormSq
      (∑ k : Fin d, (2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
      x := by
  have hcomp : ∀ k : Fin d, HasFDerivAt (fun y : Fin d → ℝ ↦ y k ^ 2)
      ((2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) x := fun k ↦ by
    simpa [mul_comm] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ)
      k).hasFDerivAt.pow 2).congr_fderiv (by simp [pow_one, mul_comm])
  have heq : realEuclidNormSq = ∑ k : Fin d, (fun y : Fin d → ℝ ↦ y k ^ 2) := by
    ext y; simp [realEuclidNormSq_def]
  rw [heq]
  exact HasFDerivAt.sum fun k _ ↦ hcomp k

private lemma hasFDerivAt_ofReal_realEuclidNorm {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ (realEuclidNorm y : ℂ))
      (Complex.ofRealCLM.comp ((2 * realEuclidNorm x)⁻¹ • (∑ k : Fin d, (2 * x k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k))) x := by
  have hpos : 0 < realEuclidNormSq x := realEuclidNormSq_pos_iff.mpr hx
  have hsqrt : HasFDerivAt realEuclidNorm
      ((2 * realEuclidNorm x)⁻¹ • (∑ k : Fin d, (2 * x k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)) x := by
    have h1 := ((hasDerivAt_id (realEuclidNormSq x)).sqrt hpos.ne').hasFDerivAt.comp x
      (hasFDerivAt_realEuclidNormSq x)
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, id_eq,
      realEuclidNorm_def]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  exact Complex.ofRealCLM.hasFDerivAt.comp x hsqrt

private lemma hasFDerivAt_ofReal_realEuclidNorm_zpow {d : ℕ} (n : ℤ) {x : Fin d → ℝ}
    (hx : x ≠ 0) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ (realEuclidNorm y : ℂ) ^ n)
      (∑ k : Fin d, ((n : ℂ) * (realEuclidNorm x : ℂ) ^ (n - 2) * (x k : ℂ)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)))
      x := by
  have hne : (realEuclidNorm x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (realEuclidNorm_pos_iff.mpr hx).ne'
  have hz := ((hasDerivAt_zpow n (realEuclidNorm x : ℂ) (Or.inl hne)).hasFDerivAt.restrictScalars
    ℝ).comp x (hasFDerivAt_ofReal_realEuclidNorm hx)
  refine hz.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n - 1 = (n - 2) + 1 by omega, zpow_add_one₀ hne]
  field_simp [hne]

private lemma contDiffAt_ofReal_realEuclidNorm_pow {d : ℕ} (m : ℕ) {x : Fin d → ℝ}
    (hx : x ≠ 0) : ContDiffAt ℝ 2 (fun y : Fin d → ℝ ↦ (realEuclidNorm y : ℂ) ^ m) x := by
  have hsum : ∀ s : Finset (Fin d), ContDiff ℝ 2 (fun y : Fin d → ℝ ↦ ∑ k ∈ s, y k ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ)
        a).contDiff.pow 2).add ih
  have hsq : ContDiff ℝ 2 (realEuclidNormSq (d := d)) := by
    change ContDiff ℝ 2 (fun y : Fin d → ℝ ↦ ∑ k : Fin d, y k ^ 2)
    convert hsum Finset.univ
  have hsqrt : ContDiffAt ℝ 2 (realEuclidNorm (d := d)) x :=
    (contDiffAt_id.sqrt (realEuclidNormSq_pos_iff.mpr hx).ne').comp x hsq.contDiffAt
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hsqrt).pow m

private lemma realSecondPartial_ofReal_norm_pow {d : ℕ} (m : ℕ) (k : Fin d) {x : Fin d → ℝ}
    (hx : x ≠ 0) :
    realSecondPartial k (fun y : Fin d → ℝ ↦ (realEuclidNorm y : ℂ) ^ m) x =
      (m : ℂ) * ((m : ℂ) - 2) * (realEuclidNorm x : ℂ) ^ ((m : ℤ) - 4) * (x k : ℂ) ^ 2 +
        (m : ℂ) * (realEuclidNorm x : ℂ) ^ ((m : ℤ) - 2) := by
  have hev : (fun y : Fin d → ℝ ↦
      fderiv ℝ (fun z : Fin d → ℝ ↦ (realEuclidNorm z : ℂ) ^ m) y (Pi.single k 1)) =ᶠ[𝓝 x]
      fun y : Fin d → ℝ ↦
        (m : ℂ) * (realEuclidNorm y : ℂ) ^ ((m : ℤ) - 2) * (y k : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hz := hasFDerivAt_ofReal_realEuclidNorm_zpow (m : ℤ) hy
    simp only [zpow_natCast] at hz
    rw [hz.fderiv]
    simp [Pi.single_apply, apply_ite Complex.ofReal]
  rw [realSecondPartial_def, hev.fderiv_eq]
  have hproj : HasFDerivAt (fun y : Fin d → ℝ ↦ (y k : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k))
      x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt
  have hprod :=
    ((hasFDerivAt_ofReal_realEuclidNorm_zpow ((m : ℤ) - 2) hx).const_mul (m : ℂ)).mul hproj
  have hfd : fderiv ℝ (fun y : Fin d → ℝ ↦
      (m : ℂ) * (realEuclidNorm y : ℂ) ^ ((m : ℤ) - 2) * (y k : ℂ)) x = _ := hprod.fderiv
  rw [hfd]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Int.cast_sub, Int.cast_natCast,
    Int.cast_ofNat]
  rw [show ((m : ℤ) - 2 - 2) = (m : ℤ) - 4 by omega]
  ring

private lemma realLaplacian_ofReal_norm_pow {d : ℕ} (m : ℕ) {x : Fin d → ℝ} (hx : x ≠ 0) :
    realLaplacian (fun y : Fin d → ℝ ↦ (realEuclidNorm y : ℂ) ^ m) x =
      (m : ℂ) * ((m : ℂ) + (d : ℂ) - 2) * (realEuclidNorm x : ℂ) ^ ((m : ℤ) - 2) := by
  rw [realLaplacian_def]
  simp_rw [realSecondPartial_ofReal_norm_pow m _ hx, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : (∑ k : Fin d, (x k : ℂ) ^ 2) = (realEuclidNorm x : ℂ) ^ 2 := by
    norm_cast; rw [realEuclidNorm_sq, realEuclidNormSq_def]
  have hne : (realEuclidNorm x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (realEuclidNorm_pos_iff.mpr hx).ne'
  rw [hsq, mul_assoc, ← zpow_natCast (realEuclidNorm x : ℂ) 2, ← zpow_add₀ hne,
    show (m : ℤ) - 4 + (2 : ℕ) = (m : ℤ) - 2 by omega]
  ring

private lemma realSecondPartial_mul {d : ℕ} {f g : (Fin d → ℝ) → ℂ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) (k : Fin d)
    {x : Fin d → ℝ} (hx : x ∈ U) :
    realSecondPartial k (fun y ↦ f y * g y) x =
      realSecondPartial k f x * g x +
        2 * (fderiv ℝ f x (Pi.single k 1) * fderiv ℝ g x (Pi.single k 1)) +
        f x * realSecondPartial k g x := by
  have hev : (fun y : Fin d → ℝ ↦ fderiv ℝ (fun z ↦ f z * g z) y (Pi.single k 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y (Pi.single k 1) * g y + f y * fderiv ℝ g y (Pi.single k 1) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hfy := (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)
    have hgy := (hg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)
    have hfd : fderiv ℝ (fun z ↦ f z * g z) y = _ := (hfy.hasFDerivAt.mul hgy.hasFDerivAt).fderiv
    rw [hfd]; simp; ring
  have hf1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (Pi.single k 1)) x :=
    (((hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hx)).clm_apply (differentiableAt_const _)
  have hg1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (Pi.single k 1)) x :=
    (((hg.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hx)).clm_apply (differentiableAt_const _)
  have hfx := (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  have hgx := (hg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  have hfd : fderiv ℝ (fun y ↦
      fderiv ℝ f y (Pi.single k 1) * g y + f y * fderiv ℝ g y (Pi.single k 1)) x = _ :=
    ((hf1.hasFDerivAt.mul hgx.hasFDerivAt).add (hfx.hasFDerivAt.mul hg1.hasFDerivAt)).fderiv
  rw [realSecondPartial_def, hev.fderiv_eq, hfd]
  simp only [add_apply, smul_apply, smul_eq_mul, ← realSecondPartial_def]
  ring

private lemma radial_fderiv_radialZeroExt_eq_zero {d : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    {x : Fin d → ℝ} (hq : DifferentiableAt ℝ (radialZeroExt q) x) :
    ∑ k : Fin d, (x k : ℂ) * fderiv ℝ (radialZeroExt q) x (Pi.single k 1) = 0 := by
  have hconst : (fun t : ℝ ↦ radialZeroExt q (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ radialZeroExt q x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact radialZeroExt_of_pos_smul q ht x
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hderiv : HasDerivAt (fun t : ℝ ↦ radialZeroExt q (t • x))
      (fderiv ℝ (radialZeroExt q) x x) 1 := by
    have hq1 : HasFDerivAt (radialZeroExt q) (fderiv ℝ (radialZeroExt q) x) ((1 : ℝ) • x) := by
      simpa [one_smul] using hq.hasFDerivAt
    convert hq1.comp_hasDerivAt 1 hsmul
    rfl
  have hzero : fderiv ℝ (radialZeroExt q) x x = 0 := by
    rw [← hderiv.deriv, hconst.deriv_eq, deriv_const]
  have hxsum : x = ∑ k : Fin d, x k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ∑ k : Fin d, (x k : ℂ) * fderiv ℝ (radialZeroExt q) x (Pi.single k 1)
      = fderiv ℝ (radialZeroExt q) x (∑ k : Fin d, x k • Pi.single k (1 : ℝ)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [(fderiv ℝ (radialZeroExt q) x).map_smul, Complex.real_smul]
    _ = fderiv ℝ (radialZeroExt q) x x := by rw [← hxsum]
    _ = 0 := hzero

private lemma radialZeroExt_contDiffAt_pos_smul {d : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    {r : ℝ} (hr : 0 < r) {x : Fin d → ℝ} (hq : ContDiffAt ℝ 2 (radialZeroExt q) x) :
    ContDiffAt ℝ 2 (radialZeroExt q) (r • x) := by
  have hinv : ContDiffAt ℝ 2 (fun y : Fin d → ℝ ↦ r⁻¹ • y) (r • x) :=
    ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)).contDiff.contDiffAt
  have hcomp : (fun y : Fin d → ℝ ↦ radialZeroExt q (r⁻¹ • y)) = radialZeroExt q :=
    funext fun y ↦ radialZeroExt_of_pos_smul q (inv_pos.mpr hr) y
  have hq' : ContDiffAt ℝ 2 (radialZeroExt q) (r⁻¹ • (r • x)) := by
    rwa [inv_smul_smul₀ hr.ne']
  have hres := hq'.comp (r • x) hinv
  simpa only [Function.comp_def, hcomp] using hres

private lemma realLaplacian_radialZeroExt_pos_smul {d : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    {r : ℝ} (hr : 0 < r) {σ : Fin d → ℝ} (hq : ContDiffAt ℝ 2 (radialZeroExt q) σ) :
    realLaplacian (radialZeroExt q) (r • σ) =
      (r : ℂ) ^ (-2 : ℤ) * realLaplacian (radialZeroExt q) σ := by
  have hcomp_eq : radialZeroExt q ∘ HSMul.hSMul r = radialZeroExt q :=
    funext fun y ↦ radialZeroExt_of_pos_smul q hr y
  have hq_r := radialZeroExt_contDiffAt_pos_smul q hr hq
  obtain ⟨U₁, hU₁, hcd₁⟩ := hq.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨V₁, hV₁U, hV₁o, hV₁⟩ := _root_.mem_nhds_iff.mp hU₁
  obtain ⟨U₂, hU₂, hcd₂⟩ := hq_r.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨V₂, hV₂U, hV₂o, hV₂⟩ := _root_.mem_nhds_iff.mp hU₂
  let W : Set (Fin d → ℝ) := V₁ ∩ ((fun y ↦ r • y) ⁻¹' V₂)
  have hWo : IsOpen W := hV₁o.inter (hV₂o.preimage (continuous_const_smul r))
  have hWσ : σ ∈ W := ⟨hV₁, hV₂⟩
  have hfd1 : ∀ y ∈ W, ∀ k : Fin d,
      fderiv ℝ (radialZeroExt q) (r • y) (Pi.single k 1) =
        (r : ℂ)⁻¹ * fderiv ℝ (radialZeroExt q) y (Pi.single k 1) := by
    intro y hy k
    have hdiff_ry : DifferentiableAt ℝ (radialZeroExt q) (r • y) :=
      ((hcd₂.mono hV₂U).differentiableOn (by norm_num)).differentiableAt (hV₂o.mem_nhds hy.2)
    have hsm : HasFDerivAt (fun z : Fin d → ℝ ↦ r • z) (r • ContinuousLinearMap.id ℝ _) y :=
      (hasFDerivAt_id y).const_smul r
    have hc := (hdiff_ry.hasFDerivAt.comp y hsm).fderiv
    rw [hcomp_eq] at hc
    have hkc := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℂ ↦ L (Pi.single k 1)) hc
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hkc
    rw [(fderiv ℝ (radialZeroExt q) (r • y)).map_smul, Complex.real_smul] at hkc
    exact (eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.mpr hr.ne')).mpr hkc.symm
  rw [realLaplacian_def, realLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let g : (Fin d → ℝ) → ℂ := fun y ↦ fderiv ℝ (radialZeroExt q) y (Pi.single k 1)
  have hg_diff_rσ : DifferentiableAt ℝ g (r • σ) :=
    (((hcd₂.mono hV₂U).fderiv_of_isOpen hV₂o (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hV₂o.mem_nhds hV₂) |>.clm_apply (differentiableAt_const _)
  have hg_diff_σ : DifferentiableAt ℝ g σ :=
    (((hcd₁.mono hV₁U).fderiv_of_isOpen hV₁o (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hV₁o.mem_nhds hV₁) |>.clm_apply (differentiableAt_const _)
  have hev : (g ∘ HSMul.hSMul r) =ᶠ[𝓝 σ] fun y ↦ (r : ℂ)⁻¹ * g y := by
    filter_upwards [hWo.mem_nhds hWσ] with y hy; exact hfd1 y hy k
  have hcomp_deriv := (hg_diff_rσ.hasFDerivAt.comp σ ((hasFDerivAt_id σ).const_smul r)).fderiv
  rw [hev.fderiv_eq, (hg_diff_σ.hasFDerivAt.const_mul ((r : ℂ)⁻¹)).fderiv] at hcomp_deriv
  have hkc := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℂ ↦ L (Pi.single k 1)) hcomp_deriv
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] at hkc
  rw [(fderiv ℝ g (r • σ)).map_smul, Complex.real_smul] at hkc
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [realSecondPartial_def, realSecondPartial_def]
  change fderiv ℝ g (r • σ) (Pi.single k 1) = (r : ℂ) ^ (-2 : ℤ) * fderiv ℝ g σ (Pi.single k 1)
  rw [show (r : ℂ) ^ (-2 : ℤ) = (r : ℂ)⁻¹ * (r : ℂ)⁻¹ by norm_num; ring, mul_assoc]
  exact (eq_inv_mul_iff_mul_eq₀ hrc).mpr hkc.symm

/-- Radial-spherical Laplacian formula (`\label{eq:realsphericalharmcharacterization}`, `l.1082`):
for $p(\mathbf{x}) = |\mathbf{x}|_{\mathbb{R}}^m q(\mathbf{x}/|\mathbf{x}|_{\mathbb{R}})$ and
$\mathbf{x} = r \sigma$ ($r > 0$, $\sigma \in \mathbb{S}_{\mathbb{R}}^{d-1}$),
$\Delta_{\mathbb{R}^d} p(r\sigma) = r^{m - 2}\big(m(m + d - 2)\, q(\sigma) +
\Delta_{\mathbb{S}_{\mathbb{R}}^{d-1}} q(\sigma)\big)$. -/
theorem realLaplacian_radialHomogExt {d m : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    {r : ℝ} (hr : 0 < r) (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hq : ContDiffAt ℝ 2 (radialZeroExt q) (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k)) :
    realLaplacian (radialHomogExt m q) (r • fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k) =
      (r : ℂ) ^ ((m : ℤ) - 2) *
        ((m : ℂ) * ((m : ℂ) + (d : ℂ) - 2) * q σ + realSphericalLaplacian q σ) := by
  let x₀ : Fin d → ℝ := fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k
  have hx₀_norm : realEuclidNorm x₀ = 1 := by
    rw [realEuclidNorm_withLp, mem_sphere_zero_iff_norm.mp σ.2]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have h := hx₀_norm
    rw [h0, show realEuclidNorm (0 : Fin d → ℝ) = 0 by simp [realEuclidNorm_def,
      realEuclidNormSq_def]] at h
    exact one_ne_zero h.symm
  let x : Fin d → ℝ := r • x₀
  have hx_ne : x ≠ 0 := smul_ne_zero hr.ne' hx₀_ne
  have hx_norm : realEuclidNorm x = r := by
    rw [realEuclidNorm_smul_real, abs_of_pos hr, hx₀_norm, mul_one]
  have hq_x := radialZeroExt_contDiffAt_pos_smul q hr hq
  obtain ⟨U₁, hU₁, hcd₁⟩ := (contDiffAt_ofReal_realEuclidNorm_pow (d := d) m hx_ne).contDiffOn
    (m := 2) (by simp) (by simp)
  obtain ⟨U₂, hU₂, hcd₂⟩ := hq_x.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨V, hV_sub, hVo, hVx⟩ := _root_.mem_nhds_iff.mp (inter_mem hU₁ hU₂)
  have hcd_f : ContDiffOn ℝ 2 (fun y : Fin d → ℝ ↦ (realEuclidNorm y : ℂ) ^ m) V :=
    hcd₁.mono (hV_sub.trans inter_subset_left)
  have hcd_g : ContDiffOn ℝ 2 (radialZeroExt q) V :=
    hcd₂.mono (hV_sub.trans inter_subset_right)
  have hev_prod : radialHomogExt m q =ᶠ[𝓝 x]
      fun y ↦ (realEuclidNorm y : ℂ) ^ m * radialZeroExt q y :=
    Eventually.of_forall fun y ↦ radialHomogExt_def m q y
  have hLap_mul : realLaplacian (radialHomogExt m q) x =
      realLaplacian (fun y ↦ (realEuclidNorm y : ℂ) ^ m) x * radialZeroExt q x +
        2 * ∑ k : Fin d,
          fderiv ℝ (fun y ↦ (realEuclidNorm y : ℂ) ^ m) x (Pi.single k 1) *
            fderiv ℝ (radialZeroExt q) x (Pi.single k 1) +
        (realEuclidNorm x : ℂ) ^ m * realLaplacian (radialZeroExt q) x := by
    rw [realLaplacian_def]
    have hsec : ∀ k : Fin d, realSecondPartial k (radialHomogExt m q) x =
        realSecondPartial k (fun y ↦ (realEuclidNorm y : ℂ) ^ m * radialZeroExt q y) x :=
      fun k ↦ by
      rw [realSecondPartial_def, realSecondPartial_def]
      have h1 : (fun y ↦ fderiv ℝ (radialHomogExt m q) y (Pi.single k 1)) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ (fun z ↦ (realEuclidNorm z : ℂ) ^ m * radialZeroExt q z) y
            (Pi.single k 1) := by
        filter_upwards [hev_prod.eventuallyEq_nhds] with y hy; rw [hy.fderiv_eq]
      rw [h1.fderiv_eq]
    simp_rw [hsec, realSecondPartial_mul hVo hcd_f hcd_g _ hVx, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← realLaplacian_def]
  have hcross : ∑ k : Fin d,
      fderiv ℝ (fun y ↦ (realEuclidNorm y : ℂ) ^ m) x (Pi.single k 1) *
        fderiv ℝ (radialZeroExt q) x (Pi.single k 1) = 0 := by
    have hfd : ∀ k : Fin d, fderiv ℝ (fun y ↦ (realEuclidNorm y : ℂ) ^ m) x (Pi.single k 1) =
        (m : ℂ) * (realEuclidNorm x : ℂ) ^ ((m : ℤ) - 2) * (x k : ℂ) := fun k ↦ by
      have hz := hasFDerivAt_ofReal_realEuclidNorm_zpow (m : ℤ) hx_ne
      simp only [zpow_natCast] at hz
      rw [hz.fderiv]; simp [Pi.single_apply, apply_ite Complex.ofReal]
    simp_rw [hfd, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      radial_fderiv_radialZeroExt_eq_zero q (hq_x.differentiableAt (by simp)), mul_zero, mul_zero]
  rw [hLap_mul, hcross, mul_zero, add_zero, realLaplacian_ofReal_norm_pow m hx_ne,
    show radialZeroExt q x = q σ by
      simp [x, x₀, radialZeroExt_of_pos_smul q hr, radialZeroExt_sphere],
    realLaplacian_radialZeroExt_pos_smul q hr hq, hx_norm, ← realSphericalLaplacian_def]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [← zpow_natCast (r : ℂ) m, ← mul_assoc, ← zpow_add₀ hrc,
    show (m : ℤ) + (-2 : ℤ) = (m : ℤ) - 2 by omega]
  ring

/-- Equivalence `\label{eq:realsphericalharmcharacterization}` (`l.1082`):
$\Delta_{\mathbb{R}^d} p = 0 \iff \Delta_{\mathbb{S}_{\mathbb{R}}^{d-1}} q = -m(m + d - 2) q$. -/
theorem realLaplacian_radialHomogExt_eq_zero_iff {d m : ℕ}
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ)
    (hq : ∀ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ContDiffAt ℝ 2 (radialZeroExt q) (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k)) :
    (∀ x : Fin d → ℝ, x ≠ 0 → realLaplacian (radialHomogExt m q) x = 0) ↔
      ∀ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        realSphericalLaplacian q σ = -((m : ℂ) * ((m : ℂ) + (d : ℂ) - 2)) * q σ := by
  constructor
  · intro h σ
    have hσ : (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k) ≠ 0 := fun h0 ↦ by
      have hn : realEuclidNorm (fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k) = 1 := by
        rw [realEuclidNorm_withLp, mem_sphere_zero_iff_norm.mp σ.2]
      rw [h0, show realEuclidNorm (0 : Fin d → ℝ) = 0 by simp [realEuclidNorm_def,
        realEuclidNormSq_def]] at hn
      exact one_ne_zero hn.symm
    have h1 := h _ hσ
    have h2 := realLaplacian_radialHomogExt (m := m) q zero_lt_one σ (hq σ)
    rw [one_smul, Complex.ofReal_one, one_zpow, one_mul] at h2
    linear_combination h1 - h2
  · intro h x hx
    let r : ℝ := realEuclidNorm x
    have hr : 0 < r := realEuclidNorm_pos_iff.mpr hx
    let σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨r⁻¹ • WithLp.toLp 2 x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          ← realEuclidNorm_withLp (WithLp.toLp 2 x)]
        exact inv_mul_cancel₀ hr.ne'⟩
    have hx_eq : x = r • fun k ↦ (σ : EuclideanSpace ℝ (Fin d)) k := by
      ext k
      simp only [σ, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [hx_eq, realLaplacian_radialHomogExt q hr σ (hq σ), h σ]
    ring

end

end Papers.arxiv_2312_12931

end
