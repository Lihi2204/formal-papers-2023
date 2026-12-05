module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "Rellich Inequality via Radial
   Dissipativity", arXiv:2305.05539 (v1), https://arxiv.org/abs/2305.05539. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.HalfLineRellich.Hardy
public import PaperLib.Analysis.Sobolev.HalfLineRellich.Rellich
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2305_05539.HalfLineDissipativity
public import Papers.arxiv_2305_05539.RadialSpherical

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Evans--Lewis Positivity, Machihara--Ozawa--Wadade Equality, and Rellich Inequality

This module formalizes under standard Lean axioms the main Euclidean $L^2(\mathbb{R}^n)$ results
obtained via radial dissipativity: canonical $L^2(\mathbb{R}^n)$ embeddings of differential and
singular-weight operators on smooth test functions supported away from the origin, the Evans--Lewis
radial-spherical cross-term positivity and acute Hilbert-space angle property in dimensions
$n \ge 4$, the spherical-harmonic eigenmode synthesis reducing the cross-term directly to the two
half-line dissipativity inequalities, the Machihara--Ozawa--Wadade / Bez--Machihara--Ozawa norm
square equality, the radially reduced and full Euclidean Rellich inequalities, and a joint
non-degenerate witness in dimensions $n \ge 5$.

## Main declarations

- `Papers.arxiv_2305_05539.laplacianToL2`,
  `Papers.arxiv_2305_05539.radialLaplacianToL2`,
  `Papers.arxiv_2305_05539.sphericalLaplacianToL2`,
  `Papers.arxiv_2305_05539.invNormSqToL2`,
  `Papers.arxiv_2305_05539.sphericalDerivDivNormToL2`,
  `Papers.arxiv_2305_05539.rellichStarToL2`,
  `Papers.arxiv_2305_05539.negSphericalLaplacianRellichStarToL2`:
  canonical embeddings of differential operators on `𝓓(puncturedSpace n, 𝕜)` into
  $L^2(\mathbb{R}^n)$.
- `Papers.arxiv_2305_05539.re_integral_inner_radialLaplacian_sphericalLaplacian_nonneg`,
  `Papers.arxiv_2305_05539.norm_radialLaplacian_sq_add_sphericalLaplacian_sq_le_laplacian_sq`,
  `Papers.arxiv_2305_05539.evansLewis_radial_spherical_testFunction`,
  `Papers.arxiv_2305_05539.angle_radialLaplacianToL2_sphericalLaplacianToL2_mem_Icc`:
  Evans--Lewis radial-spherical positivity and the $[0, \pi / 2]$ Hilbert-space angle bound for
  $n \ge 4$.
- `Papers.arxiv_2305_05539.IsSphericalEigenmode`,
  `Papers.arxiv_2305_05539.isSphericalEigenmode_const`,
  `Papers.arxiv_2305_05539.isSphericalEigenmode_coordDivNorm`,
  `Papers.arxiv_2305_05539.sphericalModeTestFun`,
  `Papers.arxiv_2305_05539.re_inner_radialLaplacian_sphericalLaplacian_sphericalModeTestFun`:
  spherical-harmonic eigenmode synthesis of the radial-spherical inner product.
- `Papers.arxiv_2305_05539.two_mul_re_integral_inner_radialLaplacian_sphericalLaplacian_eq`,
  `Papers.arxiv_2305_05539.machiharaOzawaWadade_equality`,
  `Papers.arxiv_2305_05539.machiharaOzawaWadade_equality_testFunction`,
  `Papers.arxiv_2305_05539.machiharaOzawaWadade_equality_L2`:
  Machihara--Ozawa--Wadade / Bez--Machihara--Ozawa $L^2(\mathbb{R}^n)$ equality.
- `Papers.arxiv_2305_05539.radial_rellich_inequality_euclidean`,
  `Papers.arxiv_2305_05539.rellich_inequality_euclidean`,
  `Papers.arxiv_2305_05539.rellich_inequality_testFunction`,
  `Papers.arxiv_2305_05539.rellich_inequality_L2`,
  `Papers.arxiv_2305_05539.rellich_inequality_eLpNorm`:
  Euclidean radial and full Rellich inequalities.
- `Papers.arxiv_2305_05539.exists_nondegenerate_testFunction_rellich_witness`:
  joint non-degenerate complex test-function witness in dimensions $n \ge 5$.

## Source correspondence

- `Hua-RellichRadialDissipa.ltx` (`arXiv:2305.05539v1`):
  - Abstract (line 325): angle between $\Delta_r f$ and $\Delta_s f$ in $[0, \pi / 2]$ for
    $n \ge 4$.
  - Section 1, Equation (1.1) (`\label{e:Rellich}`, lines 336--344): Euclidean Rellich inequality
    and $n \ge 5$ non-degeneracy regime.
  - Section 1, Equation (1.2) (`\label{e:equal}`, lines 359--365): Machihara--Ozawa--Wadade /
    Bez--Machihara--Ozawa equality for $f \in C_0^\infty(\mathbb{R}^n \setminus \{0\})$.
  - Section 1, Theorem 1.1 (`\label{thm:radsph}`, lines 374--383): Evans--Lewis radial-spherical
    cross-term non-negativity and Hilbert-space norm inequality for $n \ge 4$.
  - Section 2 (lines 396--407): direct proof of Theorem 1.1 via weighted half-line dissipativity
    and spherical-harmonic mode expansion.
  - Section 2, Remark 2.1 (lines 409--414): reduction of $\|\Delta_r f\|_2^2 \ge
    \mathbf{R}_n^2 \|f / |x|^2\|_2^2$ to the weighted half-line Rellich inequality and deduction of
    Equation (1.1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_05539

open Set Filter Topology MeasureTheory InnerProductSpace Laplacian PaperLib
open scoped ContDiff ComplexConjugate InnerProductSpace Laplacian ENNReal Distributions

/-! ### `Lp` and polar-coordinate helpers -/

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Finite-order $C^k$ regularity of a smooth test function on $\mathbb{R}^n \setminus \{0\}$. -/
theorem testFunction_contDiff {n : ℕ} (k : ℕ) (f : 𝓓(puncturedSpace n, 𝕜)) :
    ContDiff ℝ k (f : EuclideanSpace ℝ (Fin n) → 𝕜) :=
  f.contDiff.of_le (by simp)

/-- Closed-support inclusion $\mathrm{supp}(f) \subseteq \mathbb{R}^n \setminus \{0\}$ for a
test function on `puncturedSpace n`. -/
theorem testFunction_tsupport_compl_zero {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    tsupport (f : EuclideanSpace ℝ (Fin n) → 𝕜) ⊆ {0}ᶜ := by
  simpa only [coe_puncturedSpace] using f.tsupport_subset

private theorem inner_toLp_toLp {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hu : MemLp u 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hv : MemLp v 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⟪hu.toLp u, hv.toLp v⟫_𝕜 = ∫ x, ⟪u x, v x⟫_𝕜 := by
  rw [L2.inner_def]
  exact integral_congr_ae <| (hu.coeFn_toLp.and hv.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by
    dsimp only; rw [h1, h2]

private theorem norm_toLp_two_sq {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hu : MemLp u 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), inner_toLp_toLp hu hu]
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), ← RCLike.ofReal_pow]
  exact (@RCLike.ofRealLI 𝕜 _).integral_comp_comm (fun x ↦ ‖u x‖ ^ 2)

private theorem ofReal_integral_norm_sq_eq_eLpNorm_sq {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hu : MemLp u 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) =
      MeasureTheory.eLpNorm u 2 MeasureTheory.volume ^ 2 := by
  rw [← norm_toLp_two_sq hu, ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_toLp,
    ENNReal.ofReal_toReal hu.eLpNorm_ne_top]

private theorem nontrivial_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h⟩⟩

private theorem rpow_finrank_sub_one {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) = r ^ ((n : ℝ) - 1) := by
  rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]

private theorem integrable_toSphere_weightedHalfLineNorm_sq {n : ℕ} (hn : 1 ≤ n)
    {G : EuclideanSpace ℝ (Fin n) → 𝕜} (hG : Continuous G) (hsupp : HasCompactSupport G) :
    Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
          (rayProfile G (u : EuclideanSpace ℝ (Fin n))) ^ 2)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hint : Integrable (fun x ↦ ‖G x‖ ^ 2) :=
    (hG.norm.pow 2).integrable_of_hasCompactSupport (hsupp.mono fun _ hx h0 ↦ hx (by simp [h0]))
  obtain ⟨hprod, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere _ hint
  refine hprod.integral_prod_left.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [TauCeti.integral_volumeIoiPow _ (fun r ↦ ‖G (r • (u : EuclideanSpace ℝ (Fin n)))‖ ^ 2),
    MeasureTheory.weightedHalfLineNorm_sq]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [rayProfile_of_pos G _ hr, rpow_finrank_sub_one hn r, smul_eq_mul, mul_comm]

private theorem integral_norm_laplacian_sq_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    ∫ x, ‖Δ f x‖ ^ 2 =
      (∫ x, ‖radialLaplacian f x‖ ^ 2) + (∫ x, ‖sphericalLaplacian f x‖ ^ 2) +
        2 * RCLike.re (∫ x, ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜) := by
  have hml := memLp_two_laplacian hf hsupp
  have hmr := memLp_two_radialLaplacian hf hsupp ht
  have hms := memLp_two_sphericalLaplacian hf hsupp ht
  have hsum : hml.toLp (Δ f) = hmr.toLp (radialLaplacian f) + hms.toLp (sphericalLaplacian f) := by
    rw [Lp.ext_iff]
    have hdec := laplacian_eq_radialLaplacian_add_sphericalLaplacian hf ht
    filter_upwards [hml.coeFn_toLp, Lp.coeFn_add (hmr.toLp _) (hms.toLp _),
      hmr.coeFn_toLp, hms.coeFn_toLp] with x hx1 hxadd hxr hxs
    rw [hx1, hxadd, Pi.add_apply, hxr, hxs, hdec, Pi.add_apply]
  have hpyth := norm_add_sq (𝕜 := 𝕜) (hmr.toLp (radialLaplacian f))
    (hms.toLp (sphericalLaplacian f))
  rw [← hsum, norm_toLp_two_sq hml, norm_toLp_two_sq hmr, norm_toLp_two_sq hms,
    inner_toLp_toLp hmr hms] at hpyth
  linarith

end Helpers

/-! ### Canonical $L^2(\mathbb{R}^n)$ embeddings and Hilbert-space bridges -/

section L2Embeddings

variable {𝕜 : Type*} [RCLike 𝕜]

/-- $L^2(\mathbb{R}^n)$ membership of $x \mapsto \|x\|^{-1} (L_j f)(x)$ for $C^1$ functions with
compact support contained in $\mathbb{R}^n \setminus \{0\}$. -/
theorem memLp_two_inv_norm_smul_sphericalDeriv {n : ℕ} (j : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (fun x ↦ ‖x‖⁻¹ • sphericalDeriv j f x) 2
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  simpa only [pow_one] using
    memLp_two_inv_norm_pow_smul 1
      (contDiff_sphericalDeriv j (m := 0) (by simpa using hf) ht)
      (hasCompactSupport_sphericalDeriv j hsupp)
      ((tsupport_sphericalDeriv_subset j f).trans ht)

/-- $L^2(\mathbb{R}^n)$ membership of $-\Delta_s f_*$ for $C^3$ functions with compact support
contained in $\mathbb{R}^n \setminus \{0\}$. -/
theorem memLp_two_neg_sphericalLaplacian_rellichStar {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (fun x ↦ -sphericalLaplacian (rellichStar f) x) 2
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hf21 : ContDiff ℝ (2 + 1) f := by convert hf using 1; norm_num
  exact (memLp_two_sphericalLaplacian (contDiff_rellichStar hf21 ht)
    (hasCompactSupport_rellichStar hsupp) ((tsupport_rellichStar_subset f).trans ht)).neg

/-- Canonical embedding of $\Delta f$ into $L^2(\mathbb{R}^n)$ for a smooth compactly supported
test function $f$ on $\mathbb{R}^n \setminus \{0\}$. -/
noncomputable def laplacianToL2 {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_laplacian (testFunction_contDiff 2 f) f.hasCompactSupport).toLp
    (Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜))

/-- Definitional unfolding of `laplacianToL2`. -/
theorem laplacianToL2_def {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    laplacianToL2 f =
      (memLp_two_laplacian (testFunction_contDiff 2 f) f.hasCompactSupport).toLp
        (Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜)) := rfl

/-- Canonical embedding of $\Delta_r f$ into $L^2(\mathbb{R}^n)$ for a smooth compactly supported
test function $f$ on $\mathbb{R}^n \setminus \{0\}$. -/
noncomputable def radialLaplacianToL2 {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_radialLaplacian (testFunction_contDiff 2 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)).toLp
    (radialLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜))

/-- Definitional unfolding of `radialLaplacianToL2`. -/
theorem radialLaplacianToL2_def {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    radialLaplacianToL2 f =
      (memLp_two_radialLaplacian (testFunction_contDiff 2 f) f.hasCompactSupport
        (testFunction_tsupport_compl_zero f)).toLp
        (radialLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜)) := rfl

/-- Canonical embedding of $\Delta_s f$ into $L^2(\mathbb{R}^n)$ for a smooth compactly supported
test function $f$ on $\mathbb{R}^n \setminus \{0\}$. -/
noncomputable def sphericalLaplacianToL2 {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_sphericalLaplacian (testFunction_contDiff 2 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)).toLp
    (sphericalLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜))

/-- Definitional unfolding of `sphericalLaplacianToL2`. -/
theorem sphericalLaplacianToL2_def {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    sphericalLaplacianToL2 f =
      (memLp_two_sphericalLaplacian (testFunction_contDiff 2 f) f.hasCompactSupport
        (testFunction_tsupport_compl_zero f)).toLp
        (sphericalLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜)) := rfl

/-- Canonical embedding of $x \mapsto \|x\|^{-2} f(x)$ into $L^2(\mathbb{R}^n)$ for a smooth
compactly supported test function $f$ on $\mathbb{R}^n \setminus \{0\}$. -/
noncomputable def invNormSqToL2 {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_inv_norm_pow_smul 2 (testFunction_contDiff 0 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)).toLp
    (fun x ↦ (‖x‖ ^ 2)⁻¹ • (f : EuclideanSpace ℝ (Fin n) → 𝕜) x)

/-- Definitional unfolding of `invNormSqToL2`. -/
theorem invNormSqToL2_def {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    invNormSqToL2 f =
      (memLp_two_inv_norm_pow_smul 2 (testFunction_contDiff 0 f) f.hasCompactSupport
        (testFunction_tsupport_compl_zero f)).toLp
        (fun x ↦ (‖x‖ ^ 2)⁻¹ • (f : EuclideanSpace ℝ (Fin n) → 𝕜) x) := rfl

/-- Canonical embedding of $x \mapsto \|x\|^{-1} (L_j f)(x)$ into $L^2(\mathbb{R}^n)$ for a smooth
compactly supported test function $f$ on $\mathbb{R}^n \setminus \{0\}$. -/
noncomputable def sphericalDerivDivNormToL2 {n : ℕ} (j : Fin n) (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_inv_norm_smul_sphericalDeriv j (testFunction_contDiff 1 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)).toLp
    (fun x ↦ ‖x‖⁻¹ • sphericalDeriv j (f : EuclideanSpace ℝ (Fin n) → 𝕜) x)

/-- Definitional unfolding of `sphericalDerivDivNormToL2`. -/
theorem sphericalDerivDivNormToL2_def {n : ℕ} (j : Fin n) (f : 𝓓(puncturedSpace n, 𝕜)) :
    sphericalDerivDivNormToL2 j f =
      (memLp_two_inv_norm_smul_sphericalDeriv j (testFunction_contDiff 1 f) f.hasCompactSupport
        (testFunction_tsupport_compl_zero f)).toLp
        (fun x ↦ ‖x‖⁻¹ • sphericalDeriv j (f : EuclideanSpace ℝ (Fin n) → 𝕜) x) := rfl

/-- Canonical embedding of $f_*$ into $L^2(\mathbb{R}^n)$ for a smooth compactly supported test
function $f$ on $\mathbb{R}^n \setminus \{0\}$. -/
noncomputable def rellichStarToL2 {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_rellichStar (testFunction_contDiff 1 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)).toLp
    (rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜))

/-- Definitional unfolding of `rellichStarToL2`. -/
theorem rellichStarToL2_def {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    rellichStarToL2 f =
      (memLp_two_rellichStar (testFunction_contDiff 1 f) f.hasCompactSupport
        (testFunction_tsupport_compl_zero f)).toLp
        (rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜)) := rfl

/-- Canonical embedding of $-\Delta_s f_*$ into $L^2(\mathbb{R}^n)$ for a smooth compactly
supported test function $f$ on $\mathbb{R}^n \setminus \{0\}$. -/
noncomputable def negSphericalLaplacianRellichStarToL2 {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_neg_sphericalLaplacian_rellichStar (testFunction_contDiff 3 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)).toLp
    (fun x ↦ -sphericalLaplacian (rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜)) x)

/-- Definitional unfolding of `negSphericalLaplacianRellichStarToL2`. -/
theorem negSphericalLaplacianRellichStarToL2_def {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    negSphericalLaplacianRellichStarToL2 f =
      (memLp_two_neg_sphericalLaplacian_rellichStar (testFunction_contDiff 3 f) f.hasCompactSupport
        (testFunction_tsupport_compl_zero f)).toLp
        (fun x ↦ -sphericalLaplacian (rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜)) x) := rfl

/-- In $L^2(\mathbb{R}^n)$, the Euclidean Laplacian of a test function supported away from the
origin splits into the sum of its radial and spherical parts. -/
theorem laplacianToL2_eq_add {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    laplacianToL2 f = radialLaplacianToL2 f + sphericalLaplacianToL2 f := by
  have hml := memLp_two_laplacian (testFunction_contDiff 2 f) f.hasCompactSupport
  have hmr := memLp_two_radialLaplacian (testFunction_contDiff 2 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)
  have hms := memLp_two_sphericalLaplacian (testFunction_contDiff 2 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)
  rw [laplacianToL2_def, radialLaplacianToL2_def, sphericalLaplacianToL2_def, Lp.ext_iff]
  have hdec := laplacian_eq_radialLaplacian_add_sphericalLaplacian (testFunction_contDiff 2 f)
    (testFunction_tsupport_compl_zero f)
  filter_upwards [hml.coeFn_toLp, Lp.coeFn_add (hmr.toLp _) (hms.toLp _),
    hmr.coeFn_toLp, hms.coeFn_toLp] with x h1 hadd hr hs
  rw [h1, hadd, Pi.add_apply, hr, hs, hdec, Pi.add_apply]

/-- Norm-square bridge $\|\Delta f\|_{L^2(\mathbb{R}^n)}^2 = \int_{\mathbb{R}^n} \|\Delta f(x)\|^2$
for test functions on $\mathbb{R}^n \setminus \{0\}$. -/
theorem norm_laplacianToL2_sq {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    ‖laplacianToL2 f‖ ^ 2 = ∫ x, ‖Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 :=
  norm_toLp_two_sq _

/-- Norm-square bridge $\|\Delta_r f\|_{L^2(\mathbb{R}^n)}^2 =
\int_{\mathbb{R}^n} \|\Delta_r f(x)\|^2$ for test functions on $\mathbb{R}^n \setminus \{0\}$. -/
theorem norm_radialLaplacianToL2_sq {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    ‖radialLaplacianToL2 f‖ ^ 2 =
      ∫ x, ‖radialLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 :=
  norm_toLp_two_sq _

/-- Norm-square bridge $\|\Delta_s f\|_{L^2(\mathbb{R}^n)}^2 =
\int_{\mathbb{R}^n} \|\Delta_s f(x)\|^2$ for test functions on $\mathbb{R}^n \setminus \{0\}$. -/
theorem norm_sphericalLaplacianToL2_sq {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    ‖sphericalLaplacianToL2 f‖ ^ 2 =
      ∫ x, ‖sphericalLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 :=
  norm_toLp_two_sq _

/-- Norm-square bridge $\|f / \|\cdot\|^2\|_{L^2(\mathbb{R}^n)}^2 =
\int_{\mathbb{R}^n} \|\|x\|^{-2} f(x)\|^2$ for test functions on $\mathbb{R}^n \setminus \{0\}$. -/
theorem norm_invNormSqToL2_sq {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    ‖invNormSqToL2 f‖ ^ 2 =
      ∫ x, ‖(‖x‖ ^ 2)⁻¹ • (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 :=
  norm_toLp_two_sq _

/-- Norm-square bridge $\|L_j f / \|\cdot\|\|_{L^2(\mathbb{R}^n)}^2 =
\int_{\mathbb{R}^n} \|\|x\|^{-1} L_j f(x)\|^2$ for test functions on
$\mathbb{R}^n \setminus \{0\}$. -/
theorem norm_sphericalDerivDivNormToL2_sq {n : ℕ} (j : Fin n) (f : 𝓓(puncturedSpace n, 𝕜)) :
    ‖sphericalDerivDivNormToL2 j f‖ ^ 2 =
      ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 :=
  norm_toLp_two_sq _

/-- Norm-square bridge $\|f_*\|_{L^2(\mathbb{R}^n)}^2 = \int_{\mathbb{R}^n} \|f_*(x)\|^2$ for test
functions on $\mathbb{R}^n \setminus \{0\}$. -/
theorem norm_rellichStarToL2_sq {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    ‖rellichStarToL2 f‖ ^ 2 =
      ∫ x, ‖rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 :=
  norm_toLp_two_sq _

/-- Inner-product bridge $\langle \Delta_r f, \Delta_s f\rangle_{L^2(\mathbb{R}^n)} =
\int_{\mathbb{R}^n} \langle \Delta_r f(x), \Delta_s f(x)\rangle$ for test functions on
$\mathbb{R}^n \setminus \{0\}$. -/
theorem inner_radialLaplacianToL2_sphericalLaplacianToL2 {n : ℕ} (f : 𝓓(puncturedSpace n, 𝕜)) :
    ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_𝕜 =
      ∫ x, ⟪radialLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x,
        sphericalLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x⟫_𝕜 :=
  inner_toLp_toLp _ _

/-- Inner-product bridge $\langle -\Delta_s f_*, f_*\rangle_{L^2(\mathbb{R}^n)} =
\int_{\mathbb{R}^n} \langle -\Delta_s f_*(x), f_*(x)\rangle$ for test functions on
$\mathbb{R}^n \setminus \{0\}$. -/
theorem inner_negSphericalLaplacianRellichStarToL2_rellichStarToL2 {n : ℕ}
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    ⟪negSphericalLaplacianRellichStarToL2 f, rellichStarToL2 f⟫_𝕜 =
      ∫ x, ⟪-sphericalLaplacian (rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜)) x,
        rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜) x⟫_𝕜 :=
  inner_toLp_toLp _ _

end L2Embeddings

/-! ### Direct Evans--Lewis radial-spherical positivity and Hilbert-space angle ($n \ge 4$) -/

section EvansLewisAndAngle

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Evans--Lewis radial-spherical cross-term positivity in dimension $n \ge 4$: for every $C^3$
compactly supported function $f : \mathbb{R}^n \to \mathbb{K}$ vanishing near the origin,
$\mathrm{Re} \int_{\mathbb{R}^n} \langle \Delta_r f(x), \Delta_s f(x)\rangle\,\mathrm{d}x \ge 0$,
proved directly via polar coordinates and one-dimensional radial dissipativity. -/
theorem re_integral_inner_radialLaplacian_sphericalLaplacian_nonneg {n : ℕ} (hn : 4 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    0 ≤ RCLike.re (∫ x, ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜) := by
  rw [re_integral_inner_radialLaplacian_sphericalLaplacian_eq (by omega) hf hsupp ht, neg_nonneg]
  refine Finset.sum_nonpos fun j _ ↦ integral_nonpos fun u ↦ ?_
  have hf21 : ContDiff ℝ (2 + 1) f := by convert hf using 1; norm_num
  have hlj_cd : ContDiff ℝ 2 (sphericalDeriv j f) := contDiff_sphericalDeriv j hf21 ht
  have hlj_supp : HasCompactSupport (sphericalDeriv j f) := hasCompactSupport_sphericalDeriv j hsupp
  have hlj_ts : tsupport (sphericalDeriv j f) ⊆ {0}ᶜ :=
    (tsupport_sphericalDeriv_subset j f).trans ht
  let G : EuclideanSpace ℝ (Fin n) → 𝕜 := fun x ↦ ‖x‖ • sphericalDeriv j f x
  have hG_eq : G = fun x ↦ (‖x‖ ^ (1 : ℝ)) • sphericalDeriv j f x := by ext x; simp [G]
  have hG_cd : ContDiff ℝ 2 G := hG_eq ▸ contDiff_norm_rpow_smul 1 hlj_cd hlj_ts
  have hG_supp : HasCompactSupport G := hG_eq ▸ hasCompactSupport_norm_rpow_smul 1 hlj_supp
  have hG_ts : tsupport G ⊆ {0}ᶜ :=
    hG_eq ▸ (tsupport_norm_rpow_smul_subset 1 (sphericalDeriv j f)).trans hlj_ts
  exact re_weightedHalfLineInner_radialLaplacian_inv_sq_nonpos hn
    (contDiff_rayProfile hG_cd hG_ts u)
    (hasCompactSupport_rayProfile hG_supp u)
    (tsupport_rayProfile_subset_Ioi hG_ts u)

/-- Test-function specialization of Evans--Lewis radial-spherical cross-term positivity in
$L^2(\mathbb{R}^n)$ for $n \ge 4$: $\mathrm{Re}\langle \Delta_r f, \Delta_s f\rangle \ge 0$. -/
theorem re_inner_radialLaplacian_sphericalLaplacian_testFunction_nonneg {n : ℕ} (hn : 4 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    0 ≤ RCLike.re ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_𝕜 := by
  rw [inner_radialLaplacianToL2_sphericalLaplacianToL2]
  exact re_integral_inner_radialLaplacian_sphericalLaplacian_nonneg hn
    (testFunction_contDiff 3 f) f.hasCompactSupport (testFunction_tsupport_compl_zero f)

/-- Evans--Lewis radial-spherical $L^2(\mathbb{R}^n)$ norm inequality in dimension $n \ge 4$: for
every $C^3$ compactly supported function $f : \mathbb{R}^n \to \mathbb{K}$ vanishing near the
origin, $\int_{\mathbb{R}^n} \|\Delta_r f(x)\|^2 + \int_{\mathbb{R}^n} \|\Delta_s f(x)\|^2 \le
\int_{\mathbb{R}^n} \|\Delta f(x)\|^2$. -/
theorem norm_radialLaplacian_sq_add_sphericalLaplacian_sq_le_laplacian_sq {n : ℕ} (hn : 4 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    (∫ x, ‖radialLaplacian f x‖ ^ 2) + (∫ x, ‖sphericalLaplacian f x‖ ^ 2) ≤
      ∫ x, ‖Δ f x‖ ^ 2 := by
  have hpyth := integral_norm_laplacian_sq_eq (hf.of_le (by norm_num)) hsupp ht
  have hcross := re_integral_inner_radialLaplacian_sphericalLaplacian_nonneg hn hf hsupp ht
  linarith

/-- Extended-nonnegative $L^2$ norm (`eLpNorm`) form of the Evans--Lewis radial-spherical norm
inequality in dimension $n \ge 4$. -/
theorem eLpNorm_radialLaplacian_sq_add_sphericalLaplacian_sq_le {n : ℕ} (hn : 4 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MeasureTheory.eLpNorm (radialLaplacian f) 2 MeasureTheory.volume ^ 2 +
        MeasureTheory.eLpNorm (sphericalLaplacian f) 2 MeasureTheory.volume ^ 2 ≤
      MeasureTheory.eLpNorm (Δ f) 2 MeasureTheory.volume ^ 2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [← ofReal_integral_norm_sq_eq_eLpNorm_sq (memLp_two_radialLaplacian hf2 hsupp ht),
    ← ofReal_integral_norm_sq_eq_eLpNorm_sq (memLp_two_sphericalLaplacian hf2 hsupp ht),
    ← ofReal_integral_norm_sq_eq_eLpNorm_sq (memLp_two_laplacian hf2 hsupp),
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (norm_radialLaplacian_sq_add_sphericalLaplacian_sq_le_laplacian_sq hn hf hsupp ht)

/-- Combined Evans--Lewis radial-spherical theorem on bundled smooth test functions in
$\mathbb{R}^n \setminus \{0\}$ for $n \ge 4$: both $\mathrm{Re}\langle \Delta_r f, \Delta_s f\rangle
\ge 0$ and $\|\Delta_r f\|_2^2 + \|\Delta_s f\|_2^2 \le \|\Delta f\|_2^2$ hold in
$L^2(\mathbb{R}^n)$. -/
theorem evansLewis_radial_spherical_testFunction {n : ℕ} (hn : 4 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    0 ≤ RCLike.re ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_𝕜 ∧
      ‖radialLaplacianToL2 f‖ ^ 2 + ‖sphericalLaplacianToL2 f‖ ^ 2 ≤ ‖laplacianToL2 f‖ ^ 2 := by
  refine ⟨re_inner_radialLaplacian_sphericalLaplacian_testFunction_nonneg hn f, ?_⟩
  rw [norm_radialLaplacianToL2_sq, norm_sphericalLaplacianToL2_sq, norm_laplacianToL2_sq]
  exact norm_radialLaplacian_sq_add_sphericalLaplacian_sq_le_laplacian_sq hn
    (testFunction_contDiff 3 f) f.hasCompactSupport (testFunction_tsupport_compl_zero f)

/-- Integral corollary of `evansLewis_radial_spherical_testFunction` on bundled test functions in
$\mathbb{R}^n \setminus \{0\}$ for $n \ge 4$. -/
theorem evansLewis_radial_spherical_integral_testFunction {n : ℕ} (hn : 4 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    0 ≤ RCLike.re (∫ x, ⟪radialLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x,
          sphericalLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x⟫_𝕜) ∧
      (∫ x, ‖radialLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2) +
          (∫ x, ‖sphericalLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2) ≤
        ∫ x, ‖Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 := by
  have h := evansLewis_radial_spherical_testFunction hn f
  rwa [inner_radialLaplacianToL2_sphericalLaplacianToL2, norm_radialLaplacianToL2_sq,
    norm_sphericalLaplacianToL2_sq, norm_laplacianToL2_sq] at h

/-- Hilbert-space angle bound in dimension $n \ge 4$: for every smooth compactly supported test
function $f$ on $\mathbb{R}^n \setminus \{0\}$, the radial part $\Delta_r f$ and spherical part
$\Delta_s f$ of the standard Laplacian form an unoriented angle in $[0, \pi / 2]$ inside
$L^2(\mathbb{R}^n)$. -/
theorem angle_radialLaplacianToL2_sphericalLaplacianToL2_mem_Icc {n : ℕ} (hn : 4 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    InnerProductGeometry.angle (radialLaplacianToL2 f) (sphericalLaplacianToL2 f) ∈
      Set.Icc 0 (Real.pi / 2) := by
  have hreal : ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_ℝ =
      RCLike.re ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_𝕜 := by
    rw [L2.inner_def, L2.inner_def]
    have h := RCLike.reCLM.integral_comp_comm
      (L2.integrable_inner (𝕜 := 𝕜) (radialLaplacianToL2 f) (sphericalLaplacianToL2 f))
    dsimp only [Function.comp_def, RCLike.reCLM_apply] at h
    exact h
  have hnn : 0 ≤ ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_ℝ :=
    hreal ▸ re_inner_radialLaplacian_sphericalLaplacian_testFunction_nonneg hn f
  exact ⟨InnerProductGeometry.angle_nonneg _ _,
    le_of_not_gt fun hlt ↦
      (not_lt_of_ge hnn) (InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mpr hlt)⟩

end EvansLewisAndAngle

/-! ### Spherical-harmonic eigenmode synthesis -/

section SphericalEigenmodes

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Smooth homogeneous degree-zero spherical eigenmode $Y : \mathbb{R}^n \to \mathbb{K}$ on
$\mathbb{R}^n \setminus \{0\}$ satisfying $-\Delta_{\mathbb{S}^{n-1}} Y = \lambda Y$ away from the
origin. -/
def IsSphericalEigenmode {n : ℕ} (eig : ℝ) (Y : EuclideanSpace ℝ (Fin n) → 𝕜) : Prop :=
  ContDiffOn ℝ ∞ Y {0}ᶜ ∧
    (∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → Y (r • x) = Y x) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → -sphereLaplaceBeltrami Y x = eig • Y x

/-- Definitional unfolding of `IsSphericalEigenmode`. -/
theorem isSphericalEigenmode_def {n : ℕ} (eig : ℝ) (Y : EuclideanSpace ℝ (Fin n) → 𝕜) :
    IsSphericalEigenmode eig Y =
      (ContDiffOn ℝ ∞ Y {0}ᶜ ∧
        (∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → Y (r • x) = Y x) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → -sphereLaplaceBeltrami Y x = eig • Y x) := rfl

@[simp, grind =] theorem isSphericalEigenmode_iff {n : ℕ} {eig : ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → 𝕜} :
    IsSphericalEigenmode eig Y ↔
      ContDiffOn ℝ ∞ Y {0}ᶜ ∧
        (∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → Y (r • x) = Y x) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → -sphereLaplaceBeltrami Y x = eig • Y x :=
  Iff.rfl

private theorem radialDeriv_eq_zero_of_homogeneous_zero {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : EuclideanSpace ℝ (Fin n) → F} (hZ : ContDiffOn ℝ ∞ Z {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → Z (r • x) = Z x) :
    radialDeriv Z = 0 := by
  ext y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [radialDeriv_apply]; simp
  · have hdiff1 : DifferentiableAt ℝ Z ((1 : ℝ) • y) := by
      rw [one_smul]
      exact ((hZ y hy).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
    have hd1 : HasDerivAt (fun t : ℝ ↦ Z (t • y)) (fderiv ℝ Z y y) (1 : ℝ) := by
      have hcomp :=
        hdiff1.hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const y)
      simpa only [Function.comp_def, id_eq, one_smul] using hcomp
    have hev : (fun t : ℝ ↦ Z (t • y)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ Z y := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using hhom t ht y hy
    rw [radialDeriv_apply, Pi.zero_apply, ← hd1.deriv, hev.deriv_eq, deriv_const, smul_zero]

/-- Constant functions on $\mathbb{R}^n$ are spherical eigenmodes with eigenvalue $0$. -/
theorem isSphericalEigenmode_const {n : ℕ} (c : 𝕜) :
    IsSphericalEigenmode 0 (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  refine ⟨contDiff_const.contDiffOn, fun _ _ _ _ ↦ rfl, fun x _ ↦ ?_⟩
  have hrd : radialDeriv (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 := by
    ext y; rw [radialDeriv_apply]; simp
  have hsd : ∀ j : Fin n, sphericalDeriv j (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 := by
    intro j; ext y; rw [sphericalDeriv_apply, hrd]; simp
  rw [sphereLaplaceBeltrami_apply, sphericalLaplacian_apply]
  simp [hsd]

/-- Dipole functions $x \mapsto (x_i / \|x\|) c$ on $\mathbb{R}^n$ are spherical eigenmodes with
eigenvalue $n - 1$. -/
theorem isSphericalEigenmode_coordDivNorm {n : ℕ} (i : Fin n) (c : 𝕜) :
    IsSphericalEigenmode ((n : ℝ) - 1)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i / ‖x‖) • c) := by
  let a : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪a, x⟫_ℝ * ‖x‖ ^ (-1 : ℝ)
  let L : ℝ →L[ℝ] 𝕜 := (ContinuousLinearMap.id ℝ ℝ).smulRight c
  have ha_inner : ∀ x : EuclideanSpace ℝ (Fin n), ⟪a, x⟫_ℝ = x i := fun x ↦ by
    simp [a, PiLp.inner_apply]
  have hφ_eq : ∀ x : EuclideanSpace ℝ (Fin n), φ x = x i / ‖x‖ := fun x ↦ by
    dsimp only [φ]; rw [ha_inner x, Real.rpow_neg_one, div_eq_mul_inv]
  have hY_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i / ‖x‖) • c) = fun x ↦ L (φ x) := by
    ext x; dsimp only [L]; rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      hφ_eq x]
  have hφ_cd : ContDiffOn ℝ ∞ φ {0}ᶜ := fun x hx ↦
    ((toDual ℝ (EuclideanSpace ℝ (Fin n)) a).contDiff.contDiffAt.mul
      ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx))).contDiffWithinAt
  have hY_cd : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i / ‖x‖) • c) {0}ᶜ := by
    rw [hY_eq]; exact L.contDiff.comp_contDiffOn hφ_cd
  have hhom : ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ((r • x) i / ‖r • x‖) • c = (x i / ‖x‖) • c := fun r hr x _ ↦ by
    congr 1
    rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le,
      mul_div_mul_left _ _ hr.ne']
  refine ⟨hY_cd, hhom, fun x hx ↦ ?_⟩
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx
  have hrd : radialDeriv (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i / ‖y‖) • c) = 0 :=
    radialDeriv_eq_zero_of_homogeneous_zero hY_cd hhom
  have hrl : radialLaplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i / ‖y‖) • c) x = 0 := by
    rw [radialLaplacian_apply, hrd, radialDeriv_zero]; simp
  have hY_at2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i / ‖y‖) • c) x :=
    ((hY_cd x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  have hφ_at2 : ContDiffAt ℝ 2 φ x :=
    ((hφ_cd x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  have hdec := laplacian_eq_radialLaplacian_add_inv_norm_sq_sphereLaplaceBeltrami_of_ne_zero
    hY_at2 hx
  rw [hrl, zero_add] at hdec
  have hlapY : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i / ‖y‖) • c) x = L (Δ φ x) := by
    have hclm := hφ_at2.laplacian_CLM_comp_left (l := L)
    dsimp only [Function.comp_def] at hclm
    rw [hY_eq, hclm]
  have hlapφ := TauCeti.laplacian_inner_mul_norm_rpow_of_ne a (-1 : ℝ) hx
  change Δ φ x = _ at hlapφ
  rw [finrank_euclideanSpace_fin, ha_inner x] at hlapφ
  have hbel : sphereLaplaceBeltrami (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i / ‖y‖) • c) x =
      (‖x‖ ^ 2) • L (Δ φ x) := by
    rw [← hlapY, hdec, smul_smul, mul_inv_cancel₀ hnx2, one_smul]
  rw [hbel, hlapφ]
  dsimp only [L]
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul, ← neg_smul,
    smul_smul]
  congr 1
  have hexp3 : (-1 - 2 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
  have hrpow3 : ‖x‖ ^ (-1 - 2 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
    rw [hexp3, Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  rw [hrpow3]
  field_simp [hnx]
  ring

private theorem sphericalMode_fun_eq_smul {n : ℕ}
    (Y : EuclideanSpace ℝ (Fin n) → 𝕜) (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    (if x = 0 then (0 : 𝕜) else (g : ℝ → ℝ) ‖x‖ • Y x) = (g : ℝ → ℝ) ‖x‖ • Y x := by
  split_ifs with hx
  · subst hx
    have hg0 : (g : ℝ → ℝ) 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (0 : ℝ) (g.tsupport_subset hm)
    rw [norm_zero, hg0, zero_smul]
  · rfl

/-- Bundled smooth test function $x \mapsto g(\|x\|)\,Y(x)$ on $\mathbb{R}^n \setminus \{0\}$
constructed from a spherical eigenmode $Y$ and a radial test function $g$ on $(0, \infty)$. -/
noncomputable def sphericalModeTestFun {n : ℕ} {eig : ℝ} {Y : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hY : IsSphericalEigenmode eig Y) (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    𝓓(puncturedSpace n, 𝕜) where
  toFun x := if x = 0 then 0 else (g : ℝ → ℝ) ‖x‖ • Y x
  contDiff' := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        if x = 0 then (0 : 𝕜) else (g : ℝ → ℝ) ‖x‖ • Y x) =
        fun x ↦ (g : ℝ → ℝ) ‖x‖ • Y x := funext (sphericalMode_fun_eq_smul Y g)
    rw [heq]
    have hgr : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (g : ℝ → ℝ) ‖x‖) :=
      contDiff_comp_norm_of_tsupport_subset_Ioi g.contDiff g.tsupport_subset
    have hgts : tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ (g : ℝ → ℝ) ‖x‖) ⊆ {0}ᶜ :=
      tsupport_comp_norm_subset_compl_zero g.tsupport_subset
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉
          tsupport (fun y : EuclideanSpace ℝ (Fin n) ↦ (g : ℝ → ℝ) ‖y‖) :=
        fun hm ↦ hgts hm rfl
      refine (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with y hy
      dsimp only [Pi.zero_apply] at hy
      simp [hy]
    · exact hgr.contDiffAt.fun_smul ((hY.1 x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx))
  hasCompactSupport' := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        if x = 0 then (0 : 𝕜) else (g : ℝ → ℝ) ‖x‖ • Y x) =
        fun x ↦ (g : ℝ → ℝ) ‖x‖ • Y x := funext (sphericalMode_fun_eq_smul Y g)
    rw [heq]
    exact (hasCompactSupport_comp_norm_of_tsupport_subset_Ioi g.hasCompactSupport
      g.tsupport_subset).mono fun _ hx h0 ↦ hx (by simp [h0])
  tsupport_subset' := by
    rw [coe_puncturedSpace, funext (sphericalMode_fun_eq_smul Y g)]
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans
      (tsupport_comp_norm_subset_compl_zero g.tsupport_subset)
    rw [Function.mem_support] at hx
    exact subset_tsupport (fun y : EuclideanSpace ℝ (Fin n) ↦ (g : ℝ → ℝ) ‖y‖)
      fun h0 ↦ hx (by dsimp only at h0; simp [h0])

/-- Definitional unfolding of the underlying map of `sphericalModeTestFun`. -/
theorem sphericalModeTestFun_def {n : ℕ} {eig : ℝ} {Y : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hY : IsSphericalEigenmode eig Y) (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜) =
      fun x ↦ if x = 0 then 0 else (g : ℝ → ℝ) ‖x‖ • Y x := rfl

@[simp, grind =] theorem sphericalModeTestFun_apply {n : ℕ} {eig : ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hY : IsSphericalEigenmode eig Y) (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    sphericalModeTestFun hY g x = if x = 0 then 0 else (g : ℝ → ℝ) ‖x‖ • Y x := rfl

/-- Pointwise evaluation `sphericalModeTestFun hY g x = g ‖x‖ • Y x` across all $x \in
\mathbb{R}^n$, including $x = 0$. -/
theorem sphericalModeTestFun_eq_smul {n : ℕ} {eig : ℝ} {Y : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hY : IsSphericalEigenmode eig Y) (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    sphericalModeTestFun hY g x = (g : ℝ → ℝ) ‖x‖ • Y x :=
  sphericalMode_fun_eq_smul Y g x

private theorem sphericalDeriv_comp_norm_smul {n : ℕ} (j : Fin n) {ψ : ℝ → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → 𝕜} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ ‖x‖) (hH : DifferentiableAt ℝ H x) :
    sphericalDeriv j (fun y ↦ ψ ‖y‖ • H y) x = ψ ‖x‖ • sphericalDeriv j H x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hΦ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ ‖y‖)
      (deriv ψ ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hψ.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  have hprod := hΦ.fun_smul hH.hasFDerivAt
  rw [sphericalDeriv_apply, radialDeriv_apply, sphericalDeriv_apply, radialDeriv_apply,
    hprod.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  have hxj : ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by simp [PiLp.inner_apply]
  rw [hxj, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
  have hc1 : x j / ‖x‖ * ‖x‖⁻¹ * ψ ‖x‖ = ψ ‖x‖ * (x j / ‖x‖) * ‖x‖⁻¹ := by ring
  have hc2 : x j / ‖x‖ * ‖x‖⁻¹ * (deriv ψ ‖x‖ * (‖x‖⁻¹ * ‖x‖ ^ 2)) =
      deriv ψ ‖x‖ * (‖x‖⁻¹ * x j) := by field_simp [hnx]
  rw [hc1, hc2, smul_smul]; abel

private theorem differentiableAt_sphericalDeriv_of_contDiffOn {n : ℕ} (j : Fin n)
    {Y : EuclideanSpace ℝ (Fin n) → 𝕜} (hY : ContDiffOn ℝ ∞ Y {0}ᶜ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (sphericalDeriv j Y) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hY2 : ContDiffAt ℝ 2 Y x :=
    ((hY x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  have hdf1 : ContDiffAt ℝ 1 (fderiv ℝ Y) x := hY2.fderiv_right (m := 1) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ Y y (EuclideanSpace.single j 1)) x :=
    hdf1.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ Y y y) x := hdf1.clm_apply contDiffAt_id
  have hnorm_inv : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹) x :=
    ((contDiffAt_norm ℝ hx).of_le le_top).inv hnx
  have hcoord : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) =
        ⇑(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) := by ext y; simp [PiLp.inner_apply]
    rw [heq]; exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffAt
  have hdiv : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y j / ‖y‖) x := by
    simpa only [div_eq_mul_inv] using hcoord.mul hnorm_inv
  rw [sphericalDeriv_def, radialDeriv_def]
  exact (h1.sub (hdiv.fun_smul (hnorm_inv.fun_smul h2))).differentiableAt one_ne_zero

private theorem sphericalLaplacian_sphericalModeTestFun {n : ℕ} {eig : ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → 𝕜} (hY : IsSphericalEigenmode eig Y)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalLaplacian (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜) x =
      (-eig) • ((‖x‖ ^ 2)⁻¹ • sphericalModeTestFun hY g x) := by
  have hF_eq : (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜) =
      fun y ↦ (g : ℝ → ℝ) ‖y‖ • Y y := funext (sphericalModeTestFun_eq_smul hY g)
  have hg_diff : Differentiable ℝ (g : ℝ → ℝ) :=
    (g.contDiff.of_le (by simp) : ContDiff ℝ 1 (g : ℝ → ℝ)).differentiable one_ne_zero
  rcases eq_or_ne x 0 with rfl | hx
  · have hnot : (0 : EuclideanSpace ℝ (Fin n)) ∉
        tsupport (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜) :=
      fun hm ↦ testFunction_tsupport_compl_zero (sphericalModeTestFun hY g) hm rfl
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_sphericalLaplacian_subset _ hm)]
    simp
  · have hlj1 : ∀ j : Fin n,
        sphericalDeriv j (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜) =
          fun y ↦ (g : ℝ → ℝ) ‖y‖ • sphericalDeriv j Y y := by
      intro j; ext y
      rcases eq_or_ne y 0 with rfl | hy
      · have hnot : (0 : EuclideanSpace ℝ (Fin n)) ∉
            tsupport (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜) :=
          fun hm ↦ testFunction_tsupport_compl_zero (sphericalModeTestFun hY g) hm rfl
        have hg0 : (g : ℝ → ℝ) 0 = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (0 : ℝ) (g.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦
          hnot (tsupport_sphericalDeriv_subset j _ hm), norm_zero, hg0, zero_smul]
      · rw [hF_eq]
        exact sphericalDeriv_comp_norm_smul j hy (hg_diff ‖y‖)
          (((hY.1 y hy).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp))
    have hlj2 : ∀ j : Fin n,
        sphericalDeriv j
          (sphericalDeriv j (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜)) x =
          (g : ℝ → ℝ) ‖x‖ • sphericalDeriv j (sphericalDeriv j Y) x := fun j ↦ by
      rw [hlj1 j]
      exact sphericalDeriv_comp_norm_smul j hx (hg_diff ‖x‖)
        (differentiableAt_sphericalDeriv_of_contDiffOn j hY.1 hx)
    have hbel : sphereLaplaceBeltrami Y x = (-eig) • Y x := by
      rw [← neg_neg (sphereLaplaceBeltrami Y x), hY.2.2 x hx, neg_smul]
    rw [sphericalLaplacian_apply]
    simp_rw [hlj2]
    rw [← Finset.smul_sum, ← sphericalLaplacian_apply,
      sphericalLaplacian_eq_inv_norm_sq_sphereLaplaceBeltrami Y hx, hbel,
      sphericalModeTestFun_eq_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1; ring

private theorem rayProfile_sphericalModeTestFun {n : ℕ} {eig : ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → 𝕜} (hY : IsSphericalEigenmode eig Y)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    rayProfile (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜)
      (u : EuclideanSpace ℝ (Fin n)) =
      fun r ↦ (g : ℝ → ℝ) r • Y (u : EuclideanSpace ℝ (Fin n)) := by
  ext r; rcases lt_or_ge 0 r with hr | hr
  · have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
    rw [rayProfile_of_pos _ _ hr, sphericalModeTestFun_eq_smul, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le, hY.2.1 r hr _ hu_ne]
  · have hgr0 : (g : ℝ → ℝ) r = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ not_lt_of_ge hr (g.tsupport_subset hm)
    rw [rayProfile_of_nonpos _ _ hr, hgr0, zero_smul]

private theorem radialLaplacian_sphericalModeTestFun_smul_sphere {n : ℕ} {eig : ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → 𝕜} (hY : IsSphericalEigenmode eig Y)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : 0 < r) :
    radialLaplacian (sphericalModeTestFun hY g : EuclideanSpace ℝ (Fin n) → 𝕜)
        (r • (u : EuclideanSpace ℝ (Fin n))) =
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ) r) •
        Y (u : EuclideanSpace ℝ (Fin n)) := by
  rw [radialLaplacian_smul_sphere (testFunction_contDiff 2 (sphericalModeTestFun hY g)) u hr,
    rayProfile_sphericalModeTestFun hY g u]
  let L : ℝ →L[ℝ] 𝕜 := (ContinuousLinearMap.id ℝ ℝ).smulRight (Y (u : EuclideanSpace ℝ (Fin n)))
  have hg2 : ContDiff ℝ 2 (g : ℝ → ℝ) := g.contDiff.of_le (by simp)
  have hdg1 : ContDiff ℝ 1 (deriv (g : ℝ → ℝ)) := (contDiff_succ_iff_deriv (n := 1)).mp hg2 |>.2.2
  have hd1 : deriv (fun s : ℝ ↦ L ((g : ℝ → ℝ) s)) = fun s ↦ L (deriv (g : ℝ → ℝ) s) :=
    funext fun s ↦ (L.hasFDerivAt.comp_hasDerivAt s
      ((hg2.of_le one_le_two).differentiable one_ne_zero s).hasDerivAt).deriv
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ L ((g : ℝ → ℝ) s)) r =
      L (iteratedDeriv 2 (g : ℝ → ℝ) r) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, iteratedDeriv_succ, iteratedDeriv_one]
    exact (L.hasFDerivAt.comp_hasDerivAt r (hdg1.differentiable one_ne_zero r).hasDerivAt).deriv
  change MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (fun s ↦ L ((g : ℝ → ℝ) s)) r =
    L (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ) r)
  rw [MeasureTheory.weightedRadialLaplacian_apply, MeasureTheory.weightedRadialLaplacian_apply,
    hd2, hd1, map_add, map_smul]

/-- Exact spherical-eigenmode separation identity for $\mathrm{Re}\langle \Delta_r f,
\Delta_s f\rangle$ in dimension $n \ge 1$: for any spherical eigenmode $Y$ with eigenvalue $\lambda$
and any radial test function $g$ on $(0, \infty)$, the $L^2(\mathbb{R}^n)$ radial-spherical pairing
factors into $-\lambda$, the sphere $L^2(\mathbb{S}^{n-1})$ norm square of $Y$, and the half-line
pairing $\mathrm{Re}\langle \mathfrak{L}_{n-1} g, r^{-2} g\rangle_{L_{n-1}^2}$. -/
theorem re_inner_radialLaplacian_sphericalLaplacian_sphericalModeTestFun {n : ℕ} (hn : 1 ≤ n)
    {eig : ℝ} {Y : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hY : IsSphericalEigenmode eig Y) (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    RCLike.re ⟪radialLaplacianToL2 (sphericalModeTestFun hY g),
        sphericalLaplacianToL2 (sphericalModeTestFun hY g)⟫_𝕜 =
      -eig *
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖Y u‖ ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
        RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ))
          (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  set F := sphericalModeTestFun hY g
  have hmr := memLp_two_radialLaplacian (testFunction_contDiff 2 F) F.hasCompactSupport
    (testFunction_tsupport_compl_zero F)
  have hms := memLp_two_sphericalLaplacian (testFunction_contDiff 2 F) F.hasCompactSupport
    (testFunction_tsupport_compl_zero F)
  have hint_k : Integrable (fun x ↦ ⟪radialLaplacian (F : EuclideanSpace ℝ (Fin n) → 𝕜) x,
      sphericalLaplacian (F : EuclideanSpace ℝ (Fin n) → 𝕜) x⟫_𝕜) := by
    refine (L2.integrable_inner (𝕜 := 𝕜) (radialLaplacianToL2 F)
      (sphericalLaplacianToL2 F)).congr ?_
    filter_upwards [hmr.coeFn_toLp, hms.coeFn_toLp] with x hr hs
    rw [radialLaplacianToL2_def, sphericalLaplacianToL2_def]
    exact congrArg₂ (inner 𝕜) hr hs
  have hint_re : Integrable (fun x ↦ RCLike.re
      ⟪radialLaplacian (F : EuclideanSpace ℝ (Fin n) → 𝕜) x,
        sphericalLaplacian (F : EuclideanSpace ℝ (Fin n) → 𝕜) x⟫_𝕜) :=
    RCLike.reCLM.integrable_comp hint_k
  rw [inner_radialLaplacianToL2_sphericalLaplacianToL2]
  have hre_comm := RCLike.reCLM.integral_comp_comm hint_k
  dsimp only [Function.comp_def, RCLike.reCLM_apply] at hre_comm
  rw [← hre_comm, TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_re]
  set I_r : ℝ := RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
    (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ))
    (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r))
  have hI_r : I_r = ∫ r in Ioi (0 : ℝ),
      r ^ ((n : ℝ) - 1) *
        (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ) r *
          ((r ^ 2)⁻¹ * (g : ℝ → ℝ) r)) := by
    dsimp only [I_r]; rw [RCLike.re_to_real, MeasureTheory.weightedHalfLineInner_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by simp [smul_eq_mul]
  have hslice : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ r in Ioi (0 : ℝ),
        r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
          RCLike.re ⟪radialLaplacian (F : EuclideanSpace ℝ (Fin n) → 𝕜)
              (r • (u : EuclideanSpace ℝ (Fin n))),
            sphericalLaplacian (F : EuclideanSpace ℝ (Fin n) → 𝕜)
              (r • (u : EuclideanSpace ℝ (Fin n)))⟫_𝕜) =
        (-eig * I_r) * ‖Y u‖ ^ 2 := fun u ↦ by
    have hcongr : EqOn
        (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
          RCLike.re ⟪radialLaplacian (F : EuclideanSpace ℝ (Fin n) → 𝕜)
              (r • (u : EuclideanSpace ℝ (Fin n))),
            sphericalLaplacian (F : EuclideanSpace ℝ (Fin n) → 𝕜)
              (r • (u : EuclideanSpace ℝ (Fin n)))⟫_𝕜)
        (fun r : ℝ ↦ (-eig * ‖Y u‖ ^ 2) *
          (r ^ ((n : ℝ) - 1) *
            (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ) r *
              ((r ^ 2)⁻¹ * (g : ℝ → ℝ) r))))
        (Ioi (0 : ℝ)) := fun r hr ↦ by
      have hr0 : 0 < r := hr
      have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
      dsimp only
      rw [rpow_finrank_sub_one hn r, radialLaplacian_sphericalModeTestFun_smul_sphere hY g u hr0,
        sphericalLaplacian_sphericalModeTestFun hY g (r • (u : EuclideanSpace ℝ (Fin n))),
        sphericalModeTestFun_eq_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr0.le, hY.2.1 r hr0 _ hu_ne, smul_smul, smul_smul]
      set A := MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ) r
      set B := -eig * (r ^ 2)⁻¹ * (g : ℝ → ℝ) r
      have hinner : RCLike.re ⟪A • Y u, B • Y u⟫_𝕜 = A * B * ‖Y u‖ ^ 2 := by
        rw [RCLike.real_smul_eq_coe_mul A, RCLike.real_smul_eq_coe_mul B,
          ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
          RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), ← RCLike.ofReal_pow,
          ← mul_assoc, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      rw [hinner, smul_eq_mul]; dsimp only [A, B]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← hI_r]; ring
  simp_rw [hslice]; rw [integral_const_mul]; ring

/-- Direct spherical-eigenmode cross-term non-negativity for $n \ge 4$ and $\lambda \ge 0$, proved
from the two one-dimensional radial dissipativity inequalities
`re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq_testFunction_nonpos` and
`re_weightedHalfLineInner_inv_deriv_inv_sq_testFunction_nonpos`. -/
theorem re_inner_radialLaplacian_sphericalLaplacian_sphericalModeTestFun_nonneg {n : ℕ}
    (hn : 4 ≤ n) {eig : ℝ} (heig : 0 ≤ eig) {Y : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hY : IsSphericalEigenmode eig Y) (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    0 ≤ RCLike.re ⟪radialLaplacianToL2 (sphericalModeTestFun hY g),
        sphericalLaplacianToL2 (sphericalModeTestFun hY g)⟫_𝕜 := by
  rw [re_inner_radialLaplacian_sphericalLaplacian_sphericalModeTestFun (by omega) hY g]
  obtain ⟨a, b, ha, _, hzero⟩ :=
    MeasureTheory.exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi
      g.hasCompactSupport g.tsupport_subset
  have hg2 : ContDiff ℝ 2 (g : ℝ → ℝ) := g.contDiff.of_le (by simp)
  have hdg1 : ContDiff ℝ 1 (deriv (g : ℝ → ℝ)) := (contDiff_succ_iff_deriv (n := 1)).mp hg2 |>.2.2
  have hc_rpow : ContinuousOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1)) (Icc a b) :=
    ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc a b) ↦
      Or.inl (lt_of_lt_of_le ha hr.1).ne'
  have hc_v : ContinuousOn (fun r : ℝ ↦ (r ^ 2)⁻¹ * (g : ℝ → ℝ) r) (Icc a b) :=
    ((continuousOn_id.pow 2).inv₀ fun r (hr : r ∈ Icc a b) ↦
      pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne').mul hg2.continuous.continuousOn
  have hc_L : ContinuousOn
      (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) (g : ℝ → ℝ)) (Icc a b) := by
    rw [MeasureTheory.weightedRadialLaplacian_def]
    exact (hg2.continuous_iteratedDeriv 2 le_rfl).continuousOn.add
      ((continuousOn_const.div continuousOn_id fun r (hr : r ∈ Icc a b) ↦
        (lt_of_lt_of_le ha hr.1).ne').smul hdg1.continuous.continuousOn)
  have hc_dg : ContinuousOn (fun r : ℝ ↦ r⁻¹ * deriv (g : ℝ → ℝ) r) (Icc a b) :=
    (continuousOn_id.inv₀ fun r (hr : r ∈ Icc a b) ↦
      (lt_of_lt_of_le ha hr.1).ne').mul hdg1.continuous.continuousOn
  have hi1 : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) (g : ℝ → ℝ) r *
        ((r ^ 2)⁻¹ * (g : ℝ → ℝ) r))) (Ioi (0 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo
      (hc_rpow.mul (hc_L.mul hc_v)) fun r hr ↦ by simp [(hzero r hr).eq_of_nhds]
  have hi2 : IntegrableOn (fun r : ℝ ↦ 2 * (r ^ ((n : ℝ) - 1) *
      ((r⁻¹ * deriv (g : ℝ → ℝ) r) * ((r ^ 2)⁻¹ * (g : ℝ → ℝ) r)))) (Ioi (0 : ℝ)) :=
    (MeasureTheory.integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo
      (hc_rpow.mul (hc_dg.mul hc_v)) fun r hr ↦ by simp [(hzero r hr).eq_of_nhds]).const_mul 2
  have hsplit : RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
        (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ))
        (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)) =
      RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
        (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) (g : ℝ → ℝ))
        (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)) +
      2 * RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
        (fun r ↦ r⁻¹ • deriv (g : ℝ → ℝ) r) (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)) := by
    simp only [RCLike.re_to_real, MeasureTheory.weightedHalfLineInner_def, RCLike.conj_to_real,
      smul_eq_mul]
    rw [← integral_const_mul, ← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hdec := weightedRadialLaplacian_sub_one_eq_shifted_add n (g : ℝ → ℝ) r
    simp only [smul_eq_mul] at hdec
    rw [hdec]; ring
  have hle1 := re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq_testFunction_nonpos n g
  have hle2 := re_weightedHalfLineInner_inv_deriv_inv_sq_testFunction_nonpos hn g
  have hI_nonpos : RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℝ))
      (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)) ≤ 0 := by linarith
  have hS_nonneg : 0 ≤ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖Y u‖ ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr heig) hS_nonneg) hI_nonpos

end SphericalEigenmodes

/-! ### Machihara--Ozawa--Wadade / Bez--Machihara--Ozawa equality -/

section MachiharaOzawaWadadeEquality

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem sphericalDeriv_rellichStar_of_ne_zero {n : ℕ} (j : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f) (ht : tsupport f ⊆ {0}ᶜ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sphericalDeriv j (rellichStar f) x =
      sphericalDeriv j (radialDeriv f) x +
        (((n : ℝ) - 4) / (2 * ‖x‖)) • sphericalDeriv j f x := by
  have hf21 : ContDiff ℝ (2 + 1) f := by convert hf using 1; norm_num
  have hd_rd : DifferentiableAt ℝ (radialDeriv f) x :=
    (contDiff_radialDeriv hf21 ht).differentiable (by simp) x
  have hd_inv : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 1)⁻¹ • f y) x :=
    (contDiff_inv_norm_pow_smul 1 hf ht).differentiable (by simp) x
  let c : ℝ := ((n : ℝ) - 4) / 2
  have hd_c : DifferentiableAt ℝ (fun y ↦ c • ((‖y‖ ^ 1)⁻¹ • f y)) x :=
    ((hasFDerivAt_const c x).fun_smul hd_inv.hasFDerivAt).differentiableAt
  have hstar_eq : rellichStar f =
      fun y ↦ radialDeriv f y + c • ((‖y‖ ^ 1)⁻¹ • f y) := by
    ext y; rw [rellichStar_apply, pow_one, smul_smul]; congr 1
    dsimp only [c]; rw [← div_eq_mul_inv, div_div]
  have hlin : sphericalDeriv j (rellichStar f) x =
      sphericalDeriv j (radialDeriv f) x +
        c • sphericalDeriv j (fun y ↦ (‖y‖ ^ 1)⁻¹ • f y) x := by
    rw [hstar_eq, sphericalDeriv_apply, radialDeriv_apply, sphericalDeriv_apply, radialDeriv_apply,
      sphericalDeriv_apply, radialDeriv_apply,
      (hd_rd.hasFDerivAt.fun_add hd_c.hasFDerivAt).fderiv,
      ((hasFDerivAt_const c x).fun_smul hd_inv.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      _root_.zero_apply, zero_smul, add_zero, smul_add]
    rw [smul_comm (‖x‖⁻¹) c, smul_comm (x j / ‖x‖) c, smul_sub]; abel
  rw [hlin, sphericalDeriv_inv_norm_pow_smul j 1 hx
    ((hf.of_le (by norm_num) : ContDiff ℝ 1 f).differentiable one_ne_zero x),
    pow_one, smul_smul]
  congr 1; dsimp only [c]; rw [← div_eq_mul_inv, div_div]

/-- Exact cross-term identity for $2\,\mathrm{Re}\int_{\mathbb{R}^n}\langle \Delta_r f,
\Delta_s f\rangle$ in dimension $n \ge 1$: for every $C^3$ compactly supported map $f$ supported in
$\mathbb{R}^n \setminus \{0\}$,
$2\,\mathrm{Re}\int \langle \Delta_r f, \Delta_s f\rangle =
2\mathbf{R}_n \sum_{j=1}^n \int \|\|x\|^{-1} L_j f\|^2 +
2\,\mathrm{Re}\int \langle -\Delta_s f_*, f_*\rangle$. -/
theorem two_mul_re_integral_inner_radialLaplacian_sphericalLaplacian_eq {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    2 * RCLike.re (∫ x, ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜) =
      2 * MeasureTheory.rellichConst n *
          (∑ j : Fin n, ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j f x‖ ^ 2) +
        2 * RCLike.re (∫ x, ⟪-sphericalLaplacian (rellichStar f) x, rellichStar f x⟫_𝕜) := by
  have hf21 : ContDiff ℝ (2 + 1) f := by convert hf using 1; norm_num
  have hstar_cd : ContDiff ℝ 2 (rellichStar f) := contDiff_rellichStar hf21 ht
  have hstar_supp : HasCompactSupport (rellichStar f) := hasCompactSupport_rellichStar hsupp
  have hstar_ts : tsupport (rellichStar f) ⊆ {0}ᶜ := (tsupport_rellichStar_subset f).trans ht
  rw [re_integral_inner_radialLaplacian_sphericalLaplacian_eq hn hf hsupp ht,
    integral_inner_neg_sphericalLaplacian_self hstar_cd hstar_supp hstar_ts, RCLike.ofReal_re]
  have hper_j : ∀ j : Fin n,
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1)
            (rayProfile (fun x ↦ ‖x‖ • sphericalDeriv j f x)
              (u : EuclideanSpace ℝ (Fin n))))
          (fun r ↦ (r ^ 2)⁻¹ •
            rayProfile (fun x ↦ ‖x‖ • sphericalDeriv j f x)
              (u : EuclideanSpace ℝ (Fin n)) r))
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        -(MeasureTheory.rellichConst n * (∫ x, ‖‖x‖⁻¹ • sphericalDeriv j f x‖ ^ 2) +
          ∫ x, ‖sphericalDeriv j (rellichStar f) x‖ ^ 2) := fun j ↦ by
    let G : EuclideanSpace ℝ (Fin n) → 𝕜 := fun x ↦ ‖x‖ • sphericalDeriv j f x
    let H₁ : EuclideanSpace ℝ (Fin n) → 𝕜 := fun x ↦ ‖x‖⁻¹ • sphericalDeriv j f x
    let H₂ : EuclideanSpace ℝ (Fin n) → 𝕜 := sphericalDeriv j (rellichStar f)
    have hlj_cd : ContDiff ℝ 2 (sphericalDeriv j f) := contDiff_sphericalDeriv j hf21 ht
    have hlj_supp : HasCompactSupport (sphericalDeriv j f) :=
      hasCompactSupport_sphericalDeriv j hsupp
    have hlj_ts : tsupport (sphericalDeriv j f) ⊆ {0}ᶜ :=
      (tsupport_sphericalDeriv_subset j f).trans ht
    have hG_eq : G = fun x ↦ (‖x‖ ^ (1 : ℝ)) • sphericalDeriv j f x := by ext x; simp [G]
    have hG_cd : ContDiff ℝ 2 G := hG_eq ▸ contDiff_norm_rpow_smul 1 hlj_cd hlj_ts
    have hG_supp : HasCompactSupport G := hG_eq ▸ hasCompactSupport_norm_rpow_smul 1 hlj_supp
    have hG_ts : tsupport G ⊆ {0}ᶜ :=
      hG_eq ▸ (tsupport_norm_rpow_smul_subset 1 (sphericalDeriv j f)).trans hlj_ts
    have hH₁_eq : H₁ = fun x ↦ (‖x‖ ^ 1)⁻¹ • sphericalDeriv j f x := by ext x; simp [H₁]
    have hH₁_cont : Continuous H₁ :=
      (hH₁_eq ▸ contDiff_inv_norm_pow_smul 1 hlj_cd hlj_ts).continuous
    have hH₁_supp : HasCompactSupport H₁ := hH₁_eq ▸ hasCompactSupport_inv_norm_pow_smul 1 hlj_supp
    have hstar_11 : ContDiff ℝ (1 + 1) (rellichStar f) := by convert hstar_cd using 1; norm_num
    have hH₂_cont : Continuous H₂ := (contDiff_sphericalDeriv j hstar_11 hstar_ts).continuous
    have hH₂_supp : HasCompactSupport H₂ := hasCompactSupport_sphericalDeriv j hstar_supp
    have hpt_u : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1)
            (rayProfile G (u : EuclideanSpace ℝ (Fin n))))
          (fun r ↦ (r ^ 2)⁻¹ • rayProfile G (u : EuclideanSpace ℝ (Fin n)) r)) =
          -(MeasureTheory.rellichConst n *
              MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
                (rayProfile H₁ (u : EuclideanSpace ℝ (Fin n))) ^ 2 +
            MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
              (rayProfile H₂ (u : EuclideanSpace ℝ (Fin n))) ^ 2) := fun u ↦ by
      rw [re_weightedHalfLineInner_radialLaplacian_inv_sq_eq_rellichConst n
        (contDiff_rayProfile hG_cd hG_ts u)
        (hasCompactSupport_rayProfile hG_supp u)
        (tsupport_rayProfile_subset_Ioi hG_ts u)]
      have hexp4 : (n : ℝ) - 5 = ((n : ℝ) - 1) - ((4 : ℕ) : ℝ) := by push_cast; ring
      have hn1 : MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5)
            (rayProfile G (u : EuclideanSpace ℝ (Fin n))) ^ 2 =
          MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
            (rayProfile H₁ (u : EuclideanSpace ℝ (Fin n))) ^ 2 := by
        rw [MeasureTheory.weightedHalfLineNorm_sq, MeasureTheory.weightedHalfLineNorm_sq]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hr0 : 0 < r := hr
        rw [rayProfile_of_pos G _ hr0, rayProfile_of_pos H₁ _ hr0]
        dsimp only [G, H₁]
        rw [norm_smul, norm_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hr0.le,
          Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), mul_pow, mul_pow, inv_pow, hexp4,
          Real.rpow_sub hr0 ((n : ℝ) - 1) (4 : ℕ), Real.rpow_natCast]
        field_simp [hr0.ne']
      have hexp2 : (n : ℝ) - 3 = ((n : ℝ) - 1) - ((2 : ℕ) : ℝ) := by push_cast; ring
      have hn2 : MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3)
            (fun r ↦ deriv (rayProfile G (u : EuclideanSpace ℝ (Fin n))) r +
              (((n : ℝ) - 4) / (2 * r)) •
                rayProfile G (u : EuclideanSpace ℝ (Fin n)) r) ^ 2 =
          MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
            (rayProfile H₂ (u : EuclideanSpace ℝ (Fin n))) ^ 2 := by
        rw [MeasureTheory.weightedHalfLineNorm_sq, MeasureTheory.weightedHalfLineNorm_sq]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hr0 : 0 < r := hr
        have hru_norm : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
        have hru_ne : r • (u : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [hru_norm]; exact hr0.ne')
        have hray_star : deriv (rayProfile G (u : EuclideanSpace ℝ (Fin n))) r +
            (((n : ℝ) - 4) / (2 * r)) • rayProfile G (u : EuclideanSpace ℝ (Fin n)) r =
            r • H₂ (r • (u : EuclideanSpace ℝ (Fin n))) := by
          rw [← radialDeriv_smul_sphere (hG_cd.of_le one_le_two) u hr0, rayProfile_of_pos G _ hr0]
          dsimp only [G, H₂]
          rw [← norm_smul_sphericalDeriv_radialDeriv j (hf.of_le (by norm_num)),
            sphericalDeriv_rellichStar_of_ne_zero j hf ht hru_ne, hru_norm, smul_add,
            smul_comm (((n : ℝ) - 4) / (2 * r)) r]
        rw [hray_star, rayProfile_of_pos H₂ _ hr0, norm_smul, Real.norm_of_nonneg hr0.le, mul_pow,
          hexp2, Real.rpow_sub hr0 ((n : ℝ) - 1) (2 : ℕ), Real.rpow_natCast]
        field_simp [hr0.ne']
      rw [hn1, hn2]
    have hG_def : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ • sphericalDeriv j f x) = G := rfl
    simp_rw [hG_def, hpt_u]
    have hi_H₁ := integrable_toSphere_weightedHalfLineNorm_sq hn hH₁_cont hH₁_supp
    have hi_H₂ := integrable_toSphere_weightedHalfLineNorm_sq hn hH₂_cont hH₂_supp
    rw [integral_neg, integral_add (hi_H₁.const_mul _) hi_H₂, integral_const_mul,
      ← integral_norm_sq_eq_integral_toSphere_weightedHalfLineNorm hn hH₁_cont hH₁_supp,
      ← integral_norm_sq_eq_integral_toSphere_weightedHalfLineNorm hn hH₂_cont hH₂_supp]
  simp_rw [hper_j]
  rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Machihara--Ozawa--Wadade / Bez--Machihara--Ozawa norm-square equality in dimension $n \ge 1$
for unbundled $C^3$ compactly supported functions vanishing near the origin. -/
theorem machiharaOzawaWadade_equality {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    ∫ x, ‖Δ f x‖ ^ 2 =
      (∫ x, ‖radialLaplacian f x‖ ^ 2) + (∫ x, ‖sphericalLaplacian f x‖ ^ 2) +
        2 * MeasureTheory.rellichConst n *
          (∑ j : Fin n, ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j f x‖ ^ 2) +
        2 * RCLike.re (∫ x, ⟪-sphericalLaplacian (rellichStar f) x, rellichStar f x⟫_𝕜) := by
  rw [integral_norm_laplacian_sq_eq (hf.of_le (by norm_num)) hsupp ht,
    two_mul_re_integral_inner_radialLaplacian_sphericalLaplacian_eq hn hf hsupp ht]
  ring

/-- Real integral form of the Machihara--Ozawa--Wadade / Bez--Machihara--Ozawa equality in
dimension $n \ge 2$ on bundled smooth test functions in $\mathbb{R}^n \setminus \{0\}$. -/
theorem machiharaOzawaWadade_equality_testFunction {n : ℕ} (hn : 2 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    ∫ x, ‖Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 =
      (∫ x, ‖radialLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2) +
        (∫ x, ‖sphericalLaplacian (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2) +
        2 * MeasureTheory.rellichConst n *
          (∑ j : Fin n,
            ∫ x, ‖‖x‖⁻¹ • sphericalDeriv j (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2) +
        2 * RCLike.re
          (∫ x, ⟪-sphericalLaplacian (rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜)) x,
            rellichStar (f : EuclideanSpace ℝ (Fin n) → 𝕜) x⟫_𝕜) :=
  machiharaOzawaWadade_equality (by omega) (testFunction_contDiff 3 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)

/-- Real $L^2(\mathbb{R}^n)$ norm-square form of the Machihara--Ozawa--Wadade /
Bez--Machihara--Ozawa equality in dimension $n \ge 2$ on bundled smooth test functions. -/
theorem machiharaOzawaWadade_equality_L2_real {n : ℕ} (hn : 2 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    ‖laplacianToL2 f‖ ^ 2 =
      ‖radialLaplacianToL2 f‖ ^ 2 + ‖sphericalLaplacianToL2 f‖ ^ 2 +
        2 * MeasureTheory.rellichConst n *
          (∑ j : Fin n, ‖sphericalDerivDivNormToL2 j f‖ ^ 2) +
        2 * RCLike.re ⟪negSphericalLaplacianRellichStarToL2 f, rellichStarToL2 f⟫_𝕜 := by
  rw [norm_laplacianToL2_sq, norm_radialLaplacianToL2_sq, norm_sphericalLaplacianToL2_sq,
    inner_negSphericalLaplacianRellichStarToL2_rellichStarToL2]
  simp_rw [norm_sphericalDerivDivNormToL2_sq]
  exact machiharaOzawaWadade_equality_testFunction hn f

/-- Exact $\mathbb{K}$-valued $L^2(\mathbb{R}^n)$ form of the Machihara--Ozawa--Wadade /
Bez--Machihara--Ozawa equality in dimension $n \ge 2$ without taking the real part on
$\langle -\Delta_s f_*, f_*\rangle$. -/
theorem machiharaOzawaWadade_equality_L2 {n : ℕ} (hn : 2 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    ((‖laplacianToL2 f‖ ^ 2 : ℝ) : 𝕜) =
      ((‖radialLaplacianToL2 f‖ ^ 2 : ℝ) : 𝕜) +
        ((‖sphericalLaplacianToL2 f‖ ^ 2 : ℝ) : 𝕜) +
        ((2 * MeasureTheory.rellichConst n *
          ∑ j : Fin n, ‖sphericalDerivDivNormToL2 j f‖ ^ 2 : ℝ) : 𝕜) +
        (2 : 𝕜) * ⟪negSphericalLaplacianRellichStarToL2 f, rellichStarToL2 f⟫_𝕜 := by
  have hf21 : ContDiff ℝ (2 + 1) (f : EuclideanSpace ℝ (Fin n) → 𝕜) := by
    convert testFunction_contDiff 3 f using 1; norm_num
  have hreal := congrArg (RCLike.ofReal : ℝ → 𝕜) (machiharaOzawaWadade_equality_L2_real hn f)
  have hself : ⟪negSphericalLaplacianRellichStarToL2 f, rellichStarToL2 f⟫_𝕜 =
      ((RCLike.re ⟪negSphericalLaplacianRellichStarToL2 f, rellichStarToL2 f⟫_𝕜 : ℝ) : 𝕜) := by
    rw [inner_negSphericalLaplacianRellichStarToL2_rellichStarToL2,
      integral_inner_neg_sphericalLaplacian_self
        (contDiff_rellichStar hf21 (testFunction_tsupport_compl_zero f))
        (hasCompactSupport_rellichStar f.hasCompactSupport)
        ((tsupport_rellichStar_subset _).trans (testFunction_tsupport_compl_zero f)),
      RCLike.ofReal_re]
  rw [RCLike.ofReal_add, RCLike.ofReal_add, RCLike.ofReal_add, RCLike.ofReal_mul 2,
    RCLike.ofReal_ofNat, ← hself] at hreal
  exact hreal

end MachiharaOzawaWadadeEquality

/-! ### Euclidean radial Rellich inequality and full Rellich inequality -/

section EuclideanRellichInequality

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Radially reduced Euclidean Rellich inequality in dimension $n \ge 1$: for every $C^2$ compactly
supported map $f : \mathbb{R}^n \to \mathbb{K}$ supported away from the origin,
$\mathbf{R}_n^2 \int_{\mathbb{R}^n} \|\|x\|^{-2} f(x)\|^2 \le
\int_{\mathbb{R}^n} \|\Delta_r f(x)\|^2$. -/
theorem radial_rellich_inequality_euclidean {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MeasureTheory.rellichConst n ^ 2 * (∫ x, ‖(‖x‖ ^ 2)⁻¹ • f x‖ ^ 2) ≤
      ∫ x, ‖radialLaplacian f x‖ ^ 2 := by
  have hf0 : ContDiff ℝ 0 f := hf.of_le (by norm_num)
  have hi_lhs : Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
          (fun r ↦ (r ^ 2)⁻¹ • rayProfile f (u : EuclideanSpace ℝ (Fin n)) r) ^ 2)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    refine (integrable_toSphere_weightedHalfLineNorm_sq hn
      (contDiff_inv_norm_pow_smul 2 hf0 ht).continuous
      (hasCompactSupport_inv_norm_pow_smul 2 hsupp)).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only; congr 1
    refine MeasureTheory.weightedHalfLineNorm_congr_Ioi (𝕜 := 𝕜) fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    rw [rayProfile_of_pos _ _ hr0, rayProfile_of_pos f _ hr0, norm_smul, norm_eq_of_mem_sphere u,
      mul_one, Real.norm_of_nonneg hr0.le]
  have hi_rhs : Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1)
            (rayProfile f (u : EuclideanSpace ℝ (Fin n)))) ^ 2)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    refine (integrable_toSphere_weightedHalfLineNorm_sq hn
      (contDiff_radialLaplacian (m := 0) (by simpa using hf) ht).continuous
      (hasCompactSupport_radialLaplacian hsupp)).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only; congr 1
    exact MeasureTheory.weightedHalfLineNorm_congr_Ioi (𝕜 := 𝕜) fun r hr ↦ by
      rw [rayProfile_of_pos _ _ hr, radialLaplacian_smul_sphere hf u hr]
  rw [integral_norm_inv_norm_sq_smul_sq_eq hn hf0 hsupp ht,
    integral_norm_radialLaplacian_sq_eq hn hf hsupp ht, ← integral_const_mul]
  refine integral_mono (hi_lhs.const_mul _) hi_rhs fun u ↦ ?_
  dsimp only
  simpa only [MeasureTheory.weightedRellichConst_self_sub_one] using
    MeasureTheory.weighted_rellich_inequality_halfLine ((n : ℝ) - 1) ((n : ℝ) - 1)
      (contDiff_rayProfile hf ht u)
      (hasCompactSupport_rayProfile hsupp u)
      (tsupport_rayProfile_subset_Ioi ht u)

/-- Bundled test-function $L^2(\mathbb{R}^n)$ form of `radial_rellich_inequality_euclidean` in
dimension $n \ge 1$: $\mathbf{R}_n^2 \|f / \|\cdot\|^2\|_2^2 \le \|\Delta_r f\|_2^2$. -/
theorem radial_rellich_inequality_testFunction {n : ℕ} (hn : 1 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.rellichConst n ^ 2 * ‖invNormSqToL2 f‖ ^ 2 ≤ ‖radialLaplacianToL2 f‖ ^ 2 := by
  rw [norm_invNormSqToL2_sq, norm_radialLaplacianToL2_sq]
  exact radial_rellich_inequality_euclidean hn (testFunction_contDiff 2 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)

/-- Euclidean Rellich inequality in dimension $n \ge 4$: for every $C^3$ compactly supported map
$f : \mathbb{R}^n \to \mathbb{K}$ supported away from the origin,
$\mathbf{R}_n^2 \int_{\mathbb{R}^n} \|\|x\|^{-2} f(x)\|^2 \le
\int_{\mathbb{R}^n} \|\Delta f(x)\|^2$. -/
theorem rellich_inequality_euclidean {n : ℕ} (hn : 4 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MeasureTheory.rellichConst n ^ 2 * (∫ x, ‖(‖x‖ ^ 2)⁻¹ • f x‖ ^ 2) ≤
      ∫ x, ‖Δ f x‖ ^ 2 := by
  have hrad := radial_rellich_inequality_euclidean (by omega) (hf.of_le (by norm_num)) hsupp ht
  have hhilb := norm_radialLaplacian_sq_add_sphericalLaplacian_sq_le_laplacian_sq hn hf hsupp ht
  have hsph_nn : 0 ≤ ∫ x, ‖sphericalLaplacian f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Integral form of the Euclidean Rellich inequality in dimension $n \ge 4$ on bundled smooth test
functions in $\mathbb{R}^n \setminus \{0\}$. -/
theorem rellich_inequality_testFunction {n : ℕ} (hn : 4 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.rellichConst n ^ 2 *
        (∫ x, ‖(‖x‖ ^ 2)⁻¹ • (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2) ≤
      ∫ x, ‖Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜) x‖ ^ 2 :=
  rellich_inequality_euclidean hn (testFunction_contDiff 3 f) f.hasCompactSupport
    (testFunction_tsupport_compl_zero f)

/-- Hilbert-space $L^2(\mathbb{R}^n)$ form of the Euclidean Rellich inequality in dimension
$n \ge 4$ on bundled smooth test functions in $\mathbb{R}^n \setminus \{0\}$. -/
theorem rellich_inequality_L2 {n : ℕ} (hn : 4 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    MeasureTheory.rellichConst n ^ 2 * ‖invNormSqToL2 f‖ ^ 2 ≤ ‖laplacianToL2 f‖ ^ 2 := by
  rw [norm_invNormSqToL2_sq, norm_laplacianToL2_sq]
  exact rellich_inequality_testFunction hn f

/-- Extended-nonnegative $L^2$ norm (`eLpNorm`) form of the Euclidean Rellich inequality in
dimension $n \ge 4$ on bundled smooth test functions in $\mathbb{R}^n \setminus \{0\}$. -/
theorem rellich_inequality_eLpNorm {n : ℕ} (hn : 4 ≤ n)
    (f : 𝓓(puncturedSpace n, 𝕜)) :
    ENNReal.ofReal (MeasureTheory.rellichConst n ^ 2) *
        MeasureTheory.eLpNorm
          (fun x ↦ (‖x‖ ^ 2)⁻¹ • (f : EuclideanSpace ℝ (Fin n) → 𝕜) x) 2
          MeasureTheory.volume ^ 2 ≤
      MeasureTheory.eLpNorm (Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜)) 2
        MeasureTheory.volume ^ 2 := by
  rw [← ofReal_integral_norm_sq_eq_eLpNorm_sq
      (memLp_two_inv_norm_pow_smul 2 (testFunction_contDiff 0 f) f.hasCompactSupport
        (testFunction_tsupport_compl_zero f)),
    ← ofReal_integral_norm_sq_eq_eLpNorm_sq
      (memLp_two_laplacian (testFunction_contDiff 2 f) f.hasCompactSupport),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (rellich_inequality_testFunction hn f)

end EuclideanRellichInequality

/-! ### Joint non-degenerate intended-domain witness in dimension $n \ge 5$ -/

section NonVacuityWitness

/-- Joint non-degeneracy witness in dimension $n \ge 5$: there exists a complex-valued smooth
compactly supported test function $f \in C_0^\infty(\mathbb{R}^n \setminus \{0\}, \mathbb{C})$ for
which $\mathbf{R}_n^2 \|f / \|\cdot\|^2\|_2^2$, $\|\Delta_r f\|_2^2$, $\|\Delta_s f\|_2^2$, and
$\mathrm{Re}\langle \Delta_r f, \Delta_s f\rangle$ are all strictly positive, and both the
Evans--Lewis Hilbert-space inequality and the Euclidean Rellich inequality hold strictly. -/
theorem exists_nondegenerate_testFunction_rellich_witness {n : ℕ} (hn : 5 ≤ n) :
    ∃ f : 𝓓(puncturedSpace n, ℂ),
      0 < MeasureTheory.rellichConst n ^ 2 * ‖invNormSqToL2 f‖ ^ 2 ∧
      0 < ‖radialLaplacianToL2 f‖ ^ 2 ∧
      0 < ‖sphericalLaplacianToL2 f‖ ^ 2 ∧
      0 < RCLike.re ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_ℂ ∧
      ‖radialLaplacianToL2 f‖ ^ 2 + ‖sphericalLaplacianToL2 f‖ ^ 2 < ‖laplacianToL2 f‖ ^ 2 ∧
      MeasureTheory.rellichConst n ^ 2 * ‖invNormSqToL2 f‖ ^ 2 < ‖laplacianToL2 f‖ ^ 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let c₀ : ℂ := 1 + Complex.I
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [c₀] at hre
  let Y : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (x i₀ / ‖x‖) • c₀
  have hY : IsSphericalEigenmode ((n : ℝ) - 1) Y := isSphericalEigenmode_coordDivNorm i₀ c₀
  obtain ⟨g₀, hg₀_cd, hg₀_supp, hg₀_ts, hg₀_pos, _⟩ :=
    MeasureTheory.exists_contDiff_hasCompactSupport_Ioi_pos ((n : ℝ) - 5)
  let g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) := ⟨g₀, hg₀_cd, hg₀_supp, hg₀_ts⟩
  let f : 𝓓(puncturedSpace n, ℂ) := sphericalModeTestFun hY g
  refine ⟨f, ?_⟩
  have hn_cast : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR_pos : 0 < MeasureTheory.rellichConst n := by
    rw [MeasureTheory.rellichConst_def]; nlinarith
  have hex_r : ∃ r₀ : ℝ, 0 < r₀ ∧ g₀ r₀ ≠ 0 := by
    by_contra! hall
    have hzero : MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g₀ =
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) (0 : ℝ → ℝ) :=
      MeasureTheory.weightedHalfLineNorm_congr_Ioi fun r hr ↦ hall r hr
    rw [hzero, MeasureTheory.weightedHalfLineNorm_zero] at hg₀_pos
    exact lt_irrefl 0 hg₀_pos
  obtain ⟨r₀, hr₀_pos, hgr₀_ne⟩ := hex_r
  have hinv_pos : 0 < ‖invNormSqToL2 f‖ ^ 2 := by
    rw [norm_invNormSqToL2_sq]
    let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ‖(‖x‖ ^ 2)⁻¹ • (f : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ^ 2
    have hφ_cont : Continuous φ :=
      ((contDiff_inv_norm_pow_smul 2 (testFunction_contDiff 0 f)
        (testFunction_tsupport_compl_zero f)).continuous.norm.pow 2)
    have hmem := memLp_two_inv_norm_pow_smul 2 (testFunction_contDiff 0 f) f.hasCompactSupport
      (testFunction_tsupport_compl_zero f)
    have hφ_int : Integrable φ MeasureTheory.volume :=
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    let x₀ : EuclideanSpace ℝ (Fin n) := r₀ • EuclideanSpace.single i₀ (1 : ℝ)
    have hx₀_norm : ‖x₀‖ = r₀ := by
      simp [x₀, norm_smul, Real.norm_of_nonneg hr₀_pos.le]
    have hx₀_coord : x₀ i₀ = r₀ := by simp [x₀]
    have hfx₀_ne : (f : EuclideanSpace ℝ (Fin n) → ℂ) x₀ ≠ 0 := by
      rw [sphericalModeTestFun_eq_smul, hx₀_norm]
      dsimp only [Y]
      rw [hx₀_coord, hx₀_norm, div_self hr₀_pos.ne', one_smul]
      exact smul_ne_zero hgr₀_ne hc₀_ne
    have hφx₀_pos : 0 < φ x₀ := by
      dsimp only [φ]
      rw [hx₀_norm]
      exact pow_pos (norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hr₀_pos.ne'))
        hfx₀_ne)) 2
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hφ_cont.continuousAt.eventually (Ioi_mem_nhds hφx₀_pos))
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hφ_int).mpr ?_
    have hsub : Metric.ball x₀ δ ⊆ Function.support φ := fun y hy ↦ (hball hy).ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume x₀ hδ_pos)
      (measure_mono hsub)
  have hexp4 : (n : ℝ) - 5 = ((n : ℝ) - 1) - ((4 : ℕ) : ℝ) := by push_cast; ring
  have hinv_factor : ‖invNormSqToL2 f‖ ^ 2 =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖Y u‖ ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
      MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g₀ ^ 2 := by
    rw [norm_invNormSqToL2_sq,
      integral_norm_inv_norm_sq_smul_sq_eq (by omega) (testFunction_contDiff 0 f)
        f.hasCompactSupport (testFunction_tsupport_compl_zero f)]
    have hslice : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
          (fun r ↦ (r ^ 2)⁻¹ • rayProfile (f : EuclideanSpace ℝ (Fin n) → ℂ)
            (u : EuclideanSpace ℝ (Fin n)) r) ^ 2 =
        ‖Y u‖ ^ 2 * MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g₀ ^ 2 := fun u ↦ by
      rw [MeasureTheory.weightedHalfLineNorm_sq, MeasureTheory.weightedHalfLineNorm_sq,
        rayProfile_sphericalModeTestFun hY g u, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      have hg_coe : (g : ℝ → ℝ) r = g₀ r := rfl
      dsimp only
      rw [hg_coe, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, inv_pow,
        Real.norm_eq_abs, sq_abs, hexp4, Real.rpow_sub hr0 ((n : ℝ) - 1) (4 : ℕ),
        Real.rpow_natCast]
      field_simp [hr0.ne']
    simp_rw [hslice]; rw [integral_mul_const]
  have hS_pos : 0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖Y u‖ ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    pos_of_mul_pos_left (hinv_factor ▸ hinv_pos) (sq_nonneg _)
  have h1 : 0 < MeasureTheory.rellichConst n ^ 2 * ‖invNormSqToL2 f‖ ^ 2 :=
    mul_pos (pow_pos hR_pos 2) hinv_pos
  have hrad_le := radial_rellich_inequality_testFunction (by omega) f
  have h2 : 0 < ‖radialLaplacianToL2 f‖ ^ 2 := lt_of_lt_of_le h1 hrad_le
  have hsph_eq : ‖sphericalLaplacianToL2 f‖ ^ 2 =
      ((n : ℝ) - 1) ^ 2 * ‖invNormSqToL2 f‖ ^ 2 := by
    rw [norm_sphericalLaplacianToL2_sq, norm_invNormSqToL2_sq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [sphericalLaplacian_sphericalModeTestFun hY g x, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, neg_sq]
  have h3 : 0 < ‖sphericalLaplacianToL2 f‖ ^ 2 := by
    rw [hsph_eq]
    exact mul_pos (pow_pos (by linarith) 2) hinv_pos
  have h4 : 0 < RCLike.re ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_ℂ := by
    rw [re_inner_radialLaplacian_sphericalLaplacian_sphericalModeTestFun (by omega) hY g,
      re_weightedHalfLineInner_radialLaplacian_inv_sq_testFunction n g]
    have hg_coe : (g : ℝ → ℝ) = g₀ := rfl
    rw [hg_coe]
    have hsum_pos : 0 < ((n : ℝ) - 4) * MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g₀ ^ 2 +
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3) (deriv g₀) ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos (by linarith) (pow_pos hg₀_pos 2)) (sq_nonneg _)
    have heig_S : 0 < ((n : ℝ) - 1) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖Y u‖ ^ 2 ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      mul_pos (by linarith) hS_pos
    nlinarith
  have hpyth : ‖laplacianToL2 f‖ ^ 2 =
      ‖radialLaplacianToL2 f‖ ^ 2 + ‖sphericalLaplacianToL2 f‖ ^ 2 +
        2 * RCLike.re ⟪radialLaplacianToL2 f, sphericalLaplacianToL2 f⟫_ℂ := by
    have hadd := norm_add_sq (𝕜 := ℂ) (radialLaplacianToL2 f) (sphericalLaplacianToL2 f)
    rw [← laplacianToL2_eq_add f] at hadd
    linarith
  have h5 : ‖radialLaplacianToL2 f‖ ^ 2 + ‖sphericalLaplacianToL2 f‖ ^ 2 <
      ‖laplacianToL2 f‖ ^ 2 := by linarith
  have h6 : MeasureTheory.rellichConst n ^ 2 * ‖invNormSqToL2 f‖ ^ 2 < ‖laplacianToL2 f‖ ^ 2 := by
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end NonVacuityWitness

end Papers.arxiv_2305_05539
