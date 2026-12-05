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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial and Spherical Differential Operators and Polar-Coordinate Bridges

This module formalizes under standard Lean axioms the radial and spherical differential operators
on Euclidean space $\mathbb{R}^n$, the radial-spherical decomposition of the standard Laplacian,
their radial-multiplier commutation laws, the formal $L^2$ adjoint of the spherical derivatives
$L_j$ together with the non-negativity of $-\sum_{j=1}^n L_j^2$, and the polar-coordinate ray
bridges connecting $L^2(\mathbb{R}^n)$ norms and pairings to weighted half-line integrals on
$(0, \infty)$.

## Main declarations

- `Papers.arxiv_2305_05539.puncturedSpace`, `Papers.arxiv_2305_05539.rayProfile`:
  punctured Euclidean space $\mathbb{R}^n \setminus \{0\}$ and positive-ray restriction extended
  by zero on $(-\infty, 0]$.
- `Papers.arxiv_2305_05539.radialDeriv`, `Papers.arxiv_2305_05539.radialLaplacian`,
  `Papers.arxiv_2305_05539.sphericalDeriv`, `Papers.arxiv_2305_05539.sphericalLaplacian`,
  `Papers.arxiv_2305_05539.sphereLaplaceBeltrami`, `Papers.arxiv_2305_05539.rellichStar`:
  pointwise radial and spherical differential operators on $\mathbb{R}^n$.
- `Papers.arxiv_2305_05539.laplacian_eq_radialLaplacian_add_sphericalLaplacian_of_ne_zero`,
  `Papers.arxiv_2305_05539.laplacian_eq_radialLaplacian_add_sphericalLaplacian`:
  decomposition $\Delta = \Delta_r + \Delta_s = \Delta_r + \|x\|^{-2} \Delta_{\mathbb{S}^{n-1}}$.
- `Papers.arxiv_2305_05539.norm_smul_sphericalDeriv_radialDeriv`,
  `Papers.arxiv_2305_05539.norm_smul_sphericalDeriv_radialLaplacian`:
  commutation of $\|x\| L_j$ with $\partial_r$ and $\Delta_r$.
- `Papers.arxiv_2305_05539.integral_inner_sphericalDeriv_left`,
  `Papers.arxiv_2305_05539.integral_inner_neg_sphericalLaplacian_right`,
  `Papers.arxiv_2305_05539.integral_inner_neg_sphericalLaplacian_self`,
  `Papers.arxiv_2305_05539.re_integral_inner_neg_sphericalLaplacian_self_nonneg`:
  formal $L^2$ adjoint of $L_j$ and non-negativity of $-\Delta_s = -\sum_{j=1}^n L_j^2$.
- `Papers.arxiv_2305_05539.integral_norm_sq_eq_integral_toSphere_weightedHalfLineNorm`,
  `Papers.arxiv_2305_05539.integral_norm_inv_norm_sq_smul_sq_eq`,
  `Papers.arxiv_2305_05539.integral_norm_radialLaplacian_sq_eq`,
  `Papers.arxiv_2305_05539.re_integral_inner_radialLaplacian_sphericalLaplacian_eq`:
  polar-coordinate ray bridges to $L^2(\mathbb{R}_+, r^{n-1}\,\mathrm{d}r)$.

## Source correspondence

- `Hua-RellichRadialDissipa.ltx`, Section 1 (lines 345--373):
  definitions of $\partial_r$, $\Delta_r$, $L_j$, $\Delta_{\mathbb{S}^{n-1}}$, $\Delta_s$, $f_*$,
  the decomposition $\Delta = \Delta_r + \|x\|^{-2} \Delta_{\mathbb{S}^{n-1}}$, and the
  non-negativity of $-\sum_{j=1}^n L_j^2$ on $L^2(\mathbb{R}^n)$.
- `Hua-RellichRadialDissipa.ltx`, Section 2 (lines 396--414):
  reduction of radial-spherical $L^2(\mathbb{R}^n)$ norms and inner products to weighted half-line
  quantities via polar coordinates and Fubini's theorem.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_05539

open Set Filter Topology MeasureTheory InnerProductSpace PaperLib
open scoped ContDiff ComplexConjugate Gradient InnerProductSpace Laplacian ENNReal

/-! ### Punctured Euclidean space and positive-ray profiles -/

/-- Punctured Euclidean space $\mathbb{R}^n \setminus \{0\}$ bundled as an open subset. -/
def puncturedSpace (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), isOpen_compl_singleton⟩

/-- Definitional unfolding of `puncturedSpace`. -/
theorem puncturedSpace_def (n : ℕ) :
    puncturedSpace n = ⟨({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), isOpen_compl_singleton⟩ := rfl

@[simp, grind =] theorem coe_puncturedSpace (n : ℕ) :
    ((puncturedSpace n : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = {0}ᶜ := rfl

@[simp, grind =] theorem mem_puncturedSpace_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ puncturedSpace n ↔ x ≠ 0 := Iff.rfl

/-- Positive-ray profile $r \mapsto G(r \cdot u)$ for $r > 0$, extended by $0$ on $(-\infty, 0]$. -/
noncomputable def rayProfile {E F : Type*} [SMul ℝ E] [Zero F] (G : E → F) (u : E) (r : ℝ) : F :=
  if 0 < r then G (r • u) else 0

/-- Definitional unfolding of `rayProfile`. -/
theorem rayProfile_def {E F : Type*} [SMul ℝ E] [Zero F] (G : E → F) (u : E) (r : ℝ) :
    rayProfile G u r = if 0 < r then G (r • u) else 0 := rfl

/-- Evaluation of `rayProfile` at $r > 0$. -/
theorem rayProfile_of_pos {E F : Type*} [SMul ℝ E] [Zero F] (G : E → F) (u : E) {r : ℝ}
    (hr : 0 < r) : rayProfile G u r = G (r • u) := by rw [rayProfile_def]; split_ifs; rfl

/-- Evaluation of `rayProfile` on $(-\infty, 0]$. -/
theorem rayProfile_of_nonpos {E F : Type*} [SMul ℝ E] [Zero F] (G : E → F) (u : E) {r : ℝ}
    (hr : r ≤ 0) : rayProfile G u r = 0 := by
  rw [rayProfile_def]; split_ifs with h
  · exfalso; linarith
  · rfl

private lemma rayProfile_eventuallyEq_of_pos {E F : Type*} [SMul ℝ E] [Zero F]
    (G : E → F) (u : E) {r : ℝ} (hr : 0 < r) : rayProfile G u =ᶠ[𝓝 r] fun s : ℝ ↦ G (s • u) := by
  filter_upwards [Ioi_mem_nhds hr] with _ hs using rayProfile_of_pos G u hs

private lemma exists_pos_ball_disjoint_tsupport {n : ℕ} {F : Type*} [Zero F]
    {G : EuclideanSpace ℝ (Fin n) → F} (ht : tsupport G ⊆ {0}ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < δ → x ∉ tsupport G := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport G).isOpen_compl 0
    fun hmem ↦ ht hmem rfl
  exact ⟨δ, hδ, fun _ hx ↦ hball (by simpa [Metric.mem_ball, dist_zero_right] using hx)⟩

private lemma rayProfile_eq_zero_of_lt_inner_radius {n : ℕ} {F : Type*} [Zero F]
    {G : EuclideanSpace ℝ (Fin n) → F} {δ : ℝ}
    (hδ_zero : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < δ → x ∉ tsupport G)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : r < δ) :
    rayProfile G (u : EuclideanSpace ℝ (Fin n)) r = 0 := by
  rcases le_or_gt r 0 with hr0 | hr0
  · exact rayProfile_of_nonpos G (u : EuclideanSpace ℝ (Fin n)) hr0
  · rw [rayProfile_of_pos G (u : EuclideanSpace ℝ (Fin n)) hr0]
    exact image_eq_zero_of_notMem_tsupport (hδ_zero _ <| by
      rwa [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le])

/-- Smoothness of `rayProfile` along $u \in \mathbb{S}^{n-1}$ when $\mathrm{supp}(G) \subseteq
\{0\}^c$. -/
theorem contDiff_rayProfile {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} {G : EuclideanSpace ℝ (Fin n) → F} (hG : ContDiff ℝ k G)
    (ht : tsupport G ⊆ {0}ᶜ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContDiff ℝ k (rayProfile G (u : EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨δ, hδ, hδ_zero⟩ := exists_pos_ball_disjoint_tsupport ht
  refine contDiff_iff_contDiffAt.mpr fun r ↦ ?_
  rcases lt_or_ge 0 r with hr_pos | hr_nonpos
  · exact (hG.comp (contDiff_id.fun_smul contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (rayProfile_eventuallyEq_of_pos G (u : EuclideanSpace ℝ (Fin n)) hr_pos)
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hr_nonpos hδ)] with _ hs
    exact rayProfile_eq_zero_of_lt_inner_radius hδ_zero u hs

/-- Compact support of `rayProfile` along any unit direction $u \in \mathbb{S}^{n-1}$. -/
theorem hasCompactSupport_rayProfile {n : ℕ} {F : Type*} [Zero F]
    {G : EuclideanSpace ℝ (Fin n) → F} (hsupp : HasCompactSupport G)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasCompactSupport (rayProfile G (u : EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := max R 0)) ?_
  intro r hr; rw [Function.mem_support] at hr
  refine ⟨by_contra fun hneg ↦ hr (rayProfile_of_nonpos G _ (not_le.mp hneg).le), ?_⟩
  by_contra hgt
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_right R 0) (not_le.mp hgt)
  have hrR : R < r := lt_of_le_of_lt (le_max_left R 0) (not_le.mp hgt)
  have hnot : r • (u : EuclideanSpace ℝ (Fin n)) ∉ tsupport G := fun hmem ↦ by
    have hle : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr_pos.le] at hle; linarith
  rw [rayProfile_of_pos G _ hr_pos, image_eq_zero_of_notMem_tsupport hnot] at hr; exact hr rfl

/-- Topological support of `rayProfile` lies in $(0, \infty)$ when $\mathrm{supp}(G) \subseteq
\{0\}^c$. -/
theorem tsupport_rayProfile_subset_Ioi {n : ℕ} {F : Type*} [Zero F]
    {G : EuclideanSpace ℝ (Fin n) → F} (ht : tsupport G ⊆ {0}ᶜ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tsupport (rayProfile G (u : EuclideanSpace ℝ (Fin n))) ⊆ Ioi (0 : ℝ) := by
  obtain ⟨δ, hδ, hδ_zero⟩ := exists_pos_ball_disjoint_tsupport ht
  have hsub : Function.support (rayProfile G (u : EuclideanSpace ℝ (Fin n))) ⊆ Ici δ :=
    fun _ hr ↦ le_of_not_gt fun hlt ↦ hr (rayProfile_eq_zero_of_lt_inner_radius hδ_zero u hlt)
  exact (closure_minimal hsub isClosed_Ici).trans fun _ (hr : δ ≤ _) ↦ lt_of_lt_of_le hδ hr

/-- At $r > 0$, `deriv (rayProfile G u) r` equals the derivative of $s \mapsto G(s \cdot u)$. -/
theorem deriv_rayProfile_of_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (u : E) {r : ℝ} (hr : 0 < r) :
    deriv (rayProfile G u) r = deriv (fun s : ℝ ↦ G (s • u)) r :=
  (rayProfile_eventuallyEq_of_pos G u hr).deriv_eq

/-- At $r > 0$, `iteratedDeriv 2 (rayProfile G u) r` equals that of $s \mapsto G(s \cdot u)$. -/
theorem iteratedDeriv_two_rayProfile_of_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (u : E) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv 2 (rayProfile G u) r = iteratedDeriv 2 (fun s : ℝ ↦ G (s • u)) r := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  exact ((rayProfile_eventuallyEq_of_pos G u hr).deriv).deriv_eq

/-! ### Pointwise radial and spherical differential operators -/

section PointwiseOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise radial derivative $(\partial_r f)(x) = \|x\|^{-1} Df(x)(x)$ on $\mathbb{R}^n$. -/
noncomputable def radialDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : F := ‖x‖⁻¹ • fderiv ℝ f x x

/-- Definitional unfolding of `radialDeriv`. -/
theorem radialDeriv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    radialDeriv f = fun x ↦ ‖x‖⁻¹ • fderiv ℝ f x x := rfl

@[simp, grind =] theorem radialDeriv_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : radialDeriv f x = ‖x‖⁻¹ • fderiv ℝ f x x := rfl

@[simp] theorem radialDeriv_zero {n : ℕ} :
    radialDeriv (0 : EuclideanSpace ℝ (Fin n) → F) = 0 := by ext x; simp

private lemma sum_coord_smul_single {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) = x := by ext i; simp [Pi.single_apply]

private lemma inner_single_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by simp [PiLp.inner_apply]

private lemma sum_sq_coord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, (x j) ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]

/-- Coordinate expansion $(\partial_r f)(x) = \sum_{j=1}^n \frac{x_j}{\|x\|} \partial_j f(x)$. -/
theorem radialDeriv_eq_sum_coord {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv f x = ∑ j : Fin n, (x j / ‖x‖) • fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [radialDeriv_apply, show fderiv ℝ f x x =
      fderiv ℝ f x (∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ)) by
    rw [sum_coord_smul_single], map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_smul, div_eq_mul_inv, mul_comm]

/-- For $f : \mathbb{R}^n \to \mathbb{R}$ differentiable at $x$,
$(\partial_r f)(x) = \langle \|x\|^{-1} x, \nabla f(x) \rangle$. -/
theorem radialDeriv_real_eq_inner_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    radialDeriv f x = ⟪‖x‖⁻¹ • x, ∇ f x⟫_ℝ := by
  rw [radialDeriv_apply, ← map_smul, hf.hasGradientAt.hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- Pointwise radial Laplacian $\Delta_r f = \partial_r^2 f + \frac{n - 1}{\|x\|} \partial_r f$. -/
noncomputable def radialLaplacian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : F :=
  radialDeriv (radialDeriv f) x + (((n : ℝ) - 1) / ‖x‖) • radialDeriv f x

/-- Definitional unfolding of `radialLaplacian`. -/
theorem radialLaplacian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    radialLaplacian f =
      fun x ↦ radialDeriv (radialDeriv f) x + (((n : ℝ) - 1) / ‖x‖) • radialDeriv f x := rfl

@[simp, grind =] theorem radialLaplacian_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialLaplacian f x =
      radialDeriv (radialDeriv f) x + (((n : ℝ) - 1) / ‖x‖) • radialDeriv f x := rfl

@[simp] theorem radialLaplacian_zero {n : ℕ} :
    radialLaplacian (0 : EuclideanSpace ℝ (Fin n) → F) = 0 := by
  ext x; simp [radialLaplacian_apply, radialDeriv_zero]

/-- Spherical derivative $(L_j f)(x) = \partial_j f(x) - \frac{x_j}{\|x\|} (\partial_r f)(x)$. -/
noncomputable def sphericalDeriv {n : ℕ} (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : F :=
  fderiv ℝ f x (EuclideanSpace.single j 1) - (x j / ‖x‖) • radialDeriv f x

/-- Definitional unfolding of `sphericalDeriv`. -/
theorem sphericalDeriv_def {n : ℕ} (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F) :
    sphericalDeriv j f =
      fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) - (x j / ‖x‖) • radialDeriv f x := rfl

@[simp, grind =] theorem sphericalDeriv_apply {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalDeriv j f x =
      fderiv ℝ f x (EuclideanSpace.single j 1) - (x j / ‖x‖) • radialDeriv f x := rfl

@[simp] theorem sphericalDeriv_zero {n : ℕ} (j : Fin n) :
    sphericalDeriv j (0 : EuclideanSpace ℝ (Fin n) → F) = 0 := by ext x; simp

/-- Spherical part $\Delta_s f = \sum_{j=1}^n L_j^2 f$ of the Euclidean Laplacian. -/
noncomputable def sphericalLaplacian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : F := ∑ j : Fin n, sphericalDeriv j (sphericalDeriv j f) x

/-- Definitional unfolding of `sphericalLaplacian`. -/
theorem sphericalLaplacian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    sphericalLaplacian f = fun x ↦ ∑ j : Fin n, sphericalDeriv j (sphericalDeriv j f) x := rfl

@[simp, grind =] theorem sphericalLaplacian_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphericalLaplacian f x = ∑ j : Fin n, sphericalDeriv j (sphericalDeriv j f) x := rfl

@[simp] theorem sphericalLaplacian_zero {n : ℕ} :
    sphericalLaplacian (0 : EuclideanSpace ℝ (Fin n) → F) = 0 := by
  ext x; simp [sphericalLaplacian_apply, sphericalDeriv_zero]

/-- Laplace--Beltrami operator $\Delta_{\mathbb{S}^{n-1}} f(x) = \|x\|^2 \Delta_s f(x)$. -/
noncomputable def sphereLaplaceBeltrami {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : F := (‖x‖ ^ 2) • sphericalLaplacian f x

/-- Definitional unfolding of `sphereLaplaceBeltrami`. -/
theorem sphereLaplaceBeltrami_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    sphereLaplaceBeltrami f = fun x ↦ (‖x‖ ^ 2) • sphericalLaplacian f x := rfl

@[simp, grind =] theorem sphereLaplaceBeltrami_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphereLaplaceBeltrami f x = (‖x‖ ^ 2) • sphericalLaplacian f x := rfl

@[simp] theorem sphereLaplaceBeltrami_zero {n : ℕ} :
    sphereLaplaceBeltrami (0 : EuclideanSpace ℝ (Fin n) → F) = 0 := by ext x; simp

/-- Away from the origin, $\Delta_s f(x) = \|x\|^{-2} \Delta_{\mathbb{S}^{n-1}} f(x)$. -/
theorem sphericalLaplacian_eq_inv_norm_sq_sphereLaplaceBeltrami {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sphericalLaplacian f x = (‖x‖ ^ 2)⁻¹ • sphereLaplaceBeltrami f x := by
  rw [sphereLaplaceBeltrami_apply, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul]

/-- First-order radial Rellich remainder operator
$f_*(x) = (\partial_r f)(x) + \frac{n - 4}{2\|x\|} f(x)$ on $\mathbb{R}^n$. -/
noncomputable def rellichStar {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : F := radialDeriv f x + (((n : ℝ) - 4) / (2 * ‖x‖)) • f x

/-- Definitional unfolding of `rellichStar`. -/
theorem rellichStar_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    rellichStar f = fun x ↦ radialDeriv f x + (((n : ℝ) - 4) / (2 * ‖x‖)) • f x := rfl

@[simp, grind =] theorem rellichStar_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    rellichStar f x = radialDeriv f x + (((n : ℝ) - 4) / (2 * ‖x‖)) • f x := rfl

@[simp] theorem rellichStar_zero {n : ℕ} :
    rellichStar (0 : EuclideanSpace ℝ (Fin n) → F) = 0 := by ext x; simp

end PointwiseOperators

/-! ### Coordinate-free Fréchet calculus, regularity, Laplacian decomposition, commutators -/

section CalculusAndRegularity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def radialUnitVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x

private noncomputable def tangentialVec {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1 - (x j / ‖x‖ ^ 2) • x

private lemma radialDeriv_eq_fderiv_radialUnitVec {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : radialDeriv f x = fderiv ℝ f x (radialUnitVec x) := by
  rw [radialDeriv_apply, radialUnitVec, map_smul]

private lemma sphericalDeriv_eq_fderiv_tangentialVec {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalDeriv j f x = fderiv ℝ f x (tangentialVec j x) := by
  rw [sphericalDeriv_apply, radialDeriv_apply, tangentialVec, map_sub, map_smul, smul_smul]
  congr 2; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring

private lemma inner_tangentialVec_self {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, tangentialVec j x⟫_ℝ = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [tangentialVec, inner_sub_right, inner_smul_right, inner_single_one,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
      sub_self]

private lemma sum_coord_smul_tangentialVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, x j • tangentialVec j x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    simp_rw [tangentialVec, smul_sub, Finset.sum_sub_distrib, sum_coord_smul_single, smul_smul,
      ← Finset.sum_smul]
    rw [show (∑ j : Fin n, x j * (x j / ‖x‖ ^ 2)) = 1 by
      rw [show (∑ j : Fin n, x j * (x j / ‖x‖ ^ 2)) = (∑ j : Fin n, (x j) ^ 2) / ‖x‖ ^ 2 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_sq_coord, div_self hnorm], one_smul, sub_self]

/-- Orthogonality $\sum_{j=1}^n \frac{x_j}{\|x\|} (L_j f)(x) = 0$ of spherical derivatives. -/
theorem sum_div_norm_smul_sphericalDeriv_eq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) : ∑ j : Fin n, (x j / ‖x‖) • sphericalDeriv j f x = 0 := by
  have hvec : ∑ j : Fin n, (x j / ‖x‖) • tangentialVec j x = 0 := by
    simp_rw [show ∀ j : Fin n, (x j / ‖x‖) • tangentialVec j x =
        ‖x‖⁻¹ • (x j • tangentialVec j x) from fun _ ↦ by rw [smul_smul, div_eq_mul_inv, mul_comm],
      ← Finset.smul_sum, sum_coord_smul_tangentialVec, smul_zero]
  simp_rw [sphericalDeriv_eq_fderiv_tangentialVec, ← map_smul, ← map_sum, hvec, map_zero]

private lemma hasFDerivAt_coord {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j)
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) =
      ⇑(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) by
    ext y; simp [real_inner_comm, inner_single_one]]
  exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt

private lemma contDiff_coord {n : ℕ} {m : WithTop ℕ∞} (j : Fin n) :
    ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) =
      ⇑(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) by
    ext y; simp [real_inner_comm, inner_single_one]]
  exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff

private lemma contDiffOn_norm_rpow_compl_zero {n : ℕ} {m : WithTop ℕ∞} (p : ℝ) :
    ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ p) {0}ᶜ := fun _ hx ↦
  ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)).contDiffWithinAt

private lemma contDiffOn_inv_norm_pow_compl_zero {n : ℕ} {m : WithTop ℕ∞} (k : ℕ) :
    ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ k)⁻¹) {0}ᶜ :=
  (contDiffOn_norm_rpow_compl_zero (-(k : ℝ))).congr fun x _ ↦ by
    rw [Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]

private lemma contDiffOn_radialUnitVec_compl_zero {n : ℕ} {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (radialUnitVec (n := n)) {0}ᶜ :=
  ((contDiffOn_inv_norm_pow_compl_zero (n := n) 1).fun_smul contDiff_id.contDiffOn).congr
    fun _ _ ↦ by simp [radialUnitVec]

private lemma contDiffOn_tangentialVec_compl_zero {n : ℕ} {m : WithTop ℕ∞} (j : Fin n) :
    ContDiffOn ℝ m (tangentialVec (n := n) j) {0}ᶜ := by
  have hcoef : ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ x j / ‖x‖ ^ 2) {0}ᶜ := by
    simpa only [div_eq_mul_inv] using
      (contDiff_coord j).contDiffOn.mul (contDiffOn_inv_norm_pow_compl_zero 2)
  exact contDiff_const.contDiffOn.sub (hcoef.fun_smul contDiff_id.contDiffOn)

private lemma differentiableAt_radialUnitVec {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (radialUnitVec (n := n)) x :=
  ((contDiffOn_radialUnitVec_compl_zero (m := 1) x hx).contDiffAt
    (isOpen_compl_singleton.mem_nhds hx)).differentiableAt one_ne_zero

private lemma differentiableAt_tangentialVec {n : ℕ} (j : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : DifferentiableAt ℝ (tangentialVec j) x :=
  ((contDiffOn_tangentialVec_compl_zero (m := 1) j x hx).contDiffAt
    (isOpen_compl_singleton.mem_nhds hx)).differentiableAt one_ne_zero

private lemma hasFDerivAt_inv_norm_pow {n : ℕ} (k : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ k)⁻¹)
      ((-(k : ℝ) * ‖x‖ ^ (-(k : ℝ) - 2)) • innerSL ℝ x) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ k)⁻¹) = fun y ↦ ‖y‖ ^ (-(k : ℝ)) by
    ext y; rw [Real.rpow_neg (norm_nonneg y), Real.rpow_natCast]]
  exact TauCeti.hasFDerivAt_norm_rpow_of_ne (-(k : ℝ)) hx

private lemma fderiv_radialUnitVec_apply {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ radialUnitVec x v = (-(‖x‖ ^ 3)⁻¹ * ⟪x, v⟫_ℝ) • x + ‖x‖⁻¹ • v := by
  have hinv := hasFDerivAt_inv_norm_pow 1 hx
  simp only [pow_one, Nat.cast_one] at hinv
  have hprod := hinv.fun_smul (hasFDerivAt_id x)
  rw [show radialUnitVec = fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • id y from rfl, hprod.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, coe_innerSL_apply, id_eq, smul_eq_mul]
  rw [add_comm]; congr 2
  rw [show -(1 : ℝ) - 2 = -(3 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  ring

private lemma fderiv_radialUnitVec_radialUnitVec {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : fderiv ℝ radialUnitVec x (radialUnitVec x) = 0 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [radialUnitVec, map_smul, fderiv_radialUnitVec_apply hx, real_inner_self_eq_norm_sq,
    smul_add, smul_smul, smul_smul, ← add_smul,
    show ‖x‖⁻¹ * (-(‖x‖ ^ 3)⁻¹ * ‖x‖ ^ 2) + ‖x‖⁻¹ * ‖x‖⁻¹ = 0 by field_simp [hnx]; ring,
    zero_smul]

private lemma fderiv_radialUnitVec_of_inner_eq_zero {n : ℕ} {x v : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) : fderiv ℝ radialUnitVec x v = ‖x‖⁻¹ • v := by
  rw [fderiv_radialUnitVec_apply hx, hxv, mul_zero, zero_smul, zero_add]

private lemma fderiv_tangentialVec_apply {n : ℕ} (j : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (tangentialVec j) x v =
      -(v j / ‖x‖ ^ 2 - 2 * x j * ⟪x, v⟫_ℝ / ‖x‖ ^ 4) • x - (x j / ‖x‖ ^ 2) • v := by
  have hcoef := (hasFDerivAt_coord j x).fun_mul (hasFDerivAt_inv_norm_pow 2 hx)
  have hsub := (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x).fun_sub
    (hcoef.fun_smul (hasFDerivAt_id x))
  rw [show tangentialVec j = fun y : EuclideanSpace ℝ (Fin n) ↦
      EuclideanSpace.single j 1 - (y j * (‖y‖ ^ 2)⁻¹) • id y by
    ext y i; simp [tangentialVec, div_eq_mul_inv], hsub.fderiv]
  simp only [_root_.neg_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    coe_innerSL_apply, id_eq, smul_eq_mul, Nat.cast_ofNat, zero_sub]
  rw [show ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ = v j by rw [real_inner_comm, inner_single_one],
    show ‖x‖ ^ (-(2 : ℝ) - 2) = (‖x‖ ^ 4)⁻¹ by
      rw [show -(2 : ℝ) - 2 = -(4 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg x),
        Real.rpow_natCast]]
  ext i; simp; ring

private lemma fderiv_tangentialVec_radialUnitVec {n : ℕ} (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    fderiv ℝ (tangentialVec j) x (radialUnitVec x) = 0 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [radialUnitVec, map_smul, fderiv_tangentialVec_apply j hx, real_inner_self_eq_norm_sq,
    ← sub_smul, show -(x j / ‖x‖ ^ 2 - 2 * x j * ‖x‖ ^ 2 / ‖x‖ ^ 4) - x j / ‖x‖ ^ 2 = 0 by
      field_simp [hnx]; ring, zero_smul, smul_zero]

private lemma sum_fderiv_tangentialVec_self {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ j : Fin n, fderiv ℝ (tangentialVec j) x (tangentialVec j x) =
      -(((n : ℝ) - 1) / ‖x‖) • radialUnitVec x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx
  have hterm : ∀ j : Fin n, fderiv ℝ (tangentialVec j) x (tangentialVec j x) =
      -((1 - (x j) ^ 2 / ‖x‖ ^ 2) / ‖x‖ ^ 2) • x -
        (‖x‖ ^ 2)⁻¹ • (x j • tangentialVec j x) := fun j ↦ by
    rw [fderiv_tangentialVec_apply j hx, inner_tangentialVec_self, mul_zero, zero_div, sub_zero,
      show (tangentialVec j x) j = 1 - (x j) ^ 2 / ‖x‖ ^ 2 by
        simp [tangentialVec, sq, div_mul_eq_mul_div],
      show x j / ‖x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ * x j by ring, ← smul_smul]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_coord_smul_tangentialVec,
    smul_zero, sub_zero, ← Finset.sum_smul]
  rw [show ∑ j : Fin n, -((1 - (x j) ^ 2 / ‖x‖ ^ 2) / ‖x‖ ^ 2) = -(((n : ℝ) - 1) / ‖x‖ ^ 2) by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, sum_sq_coord, div_self hnx2],
    radialUnitVec, smul_smul]
  congr 1; field_simp [hnx]

private lemma fderiv_fderiv_apply_field {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x) (hV : DifferentiableAt ℝ V x)
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (V y)) x w =
      fderiv ℝ (fderiv ℝ f) x w (V x) + fderiv ℝ f x (fderiv ℝ V x w) := by
  rw [fderiv_clm_apply hf2 hV]; simp [add_comm]

/-- Away from $0$, $(\partial_r^2 f)(x) = \|x\|^{-2} D^2 f(x)(x, x)$ for $C^2$ maps. -/
theorem radialDeriv_radialDeriv_of_ne_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    radialDeriv (radialDeriv f) x = (‖x‖ ^ 2)⁻¹ • fderiv ℝ (fderiv ℝ f) x x x := by
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [radialDeriv_eq_fderiv_radialUnitVec, funext (radialDeriv_eq_fderiv_radialUnitVec f),
    fderiv_fderiv_apply_field hf2 (differentiableAt_radialUnitVec hx),
    fderiv_radialUnitVec_radialUnitVec hx, map_zero, add_zero]
  simp only [radialUnitVec, map_smul, _root_.smul_apply, smul_smul]
  rw [← sq, inv_pow]

private lemma sum_bilinear_tangentialVec {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ j : Fin n, H (tangentialVec j x) (tangentialVec j x) =
      (∑ j : Fin n, H (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) -
        (‖x‖ ^ 2)⁻¹ • H x x := by
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hexp : ∀ j : Fin n, H (tangentialVec j x) (tangentialVec j x) =
      H (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
        (‖x‖ ^ 2)⁻¹ • H (x j • EuclideanSpace.single j 1) x -
        (‖x‖ ^ 2)⁻¹ • H x (x j • EuclideanSpace.single j 1) +
        ((x j) ^ 2 / ‖x‖ ^ 4) • H x x := fun j ↦ by
    have hc1 : x j / ‖x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ * x j := by ring
    have hc2 : (‖x‖ ^ 2)⁻¹ * x j * ((‖x‖ ^ 2)⁻¹ * x j) = (x j) ^ 2 / ‖x‖ ^ 4 := by ring
    simp only [tangentialVec, hc1, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
      smul_sub, smul_smul, hc2]; abel_nf
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← map_sum, ← _root_.sum_apply, ← map_sum, sum_coord_smul_single, ← Finset.sum_smul]
  rw [show (∑ j : Fin n, (x j) ^ 2 / ‖x‖ ^ 4) = (‖x‖ ^ 2)⁻¹ by
    rw [← Finset.sum_div, sum_sq_coord]; field_simp [hnx2]]; abel_nf

/-! ### Smoothness, compact support, topological support, and $L^2$ preservation -/

private lemma contDiff_smul_of_tsupport_subset_compl_zero {n : ℕ} {m : WithTop ℕ∞}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hφ : ContDiffOn ℝ m φ {0}ᶜ) (hf : ContDiff ℝ m f) (ht : tsupport f ⊆ {0}ᶜ) :
    ContDiff ℝ m (fun x ↦ φ x • f x) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).contDiff_of_tsupport_subset_right
    hφ hf.contDiffOn isOpen_compl_singleton ht

private lemma contDiff_fderiv_apply_of_tsupport_subset_compl_zero {n : ℕ} {m : WithTop ℕ∞}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → F}
    (hV : ContDiffOn ℝ m V {0}ᶜ) (hf : ContDiff ℝ (m + 1) f) (ht : tsupport f ⊆ {0}ᶜ) :
    ContDiff ℝ m (fun x ↦ fderiv ℝ f x (V x)) :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] F)).flip
    |>.contDiff_of_tsupport_subset_right hV (hf.fderiv_right le_rfl).contDiffOn
      isOpen_compl_singleton ((tsupport_fderiv_subset ℝ).trans ht)

private lemma tsupport_smul_subset_right {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → F) : tsupport (fun x ↦ φ x • f x) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ subset_tsupport f fun h0 ↦ hx (by simp [h0])) (isClosed_tsupport f)

/-- Topological support inclusion $\mathrm{supp}(\partial_r f) \subseteq \mathrm{supp}(f)$. -/
theorem tsupport_radialDeriv_subset {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    tsupport (radialDeriv f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by
    by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])) (isClosed_tsupport f)

/-- Compact support preservation under `radialDeriv`. -/
theorem hasCompactSupport_radialDeriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (radialDeriv f) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_radialDeriv_subset f))

/-- Smoothness preservation under `radialDeriv` on $\mathbb{R}^n \setminus \{0\}$. -/
theorem contDiff_radialDeriv {n : ℕ} {m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ (m + 1) f) (ht : tsupport f ⊆ {0}ᶜ) : ContDiff ℝ m (radialDeriv f) := by
  rw [funext (radialDeriv_eq_fderiv_radialUnitVec f)]
  exact contDiff_fderiv_apply_of_tsupport_subset_compl_zero
    contDiffOn_radialUnitVec_compl_zero hf ht

/-- $L^2(\mathbb{R}^n)$ membership of `radialDeriv f`. -/
theorem memLp_two_radialDeriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (radialDeriv f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (contDiff_radialDeriv (m := 0) (by simpa using hf) ht).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_radialDeriv hsupp)

/-- Topological support inclusion $\mathrm{supp}(\Delta_r f) \subseteq \mathrm{supp}(f)$. -/
theorem tsupport_radialLaplacian_subset {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    tsupport (radialLaplacian f) ⊆ tsupport f :=
  (tsupport_add _ _).trans <| union_subset
    ((tsupport_radialDeriv_subset _).trans (tsupport_radialDeriv_subset f))
    ((tsupport_smul_subset_right _ _).trans (tsupport_radialDeriv_subset f))

/-- Compact support preservation under `radialLaplacian`. -/
theorem hasCompactSupport_radialLaplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (radialLaplacian f) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_radialLaplacian_subset f))

/-- Smoothness preservation under `radialLaplacian` on $\mathbb{R}^n \setminus \{0\}$. -/
theorem contDiff_radialLaplacian {n : ℕ} {m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ (m + 2) f) (ht : tsupport f ⊆ {0}ᶜ) : ContDiff ℝ m (radialLaplacian f) := by
  have hm : (m + 1) + 1 = m + 2 := by rw [add_assoc]; norm_num
  have hf1 : ContDiff ℝ (m + 1) (radialDeriv f) := contDiff_radialDeriv (hm.symm ▸ hf) ht
  have ht1 : tsupport (radialDeriv f) ⊆ {0}ᶜ := (tsupport_radialDeriv_subset f).trans ht
  have hcoef : ContDiffOn ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ ((n : ℝ) - 1) / ‖x‖) {0}ᶜ := by
    simpa only [div_eq_mul_inv, pow_one] using
      contDiff_const.contDiffOn.mul (contDiffOn_inv_norm_pow_compl_zero 1)
  exact (contDiff_radialDeriv hf1 ht1).add
    (contDiff_smul_of_tsupport_subset_compl_zero hcoef (hf1.of_le (by simp)) ht1)

/-- $L^2(\mathbb{R}^n)$ membership of `radialLaplacian f`. -/
theorem memLp_two_radialLaplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (radialLaplacian f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (contDiff_radialLaplacian (m := 0) (by simpa using hf) ht).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_radialLaplacian hsupp)

/-- Topological support inclusion $\mathrm{supp}(L_j f) \subseteq \mathrm{supp}(f)$. -/
theorem tsupport_sphericalDeriv_subset {n : ℕ} (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → F) :
    tsupport (sphericalDeriv j f) ⊆ tsupport f :=
  closure_minimal (fun x hx ↦ by
    by_contra hnot; rw [Function.mem_support, sphericalDeriv_eq_fderiv_tangentialVec] at hx
    exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])) (isClosed_tsupport f)

/-- Compact support preservation under `sphericalDeriv j`. -/
theorem hasCompactSupport_sphericalDeriv {n : ℕ} (j : Fin n) {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (sphericalDeriv j f) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_sphericalDeriv_subset j f))

/-- Smoothness preservation under `sphericalDeriv j` on $\mathbb{R}^n \setminus \{0\}$. -/
theorem contDiff_sphericalDeriv {n : ℕ} (j : Fin n) {m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiff ℝ (m + 1) f) (ht : tsupport f ⊆ {0}ᶜ) :
    ContDiff ℝ m (sphericalDeriv j f) := by
  rw [funext (sphericalDeriv_eq_fderiv_tangentialVec j f)]
  exact contDiff_fderiv_apply_of_tsupport_subset_compl_zero
    (contDiffOn_tangentialVec_compl_zero j) hf ht

/-- $L^2(\mathbb{R}^n)$ membership of `sphericalDeriv j f`. -/
theorem memLp_two_sphericalDeriv {n : ℕ} (j : Fin n) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (sphericalDeriv j f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (contDiff_sphericalDeriv j (m := 0) (by simpa using hf) ht).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_sphericalDeriv j hsupp)

/-- Topological support inclusion $\mathrm{supp}(\Delta_s f) \subseteq \mathrm{supp}(f)$. -/
theorem tsupport_sphericalLaplacian_subset {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    tsupport (sphericalLaplacian f) ⊆ tsupport f :=
  closure_minimal (fun x hx ↦ by
    by_contra hnot; rw [Function.mem_support, sphericalLaplacian_apply] at hx
    exact hx <| Finset.sum_eq_zero fun j _ ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
      hnot ((tsupport_sphericalDeriv_subset j _).trans (tsupport_sphericalDeriv_subset j f) hmem))
    (isClosed_tsupport f)

/-- Compact support preservation under `sphericalLaplacian`. -/
theorem hasCompactSupport_sphericalLaplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (sphericalLaplacian f) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_sphericalLaplacian_subset f))

/-- Smoothness preservation under `sphericalLaplacian` on $\mathbb{R}^n \setminus \{0\}$. -/
theorem contDiff_sphericalLaplacian {n : ℕ} {m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ (m + 2) f) (ht : tsupport f ⊆ {0}ᶜ) :
    ContDiff ℝ m (sphericalLaplacian f) := by
  have hm : (m + 1) + 1 = m + 2 := by rw [add_assoc]; norm_num
  exact ContDiff.sum fun j _ ↦
    contDiff_sphericalDeriv j (contDiff_sphericalDeriv j (hm.symm ▸ hf) ht)
      ((tsupport_sphericalDeriv_subset j f).trans ht)

/-- $L^2(\mathbb{R}^n)$ membership of `sphericalLaplacian f`. -/
theorem memLp_two_sphericalLaplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (sphericalLaplacian f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (contDiff_sphericalLaplacian (m := 0) (by simpa using hf) ht).continuous
    |>.memLp_of_hasCompactSupport (hasCompactSupport_sphericalLaplacian hsupp)

/-- Support inclusion $\mathrm{supp}(\Delta_{\mathbb{S}^{n-1}} f) \subseteq \mathrm{supp}(f)$. -/
theorem tsupport_sphereLaplaceBeltrami_subset {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    tsupport (sphereLaplaceBeltrami f) ⊆ tsupport f :=
  (tsupport_smul_subset_right _ _).trans (tsupport_sphericalLaplacian_subset f)

/-- Compact support preservation under `sphereLaplaceBeltrami`. -/
theorem hasCompactSupport_sphereLaplaceBeltrami {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (sphereLaplaceBeltrami f) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_sphereLaplaceBeltrami_subset f))

/-- Smoothness preservation under `sphereLaplaceBeltrami` on $\mathbb{R}^n \setminus \{0\}$. -/
theorem contDiff_sphereLaplaceBeltrami {n : ℕ} {m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiff ℝ (m + 2) f) (ht : tsupport f ⊆ {0}ᶜ) :
    ContDiff ℝ m (sphereLaplaceBeltrami f) :=
  (contDiff_id.norm_sq ℝ).fun_smul (contDiff_sphericalLaplacian hf ht)

/-- $L^2(\mathbb{R}^n)$ membership of `sphereLaplaceBeltrami f`. -/
theorem memLp_two_sphereLaplaceBeltrami {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (sphereLaplaceBeltrami f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (contDiff_sphereLaplaceBeltrami (m := 0) (by simpa using hf) ht).continuous
    |>.memLp_of_hasCompactSupport (hasCompactSupport_sphereLaplaceBeltrami hsupp)

/-- Topological support inclusion $\mathrm{supp}(f_*) \subseteq \mathrm{supp}(f)$. -/
theorem tsupport_rellichStar_subset {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → F) :
    tsupport (rellichStar f) ⊆ tsupport f :=
  (tsupport_add _ _).trans <|
    union_subset (tsupport_radialDeriv_subset f) (tsupport_smul_subset_right _ f)

/-- Compact support preservation under `rellichStar`. -/
theorem hasCompactSupport_rellichStar {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (rellichStar f) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_rellichStar_subset f))

/-- Smoothness preservation under `rellichStar` on $\mathbb{R}^n \setminus \{0\}$. -/
theorem contDiff_rellichStar {n : ℕ} {m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ (m + 1) f) (ht : tsupport f ⊆ {0}ᶜ) : ContDiff ℝ m (rellichStar f) := by
  have hcoef : ContDiffOn ℝ m
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((n : ℝ) - 4) / (2 * ‖x‖)) {0}ᶜ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ((n : ℝ) - 4) / (2 * ‖x‖)) =
        fun x ↦ (((n : ℝ) - 4) / 2) * (‖x‖ ^ 1)⁻¹ by ext x; rw [pow_one]; ring]
    exact contDiff_const.contDiffOn.mul (contDiffOn_inv_norm_pow_compl_zero 1)
  exact (contDiff_radialDeriv hf ht).add
    (contDiff_smul_of_tsupport_subset_compl_zero hcoef (hf.of_le (by simp)) ht)

/-- $L^2(\mathbb{R}^n)$ membership of `rellichStar f`. -/
theorem memLp_two_rellichStar {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (rellichStar f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (contDiff_rellichStar (m := 0) (by simpa using hf) ht).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_rellichStar hsupp)

/-- Topological support inclusion $\mathrm{supp}(\|x\|^p f) \subseteq \mathrm{supp}(f)$. -/
theorem tsupport_norm_rpow_smul_subset {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → F) :
    tsupport (fun x ↦ (‖x‖ ^ p) • f x) ⊆ tsupport f := tsupport_smul_subset_right _ f

/-- Compact support preservation under $x \mapsto \|x\|^p f(x)$. -/
theorem hasCompactSupport_norm_rpow_smul {n : ℕ} (p : ℝ) {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (fun x ↦ (‖x‖ ^ p) • f x) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_norm_rpow_smul_subset p f))

/-- Smoothness preservation under $x \mapsto \|x\|^p f(x)$ on $\mathbb{R}^n \setminus \{0\}$. -/
theorem contDiff_norm_rpow_smul {n : ℕ} (p : ℝ) {m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiff ℝ m f) (ht : tsupport f ⊆ {0}ᶜ) :
    ContDiff ℝ m (fun x ↦ (‖x‖ ^ p) • f x) :=
  contDiff_smul_of_tsupport_subset_compl_zero (contDiffOn_norm_rpow_compl_zero p) hf ht

/-- $L^2(\mathbb{R}^n)$ membership of $x \mapsto \|x\|^p f(x)$. -/
theorem memLp_two_norm_rpow_smul {n : ℕ} (p : ℝ) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 0 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (fun x ↦ (‖x‖ ^ p) • f x) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (contDiff_norm_rpow_smul p hf ht).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_norm_rpow_smul p hsupp)

/-- Topological support inclusion $\mathrm{supp}(\|x\|^{-k} f) \subseteq \mathrm{supp}(f)$. -/
theorem tsupport_inv_norm_pow_smul_subset {n : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → F) :
    tsupport (fun x ↦ (‖x‖ ^ k)⁻¹ • f x) ⊆ tsupport f := tsupport_smul_subset_right _ f

/-- Compact support preservation under $x \mapsto (\|x\|^k)^{-1} f(x)$. -/
theorem hasCompactSupport_inv_norm_pow_smul {n : ℕ} (k : ℕ) {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (fun x ↦ (‖x‖ ^ k)⁻¹ • f x) :=
  hsupp.mono' ((subset_tsupport _).trans (tsupport_inv_norm_pow_smul_subset k f))

/-- Smoothness of $x \mapsto (\|x\|^k)^{-1} f(x)$ when $\mathrm{supp}(f) \subseteq \{0\}^c$. -/
theorem contDiff_inv_norm_pow_smul {n : ℕ} (k : ℕ) {m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiff ℝ m f) (ht : tsupport f ⊆ {0}ᶜ) :
    ContDiff ℝ m (fun x ↦ (‖x‖ ^ k)⁻¹ • f x) :=
  contDiff_smul_of_tsupport_subset_compl_zero (contDiffOn_inv_norm_pow_compl_zero k) hf ht

/-- $L^2(\mathbb{R}^n)$ membership of $x \mapsto (\|x\|^k)^{-1} f(x)$. -/
theorem memLp_two_inv_norm_pow_smul {n : ℕ} (k : ℕ) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 0 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    MemLp (fun x ↦ (‖x‖ ^ k)⁻¹ • f x) 2
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (contDiff_inv_norm_pow_smul k hf ht).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_inv_norm_pow_smul k hsupp)

/-- Punctured-space support preservation under $\Delta$. -/
theorem tsupport_laplacian_subset_compl_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (ht : tsupport f ⊆ {0}ᶜ) : tsupport (Δ f) ⊆ {0}ᶜ :=
  (TauCeti.tsupport_laplacian_subset f).trans ht

/-- Compact support preservation under the Euclidean Laplacian $\Delta$. -/
theorem hasCompactSupport_laplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hsupp : HasCompactSupport f) : HasCompactSupport (Δ f) := hsupp.laplacian

/-- Smoothness preservation under the Euclidean Laplacian $\Delta$. -/
theorem contDiff_laplacian {n : ℕ} {m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ (m + 2) f) : ContDiff ℝ m (Δ f) := hf.laplacian le_rfl

/-- $L^2(\mathbb{R}^n)$ membership of $\Delta f$ for $C^2$ functions with compact support. -/
theorem memLp_two_laplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) :
    MemLp (Δ f) 2 (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  hf.continuous_laplacian.memLp_of_hasCompactSupport hsupp.laplacian

/-! ### Laplacian decomposition, ray evaluation, and radial-spherical commutators -/

/-- Pointwise decomposition $\Delta f(x) = \Delta_r f(x) + \Delta_s f(x)$ away from $0$. -/
theorem laplacian_eq_radialLaplacian_add_sphericalLaplacian_of_ne_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    Δ f x = radialLaplacian f x + sphericalLaplacian f x := by
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap : Δ f x = ∑ j : Fin n, fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin n) ℝ)) x]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [iteratedFDeriv_two_apply]
  have hsph : sphericalLaplacian f x =
      (∑ j : Fin n, fderiv ℝ (fderiv ℝ f) x (tangentialVec j x) (tangentialVec j x)) +
        fderiv ℝ f x (∑ j : Fin n, fderiv ℝ (tangentialVec j) x (tangentialVec j x)) := by
    rw [sphericalLaplacian_apply, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sphericalDeriv_eq_fderiv_tangentialVec, funext (sphericalDeriv_eq_fderiv_tangentialVec j f)]
    exact fderiv_fderiv_apply_field hf2 (differentiableAt_tangentialVec j hx) _
  rw [hsph, sum_bilinear_tangentialVec (fderiv ℝ (fderiv ℝ f) x) hx,
    sum_fderiv_tangentialVec_self hx, ← hlap, neg_smul, map_neg, map_smul,
    ← radialDeriv_eq_fderiv_radialUnitVec, radialLaplacian_apply,
    radialDeriv_radialDeriv_of_ne_zero hf hx]
  abel_nf

/-- Pointwise decomposition
$\Delta f(x) = \Delta_r f(x) + \|x\|^{-2} \Delta_{\mathbb{S}^{n-1}} f(x)$ away from $0$. -/
theorem laplacian_eq_radialLaplacian_add_inv_norm_sq_sphereLaplaceBeltrami_of_ne_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    Δ f x = radialLaplacian f x + (‖x‖ ^ 2)⁻¹ • sphereLaplaceBeltrami f x := by
  rw [← sphericalLaplacian_eq_inv_norm_sq_sphereLaplaceBeltrami f hx,
    laplacian_eq_radialLaplacian_add_sphericalLaplacian_of_ne_zero hf hx]

/-- Global identity $\Delta f = \Delta_r f + \Delta_s f$ on $\mathbb{R}^n$ for $C^2$ maps
supported away from $0$. -/
theorem laplacian_eq_radialLaplacian_add_sphericalLaplacian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiff ℝ 2 f) (ht : tsupport f ⊆ {0}ᶜ) :
    Δ f = radialLaplacian f + sphericalLaplacian f := by
  ext x; rcases ne_or_eq x 0 with hx | rfl
  · exact laplacian_eq_radialLaplacian_add_sphericalLaplacian_of_ne_zero hf.contDiffAt hx
  · change Δ f 0 = radialLaplacian f 0 + sphericalLaplacian f 0
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (TauCeti.tsupport_laplacian_subset f h) rfl,
      image_eq_zero_of_notMem_tsupport fun h ↦ ht (tsupport_radialLaplacian_subset f h) rfl,
      image_eq_zero_of_notMem_tsupport fun h ↦ ht (tsupport_sphericalLaplacian_subset f h) rfl,
      add_zero]

/-- For $r > 0$, $(\partial_r f)(r \cdot u)$ equals `deriv (rayProfile f u) r`. -/
theorem radialDeriv_smul_sphere {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ 1 f) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ}
    (hr : 0 < r) : radialDeriv f (r • (u : EuclideanSpace ℝ (Fin n))) =
      deriv (rayProfile f (u : EuclideanSpace ℝ (Fin n))) r := by
  rw [deriv_rayProfile_of_pos f (u : EuclideanSpace ℝ (Fin n)) hr]
  have hd : HasDerivAt (fun s : ℝ ↦ f (s • (u : EuclideanSpace ℝ (Fin n))))
      (fderiv ℝ f (r • (u : EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))) r := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hf.differentiable one_ne_zero (r • (u : EuclideanSpace ℝ (Fin n)))).hasFDerivAt
        |>.comp_hasDerivAt r ((hasDerivAt_id r).smul_const (u : EuclideanSpace ℝ (Fin n)))
  rw [hd.deriv, radialDeriv_apply, norm_smul, norm_eq_of_mem_sphere u, mul_one,
    Real.norm_of_nonneg hr.le, map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Along $x = r \cdot u$ ($r > 0$), $(\Delta_r f)(r \cdot u)$ agrees with
`MeasureTheory.weightedRadialLaplacian (n - 1)` on `rayProfile f u`. -/
theorem radialLaplacian_smul_sphere {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : 0 < r) :
    radialLaplacian f (r • (u : EuclideanSpace ℝ (Fin n))) =
      MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1)
        (rayProfile f (u : EuclideanSpace ℝ (Fin n))) r := by
  have hru_norm : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  have hru_ne : r • (u : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hru_norm]; exact hr.ne')
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hdf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hd_eq : deriv (rayProfile f (u : EuclideanSpace ℝ (Fin n))) =ᶠ[𝓝 r]
      fun s : ℝ ↦ fderiv ℝ f (s • (u : EuclideanSpace ℝ (Fin n)))
        (u : EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [← radialDeriv_smul_sphere hf1 u hs, radialDeriv_apply, norm_smul, norm_eq_of_mem_sphere u,
      mul_one, Real.norm_of_nonneg hs.le, map_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hd2 : HasDerivAt
      (fun s : ℝ ↦ fderiv ℝ f (s • (u : EuclideanSpace ℝ (Fin n)))
        (u : EuclideanSpace ℝ (Fin n)))
      (fderiv ℝ (fderiv ℝ f) (r • (u : EuclideanSpace ℝ (Fin n)))
        (u : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))) r := by
    have hcomp := (hdf1.differentiable one_ne_zero (r • (u : EuclideanSpace ℝ (Fin n)))).hasFDerivAt
      |>.comp_hasDerivAt r ((hasDerivAt_id r).smul_const (u : EuclideanSpace ℝ (Fin n)))
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, id_eq, one_smul] using
      (ContinuousLinearMap.apply ℝ 𝕜 (u : EuclideanSpace ℝ (Fin n))).hasFDerivAt
        |>.comp_hasDerivAt r hcomp
  rw [radialLaplacian_apply, radialDeriv_radialDeriv_of_ne_zero hf.contDiffAt hru_ne,
    radialDeriv_smul_sphere hf1 u hr, hru_norm, MeasureTheory.weightedRadialLaplacian_apply,
    show iteratedDeriv 2 (rayProfile f (u : EuclideanSpace ℝ (Fin n))) r =
        fderiv ℝ (fderiv ℝ f) (r • (u : EuclideanSpace ℝ (Fin n)))
          (u : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq.deriv_eq, hd2.deriv]]
  simp only [map_smul, _root_.smul_apply, smul_smul]
  rw [show (r ^ 2)⁻¹ * (r * r) = 1 by rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')], one_smul]

/-- Along $x = r \cdot u$ ($r > 0$), `rellichStar f (r • u)` agrees with
`MeasureTheory.halfLineRellichStar (n - 1)` on `rayProfile f u`. -/
theorem rellichStar_smul_sphere {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 1 f)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : 0 < r) :
    rellichStar f (r • (u : EuclideanSpace ℝ (Fin n))) =
      MeasureTheory.halfLineRellichStar ((n : ℝ) - 1)
        (rayProfile f (u : EuclideanSpace ℝ (Fin n))) r := by
  rw [rellichStar_apply, radialDeriv_smul_sphere hf u hr, norm_smul, norm_eq_of_mem_sphere u,
    mul_one, Real.norm_of_nonneg hr.le, MeasureTheory.halfLineRellichStar_apply,
    rayProfile_of_pos f _ hr, show (n : ℝ) - 1 - 3 = (n : ℝ) - 4 by ring]

/-- Spherical derivatives annihilate real powers of the norm away from $0$. -/
theorem sphericalDeriv_norm_rpow_smul {n : ℕ} (j : Fin n) (p : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f x) :
    sphericalDeriv j (fun y ↦ (‖y‖ ^ p) • f y) x = (‖x‖ ^ p) • sphericalDeriv j f x := by
  rw [sphericalDeriv_eq_fderiv_tangentialVec, sphericalDeriv_eq_fderiv_tangentialVec,
    ((TauCeti.hasFDerivAt_norm_rpow_of_ne p hx).fun_smul hf.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, smul_eq_mul, inner_tangentialVec_self, mul_zero, zero_smul, add_zero]

/-- Spherical derivatives commute with inverse natural-power norm multipliers away from $0$. -/
theorem sphericalDeriv_inv_norm_pow_smul {n : ℕ} (j : Fin n) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f x) :
    sphericalDeriv j (fun y ↦ (‖y‖ ^ k)⁻¹ • f y) x = (‖x‖ ^ k)⁻¹ • sphericalDeriv j f x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ k)⁻¹ • f y) =
      fun y ↦ (‖y‖ ^ (-(k : ℝ))) • f y by
    ext y; rw [Real.rpow_neg (norm_nonneg y), Real.rpow_natCast],
    sphericalDeriv_norm_rpow_smul j (-(k : ℝ)) hx hf, Real.rpow_neg (norm_nonneg x),
    Real.rpow_natCast]

private lemma radialDeriv_norm_smul_of_ne_zero {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → F}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hg : DifferentiableAt ℝ g x) :
    radialDeriv (fun y ↦ ‖y‖ • g y) x = g x + ‖x‖ • radialDeriv g x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [radialDeriv_eq_fderiv_radialUnitVec, radialDeriv_eq_fderiv_radialUnitVec,
    ((TauCeti.hasFDerivAt_norm_of_ne hx).fun_smul hg.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, radialUnitVec, inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
  rw [show ‖x‖⁻¹ * (‖x‖⁻¹ * ‖x‖ ^ 2) = 1 by field_simp [hnx], one_smul, add_comm]

/-- Pointwise radial-spherical first-order commutator away from $0$:
$(L_j \partial_r f)(x) = (\partial_r L_j f)(x) + \|x\|^{-1} (L_j f)(x)$. -/
theorem sphericalDeriv_radialDeriv_of_ne_zero {n : ℕ} (j : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    sphericalDeriv j (radialDeriv f) x =
      radialDeriv (sphericalDeriv j f) x + ‖x‖⁻¹ • sphericalDeriv j f x := by
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : sphericalDeriv j (radialDeriv f) x =
      fderiv ℝ (fderiv ℝ f) x (tangentialVec j x) (radialUnitVec x) +
        ‖x‖⁻¹ • sphericalDeriv j f x := by
    calc sphericalDeriv j (radialDeriv f) x
      _ = fderiv ℝ (fun y ↦ fderiv ℝ f y (radialUnitVec y)) x (tangentialVec j x) := by
          rw [sphericalDeriv_eq_fderiv_tangentialVec,
            funext (radialDeriv_eq_fderiv_radialUnitVec f)]
      _ = fderiv ℝ (fderiv ℝ f) x (tangentialVec j x) (radialUnitVec x) +
            fderiv ℝ f x (fderiv ℝ radialUnitVec x (tangentialVec j x)) :=
          fderiv_fderiv_apply_field hf2 (differentiableAt_radialUnitVec hx) _
      _ = fderiv ℝ (fderiv ℝ f) x (tangentialVec j x) (radialUnitVec x) +
            ‖x‖⁻¹ • sphericalDeriv j f x := by
          rw [fderiv_radialUnitVec_of_inner_eq_zero hx (inner_tangentialVec_self j x),
            map_smul, ← sphericalDeriv_eq_fderiv_tangentialVec j f x]
  have h2 : radialDeriv (sphericalDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (radialUnitVec x) (tangentialVec j x) := by
    rw [radialDeriv_eq_fderiv_radialUnitVec, funext (sphericalDeriv_eq_fderiv_tangentialVec j f),
      fderiv_fderiv_apply_field hf2 (differentiableAt_tangentialVec j hx),
      fderiv_tangentialVec_radialUnitVec j hx, map_zero, add_zero]
  rw [h1, h2, (hf.isSymmSndFDerivAt (by simp)).eq _ _]

private lemma norm_smul_sphericalDeriv_radialDeriv_contDiffAt {n : ℕ} (j : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : x ≠ 0) :
    ‖x‖ • sphericalDeriv j (radialDeriv f) x =
      radialDeriv (fun y ↦ ‖y‖ • sphericalDeriv j f y) x := by
  have hdiff_sph : DifferentiableAt ℝ (sphericalDeriv j f) x := by
    rw [funext (sphericalDeriv_eq_fderiv_tangentialVec j f)]
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_tangentialVec j hx)
  rw [sphericalDeriv_radialDeriv_of_ne_zero j hf hx, smul_add, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul,
    radialDeriv_norm_smul_of_ne_zero hx hdiff_sph, add_comm]

/-- First-order radial-spherical intertwining relation
$\|x\| (L_j \partial_r f)(x) = \partial_r (\|y\| L_j f)(x)$ on $\mathbb{R}^n$ for $C^2$ maps. -/
theorem norm_smul_sphericalDeriv_radialDeriv {n : ℕ} (j : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ • sphericalDeriv j (radialDeriv f) x =
      radialDeriv (fun y ↦ ‖y‖ • sphericalDeriv j f y) x := by
  rcases ne_or_eq x 0 with hx | rfl
  · exact norm_smul_sphericalDeriv_radialDeriv_contDiffAt j hf.contDiffAt hx
  · simp

/-- Second-order radial-spherical intertwining relation
$\|x\| (L_j \Delta_r f)(x) = \Delta_r (\|y\| L_j f)(x)$ on $\mathbb{R}^n$ for $C^3$ maps. -/
theorem norm_smul_sphericalDeriv_radialLaplacian {n : ℕ} (j : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ • sphericalDeriv j (radialLaplacian f) x =
      radialLaplacian (fun y ↦ ‖y‖ • sphericalDeriv j f y) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialLaplacian_apply]
  · have hrf_c2 : ContDiffAt ℝ 2 (radialDeriv f) x := by
      rw [funext (radialDeriv_eq_fderiv_radialUnitVec f)]
      exact ((hf.fderiv_right (m := 2) (by norm_num)).contDiffAt).clm_apply
        ((contDiffOn_radialUnitVec_compl_zero x hx).contDiffAt
          (isOpen_compl_singleton.mem_nhds hx))
    have h1 : ‖x‖ • sphericalDeriv j (radialDeriv (radialDeriv f)) x =
        radialDeriv (radialDeriv (fun z ↦ ‖z‖ • sphericalDeriv j f z)) x := by
      rw [norm_smul_sphericalDeriv_radialDeriv_contDiffAt j hrf_c2 hx, radialDeriv_apply,
        radialDeriv_apply,
        funext (norm_smul_sphericalDeriv_radialDeriv j (hf.of_le (by norm_num)))]
    have h2 : ‖x‖ • sphericalDeriv j (fun y ↦ (((n : ℝ) - 1) / ‖y‖) • radialDeriv f y) x =
        (((n : ℝ) - 1) / ‖x‖) • radialDeriv (fun z ↦ ‖z‖ • sphericalDeriv j f z) x := by
      have hdr_diff : DifferentiableAt ℝ (radialDeriv f) x := hrf_c2.differentiableAt (by norm_num)
      have hprod_diff : DifferentiableAt ℝ (fun y ↦ (‖y‖ ^ 1)⁻¹ • radialDeriv f y) x :=
        ((hasFDerivAt_inv_norm_pow 1 hx).differentiableAt).fun_smul hdr_diff
      have hconst := (hasFDerivAt_const ((n : ℝ) - 1) x).fun_smul hprod_diff.hasFDerivAt
      have hlin : sphericalDeriv j
          (fun y ↦ ((n : ℝ) - 1) • ((‖y‖ ^ 1)⁻¹ • radialDeriv f y)) x =
          ((n : ℝ) - 1) • sphericalDeriv j (fun y ↦ (‖y‖ ^ 1)⁻¹ • radialDeriv f y) x := by
        rw [sphericalDeriv_eq_fderiv_tangentialVec, sphericalDeriv_eq_fderiv_tangentialVec,
          hconst.fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
          _root_.zero_apply, zero_smul, add_zero]
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ (((n : ℝ) - 1) / ‖y‖) • radialDeriv f y) =
          fun y ↦ ((n : ℝ) - 1) • ((‖y‖ ^ 1)⁻¹ • radialDeriv f y) by
        ext y; rw [pow_one, smul_smul, div_eq_mul_inv],
        hlin, sphericalDeriv_inv_norm_pow_smul j 1 hx hdr_diff, pow_one, smul_smul, smul_smul,
        show ‖x‖ * ((n : ℝ) - 1) * ‖x‖⁻¹ = (((n : ℝ) - 1) / ‖x‖) * ‖x‖ by ring, ← smul_smul,
        norm_smul_sphericalDeriv_radialDeriv j (hf.of_le (by norm_num)) x]
    have hadd : sphericalDeriv j (radialLaplacian f) x =
        sphericalDeriv j (radialDeriv (radialDeriv f)) x +
          sphericalDeriv j (fun y ↦ (((n : ℝ) - 1) / ‖y‖) • radialDeriv f y) x := by
      have hd1 : DifferentiableAt ℝ (radialDeriv (radialDeriv f)) x := by
        rw [funext (radialDeriv_eq_fderiv_radialUnitVec (radialDeriv f))]
        exact ((hrf_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_radialUnitVec hx)
      have hd2 : DifferentiableAt ℝ (fun y ↦ (((n : ℝ) - 1) / ‖y‖) • radialDeriv f y) x := by
        have hcoef : DifferentiableAt ℝ
            (fun y : EuclideanSpace ℝ (Fin n) ↦ ((n : ℝ) - 1) / ‖y‖) x := by
          simpa only [div_eq_mul_inv, pow_one] using
            (differentiableAt_const (𝕜 := ℝ) ((n : ℝ) - 1)).fun_mul
              (hasFDerivAt_inv_norm_pow 1 hx).differentiableAt
        exact hcoef.fun_smul (hrf_c2.differentiableAt (by norm_num))
      rw [radialLaplacian_def, sphericalDeriv_eq_fderiv_tangentialVec,
        sphericalDeriv_eq_fderiv_tangentialVec, sphericalDeriv_eq_fderiv_tangentialVec,
        (hd1.hasFDerivAt.fun_add hd2.hasFDerivAt).fderiv, _root_.add_apply]
    rw [hadd, smul_add, h1, h2, radialLaplacian_apply]

end CalculusAndRegularity

/-! ### Formal $L^2$ adjoint of $L_j$, non-negativity of $-\Delta_s$, and polar bridges -/

section AdjointAndPolarBridges

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sum_div_tangentialVec {n : ℕ} (j : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : ∑ k : Fin n, (fderiv ℝ (tangentialVec j) x (EuclideanSpace.single k 1)) k =
      -((n : ℝ) - 1) * x j / ‖x‖ ^ 2 := by
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hterm : ∀ k : Fin n,
      (fderiv ℝ (tangentialVec j) x (EuclideanSpace.single k 1)) k =
        -((EuclideanSpace.single k (1 : ℝ)) j * x k / ‖x‖ ^ 2) +
          2 * x j * (x k) ^ 2 / ‖x‖ ^ 4 - x j / ‖x‖ ^ 2 := fun k ↦ by
    rw [fderiv_tangentialVec_apply j hx, inner_single_one]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (EuclideanSpace.single k (1 : ℝ)) k = 1 by simp]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ k : Fin n, -((EuclideanSpace.single k (1 : ℝ)) j * x k / ‖x‖ ^ 2) =
      -(x j / ‖x‖ ^ 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]; congr 2
    have hite : ∀ k : Fin n, (EuclideanSpace.single k (1 : ℝ)) j * x k =
        if k = j then x j else 0 := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    simp_rw [hite]; simp
  have hs2 : ∑ k : Fin n, 2 * x j * (x k) ^ 2 / ‖x‖ ^ 4 = 2 * x j / ‖x‖ ^ 2 := by
    simp_rw [show ∀ k : Fin n, 2 * x j * (x k) ^ 2 / ‖x‖ ^ 4 =
        (2 * x j / ‖x‖ ^ 4) * (x k) ^ 2 from fun _ ↦ by ring, ← Finset.mul_sum, sum_sq_coord]
    field_simp [hnx2]
  rw [hs1, hs2, show (∑ _k : Fin n, x j / ‖x‖ ^ 2) = (n : ℝ) * x j / ‖x‖ ^ 2 by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_assoc]]; ring

private lemma fderiv_inner_rclike_apply {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → 𝕜}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ ⟪u y, v y⟫_𝕜) x w =
      ⟪fderiv ℝ u x w, v x⟫_𝕜 + ⟪u x, fderiv ℝ v x w⟫_𝕜 := by
  have hcu : HasFDerivAt (fun y ↦ RCLike.conjCLE.toContinuousLinearMap (u y))
      (RCLike.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x)) x :=
    RCLike.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hu.hasFDerivAt
  rw [show (fun y ↦ ⟪u y, v y⟫_𝕜) = fun y ↦ RCLike.conjCLE.toContinuousLinearMap (u y) * v y by
    ext y; simp [RCLike.inner_apply, mul_comm], (hcu.fun_mul' hv.hasFDerivAt).fderiv]
  simp [RCLike.inner_apply, mul_comm, add_comm]

private lemma hasCompactSupport_inner_of_or {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → 𝕜}
    (h : HasCompactSupport u ∨ HasCompactSupport v) :
    HasCompactSupport (fun x ↦ ⟪u x, v x⟫_𝕜) :=
  h.elim (fun hu ↦ hu.mono fun _ hx h0 ↦ hx (by simp [h0]))
    fun hv ↦ hv.mono fun _ hx h0 ↦ hx (by simp [h0])

private lemma contDiff_drift_smul {n : ℕ} (j : Fin n) {w : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hw : ContDiff ℝ 0 w) (htw : tsupport w ⊆ {0}ᶜ) :
    ContDiff ℝ 0 (fun x : EuclideanSpace ℝ (Fin n) ↦ (((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • w x) := by
  refine contDiff_smul_of_tsupport_subset_compl_zero ?_ hw htw
  simpa only [div_eq_mul_inv] using
    (contDiff_const.mul (contDiff_coord j)).contDiffOn.mul (contDiffOn_inv_norm_pow_compl_zero 2)

/-- Formal $L^2(\mathbb{R}^n)$ integration-by-parts identity for $L_j$ in the first slot:
$\int \langle L_j u, v\rangle = \int \langle u, -L_j v + \frac{(n - 1) x_j}{\|x\|^2} v\rangle$. -/
theorem integral_inner_sphericalDeriv_left {n : ℕ} (j : Fin n)
    {u v : EuclideanSpace ℝ (Fin n) → 𝕜} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport u ∨ HasCompactSupport v)
    (htu : tsupport u ⊆ {0}ᶜ) (htv : tsupport v ⊆ {0}ᶜ) :
    ∫ x, ⟪sphericalDeriv j u x, v x⟫_𝕜 =
      ∫ x, ⟪u x, -sphericalDeriv j v x + (((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • v x⟫_𝕜 := by
  set P : EuclideanSpace ℝ (Fin n) → 𝕜 := fun x ↦ ⟪u x, v x⟫_𝕜
  have hP_cd : ContDiff ℝ 1 P := by
    rw [show P = fun x ↦ RCLike.conjCLE.toContinuousLinearMap (u x) * v x by
      ext x; simp [P, RCLike.inner_apply, mul_comm]]
    exact (RCLike.conjCLE.toContinuousLinearMap.contDiff.comp hu).mul hv
  have hP_supp : HasCompactSupport P := hasCompactSupport_inner_of_or hsupp
  have hP_ts : tsupport P ⊆ {0}ᶜ :=
    (closure_minimal (fun _ hx ↦ subset_tsupport u fun hu0 ↦ by
      rw [Function.mem_support] at hx; exact hx (by simp [P, hu0]))
      (isClosed_tsupport u)).trans htu
  let W : Fin n → EuclideanSpace ℝ (Fin n) → 𝕜 := fun k x ↦ (tangentialVec j x k) • P x
  have hW_cd : ∀ k : Fin n, ContDiff ℝ 1 (W k) := fun k ↦
    contDiff_smul_of_tsupport_subset_compl_zero
      ((contDiff_coord k).comp_contDiffOn (contDiffOn_tangentialVec_compl_zero j)) hP_cd hP_ts
  have hW_supp : ∀ k : Fin n, HasCompactSupport (W k) := fun k ↦
    hP_supp.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ P))
  have hsum_int : ∫ x, ∑ k : Fin n, fderiv ℝ (W k) x (EuclideanSpace.single k 1) = 0 := by
    rw [integral_finsetSum _ fun k _ ↦
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hW_cd k) (hW_supp k) _]
    exact Finset.sum_eq_zero fun k _ ↦
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hW_cd k) (hW_supp k) _
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ k : Fin n, fderiv ℝ (W k) x (EuclideanSpace.single k 1) =
        ⟪sphericalDeriv j u x, v x⟫_𝕜 -
          ⟪u x, -sphericalDeriv j v x + (((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • v x⟫_𝕜 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have hu0 : u =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ htu hm rfl
      have hW0 : ∀ k : Fin n, fderiv ℝ (W k) 0 (EuclideanSpace.single k 1) = 0 := fun k ↦ by
        have hk0 : W k =ᶠ[𝓝 0] 0 := by filter_upwards [hu0] with y hy; simp [W, P, hy]
        simp [hk0.fderiv_eq]
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ htu (tsupport_sphericalDeriv_subset j u hm) rfl,
        hu0.eq_of_nhds]; simp [hW0]
    · have hterm : ∀ k : Fin n, fderiv ℝ (W k) x (EuclideanSpace.single k 1) =
          ((fderiv ℝ (tangentialVec j) x (EuclideanSpace.single k 1)) k) • P x +
            (tangentialVec j x k) •
              (⟪fderiv ℝ u x (EuclideanSpace.single k 1), v x⟫_𝕜 +
                ⟪u x, fderiv ℝ v x (EuclideanSpace.single k 1)⟫_𝕜) := fun k ↦ by
        have hvk : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ tangentialVec j y k)
            ((innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).comp
              (fderiv ℝ (tangentialVec j) x)) x :=
          (hasFDerivAt_coord k (tangentialVec j x)).comp x
            (differentiableAt_tangentialVec j hx).hasFDerivAt
        change fderiv ℝ (fun y ↦ (tangentialVec j y k) • P y) x (EuclideanSpace.single k 1) = _
        rw [(hvk.fun_smul (hP_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, coe_innerSL_apply]
        rw [real_inner_comm, inner_single_one,
          fderiv_inner_rclike_apply (hu.differentiable one_ne_zero x)
            (hv.differentiable one_ne_zero x), add_comm]
      simp_rw [hterm, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
        sum_div_tangentialVec j hx]
      have hsum_u : ∑ k : Fin n, (tangentialVec j x k) •
          ⟪fderiv ℝ u x (EuclideanSpace.single k 1), v x⟫_𝕜 =
          ⟪sphericalDeriv j u x, v x⟫_𝕜 := by
        have h1 : ∀ k : Fin n, (tangentialVec j x k) •
            ⟪fderiv ℝ u x (EuclideanSpace.single k 1), v x⟫_𝕜 =
            ⟪fderiv ℝ u x ((tangentialVec j x k) • EuclideanSpace.single k 1), v x⟫_𝕜 := fun _ ↦ by
          rw [map_smul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
            RCLike.inner_apply, RCLike.inner_apply, map_mul, RCLike.conj_ofReal]; ring
        simp_rw [h1, ← sum_inner, ← map_sum, sum_coord_smul_single,
          ← sphericalDeriv_eq_fderiv_tangentialVec]
      have hsum_v : ∑ k : Fin n, (tangentialVec j x k) •
          ⟪u x, fderiv ℝ v x (EuclideanSpace.single k 1)⟫_𝕜 =
          ⟪u x, sphericalDeriv j v x⟫_𝕜 := by
        have h1 : ∀ k : Fin n, (tangentialVec j x k) •
            ⟪u x, fderiv ℝ v x (EuclideanSpace.single k 1)⟫_𝕜 =
            ⟪u x, fderiv ℝ v x ((tangentialVec j x k) • EuclideanSpace.single k 1)⟫_𝕜 := fun _ ↦ by
          rw [map_smul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
            RCLike.inner_apply, RCLike.inner_apply]; ring
        simp_rw [h1, ← inner_sum, ← map_sum, sum_coord_smul_single,
          ← sphericalDeriv_eq_fderiv_tangentialVec]
      have hdrift : (-((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • P x =
          -⟪u x, (((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • v x⟫_𝕜 := by
        dsimp only [P]
        rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, RCLike.inner_apply,
          RCLike.inner_apply,
          show (-((n : ℝ) - 1) * x j / ‖x‖ ^ 2 : ℝ) = -(((n : ℝ) - 1) * x j / ‖x‖ ^ 2) by ring,
          RCLike.ofReal_neg]; ring
      rw [hsum_u, hsum_v, hdrift, inner_add_right, inner_neg_right]; abel_nf
  have hint_lhs : Integrable (fun x ↦ ⟪sphericalDeriv j u x, v x⟫_𝕜) :=
    ((contDiff_sphericalDeriv j (m := 0) (by simpa using hu) htu).continuous.inner hv.continuous)
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_inner_of_or (hsupp.imp (hasCompactSupport_sphericalDeriv j) id))
  have hint_rhs : Integrable
      (fun x ↦ ⟪u x, -sphericalDeriv j v x + (((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • v x⟫_𝕜) := by
    refine (hu.continuous.inner
      (((contDiff_sphericalDeriv j (m := 0) (by simpa using hv) htv).continuous.neg).add
        (contDiff_drift_smul j (hv.of_le (by norm_num)) htv).continuous))
      |>.integrable_of_hasCompactSupport (hasCompactSupport_inner_of_or ?_)
    exact hsupp.imp id fun hvc ↦ (hasCompactSupport_sphericalDeriv j hvc).neg.add
      (hvc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ v)))
  simp_rw [hpt] at hsum_int; rw [integral_sub hint_lhs hint_rhs] at hsum_int
  exact sub_eq_zero.mp hsum_int

/-- Formal $L^2(\mathbb{R}^n)$ integration-by-parts identity for $L_j$ in the second slot:
$\int \langle u, L_j v\rangle = \int \langle -L_j u + \frac{(n - 1) x_j}{\|x\|^2} u, v\rangle$. -/
theorem integral_inner_sphericalDeriv_right {n : ℕ} (j : Fin n)
    {u v : EuclideanSpace ℝ (Fin n) → 𝕜} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport u ∨ HasCompactSupport v)
    (htu : tsupport u ⊆ {0}ᶜ) (htv : tsupport v ⊆ {0}ᶜ) :
    ∫ x, ⟪u x, sphericalDeriv j v x⟫_𝕜 =
      ∫ x, ⟪-sphericalDeriv j u x + (((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • u x, v x⟫_𝕜 := by
  have h := congrArg (starRingEnd 𝕜)
    (integral_inner_sphericalDeriv_left j hv hu hsupp.symm htv htu)
  rw [← integral_conj, ← integral_conj] at h; simpa only [inner_conj_symm] using h

/-- Integration by parts for $-\Delta_s = -\sum_{j=1}^n L_j^2$ in the second slot:
$\int \langle u, -\Delta_s v\rangle = \sum_{j=1}^n \int \langle L_j u, L_j v\rangle$. -/
theorem integral_inner_neg_sphericalLaplacian_right {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → 𝕜} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hsupp : HasCompactSupport v) (htu : tsupport u ⊆ {0}ᶜ) (htv : tsupport v ⊆ {0}ᶜ) :
    ∫ x, ⟪u x, -sphericalLaplacian v x⟫_𝕜 =
      ∑ j : Fin n, ∫ x, ⟪sphericalDeriv j u x, sphericalDeriv j v x⟫_𝕜 := by
  have hv11 : ContDiff ℝ (1 + 1) v := by convert hv using 1; norm_num
  have hljv_cd : ∀ j : Fin n, ContDiff ℝ 1 (sphericalDeriv j v) := fun j ↦
    contDiff_sphericalDeriv j hv11 htv
  have hljv_supp : ∀ j : Fin n, HasCompactSupport (sphericalDeriv j v) := fun j ↦
    hasCompactSupport_sphericalDeriv j hsupp
  have hljv_ts : ∀ j : Fin n, tsupport (sphericalDeriv j v) ⊆ {0}ᶜ := fun j ↦
    (tsupport_sphericalDeriv_subset j v).trans htv
  have hint_step1 : ∀ j : Fin n,
      Integrable (fun x ↦ ⟪u x, -sphericalDeriv j (sphericalDeriv j v) x⟫_𝕜) := fun j ↦
    (hu.continuous.inner
      (contDiff_sphericalDeriv j (m := 0) (by simpa using hljv_cd j) (hljv_ts j)).continuous.neg)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_inner_of_or
        (Or.inr (hasCompactSupport_sphericalDeriv j (hljv_supp j)).neg))
  have hlhs : ∫ x, ⟪u x, -sphericalLaplacian v x⟫_𝕜 =
      ∑ j : Fin n, -∫ x, ⟪u x, sphericalDeriv j (sphericalDeriv j v) x⟫_𝕜 := by
    simp_rw [show ∀ x, ⟪u x, -sphericalLaplacian v x⟫_𝕜 =
        ∑ j : Fin n, ⟪u x, -sphericalDeriv j (sphericalDeriv j v) x⟫_𝕜 from fun _ ↦ by
      rw [sphericalLaplacian_apply, ← Finset.sum_neg_distrib, inner_sum]]
    rw [integral_finsetSum _ fun j _ ↦ hint_step1 j]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [inner_neg_right, integral_neg]
  have hi_drift : ∀ j : Fin n, Integrable
      (fun x ↦ ⟪(((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • u x, sphericalDeriv j v x⟫_𝕜) := fun j ↦
    ((contDiff_drift_smul j (hu.of_le (by norm_num)) htu).continuous.inner
      (hljv_cd j).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_inner_of_or (Or.inr (hljv_supp j)))
  have hibp : ∀ j : Fin n, -∫ x, ⟪u x, sphericalDeriv j (sphericalDeriv j v) x⟫_𝕜 =
      (∫ x, ⟪sphericalDeriv j u x, sphericalDeriv j v x⟫_𝕜) -
        ∫ x, ⟪(((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • u x, sphericalDeriv j v x⟫_𝕜 := fun j ↦ by
    rw [integral_inner_sphericalDeriv_right j hu (hljv_cd j) (Or.inr (hljv_supp j)) htu (hljv_ts j)]
    have hi1 : Integrable (fun x ↦ ⟪-sphericalDeriv j u x, sphericalDeriv j v x⟫_𝕜) :=
      ((contDiff_sphericalDeriv j (m := 0) (by simpa using hu) htu).continuous.neg.inner
        (hljv_cd j).continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_inner_of_or (Or.inr (hljv_supp j)))
    simp_rw [inner_add_left]; rw [integral_add hi1 (hi_drift j)]
    simp_rw [inner_neg_left, integral_neg]; abel_nf
  have hdrift_zero :
      ∑ j : Fin n, ∫ x, ⟪(((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • u x, sphericalDeriv j v x⟫_𝕜 = 0 := by
    rw [← integral_finsetSum _ fun j _ ↦ hi_drift j]
    have hpt0 : ∀ x : EuclideanSpace ℝ (Fin n),
        ∑ j : Fin n, ⟪(((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • u x, sphericalDeriv j v x⟫_𝕜 = 0 := by
      intro x
      simp_rw [show ∀ j : Fin n,
          ⟪(((n : ℝ) - 1) * x j / ‖x‖ ^ 2) • u x, sphericalDeriv j v x⟫_𝕜 =
            ⟪(((n : ℝ) - 1) / ‖x‖) • u x, (x j / ‖x‖) • sphericalDeriv j v x⟫_𝕜 from fun j ↦ by
        rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
          RCLike.real_smul_eq_coe_mul, RCLike.inner_apply, RCLike.inner_apply,
          map_mul, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal,
          show (((n : ℝ) - 1) * x j / ‖x‖ ^ 2 : ℝ) = (((n : ℝ) - 1) / ‖x‖) * (x j / ‖x‖) by
            rw [sq, div_mul_div_comm], RCLike.ofReal_mul]; ring,
        ← inner_sum, sum_div_norm_smul_sphericalDeriv_eq_zero, inner_zero_right]
    simp_rw [hpt0]; exact integral_zero _ _
  rw [hlhs]; simp_rw [hibp]; rw [Finset.sum_sub_distrib, hdrift_zero, sub_zero]

/-- Integration by parts for $-\Delta_s = -\sum_{j=1}^n L_j^2$ in the first slot:
$\int \langle -\Delta_s u, v\rangle = \sum_{j=1}^n \int \langle L_j u, L_j v\rangle$. -/
theorem integral_inner_neg_sphericalLaplacian_left {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → 𝕜} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport u) (htu : tsupport u ⊆ {0}ᶜ) (htv : tsupport v ⊆ {0}ᶜ) :
    ∫ x, ⟪-sphericalLaplacian u x, v x⟫_𝕜 =
      ∑ j : Fin n, ∫ x, ⟪sphericalDeriv j u x, sphericalDeriv j v x⟫_𝕜 := by
  have h := congrArg (starRingEnd 𝕜)
    (integral_inner_neg_sphericalLaplacian_right hv hu hsupp htv htu)
  rw [← integral_conj, map_sum] at h; simpa only [← integral_conj, inner_conj_symm] using h

/-- Exact quadratic-form identity
$\int \langle -\Delta_s f(x), f(x)\rangle = \sum_{j=1}^n \int \|L_j f(x)\|^2$
for $C^2$ functions with compact support in $\mathbb{R}^n \setminus \{0\}$. -/
theorem integral_inner_neg_sphericalLaplacian_self {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    ∫ x, ⟪-sphericalLaplacian f x, f x⟫_𝕜 =
      ((∑ j : Fin n, ∫ x, ‖sphericalDeriv j f x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [integral_inner_neg_sphericalLaplacian_left hf (hf.of_le one_le_two) hsupp ht ht,
    RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact (@RCLike.ofRealLI 𝕜 _).integral_comp_comm (fun x ↦ ‖sphericalDeriv j f x‖ ^ 2)

/-- Non-negativity $\Re \int_{\mathbb{R}^n} \langle -\Delta_s f(x), f(x)\rangle \ge 0$ of
$-\sum_{j=1}^n L_j^2$ on $C_0^2(\mathbb{R}^n \setminus \{0\})$. -/
theorem re_integral_inner_neg_sphericalLaplacian_self_nonneg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    0 ≤ RCLike.re (∫ x, ⟪-sphericalLaplacian f x, f x⟫_𝕜) := by
  rw [integral_inner_neg_sphericalLaplacian_self hf hsupp ht, RCLike.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h⟩⟩

private lemma rpow_sub_one_eq_pow_of_one_le {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) = r ^ ((n : ℝ) - 1) := by
  rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]

/-- Polar-coordinate decomposition of $\|G\|_{L^2(\mathbb{R}^n)}^2$ into the integral over
$\mathbb{S}^{n-1}$ of the weighted half-line norm square $\|G(\cdot\,u)\|_{L_{n-1}^2}^2$. -/
theorem integral_norm_sq_eq_integral_toSphere_weightedHalfLineNorm {n : ℕ} (hn : 1 ≤ n)
    {G : EuclideanSpace ℝ (Fin n) → 𝕜} (hG : Continuous G) (hsupp : HasCompactSupport G) :
    ∫ x, ‖G x‖ ^ 2 =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
          (rayProfile G (u : EuclideanSpace ℝ (Fin n))) ^ 2
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have hint : Integrable (fun x ↦ ‖G x‖ ^ 2) :=
    (hG.norm.pow 2).integrable_of_hasCompactSupport (hsupp.mono fun _ hx h0 ↦ hx (by simp [h0]))
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [MeasureTheory.weightedHalfLineNorm_sq]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [rayProfile_of_pos G _ hr, rpow_sub_one_eq_pow_of_one_le hn r, smul_eq_mul, mul_comm]

/-- Polar-coordinate ray bridge for $\int_{\mathbb{R}^n} \|f(x) / \|x\|^2\|^2$. -/
theorem integral_norm_inv_norm_sq_smul_sq_eq {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 0 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    ∫ x, ‖(‖x‖ ^ 2)⁻¹ • f x‖ ^ 2 =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
          (fun r ↦ (r ^ 2)⁻¹ • rayProfile f (u : EuclideanSpace ℝ (Fin n)) r) ^ 2
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [integral_norm_sq_eq_integral_toSphere_weightedHalfLineNorm hn
    (contDiff_inv_norm_pow_smul 2 hf ht).continuous (hasCompactSupport_inv_norm_pow_smul 2 hsupp)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; congr 1
  refine MeasureTheory.weightedHalfLineNorm_congr_Ioi (𝕜 := 𝕜) fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  rw [rayProfile_of_pos _ _ hr0, rayProfile_of_pos f _ hr0, norm_smul, norm_eq_of_mem_sphere u,
    mul_one, Real.norm_of_nonneg hr0.le]

/-- Polar-coordinate ray bridge for $\int_{\mathbb{R}^n} \|\Delta_r f(x)\|^2$. -/
theorem integral_norm_radialLaplacian_sq_eq {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    ∫ x, ‖radialLaplacian f x‖ ^ 2 =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1)
            (rayProfile f (u : EuclideanSpace ℝ (Fin n)))) ^ 2
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [integral_norm_sq_eq_integral_toSphere_weightedHalfLineNorm hn
    (contDiff_radialLaplacian (m := 0) (by simpa using hf) ht).continuous
    (hasCompactSupport_radialLaplacian hsupp)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; congr 1
  exact MeasureTheory.weightedHalfLineNorm_congr_Ioi (𝕜 := 𝕜) fun r hr ↦ by
    rw [rayProfile_of_pos _ _ hr, radialLaplacian_smul_sphere hf u hr]

/-- Polar-coordinate ray bridge expressing
$\Re \int_{\mathbb{R}^n} \langle \Delta_r f, \Delta_s f\rangle$ via one-dimensional weighted
half-line inner products applied to $G_j(x) = \|x\| L_j f(x)$. -/
theorem re_integral_inner_radialLaplacian_sphericalLaplacian_eq {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 3 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ {0}ᶜ) :
    RCLike.re (∫ x, ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜) =
      -∑ j : Fin n, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
          (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1)
            (rayProfile (fun x ↦ ‖x‖ • sphericalDeriv j f x) (u : EuclideanSpace ℝ (Fin n))))
          (fun r ↦ (r ^ 2)⁻¹ •
            rayProfile (fun x ↦ ‖x‖ • sphericalDeriv j f x) (u : EuclideanSpace ℝ (Fin n)) r))
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have hf12 : ContDiff ℝ (1 + 2) f := by convert hf using 1; norm_num
  have hf21 : ContDiff ℝ (2 + 1) f := by convert hf using 1; norm_num
  have hrl_c1 : ContDiff ℝ 1 (radialLaplacian f) := contDiff_radialLaplacian hf12 ht
  have hrl_ts : tsupport (radialLaplacian f) ⊆ {0}ᶜ :=
    (tsupport_radialLaplacian_subset f).trans ht
  have hneg : ∫ x, ⟪radialLaplacian f x, sphericalLaplacian f x⟫_𝕜 =
      -∫ x, ⟪radialLaplacian f x, -sphericalLaplacian f x⟫_𝕜 := by
    simp_rw [inner_neg_right, integral_neg, neg_neg]
  rw [hneg, integral_inner_neg_sphericalLaplacian_right hrl_c1 (hf.of_le (by norm_num))
    hsupp hrl_ts ht, map_neg, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  set G : EuclideanSpace ℝ (Fin n) → 𝕜 := fun x ↦ ‖x‖ • sphericalDeriv j f x
  have hljf_c2 : ContDiff ℝ 2 (sphericalDeriv j f) := contDiff_sphericalDeriv j hf21 ht
  have hljf_ts : tsupport (sphericalDeriv j f) ⊆ {0}ᶜ :=
    (tsupport_sphericalDeriv_subset j f).trans ht
  have hG_c2 : ContDiff ℝ 2 G := by
    rw [show G = fun x ↦ (‖x‖ ^ (1 : ℝ)) • sphericalDeriv j f x by ext x; simp [G]]
    exact contDiff_norm_rpow_smul 1 hljf_c2 hljf_ts
  have hG_supp : HasCompactSupport G :=
    (hasCompactSupport_sphericalDeriv j hsupp).mono'
      ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  have hG_ts : tsupport G ⊆ {0}ᶜ := (tsupport_smul_subset_right _ _).trans hljf_ts
  let H : EuclideanSpace ℝ (Fin n) → 𝕜 := fun x ↦ ⟪radialLaplacian G x, (‖x‖ ^ 2)⁻¹ • G x⟫_𝕜
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪sphericalDeriv j (radialLaplacian f) x, sphericalDeriv j f x⟫_𝕜 = H x := by
    intro x; rcases eq_or_ne x 0 with rfl | hx
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hljf_ts hm rfl, inner_zero_right]; simp [H]
    · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hcomm := norm_smul_sphericalDeriv_radialLaplacian j hf x
      rw [show sphericalDeriv j (radialLaplacian f) x = ‖x‖⁻¹ • radialLaplacian G x by
          rw [← hcomm, smul_smul, inv_mul_cancel₀ hnx, one_smul],
        show sphericalDeriv j f x = ‖x‖⁻¹ • G x by
          rw [show G x = ‖x‖ • sphericalDeriv j f x from rfl, smul_smul,
            inv_mul_cancel₀ hnx, one_smul]]
      dsimp only [H]
      rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
        RCLike.real_smul_eq_coe_mul, RCLike.inner_apply, RCLike.inner_apply,
        map_mul, RCLike.conj_ofReal,
        ← show (‖x‖⁻¹ : ℝ) * ‖x‖⁻¹ = (‖x‖ ^ 2)⁻¹ by rw [← inv_pow, sq], RCLike.ofReal_mul]; ring
  have hH_int : Integrable H :=
    ((contDiff_radialLaplacian (m := 0) (by simpa using hG_c2) hG_ts).continuous.inner
      (contDiff_inv_norm_pow_smul 2 (m := 0) (hG_c2.of_le (by norm_num)) hG_ts).continuous)
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_inner_of_or (Or.inl (hasCompactSupport_radialLaplacian hG_supp)))
  simp_rw [hpt]
  obtain ⟨hprod_int, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere H hH_int
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi H hH_int]
  set S : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → 𝕜 := fun u ↦
    MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1)
        (rayProfile G (u : EuclideanSpace ℝ (Fin n))))
      (fun r ↦ (r ^ 2)⁻¹ • rayProfile G (u : EuclideanSpace ℝ (Fin n)) r)
  have hray_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ r in Ioi (0 : ℝ),
        r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
          H (r • (u : EuclideanSpace ℝ (Fin n)))) = S u := fun u ↦ by
    dsimp only [S]; rw [MeasureTheory.weightedHalfLineInner_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    rw [rpow_sub_one_eq_pow_of_one_le hn r]; dsimp only [H]
    rw [radialLaplacian_smul_sphere hG_c2 u hr0, rayProfile_of_pos G _ hr0,
      norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le,
      RCLike.inner_apply, mul_comm]
  have hS_int : Integrable S
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    hprod_int.integral_prod_left.congr <| ae_of_all _ fun u ↦ by
      dsimp only
      rw [TauCeti.integral_volumeIoiPow _ (fun r ↦ H (r • (u : EuclideanSpace ℝ (Fin n)))),
        hray_eq u]
  simp_rw [hray_eq]
  have hre := RCLike.reCLM.integral_comp_comm hS_int
  dsimp only [Function.comp_def, RCLike.reCLM_apply] at hre
  exact hre.symm

end AdjointAndPolarBridges

end Papers.arxiv_2305_05539
