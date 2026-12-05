/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad N. Ivaki, Emanuel Milman,
   "Uniqueness of solutions to a class of isotropic curvature problems", arXiv:2304.12839,
   https://arxiv.org/abs/2304.12839, DOI: https://doi.org/10.1016/j.aim.2023.109350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2304_12839.SpectralEstimate

import PaperLib.Geometry.Convex.MixedVolume.WeightedPoincare
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Nonlinear Isotropic Minkowski Uniqueness, Dual-Curvature Corollaries, and $\sigma_k$ Rigidity

Formalizes the nonlinear isotropic Gauss-curvature and $\sigma_k$ uniqueness theorems and their
corollaries from Sections 1, 5, and 6 of M. N. Ivaki and E. Milman, *Uniqueness of solutions to a
class of isotropic curvature problems* (`arXiv:2304.12839`):

1. **Nonlinear isotropic Gauss-curvature uniqueness**: for all `n : ℕ`, if `K` is a `C²_+` convex
   body in $\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}`,
   `0 ∈ interior K`, vanishing barycenter, and $\varphi(h, \|Dh\|) \mathcal{K} = h^{n+2}$ on
   $\mathbb{S}^n$ for a $C^1$ function $\varphi : (0, \infty)^2 \to (0, \infty)$ satisfying
   $\partial_1 \varphi \ge 0$, $\partial_2 \varphi \ge 0$, and pointwise
   $\partial_1 \varphi > 0 \lor \partial_2 \varphi > 0$, then `K` is an origin-centered Euclidean
   ball.
2. **Gaussian Minkowski and $L_p$ dual-curvature corollaries**: deduces origin-centered spherical
   uniqueness for $c \exp(\frac{1}{2} \|Dh\|^2) \mathcal{K} = 1$ ($c > 0$) and for
   $h^{p-1} \|Dh\|^{n+1-q} \mathcal{K} = c$ ($p \ge -(n+1)$, $q \le n+1$, at least one strict,
   $c > 0$).
3. **Origin-symmetric nonlinear $\sigma_k$ uniqueness and $k = 0$ counterexample**: proves for
   $1 \le k < n$ that any origin-symmetric `C²_+` convex body with `C³` support function on
   $\mathbb{R}^{n+1} \setminus \{0\}$, `0 ∈ interior K`, and $h \sigma_k = \varphi(h, \|Dh\|)$
   under $k - 1 + x \partial_1(\log \varphi)(x, y) \ge 0$ and $\partial_2 \varphi(x, y) \ge 0$ is
   an origin-centered Euclidean ball, exhibits the compiling $k = 0$ counterexample on non-spherical
   origin-symmetric unimodular ellipsoids (`sigma_k_soliton_zero_counterexample`), and provides
   concrete `[Nontrivial]` active positive witnesses.

## Main declarations

- **Nonlinear Gauss-curvature uniqueness & corollaries**:
  `Papers.«arxiv-2304.12839».eq_closedBall_of_mul_gaussCurvature_eq_pow`,
  `Papers.«arxiv-2304.12839».eq_closedBall_of_exp_mul_gaussCurvature_eq_one`,
  `Papers.«arxiv-2304.12839».eq_closedBall_of_rpow_mul_gaussCurvature_eq`.
- **Origin-symmetric nonlinear $\sigma_k$ uniqueness & $k = 0$ counterexample**:
  `Papers.«arxiv-2304.12839».eq_closedBall_of_mul_principalRadiiSymm_eq`,
  `Papers.«arxiv-2304.12839».sigma_k_soliton_zero_counterexample`.
- **Concrete `[Nontrivial]` active positive witnesses**:
  `Papers.«arxiv-2304.12839».unitBall_mul_gaussCurvature_eq_pow_witness`,
  `Papers.«arxiv-2304.12839».unitBall_exp_mul_gaussCurvature_eq_one_witness`,
  `Papers.«arxiv-2304.12839».unitBall_rpow_mul_gaussCurvature_eq_witness`,
  `Papers.«arxiv-2304.12839».unitBall_mul_principalRadiiSymm_eq_witness`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{gen of Saroglou}` (`lines 89`--`91`, proof `lines 322`--`338`):
  `eq_closedBall_of_mul_gaussCurvature_eq_pow`.
- Corollary 1.4 (`lines 95`--`97`):
  `eq_closedBall_of_exp_mul_gaussCurvature_eq_one`.
- Corollary 1.5 (`lines 108`--`110`):
  `eq_closedBall_of_rpow_mul_gaussCurvature_eq`.
- `\label{sigma k soliton}` (`lines 115`--`117`, proof `lines 345`--`371`):
  `eq_closedBall_of_mul_principalRadiiSymm_eq`,
  `sigma_k_soliton_zero_counterexample`.

## Formalization notes

In Theorem 1.6 (`\label{sigma k soliton}`, `main.tex:115`,
`lines 115`--`117`, `arXiv:2304.12839v1`), the formal statement writes $k < n$ without explicitly
requiring $1 \le k$ (though the preceding prose on `line 113` writes $1 \le k < n$). At $k = 0$,
$\sigma_0 \equiv 1$, and taking $\varphi(x, y) = x$ satisfies
$0 - 1 + x \partial_1(\log \varphi) = 0 \ge 0$, $\partial_2 \varphi = 0 \ge 0$, and
$h \sigma_0 = h = \varphi(h, \|Dh\|)$ identically on every smooth origin-symmetric strictly convex
body, while the proof (`line 368`) uses strict positive definiteness of $A[h] \circ S_k(A[h])$
(which vanishes at $k = 0$ since $S_0 = 0$). This $k = 0$ case is refuted by
`Papers.«arxiv-2304.12839».sigma_k_soliton_zero_counterexample` and completed with the sharp
hypothesis `1 ≤ k` in `Papers.«arxiv-2304.12839».eq_closedBall_of_mul_principalRadiiSymm_eq`.
See `Papers/arxiv-2304.12839/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_12839

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private one-dimensional, bivariate chain-rule, and symmetry helpers -/

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Sph (n : ℕ) := sphere (0 : Euc n) 1

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

private lemma integrable_of_continuous_toSphere {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Sph n → F} (hf : Continuous f) :
    Integrable f (volume : Measure (Euc n)).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
private def eucZeroEquivReal : Euc 0 ≃ₗᵢ[ℝ] ℝ where
  toFun z := z 0
  invFun t := EuclideanSpace.single 0 t
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv z := by
    ext i; fin_cases i; simp
  right_inv t := by simp
  norm_map' z := by
    change |z 0| = ‖z‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Any compact convex body in `EuclideanSpace ℝ (Fin 1)` containing `0` in its interior and
having `barycenter = 0` is an origin-centered closed ball. -/
private lemma eq_closedBall_zero_of_barycenter_eq_zero {K : ConvexBody (Euc 0)}
    (h0 : (0 : Euc 0) ∈ interior (K : Set (Euc 0)))
    (hbary : Convex.barycenter (K : Set (Euc 0)) = 0) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc 0) r hr.le ∧
        (K : Set (Euc 0)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc 0)) = Metric.sphere 0 r := by
  let L : Euc 0 ≃ₗᵢ[ℝ] ℝ := eucZeroEquivReal
  let S : Set ℝ := L '' (K : Set (Euc 0))
  have hS_conv : Convex ℝ S := K.convex.linear_image L.toLinearMap
  have hS_comp : IsCompact S := K.isCompact.image L.continuous
  have h0_K : (0 : Euc 0) ∈ (K : Set (Euc 0)) := interior_subset h0
  have hS_ne : S.Nonempty := ⟨L 0, 0, h0_K, rfl⟩
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have ha_mem : a ∈ S := hS_comp.sInf_mem hS_ne
  have hb_mem : b ∈ S := hS_comp.sSup_mem hS_ne
  have hS_eq : S = Icc a b := Subset.antisymm
    (fun t ht ↦ ⟨csInf_le hS_comp.bddBelow ht, le_csSup hS_comp.bddAbove ht⟩)
    (by
      have hle : a ≤ b := csInf_le hS_comp.bddBelow hb_mem
      rw [← segment_eq_Icc hle]
      exact hS_conv.segment_subset ha_mem hb_mem)
  have h0_intS : (0 : ℝ) ∈ interior S := by
    have himg : S = L.toHomeomorph '' (K : Set (Euc 0)) := rfl
    rw [himg, ← L.toHomeomorph.image_interior]
    exact ⟨0, h0, L.map_zero⟩
  rw [hS_eq, interior_Icc] at h0_intS
  have hab : a < b := h0_intS.1.trans h0_intS.2
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hpre : L ⁻¹' S = (K : Set (Euc 0)) := L.toEquiv.preimage_image (K : Set (Euc 0))
  have hmeasS : MeasurableSet S := hS_comp.isClosed.measurableSet
  have hvol_eq :
      (volume : Measure ℝ).real S = (volume : Measure (Euc 0)).real (K : Set (Euc 0)) := by
    simp only [Measure.real, ← hmp.measure_preimage hmeasS.nullMeasurableSet, hpre]
  have hint_eq : ∫ t in S, t = L (∫ x in (K : Set (Euc 0)), x) := by
    have hmap : Measure.map L (volume.restrict (K : Set (Euc 0))) = volume.restrict S := by
      rw [← hpre]; exact (hmp.restrict_preimage hmeasS).map_eq
    rw [← hmap, integral_map L.continuous.measurable.aemeasurable (f := fun t : ℝ ↦ t)
      aestronglyMeasurable_id]
    exact L.toContinuousLinearMap.integral_comp_comm
      (continuousOn_id.integrableOn_compact (μ := (volume : Measure (Euc 0))) K.isCompact)
  have hbaryS : Convex.barycenter S = 0 := by
    rw [Convex.barycenter_def, hvol_eq, hint_eq, ← map_smul, ← Convex.barycenter_def, hbary,
      map_zero]
  rw [hS_eq, Convex.barycenter_Icc hab] at hbaryS
  have ha_eq : a = -b := by linarith
  have hb_pos : 0 < b := h0_intS.2
  have hcoe : (K : Set (Euc 0)) = Metric.closedBall 0 b := by
    ext z
    have hz_mem : z ∈ (K : Set (Euc 0)) ↔ L z ∈ S :=
      ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ L.injective hwz ▸ hw⟩
    rw [hz_mem, hS_eq, ha_eq, mem_Icc, Metric.mem_closedBall, dist_zero_right, ← L.norm_map,
      Real.norm_eq_abs, abs_le]
  exact ⟨b, hb_pos, SetLike.coe_injective (by rw [coe_closedBall, hcoe]),
    hcoe, by rw [hcoe, frontier_closedBall 0 hb_pos.ne']⟩

/-- Partial derivative along the first argument of a `C¹` bivariate function on `(0, ∞)²`. -/
private lemma hasDerivAt_comp₂_fst {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ φ t y) (fderiv ℝ (Function.uncurry φ) (x, y) (1, 0)) x := by
  have hmem : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hx, hy⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (x, y) :=
    (hφ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)).differentiableAt one_ne_zero
  have hι : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x := by
    simpa using ((ContinuousLinearMap.inl ℝ ℝ ℝ).hasDerivAt (x := x)).add_const (0, y)
  exact hdiff.hasFDerivAt.comp_hasDerivAt x hι

/-- Partial derivative along the second argument of a `C¹` bivariate function on `(0, ∞)²`. -/
private lemma hasDerivAt_comp₂_snd {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ φ x t) (fderiv ℝ (Function.uncurry φ) (x, y) (0, 1)) y := by
  have hmem : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hx, hy⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (x, y) :=
    (hφ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)).differentiableAt one_ne_zero
  have hι : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y := by
    simpa using ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasDerivAt (x := y)).const_add (x, 0)
  exact hdiff.hasFDerivAt.comp_hasDerivAt y hι

/-- Logarithmic partial derivative identity `∂₁(log φ)(x, y) = (φ x y)⁻¹ * ∂₁φ(x, y)` on
`(0, ∞)²`. -/
private lemma deriv_log_comp₂_fst {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0))
    (hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun t ↦ Real.log (φ t y)) x = (φ x y)⁻¹ * deriv (fun t ↦ φ t y) x := by
  have hd₁ := hasDerivAt_comp₂_fst hφ hx hy
  rw [hd₁.deriv]
  exact ((Real.hasDerivAt_log (hφ_pos x y hx hy).ne').comp x hd₁).deriv

/-- `C¹` regularity on `S^n` of `y ↦ φ (f y) (g y)` for positive `C¹` functions `f, g`. -/
private lemma contMDiff_comp₂ {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {f g : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g)
    (hf_pos : ∀ y : Sph n, 0 < f y) (hg_pos : ∀ y : Sph n, 0 < g y) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun y : Sph n ↦ φ (f y) (g y)) := fun y ↦ by
  have hmem : (f y, g y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hf_pos y, hg_pos y⟩
  exact (hφ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)).contMDiffAt.comp y
    ((hf y).prodMk_space (hg y))

/-- Continuity on `S^n` of `y ↦ deriv (fun t ↦ φ t (g y)) (f y)` for continuous positive `f, g`. -/
private lemma continuous_deriv_comp₂_fst {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {f g : Sph n → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_pos : ∀ y : Sph n, 0 < f y) (hg_pos : ∀ y : Sph n, 0 < g y) :
    Continuous (fun y : Sph n ↦ deriv (fun t ↦ φ t (g y)) (f y)) := by
  have hfd_cont : Continuous (fun y : Sph n ↦ fderiv ℝ (Function.uncurry φ) (f y, g y)) :=
    (hφ.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) le_rfl).comp_continuous
      (hf.prodMk hg) (fun y ↦ ⟨hf_pos y, hg_pos y⟩)
  exact (hfd_cont.clm_apply continuous_const).congr fun y ↦
    (hasDerivAt_comp₂_fst hφ (hf_pos y) (hg_pos y)).deriv.symm

/-- Continuity on `S^n` of `y ↦ deriv (fun t ↦ φ (f y) t) (g y)` for continuous positive `f, g`. -/
private lemma continuous_deriv_comp₂_snd {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {f g : Sph n → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_pos : ∀ y : Sph n, 0 < f y) (hg_pos : ∀ y : Sph n, 0 < g y) :
    Continuous (fun y : Sph n ↦ deriv (fun t ↦ φ (f y) t) (g y)) := by
  have hfd_cont : Continuous (fun y : Sph n ↦ fderiv ℝ (Function.uncurry φ) (f y, g y)) :=
    (hφ.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) le_rfl).comp_continuous
      (hf.prodMk hg) (fun y ↦ ⟨hf_pos y, hg_pos y⟩)
  exact (hfd_cont.clm_apply continuous_const).congr fun y ↦
    (hasDerivAt_comp₂_snd hφ (hf_pos y) (hg_pos y)).deriv.symm

/-- **Bivariate Riemannian gradient chain rule** on `S^n` for `y ↦ φ (f y) (g y)`. -/
private lemma mgradient_comp₂ {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {f g : Sph n → ℝ} {x : Sph n}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g x)
    (hfx : 0 < f x) (hgx : 0 < g x) :
    mgradient (𝓡 n) (fun y : Sph n ↦ φ (f y) (g y)) x =
      deriv (fun t ↦ φ t (g x)) (f x) • mgradient (𝓡 n) f x +
        deriv (fun t ↦ φ (f x) t) (g x) • mgradient (𝓡 n) g x := by
  have hmem : (f x, g x) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hfx, hgx⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (f x, g x) :=
    (hφ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)).differentiableAt one_ne_zero
  have hd₁ := (hasDerivAt_comp₂_fst hφ hfx hgx).deriv
  have hd₂ := (hasDerivAt_comp₂_snd hφ hfx hgx).deriv
  have hpair : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ × ℝ) (fun y : Sph n ↦ (f y, g y)) x
      ((mvfderiv (𝓡 n) f x).prod (mvfderiv (𝓡 n) g x)) :=
    hf.hasMFDerivAt.prodMk hg.hasMFDerivAt
  have hpair_mv : mvfderiv (𝓡 n) (fun y : Sph n ↦ (f y, g y)) x =
      (mvfderiv (𝓡 n) f x).prod (mvfderiv (𝓡 n) g x) :=
    ContinuousLinearMap.ext fun w ↦ by
      rw [mvfderiv_apply_eq_mfderiv_apply _ x w, hpair.mfderiv]; rfl
  have hcomp_eq : (fun y : Sph n ↦ φ (f y) (g y)) =
      (Function.uncurry φ) ∘ (fun y : Sph n ↦ (f y, g y)) := rfl
  refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_mgradient, inner_mgradient,
    hcomp_eq, TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := fun y : Sph n ↦ (f y, g y))
      (φ := Function.uncurry φ) hdiff hpair.mdifferentiableAt,
    hpair_mv, ContinuousLinearMap.prod_apply, hd₁, hd₂]
  set L := fderiv ℝ (Function.uncurry φ) (f x, g x)
  set a := mvfderiv (𝓡 n) f x v
  set b := mvfderiv (𝓡 n) g x v
  have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hdecomp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma contDiffOn_gradient_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) : ContDiffOn ℝ 1 (gradient K.innerSupportFun) ({0}ᶜ : Set (Euc n)) :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hy ↦ (((isC2Plus_iff.mp hK).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hy)).fderiv_right (m := 1) le_rfl).contDiffWithinAt)

private lemma continuous_gradient_sphere {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) :
    Continuous (fun x : Sph n ↦ gradient K.innerSupportFun x.1) :=
  (contDiffOn_gradient_innerSupportFun hK).continuousOn.comp_continuous continuous_subtype_val
    sphere_val_ne_zero

private lemma continuous_fderiv_gradient_sphere {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) : Continuous (fun x : Sph n ↦ fderiv ℝ (gradient K.innerSupportFun) x.1) :=
  ((contDiffOn_gradient_innerSupportFun hK).continuousOn_fderiv_of_isOpen
    isClosed_singleton.isOpen_compl le_rfl).comp_continuous continuous_subtype_val
    sphere_val_ne_zero

/-- Evenness of `innerSupportFun` for an origin-symmetric convex body. -/
private lemma innerSupportFun_neg_eq_of_isOriginSymmetric {n : ℕ} {K : ConvexBody (Euc n)}
    (hsym : K.IsOriginSymmetric) (z : Euc n) :
    K.innerSupportFun (-z) = K.innerSupportFun z := by
  rw [innerSupportFun_def, innerSupportFun_def]
  congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨y, hy, hyr⟩ ↦ ⟨-y, hsym.neg_mem hy,
      by rw [inner_neg_left]; rw [inner_neg_right] at hyr; exact hyr⟩,
    fun ⟨y, hy, hyr⟩ ↦ ⟨-y, hsym.neg_mem hy,
      by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hyr⟩⟩

/-- Oddness of `gradient K.innerSupportFun` on `{0}ᶜ` for an origin-symmetric `C²_+` convex body. -/
private lemma gradient_innerSupportFun_neg_of_isOriginSymmetric {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (hsym : K.IsOriginSymmetric) {z : Euc n} (hz : z ≠ 0) :
    gradient K.innerSupportFun (-z) = -gradient K.innerSupportFun z := by
  have hK2 := (isC2Plus_iff.mp hK).1
  have hd_pos : DifferentiableAt ℝ K.innerSupportFun z :=
    (hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt (by norm_num)
  have hd_neg : DifferentiableAt ℝ K.innerSupportFun (-z) :=
    (hK2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (neg_ne_zero.mpr hz))).differentiableAt (by norm_num)
  have hneg_clm : HasFDerivAt (Neg.neg : Euc n → Euc n) (-ContinuousLinearMap.id ℝ (Euc n)) z :=
    (-ContinuousLinearMap.id ℝ (Euc n)).hasFDerivAt
  have hcomp := hd_neg.hasGradientAt.hasFDerivAt.comp z hneg_clm
  have heven : (K.innerSupportFun ∘ Neg.neg) = K.innerSupportFun :=
    funext (innerSupportFun_neg_eq_of_isOriginSymmetric hsym)
  rw [heven] at hcomp
  have hfd_eq := hcomp.unique hd_pos.hasGradientAt.hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv := congrArg (fun L : Euc n →L[ℝ] ℝ ↦ L v) hfd_eq
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, inner_neg_right,
    inner_neg_left] at hv ⊢
  linarith

/-- Evenness of `fderiv ℝ (gradient K.innerSupportFun)` on `{0}ᶜ` for an origin-symmetric `C²_+`
convex body. -/
private lemma fderiv_gradient_innerSupportFun_neg_of_isOriginSymmetric {n : ℕ}
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (hsym : K.IsOriginSymmetric) {z : Euc n}
    (hz : z ≠ 0) :
    fderiv ℝ (gradient K.innerSupportFun) (-z) = fderiv ℝ (gradient K.innerSupportFun) z := by
  have hg1 := contDiffOn_gradient_innerSupportFun hK
  have hd_pos : DifferentiableAt ℝ (gradient K.innerSupportFun) z :=
    (hg1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt one_ne_zero
  have hd_neg : DifferentiableAt ℝ (gradient K.innerSupportFun) (-z) :=
    (hg1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (neg_ne_zero.mpr hz))).differentiableAt one_ne_zero
  have hneg_clm : HasFDerivAt (Neg.neg : Euc n → Euc n) (-ContinuousLinearMap.id ℝ (Euc n)) z :=
    (-ContinuousLinearMap.id ℝ (Euc n)).hasFDerivAt
  have hcomp := hd_neg.hasFDerivAt.comp z hneg_clm
  have hev : (gradient K.innerSupportFun ∘ Neg.neg) =ᶠ[𝓝 z] (-gradient K.innerSupportFun) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
    exact gradient_innerSupportFun_neg_of_isOriginSymmetric hK hsym hw
  have hneg := (hd_pos.hasFDerivAt.neg).congr_of_eventuallyEq hev
  have hfd_eq := hcomp.unique hneg
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := congrArg (fun L : Euc n →L[ℝ] Euc n ↦ L (-v)) hfd_eq
  simpa using hv

/-- Antipodal invariance of `principalRadiiSymm` for an origin-symmetric `C²_+` convex body. -/
private lemma principalRadiiSymm_neg_of_isOriginSymmetric {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (hsym : K.IsOriginSymmetric) (k : ℕ) (x : Sph n) :
    principalRadiiSymm k K (-x) = principalRadiiSymm k K x := by
  let W₁ := (ℝ ∙ (-x : Sph n).1)ᗮ
  let W₂ := (ℝ ∙ x.1)ᗮ
  have hmem (v : Euc n) : v ∈ W₁ ↔ v ∈ W₂ := by
    change v ∈ (ℝ ∙ (-x.1))ᗮ ↔ v ∈ (ℝ ∙ x.1)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_neg_left, neg_eq_zero]
  let e : W₁ ≃ₗ[ℝ] W₂ :=
    { toFun := fun u ↦ ⟨u.1, (hmem u.1).mp u.2⟩
      invFun := fun v ↦ ⟨v.1, (hmem v.1).mpr v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconj : e.conj (tangentialHessian K.innerSupportFun (-x : Sph n).1) =
      tangentialHessian K.innerSupportFun x.1 := by
    refine LinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    let v' : W₁ := ⟨v.1, (hmem v.1).mpr v.2⟩
    change ⟪(tangentialHessian K.innerSupportFun (-x : Sph n).1 (e.symm u)).1, v'.1⟫_ℝ =
      ⟪tangentialHessian K.innerSupportFun x.1 u, v⟫_ℝ
    rw [← Submodule.coe_inner, inner_tangentialHessian_eq, inner_tangentialHessian_eq]
    change ⟪fderiv ℝ (gradient K.innerSupportFun) (-x.1) u.1, v.1⟫_ℝ =
      ⟪fderiv ℝ (gradient K.innerSupportFun) x.1 u.1, v.1⟫_ℝ
    rw [fderiv_gradient_innerSupportFun_neg_of_isOriginSymmetric hK hsym (sphere_val_ne_zero x)]
  rw [principalRadiiSymm_def, principalRadiiSymm_def, ← hconj, LinearMap.elemSymm_conj]

/-- Vanishing of $\int_{\mathbb{S}^n} (h \sigma_k) Dh\, d\mu$ for any origin-symmetric `C²_+`
convex body. -/
private lemma integral_principalRadiiSymm_gradient_eq_zero_of_isOriginSymmetric {n : ℕ}
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (hsym : K.IsOriginSymmetric) (k : ℕ) :
    ∫ x : Sph n, (K.innerSupportFun x.1 * principalRadiiSymm k K x) •
        gradient K.innerSupportFun x.1 ∂(volume : Measure (Euc n)).toSphere = 0 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let F : Sph n → Euc n := fun x ↦
    (K.innerSupportFun x.1 * principalRadiiSymm k K x) • gradient K.innerSupportFun x.1
  have hF_cont : Continuous F :=
    ((contMDiff_innerSupportFun_sphere hK).continuous.mul
        (continuous_principalRadiiSymm hK k)).smul
      (continuous_gradient_sphere hK)
  let L : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.neg ℝ
  let negSph : Sph n → Sph n := fun x ↦ -x
  have hmap : Measure.map negSph σ = σ := by
    have hm := L.map_toSphere (μ := (volume : Measure (Euc n)))
    rwa [L.measurePreserving.map_eq] at hm
  have hmeas : Measurable negSph := continuous_neg.measurable
  have hF_odd (x : Sph n) : F (-x) = -F x := by
    dsimp only [F]
    change (K.innerSupportFun (-x.1) * principalRadiiSymm k K (-x)) •
        gradient K.innerSupportFun (-x.1) = _
    rw [innerSupportFun_neg_eq_of_isOriginSymmetric hsym x.1,
      principalRadiiSymm_neg_of_isOriginSymmetric hK hsym k x,
      gradient_innerSupportFun_neg_of_isOriginSymmetric hK hsym (sphere_val_ne_zero x), smul_neg]
  have heq_neg : ∫ x : Sph n, F x ∂σ = -∫ x : Sph n, F x ∂σ := by
    calc ∫ x : Sph n, F x ∂σ
        = ∫ y : Sph n, F y ∂(Measure.map negSph σ) := by rw [hmap]
      _ = ∫ x : Sph n, F (-x) ∂σ := integral_map hmeas.aemeasurable hF_cont.aestronglyMeasurable
      _ = ∫ x : Sph n, -F x ∂σ := integral_congr_ae (.of_forall hF_odd)
      _ = -∫ x : Sph n, F x ∂σ := integral_neg F
  have htwo : (2 : ℝ) • ∫ x : Sph n, F x ∂σ = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr heq_neg
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private def ambientNewton {n : ℕ} (K : ConvexBody (Euc n)) : ℕ → Sph n → Euc n → Euc n
  | 0, _, _ => 0
  | k + 1, x, z =>
      principalRadiiSymm k K x • z -
        fderiv ℝ (gradient K.innerSupportFun) x.1 (ambientNewton K k x z)

private lemma coe_newtonTensor_tangentialHessian_eq {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (k : ℕ) (x : Sph n) (u : (ℝ ∙ x.1)ᗮ) :
    ((LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1) u : (ℝ ∙ x.1)ᗮ) : Euc n) =
      ambientNewton K k x u.1 := by
  induction k with
  | zero => simp [ambientNewton]
  | succ k ih =>
    rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.coe_sub, Submodule.coe_smul,
      coe_tangentialHessian_eq (isC2Plus_iff.mp hK).1
        (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x), ih,
      ← principalRadiiSymm_def]
    rfl

private lemma continuous_ambientNewton {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (k : ℕ)
    {z : Sph n → Euc n} (hz : Continuous z) :
    Continuous (fun x : Sph n ↦ ambientNewton K k x (z x)) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact ((continuous_principalRadiiSymm hK k).smul hz).sub
      ((continuous_fderiv_gradient_sphere hK).clm_apply ih)

private lemma continuous_coe_mgradient_innerSupportFun {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) :
    Continuous (fun x : Sph n ↦
      (sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x) : Euc n)) := by
  refine ((continuous_gradient_sphere hK).sub
    ((contMDiff_innerSupportFun_sphere hK).continuous.smul continuous_subtype_val)).congr
      fun x ↦ ?_
  have hdecomp := gradient_innerSupportFun_eq_add_mgradient hK x
  exact (eq_sub_of_add_eq' hdecomp.symm).symm

private lemma continuous_inner_newtonTensor_mgradient_innerSupportFun {n : ℕ}
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (m : ℕ) :
    Continuous (fun x : Sph n ↦
      ⟪LinearMap.newtonTensor m (tangentialHessian K.innerSupportFun x.1)
          (sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x)),
        sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x)⟫_ℝ) := by
  have hw := continuous_coe_mgradient_innerSupportFun hK
  refine ((continuous_ambientNewton hK m hw).inner (𝕜 := ℝ) hw).congr fun x ↦ ?_
  change ⟪ambientNewton K m x _, _⟫_ℝ = _
  rw [← coe_newtonTensor_tangentialHessian_eq hK, Submodule.coe_inner]

private lemma continuous_inner_comp_newtonTensor_mgradient_innerSupportFun {n : ℕ}
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (k : ℕ) :
    Continuous (fun x : Sph n ↦
      ⟪sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x),
        (tangentialHessian K.innerSupportFun x.1 ∘ₗ
          LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1))
          (sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x))⟫_ℝ) := by
  refine (((continuous_principalRadiiSymm hK k).mul
      (continuous_norm_sq_mgradient
        ((contMDiff_innerSupportFun_sphere hK).of_le one_le_two))).sub
    (continuous_inner_newtonTensor_mgradient_innerSupportFun hK (k + 1))).congr fun x ↦ ?_
  let T := tangentialHessian K.innerSupportFun x.1
  let w := sphereTangentEquiv x (mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x)
  have hrec : (T ∘ₗ LinearMap.newtonTensor k T) w =
      principalRadiiSymm k K x • w - LinearMap.newtonTensor (k + 1) T w := by
    rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ← principalRadiiSymm_def, sub_sub_cancel]
  change principalRadiiSymm k K x *
      ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 -
      ⟪LinearMap.newtonTensor (k + 1) T w, w⟫_ℝ = ⟪w, (T ∘ₗ LinearMap.newtonTensor k T) w⟫_ℝ
  rw [hrec, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    LinearIsometryEquiv.norm_map, real_inner_comm (LinearMap.newtonTensor (k + 1) T w) w]

end Helpers

/-! ### Section 1: Nonlinear isotropic Gauss-curvature uniqueness & dual-curvature corollaries -/

section NonlinearGaussCurvature

variable {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Nonlinear Isotropic Gauss-Curvature Uniqueness**: for every `n : ℕ` and any `C²_+` convex
body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$,
`0 ∈ interior K`, and $\mathrm{barycenter}(K) = 0$, if $\varphi : (0, \infty)^2 \to (0, \infty)$ is
$C^1$ with $\partial_1 \varphi \ge 0$, $\partial_2 \varphi \ge 0$, and pointwise
$\partial_1 \varphi > 0 \lor \partial_2 \varphi > 0$, and
$\varphi(h(x), \|Dh(x)\|) \mathcal{K}(x) = h(x)^{n+2}$ on $\mathbb{S}^n$, then `K` is an
origin-centered Euclidean ball. -/
theorem eq_closedBall_of_mul_gaussCurvature_eq_pow (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbary : Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0)
    {φ : ℝ → ℝ → ℝ}
    (hφ_diff : ContDiffOn ℝ 1 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y)
    (hφ₁ : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ t y) x)
    (hφ₂ : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y)
    (hφ_strict : ∀ x y : ℝ, 0 < x → 0 < y →
      0 < deriv (fun t ↦ φ t y) x ∨ 0 < deriv (fun t ↦ φ x t) y)
    (heq : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      φ (K.innerSupportFun x.1) ‖gradient K.innerSupportFun x.1‖ * K.gaussCurvature x =
        K.innerSupportFun x.1 ^ (n + 2)) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le ∧
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r ∧
        frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact eq_closedBall_zero_of_barycenter_eq_zero h0 hbary
  · let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
    let g : Sph n → ℝ := fun y ↦ ‖gradient K.innerSupportFun y.1‖
    let ψ : Sph n → ℝ := fun y ↦ φ (h y) (g y)
    have hh_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 h := (contMDiff_innerSupportFun_sphere hK).of_le one_le_two
    have hg_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g := contMDiff_norm_gradient_innerSupportFun hK h0
    have hh_pos (y : Sph n) : 0 < h y := innerSupportFun_pos_of_zero_mem_interior h0 y
    have hg_pos (y : Sph n) : 0 < g y := norm_gradient_innerSupportFun_pos hK h0 y
    have hψ_pos (y : Sph n) : 0 < ψ y := hφ_pos (h y) (g y) (hh_pos y) (hg_pos y)
    have hψ_mdiff : MDifferentiable (𝓡 n) 𝓘(ℝ) ψ :=
      (contMDiff_comp₂ hφ_diff hh_c1 hg_c1 hh_pos hg_pos).mdifferentiable one_ne_zero
    have hratio_eq :
        (fun y : Sph n ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) =
          fun y : Sph n ↦ Real.log (ψ y) := funext fun y ↦ congrArg Real.log <| by
      rw [div_eq_iff (hK.gaussCurvature_ne_zero y)]
      exact (heq y).symm
    obtain ⟨c, hc_pos, hc_hess⟩ := exists_pos_le_inner_tangentialHessian hK
    let w : Sph n → ℝ := fun x ↦
      (deriv (fun t ↦ φ t (g x)) (h x) + deriv (fun t ↦ φ (h x) t) (g x) * (c / g x)) *
        (h x ^ n)⁻¹
    have hw_cont : Continuous w :=
      ((continuous_deriv_comp₂_fst hφ_diff hh_c1.continuous hg_c1.continuous hh_pos hg_pos).add
        ((continuous_deriv_comp₂_snd hφ_diff hh_c1.continuous hg_c1.continuous hh_pos hg_pos).mul
          (continuous_const.div hg_c1.continuous (fun x ↦ (hg_pos x).ne')))).mul
        ((hh_c1.continuous.pow n).inv₀ fun x ↦ pow_ne_zero n (hh_pos x).ne')
    have hw_pos (x : Sph n) : 0 < w x := by
      have hd₁_nn := hφ₁ (h x) (g x) (hh_pos x) (hg_pos x)
      have hd₂_nn := hφ₂ (h x) (g x) (hh_pos x) (hg_pos x)
      have hcg_pos : 0 < c / g x := div_pos hc_pos (hg_pos x)
      have hsum_pos : 0 < deriv (fun t ↦ φ t (g x)) (h x) +
          deriv (fun t ↦ φ (h x) t) (g x) * (c / g x) := by
        rcases hφ_strict (h x) (g x) (hh_pos x) (hg_pos x) with hd₁_pos | hd₂_pos
        · exact add_pos_of_pos_of_nonneg hd₁_pos (mul_nonneg hd₂_nn hcg_pos.le)
        · exact add_pos_of_nonneg_of_pos hd₁_nn (mul_pos hd₂_pos hcg_pos)
      exact mul_pos hsum_pos (inv_pos.mpr (pow_pos (hh_pos x) n))
    have hpt_ge (x : Sph n) :
        w x * ‖mgradient (𝓡 n) h x‖ ^ 2 ≤
          ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
              (sphereTangentEquiv x (mgradient (𝓡 n)
                (fun y : Sph n ↦
                  Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x) : Euc n)⟫_ℝ *
            (K.innerSupportFun x.1 / K.gaussCurvature x) := by
      rw [hratio_eq]
      have hlog_grad : mgradient (𝓡 n) (Real.log ∘ ψ) x = (ψ x)⁻¹ • mgradient (𝓡 n) ψ x :=
        mgradient_comp_hasDerivAt (Real.hasDerivAt_log (hψ_pos x).ne') (hψ_mdiff x)
      let vψ := sphereTangentEquiv x (mgradient (𝓡 n) ψ x)
      have horth : ⟪x.1, (vψ : Euc n)⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp vψ.2
      have hX_inner :
          ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
              (sphereTangentEquiv x (mgradient (𝓡 n) (Real.log ∘ ψ) x) : Euc n)⟫_ℝ =
            h x * (ψ x)⁻¹ * ⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) ψ x⟫_ℝ := by
        rw [hlog_grad, map_smul, Submodule.coe_smul, real_inner_smul_right,
          gradient_innerSupportFun_eq_add_mgradient hK x, smul_add, inner_add_left, smul_smul,
          real_inner_smul_left, horth, mul_zero, zero_add, real_inner_smul_left,
          ← Submodule.coe_inner, (sphereTangentEquiv x).inner_map_map]
        dsimp only [h, Function.comp_apply]; ring
      have hcone_eq : K.innerSupportFun x.1 / K.gaussCurvature x =
          ψ x * (h x ^ (n + 1))⁻¹ := by
        have hK_ne := hK.gaussCurvature_ne_zero x
        have hh_ne := (hh_pos x).ne'
        have hx_eq := heq x
        rw [div_eq_iff hK_ne]
        have hmul : ψ x * (h x ^ (n + 1))⁻¹ * K.gaussCurvature x =
            (ψ x * K.gaussCurvature x) * (h x ^ (n + 1))⁻¹ := by ring
        rw [hmul]
        dsimp only [ψ, h, g, Function.comp_apply]
        rw [hx_eq, pow_succ]
        dsimp only [h, Function.comp_apply] at hh_ne
        field_simp [hh_ne]
      have hψ_grad := mgradient_comp₂ hφ_diff (hh_c1.mdifferentiable one_ne_zero x)
        (hg_c1.mdifferentiable one_ne_zero x) (hh_pos x) (hg_pos x)
      have hg_hess : (c / g x) * ‖mgradient (𝓡 n) h x‖ ^ 2 ≤
          ⟪mgradient (𝓡 n) g x, mgradient (𝓡 n) h x⟫_ℝ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hg_pos x), mul_comm _ (g x),
          norm_gradient_mul_inner_mgradient_norm_gradient_eq hK h0 x]
        simpa [LinearIsometryEquiv.norm_map] using
          hc_hess x (sphereTangentEquiv x (mgradient (𝓡 n) h x))
      have hin_ge :
          (deriv (fun t ↦ φ t (g x)) (h x) + deriv (fun t ↦ φ (h x) t) (g x) * (c / g x)) *
              ‖mgradient (𝓡 n) h x‖ ^ 2 ≤
            ⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) ψ x⟫_ℝ := by
        rw [hψ_grad, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm (mgradient (𝓡 n) g x) (mgradient (𝓡 n) h x)]
        have hd₂_nn := hφ₂ (h x) (g x) (hh_pos x) (hg_pos x)
        nlinarith [mul_le_mul_of_nonneg_left hg_hess hd₂_nn]
      change w x * ‖mgradient (𝓡 n) h x‖ ^ 2 ≤
        ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
            (sphereTangentEquiv x (mgradient (𝓡 n) (Real.log ∘ ψ) x) : Euc n)⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)
      rw [hX_inner, hcone_eq]
      have hcancel : h x * (ψ x)⁻¹ * ⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) ψ x⟫_ℝ *
          (ψ x * (h x ^ (n + 1))⁻¹) =
          ⟪mgradient (𝓡 n) h x, mgradient (𝓡 n) ψ x⟫_ℝ * (h x ^ n)⁻¹ := by
        have hψ_ne := (hψ_pos x).ne'
        have hh_ne := (hh_pos x).ne'
        rw [pow_succ]
        field_simp [hψ_ne, hh_ne]
      rw [hcancel]
      dsimp only [w]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hin_ge (inv_pos.mpr (pow_pos (hh_pos x) n)).le
    have hcent := (integral_coneVolume_gradient_eq_zero_iff_barycenter_eq_zero hK h0).mpr hbary
    have hspec := integral_sub_mul_laplaceBeltrami_le hK hK3 h0
    rw [hcent, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div,
      ← integral_inner_gradient_coneVolume_mgradient_log_eq hK hK3 h0] at hspec
    have hF_cont : Continuous (fun x : Sph n ↦ w x * ‖mgradient (𝓡 n) h x‖ ^ 2) :=
      hw_cont.mul (continuous_norm_sq_mgradient hh_c1)
    have hF_nn (x : Sph n) : 0 ≤ w x * ‖mgradient (𝓡 n) h x‖ ^ 2 :=
      mul_nonneg (hw_pos x).le (sq_nonneg _)
    have hint_rhs : Integrable (fun x : Sph n ↦
        ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
            (sphereTangentEquiv x (mgradient (𝓡 n)
              (fun y : Sph n ↦
                Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x) : Euc n)⟫_ℝ *
          (K.innerSupportFun x.1 / K.gaussCurvature x)) σ := by
      have hlog_c1 := contMDiff_log_coneVolumeRatio hK hK3 h0
      have hcont_in : Continuous (fun x : Sph n ↦
          ⟪K.innerSupportFun x.1 • gradient K.innerSupportFun x.1,
            (sphereTangentEquiv x (mgradient (𝓡 n)
              (fun y : Sph n ↦ Real.log
                (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x) : Euc n)⟫_ℝ) := by
        refine (hh_c1.continuous.mul (continuous_inner_mgradient hh_c1 hlog_c1)).congr fun x ↦ ?_
        let vΦ := sphereTangentEquiv x (mgradient (𝓡 n)
          (fun y : Sph n ↦ Real.log (K.innerSupportFun y.1 ^ (n + 2) / K.gaussCurvature y)) x)
        have horth : ⟪x.1, (vΦ : Euc n)⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp vΦ.2
        rw [gradient_innerSupportFun_eq_add_mgradient hK x, smul_add, inner_add_left, smul_smul,
          real_inner_smul_left, horth, mul_zero, zero_add, real_inner_smul_left,
          ← Submodule.coe_inner, (sphereTangentEquiv x).inner_map_map]
        rfl
      exact integrable_of_continuous_toSphere (hcont_in.mul
        (hh_c1.continuous.div (continuous_gaussCurvature hK) (fun x ↦ hK.gaussCurvature_ne_zero x)))
    have hint_le : ∫ x : Sph n, w x * ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ ≤ 0 :=
      (integral_mono (integrable_of_continuous_toSphere hF_cont) hint_rhs hpt_ge).trans hspec
    have hint_zero : ∫ x : Sph n, w x * ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ = 0 :=
      le_antisymm hint_le (integral_nonneg hF_nn)
    have hall_zero := congrFun ((hF_cont.ae_eq_iff_eq σ continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg_ae (.of_forall hF_nn)
        (integrable_of_continuous_toSphere hF_cont)).mp hint_zero))
    have hgrad_zero (x : Sph n) : mgradient (𝓡 n) h x = 0 := by
      have hx0 : w x * ‖mgradient (𝓡 n) h x‖ ^ 2 = 0 := hall_zero x
      have hsq0 := (mul_eq_zero.mp hx0).resolve_left (hw_pos x).ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact eq_closedBall_of_mgradient_innerSupportFun_eq_zero hn hK h0 hgrad_zero

/-- **Gaussian Minkowski Uniqueness**: for every `n : ℕ`, `c > 0`, and any `C²_+` convex body `K`
in $\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$,
`0 ∈ interior K`, and $\mathrm{barycenter}(K) = 0$, if
$c \exp(\frac{1}{2} \|Dh(x)\|^2) \mathcal{K}(x) = 1$ on $\mathbb{S}^n$, then `K` is an
origin-centered Euclidean ball. -/
theorem eq_closedBall_of_exp_mul_gaussCurvature_eq_one (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbary : Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0)
    {c : ℝ} (hc : 0 < c)
    (heq : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      c * Real.exp (2⁻¹ * ‖gradient K.innerSupportFun x.1‖ ^ 2) * K.gaussCurvature x = 1) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le ∧
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r ∧
        frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 r := by
  let φ : ℝ → ℝ → ℝ := fun x y ↦ x ^ (n + 2) * (c * Real.exp (2⁻¹ * y ^ 2))
  have hφ_diff : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0) :=
    ((contDiff_fst.pow (n + 2)).mul
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_snd.pow 2))))
      ).contDiffOn
  have hd₁ (x y : ℝ) (hx : 0 < x) :
      0 < deriv (fun t ↦ φ t y) x := by
    have hd : HasDerivAt (fun t ↦ φ t y)
        (((n + 2 : ℕ) : ℝ) * x ^ (n + 1) * (c * Real.exp (2⁻¹ * y ^ 2))) x := by
      simpa [φ] using (hasDerivAt_pow (n + 2) x).mul_const (c * Real.exp (2⁻¹ * y ^ 2))
    rw [hd.deriv]
    exact mul_pos (mul_pos (by positivity) (pow_pos hx (n + 1))) (mul_pos hc (Real.exp_pos _))
  have hd₂ (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      0 ≤ deriv (fun t ↦ φ x t) y := by
    have hquad : HasDerivAt (fun t : ℝ ↦ 2⁻¹ * t ^ 2) y y := by
      convert (hasDerivAt_pow 2 y).const_mul (2⁻¹ : ℝ) using 1; ring
    have hd : HasDerivAt (fun t ↦ φ x t)
        (x ^ (n + 2) * (c * (Real.exp (2⁻¹ * y ^ 2) * y))) y :=
      ((Real.hasDerivAt_exp _).comp y hquad).const_mul c |>.const_mul (x ^ (n + 2))
    rw [hd.deriv]
    exact (mul_pos (pow_pos hx (n + 2)) (mul_pos hc (mul_pos (Real.exp_pos _) hy))).le
  exact eq_closedBall_of_mul_gaussCurvature_eq_pow hK hK3 h0 hbary hφ_diff
    (fun x y hx _ ↦ mul_pos (pow_pos hx (n + 2)) (mul_pos hc (Real.exp_pos _)))
    (fun x y hx _ ↦ (hd₁ x y hx).le) hd₂ (fun x y hx _ ↦ Or.inl (hd₁ x y hx))
    (fun x ↦ by
      dsimp only [φ]
      rw [mul_assoc, heq x, mul_one])

/-- **$L_p$ Dual-Curvature Uniqueness**: for every `n : ℕ` and any `C²_+` convex body `K` in
$\mathbb{R}^{n+1}$ with `C³` support function on $\mathbb{R}^{n+1} \setminus \{0\}$,
`0 ∈ interior K`, and $\mathrm{barycenter}(K) = 0$, if $p \ge -(n + 1)$, $q \le n + 1$, at least
one of these two inequalities is strict, $c > 0$, and
$h(x)^{p-1} \|Dh(x)\|^{n+1-q} \mathcal{K}(x) = c$ on $\mathbb{S}^n$, then `K` is an origin-centered
Euclidean ball. -/
theorem eq_closedBall_of_rpow_mul_gaussCurvature_eq (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbary : Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0)
    {p q c : ℝ} (hp : -(n + 1 : ℝ) ≤ p) (hq : q ≤ (n + 1 : ℝ))
    (hpq : -(n + 1 : ℝ) < p ∨ q < (n + 1 : ℝ)) (hc : 0 < c)
    (heq : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.innerSupportFun x.1 ^ (p - 1) *
        ‖gradient K.innerSupportFun x.1‖ ^ ((n + 1 : ℝ) - q) * K.gaussCurvature x = c) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le ∧
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r ∧
        frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 r := by
  let a : ℝ := (n + 1 : ℝ) + p
  let b : ℝ := (n + 1 : ℝ) - q
  have ha_nn : 0 ≤ a := by dsimp only [a]; linarith
  have hb_nn : 0 ≤ b := by dsimp only [b]; linarith
  let φ : ℝ → ℝ → ℝ := fun x y ↦ c⁻¹ * x ^ a * y ^ b
  have hφ_diff : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0) := fun z hz ↦
    ((((contDiffAt_const (c := c⁻¹)).mul
      ((Real.contDiffAt_rpow_const_of_ne hz.1.ne').comp z contDiffAt_fst)).mul
      ((Real.contDiffAt_rpow_const_of_ne hz.2.ne').comp z contDiffAt_snd)).of_le le_top
      ).contDiffWithinAt
  have hd₁_eq (x y : ℝ) (hx : 0 < x) :
      deriv (fun t ↦ φ t y) x = c⁻¹ * (a * x ^ (a - 1)) * y ^ b :=
    (((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).const_mul c⁻¹).mul_const (y ^ b)).deriv
  have hd₂_eq (x y : ℝ) (hy : 0 < y) :
      deriv (fun t ↦ φ x t) y = c⁻¹ * x ^ a * (b * y ^ (b - 1)) :=
    ((Real.hasDerivAt_rpow_const (p := b) (Or.inl hy.ne')).const_mul (c⁻¹ * x ^ a)).deriv
  refine eq_closedBall_of_mul_gaussCurvature_eq_pow hK hK3 h0 hbary hφ_diff
    (fun x y hx hy ↦ mul_pos (mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos hx a))
      (Real.rpow_pos_of_pos hy b))
    (fun x y hx hy ↦ by
      rw [hd₁_eq x y hx]
      exact mul_nonneg (mul_nonneg (inv_pos.mpr hc).le
        (mul_nonneg ha_nn (Real.rpow_pos_of_pos hx _).le)) (Real.rpow_pos_of_pos hy _).le)
    (fun x y hx hy ↦ by
      rw [hd₂_eq x y hy]
      exact mul_nonneg (mul_nonneg (inv_pos.mpr hc).le (Real.rpow_pos_of_pos hx _).le)
        (mul_nonneg hb_nn (Real.rpow_pos_of_pos hy _).le))
    (fun x y hx hy ↦ by
      rcases hpq with hp_lt | hq_lt
      · refine Or.inl ?_
        rw [hd₁_eq x y hx]
        exact mul_pos (mul_pos (inv_pos.mpr hc)
          (mul_pos (by dsimp only [a]; linarith) (Real.rpow_pos_of_pos hx _)))
          (Real.rpow_pos_of_pos hy _)
      · refine Or.inr ?_
        rw [hd₂_eq x y hy]
        exact mul_pos (mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos hx _))
          (mul_pos (by dsimp only [b]; linarith) (Real.rpow_pos_of_pos hy _)))
    (fun x ↦ ?_)
  have hx_pos : 0 < K.innerSupportFun x.1 := innerSupportFun_pos_of_zero_mem_interior h0 x
  have hexp : a = ((n + 2 : ℕ) : ℝ) + (p - 1) := by dsimp only [a]; push_cast; ring
  dsimp only [φ]
  rw [hexp, Real.rpow_add hx_pos, Real.rpow_natCast]
  calc c⁻¹ * (K.innerSupportFun x.1 ^ (n + 2) * K.innerSupportFun x.1 ^ (p - 1)) *
          ‖gradient K.innerSupportFun x.1‖ ^ b * K.gaussCurvature x
      = K.innerSupportFun x.1 ^ (n + 2) * (c⁻¹ *
          (K.innerSupportFun x.1 ^ (p - 1) * ‖gradient K.innerSupportFun x.1‖ ^ b *
            K.gaussCurvature x)) := by ring
    _ = K.innerSupportFun x.1 ^ (n + 2) * (c⁻¹ * c) := by rw [heq x]
    _ = K.innerSupportFun x.1 ^ (n + 2) := by rw [inv_mul_cancel₀ hc.ne', mul_one]

end NonlinearGaussCurvature

/-! ### Section 2: Origin-symmetric nonlinear $\sigma_k$ uniqueness & $k = 0$ counterexample -/

section NonlinearSigmaK

variable {n k : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Origin-Symmetric Nonlinear Isotropic $\sigma_k$ Uniqueness**: for `1 ≤ k`, `k < n`, and any
origin-symmetric `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with `C³` support function on
$\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`, if
$\varphi : (0, \infty)^2 \to (0, \infty)$ is $C^1$ with
$k - 1 + x \partial_1(\log \varphi)(x, y) \ge 0$ and $\partial_2 \varphi(x, y) \ge 0$ on
$(0, \infty)^2$, and $h(x) \sigma_k(x) = \varphi(h(x), \|Dh(x)\|)$ on $\mathbb{S}^n$, then `K` is
an origin-centered Euclidean ball. -/
theorem eq_closedBall_of_mul_principalRadiiSymm_eq (hk1 : 1 ≤ k) (hkn : k < n)
    (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hsym : K.IsOriginSymmetric)
    {φ : ℝ → ℝ → ℝ}
    (hφ_diff : ContDiffOn ℝ 1 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y)
    (hφ₁ : ∀ x y : ℝ, 0 < x → 0 < y →
      0 ≤ (k : ℝ) - 1 + x * deriv (fun t ↦ Real.log (φ t y)) x)
    (hφ₂ : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y)
    (heq : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      K.innerSupportFun x.1 * principalRadiiSymm k K x =
        φ (K.innerSupportFun x.1) ‖gradient K.innerSupportFun x.1‖) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r hr.le ∧
        (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r ∧
        frontier (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.sphere 0 r := by
  have hn : 1 ≤ n := by omega
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let h : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  let g : Sph n → ℝ := fun x ↦ ‖gradient K.innerSupportFun x.1‖
  let ψ : Sph n → ℝ := fun x ↦ φ (h x) (g x)
  have hh_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 h := contMDiff_innerSupportFun_sphere hK
  have hh_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 h := hh_c2.of_le one_le_two
  have hg_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g := contMDiff_norm_gradient_innerSupportFun hK h0
  have hh_pos (x : Sph n) : 0 < h x := innerSupportFun_pos_of_zero_mem_interior h0 x
  have hg_pos (x : Sph n) : 0 < g x := norm_gradient_innerSupportFun_pos hK h0 x
  have hψ_pos (x : Sph n) : 0 < ψ x := hφ_pos (h x) (g x) (hh_pos x) (hg_pos x)
  have hψ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 ψ := contMDiff_comp₂ hφ_diff hh_c1 hg_c1 hh_pos hg_pos
  have hhψ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (h * ψ) := hh_c1.mul hψ_c1
  -- Step 1 & 2: Zero centroid from origin symmetry + general-`k` spectral inequality
  have hcent := integral_principalRadiiSymm_gradient_eq_zero_of_isOriginSymmetric hK hsym k
  have hspec := mul_integral_norm_sq_gradient_principalRadiiSymm_le hn hk1 hkn.le hK hK3 h0
  rw [hcent, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at hspec
  have hspec_lhs :
      (k : ℝ) * (∫ x : Sph n, g x ^ 2 * (h x * principalRadiiSymm k K x) ∂σ) =
        (k : ℝ) * (∫ x : Sph n, h x ^ 2 * ψ x ∂σ) +
          (k : ℝ) * ∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x ∂σ := by
    have hint_h2 : Integrable (fun x : Sph n ↦ h x ^ 2 * ψ x) σ :=
      integrable_of_continuous_toSphere ((hh_c1.continuous.pow 2).mul hψ_c1.continuous)
    have hint_gr2 : Integrable (fun x : Sph n ↦ ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x) σ :=
      integrable_of_continuous_toSphere ((continuous_norm_sq_mgradient hh_c1).mul hψ_c1.continuous)
    rw [show (fun x : Sph n ↦ g x ^ 2 * (h x * principalRadiiSymm k K x)) =
        fun x : Sph n ↦ h x ^ 2 * ψ x + ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x from funext fun x ↦ by
          dsimp only [g, h, Function.comp_apply]
          rw [heq x, norm_gradient_innerSupportFun_sq_eq hK x]; dsimp only [ψ, h, g,
            Function.comp_apply]; ring,
      integral_add hint_h2 hint_gr2, mul_add]
  have hspec_rhs_split :
      (∫ x : Sph n, h x ^ 2 * (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
          ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x) ∂σ) =
        (∫ x : Sph n, h x * ψ x * principalRadiiSymm 1 K x ∂σ) -
          ((k + 1 : ℕ) : ℝ) * ∫ x : Sph n, h x ^ 2 * principalRadiiSymm (k + 1) K x ∂σ := by
    have hint₁ : Integrable (fun x : Sph n ↦ h x * ψ x * principalRadiiSymm 1 K x) σ :=
      integrable_of_continuous_toSphere
        ((hh_c1.continuous.mul hψ_c1.continuous).mul (continuous_principalRadiiSymm hK 1))
    have hint₂ : Integrable (fun x : Sph n ↦
        ((k + 1 : ℕ) : ℝ) * (h x ^ 2 * principalRadiiSymm (k + 1) K x)) σ :=
      (integrable_of_continuous_toSphere
        ((hh_c1.continuous.pow 2).mul (continuous_principalRadiiSymm hK (k + 1)))).const_mul _
    rw [show (fun x : Sph n ↦ h x ^ 2 * (principalRadiiSymm 1 K x * principalRadiiSymm k K x -
          ((k + 1 : ℕ) : ℝ) * principalRadiiSymm (k + 1) K x)) =
        fun x : Sph n ↦ h x * ψ x * principalRadiiSymm 1 K x -
          ((k + 1 : ℕ) : ℝ) * (h x ^ 2 * principalRadiiSymm (k + 1) K x) from funext fun x ↦ by
          have hx := heq x
          dsimp only [h, ψ, g, Function.comp_apply] at hx ⊢
          linear_combination K.innerSupportFun x.1 * principalRadiiSymm 1 K x * hx,
      integral_sub hint₁ hint₂, integral_const_mul]
  -- Step 3: Expand `∫ h * ψ * σ_1` via `σ_1 = Δ̄h + n h` and IBP
  have hd₁_cont : Continuous (fun x : Sph n ↦ deriv (fun t ↦ φ t (g x)) (h x)) :=
    continuous_deriv_comp₂_fst hφ_diff hh_c1.continuous hg_c1.continuous hh_pos hg_pos
  have hibp_bound :
      (∫ x : Sph n, h x * ψ x * principalRadiiSymm 1 K x ∂σ) ≤
        (n : ℝ) * (∫ x : Sph n, h x ^ 2 * ψ x ∂σ) -
          ∫ x : Sph n, (ψ x + h x * deriv (fun t ↦ φ t (g x)) (h x)) *
            ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ := by
    have hint_lap : Integrable (fun x : Sph n ↦ (h * ψ) x * laplaceBeltrami (𝓡 n) h x) σ :=
      integrable_of_continuous_toSphere (hhψ_c1.continuous.mul (continuous_laplaceBeltrami hh_c2))
    have hint_nh : Integrable (fun x : Sph n ↦ (n : ℝ) * (h x ^ 2 * ψ x)) σ :=
      (integrable_of_continuous_toSphere
        ((hh_c1.continuous.pow 2).mul hψ_c1.continuous)).const_mul _
    have hsplit : (∫ x : Sph n, h x * ψ x * principalRadiiSymm 1 K x ∂σ) =
        (n : ℝ) * (∫ x : Sph n, h x ^ 2 * ψ x ∂σ) +
          ∫ x : Sph n, (h * ψ) x * laplaceBeltrami (𝓡 n) h x ∂σ := by
      rw [show (fun x : Sph n ↦ h x * ψ x * principalRadiiSymm 1 K x) =
          fun x : Sph n ↦ (n : ℝ) * (h x ^ 2 * ψ x) + (h * ψ) x * laplaceBeltrami (𝓡 n) h x from
          funext fun x ↦ by
            rw [principalRadiiSymm_one_eq_laplaceBeltrami_add hK x]
            dsimp only [Pi.mul_apply, h, Function.comp_apply]; ring,
        integral_add hint_nh hint_lap, integral_const_mul]
    rw [hsplit, integral_mul_laplaceBeltrami_toSphere hhψ_c1 hh_c2]
    have hpt_ibp (x : Sph n) :
        (ψ x + h x * deriv (fun t ↦ φ t (g x)) (h x)) * ‖mgradient (𝓡 n) h x‖ ^ 2 ≤
          ⟪mgradient (𝓡 n) (h * ψ) x, mgradient (𝓡 n) h x⟫_ℝ := by
      have hm_mul := congrFun (mgradient_mul
        (hh_c1.mdifferentiable one_ne_zero) (hψ_c1.mdifferentiable one_ne_zero)) x
      have hm_ψ := mgradient_comp₂ hφ_diff (hh_c1.mdifferentiable one_ne_zero x)
        (hg_c1.mdifferentiable one_ne_zero x) (hh_pos x) (hg_pos x)
      have hg_nn : 0 ≤ ⟪mgradient (𝓡 n) g x, mgradient (𝓡 n) h x⟫_ℝ := by
        have hmul_eq := norm_gradient_mul_inner_mgradient_norm_gradient_eq hK h0 x
        obtain ⟨c, hc_pos, hc_hess⟩ := exists_pos_le_inner_tangentialHessian hK
        have hhess_nn : 0 ≤ ⟪sphereTangentEquiv x (mgradient (𝓡 n) h x),
            tangentialHessian K.innerSupportFun x.1
              (sphereTangentEquiv x (mgradient (𝓡 n) h x))⟫_ℝ :=
          (mul_nonneg hc_pos.le (sq_nonneg _)).trans
            (hc_hess x (sphereTangentEquiv x (mgradient (𝓡 n) h x)))
        exact nonneg_of_mul_nonneg_right (hmul_eq.symm ▸ hhess_nn) (hg_pos x)
      rw [hm_mul, hm_ψ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hrem_nn : 0 ≤ h x * (deriv (fun t ↦ φ (h x) t) (g x) *
          ⟪mgradient (𝓡 n) g x, mgradient (𝓡 n) h x⟫_ℝ) :=
        mul_nonneg (hh_pos x).le (mul_nonneg (hφ₂ (h x) (g x) (hh_pos x) (hg_pos x)) hg_nn)
      linarith
    have hint_low : Integrable (fun x : Sph n ↦
        (ψ x + h x * deriv (fun t ↦ φ t (g x)) (h x)) * ‖mgradient (𝓡 n) h x‖ ^ 2) σ :=
      integrable_of_continuous_toSphere
        ((hψ_c1.continuous.add (hh_c1.continuous.mul hd₁_cont)).mul
          (continuous_norm_sq_mgradient hh_c1))
    have hint_hi : Integrable (fun x : Sph n ↦
        ⟪mgradient (𝓡 n) (h * ψ) x, mgradient (𝓡 n) h x⟫_ℝ) σ :=
      integrable_of_continuous_toSphere (continuous_inner_mgradient hhψ_c1 hh_c1)
    linarith [integral_mono hint_low hint_hi hpt_ibp]
  -- Step 4: Squared-support Newton-tensor identity for `- (k + 1) ∫ h² σ_{k+1}`
  have hnewton_eq :
      -((k + 1 : ℕ) : ℝ) * (∫ x : Sph n, h x ^ 2 * principalRadiiSymm (k + 1) K x ∂σ) =
        -((n : ℝ) - (k : ℝ)) * (∫ x : Sph n, h x ^ 2 * ψ x ∂σ) +
          2 * (∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x ∂σ) -
          2 * ∫ x : Sph n, h x *
            ⟪sphereTangentEquiv x (mgradient (𝓡 n) h x),
              (tangentialHessian K.innerSupportFun x.1 ∘ₗ
                LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1))
                (sphereTangentEquiv x (mgradient (𝓡 n) h x))⟫_ℝ ∂σ := by
    have hbase := neg_mul_integral_innerSupportFun_sq_elemSymm_succ_eq k hK
    simp_rw [← principalRadiiSymm_def] at hbase
    have htr_eq :
        (∫ x : Sph n, K.innerSupportFun x.1 ^ 3 *
            LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ
              (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun x.1)) ∂σ) =
          ((n : ℝ) - (k : ℝ)) * ∫ x : Sph n, h x ^ 2 * ψ x ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hsym_T := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero x)
      have hdim : Module.finrank ℝ (ℝ ∙ x.1)ᗮ = n :=
        finrank_orth_span_sphere (Nat.le_add_left 1 n) x
      rw [hsym_T.trace_newtonTensor_succ (hkn.le.trans_eq hdim.symm), hdim,
        Nat.cast_sub hkn.le, ← principalRadiiSymm_def]
      have hx := heq x
      dsimp only [h, ψ, g, Function.comp_apply] at hx ⊢
      linear_combination ((n : ℝ) - (k : ℝ)) * K.innerSupportFun x.1 ^ 2 * hx
    have hint_q1 : Integrable (fun x : Sph n ↦ ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x) σ :=
      integrable_of_continuous_toSphere ((continuous_norm_sq_mgradient hh_c1).mul hψ_c1.continuous)
    have hint_q2 : Integrable (fun x : Sph n ↦ h x *
        ⟪sphereTangentEquiv x (mgradient (𝓡 n) h x),
          (tangentialHessian K.innerSupportFun x.1 ∘ₗ
            LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1))
            (sphereTangentEquiv x (mgradient (𝓡 n) h x))⟫_ℝ) σ :=
      integrable_of_continuous_toSphere
        (hh_c1.continuous.mul (continuous_inner_comp_newtonTensor_mgradient_innerSupportFun hK k))
    have hquad_eq :
        (∫ x : Sph n, K.innerSupportFun x.1 *
            ⟪LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun x.1)
                (sphereTangentEquiv x (mgradient (𝓡 n) h x)),
              sphereTangentEquiv x (mgradient (𝓡 n) h x)⟫_ℝ ∂σ) =
          (∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x ∂σ) -
            ∫ x : Sph n, h x *
              ⟪sphereTangentEquiv x (mgradient (𝓡 n) h x),
                (tangentialHessian K.innerSupportFun x.1 ∘ₗ
                  LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1))
                  (sphereTangentEquiv x (mgradient (𝓡 n) h x))⟫_ℝ ∂σ := by
      rw [← integral_sub hint_q1 hint_q2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      let T := tangentialHessian K.innerSupportFun x.1
      let w := sphereTangentEquiv x (mgradient (𝓡 n) h x)
      change K.innerSupportFun x.1 * ⟪LinearMap.newtonTensor (k + 1) T w, w⟫_ℝ =
        ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x -
          h x * ⟪w, (T ∘ₗ LinearMap.newtonTensor k T) w⟫_ℝ
      rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, ← principalRadiiSymm_def, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map,
        real_inner_comm ((T ∘ₗ LinearMap.newtonTensor k T) w) w]
      have hx := heq x
      dsimp only [h, ψ, g, Function.comp_apply] at hx ⊢
      linear_combination ‖mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x‖ ^ 2 * hx
    change -((k + 1 : ℕ) : ℝ) *
        (∫ u : Sph n, K.innerSupportFun u.1 ^ 2 * principalRadiiSymm (k + 1) K u ∂σ) =
      -(∫ u : Sph n, K.innerSupportFun u.1 ^ 3 *
          LinearMap.trace ℝ (ℝ ∙ u.1)ᗮ
            (LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.1)) ∂σ) +
        2 * ∫ u : Sph n, K.innerSupportFun u.1 *
          ⟪LinearMap.newtonTensor (k + 1) (tangentialHessian K.innerSupportFun u.1)
              (sphereTangentEquiv u (mgradient (𝓡 n) h u)),
            sphereTangentEquiv u (mgradient (𝓡 n) h u)⟫_ℝ ∂σ at hbase
    rw [htr_eq, hquad_eq] at hbase
    dsimp only [h, Function.comp_apply] at hbase ⊢
    linarith
  -- Step 5 & 6: Cancellation and strict positivity of `A[h] ∘ₗ S_k(A[h])` for `1 ≤ k`
  let F₁ : Sph n → ℝ := fun x ↦
    (((k : ℝ) - 1) * ψ x + h x * deriv (fun t ↦ φ t (g x)) (h x)) * ‖mgradient (𝓡 n) h x‖ ^ 2
  let F₂ : Sph n → ℝ := fun x ↦
    2 * (h x * ⟪sphereTangentEquiv x (mgradient (𝓡 n) h x),
      (tangentialHessian K.innerSupportFun x.1 ∘ₗ
        LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1))
        (sphereTangentEquiv x (mgradient (𝓡 n) h x))⟫_ℝ)
  have hF₁_cont : Continuous F₁ :=
    (((continuous_const.mul hψ_c1.continuous).add (hh_c1.continuous.mul hd₁_cont)).mul
      (continuous_norm_sq_mgradient hh_c1))
  have hF₂_cont : Continuous F₂ :=
    continuous_const.mul
      (hh_c1.continuous.mul (continuous_inner_comp_newtonTensor_mgradient_innerSupportFun hK k))
  have hF₁_nn (x : Sph n) : 0 ≤ F₁ x := by
    have hlog_eq : ((k : ℝ) - 1) * ψ x + h x * deriv (fun t ↦ φ t (g x)) (h x) =
        ((k : ℝ) - 1 + h x * deriv (fun t ↦ Real.log (φ t (g x))) (h x)) * ψ x := by
      rw [deriv_log_comp₂_fst hφ_diff hφ_pos (hh_pos x) (hg_pos x)]
      have hψ_ne := (hψ_pos x).ne'
      dsimp only [ψ] at hψ_ne ⊢
      field_simp [hψ_ne]
    dsimp only [F₁]
    rw [hlog_eq]
    exact mul_nonneg (mul_nonneg (hφ₁ (h x) (g x) (hh_pos x) (hg_pos x)) (hψ_pos x).le)
      (sq_nonneg _)
  have hT_comp_pos (x : Sph n) {v : (ℝ ∙ x.1)ᗮ} (hv : v ≠ 0) :
      0 < ⟪v, (tangentialHessian K.innerSupportFun x.1 ∘ₗ
        LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)) v⟫_ℝ := by
    have hsym_T := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero x)
    have hdim : Module.finrank ℝ (ℝ ∙ x.1)ᗮ = n :=
      finrank_orth_span_sphere (Nat.le_add_left 1 n) x
    exact hsym_T.comp_newtonTensor_pos_of_pos
      (fun u hu ↦ by
        rw [real_inner_comm, inner_tangentialHessian_eq]
        exact (isC2Plus_iff.mp hK).2 x u hu)
      hk1 (hkn.le.trans_eq hdim.symm) hv
  have hF₂_nn (x : Sph n) : 0 ≤ F₂ x := by
    dsimp only [F₂]
    by_cases hw : sphereTangentEquiv x (mgradient (𝓡 n) h x) = 0
    · simp [hw]
    · exact mul_nonneg zero_le_two (mul_nonneg (hh_pos x).le (hT_comp_pos x hw).le)
  have hint_F_le : ∫ x : Sph n, (F₁ x + F₂ x) ∂σ ≤ 0 := by
    have hint_gr2 : Integrable (fun x : Sph n ↦ ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x) σ :=
      integrable_of_continuous_toSphere ((continuous_norm_sq_mgradient hh_c1).mul hψ_c1.continuous)
    have hint_ibp_term : Integrable (fun x : Sph n ↦
        (ψ x + h x * deriv (fun t ↦ φ t (g x)) (h x)) * ‖mgradient (𝓡 n) h x‖ ^ 2) σ :=
      integrable_of_continuous_toSphere
        ((hψ_c1.continuous.add (hh_c1.continuous.mul hd₁_cont)).mul
          (continuous_norm_sq_mgradient hh_c1))
    have hF₁_int_eq : ∫ x : Sph n, F₁ x ∂σ =
        ((k : ℝ) - 2) * (∫ x : Sph n, ‖mgradient (𝓡 n) h x‖ ^ 2 * ψ x ∂σ) +
          ∫ x : Sph n, (ψ x + h x * deriv (fun t ↦ φ t (g x)) (h x)) *
            ‖mgradient (𝓡 n) h x‖ ^ 2 ∂σ := by
      rw [← integral_const_mul, ← integral_add (hint_gr2.const_mul _) hint_ibp_term]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [F₁]; ring)
    have hF₂_int_eq : ∫ x : Sph n, F₂ x ∂σ =
        2 * ∫ x : Sph n, h x *
          ⟪sphereTangentEquiv x (mgradient (𝓡 n) h x),
            (tangentialHessian K.innerSupportFun x.1 ∘ₗ
              LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1))
              (sphereTangentEquiv x (mgradient (𝓡 n) h x))⟫_ℝ ∂σ := integral_const_mul _ _
    rw [integral_add (integrable_of_continuous_toSphere hF₁_cont)
      (integrable_of_continuous_toSphere hF₂_cont), hF₁_int_eq, hF₂_int_eq]
    change _ ≤ (0 : ℝ)
    dsimp only [σ, g, h, Function.comp_apply] at hspec_lhs hspec_rhs_split hibp_bound
    dsimp only [σ, g, h, Function.comp_apply] at hnewton_eq ⊢
    linarith
  have hF_cont : Continuous (fun x : Sph n ↦ F₁ x + F₂ x) := hF₁_cont.add hF₂_cont
  have hF_nn (x : Sph n) : 0 ≤ F₁ x + F₂ x := add_nonneg (hF₁_nn x) (hF₂_nn x)
  have hall_zero := congrFun ((hF_cont.ae_eq_iff_eq σ continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall hF_nn)
      (integrable_of_continuous_toSphere hF_cont)).mp
      (le_antisymm hint_F_le (integral_nonneg hF_nn))))
  have hgrad_zero (x : Sph n) : mgradient (𝓡 n) h x = 0 := by
    by_contra hne
    have hw_ne : sphereTangentEquiv x (mgradient (𝓡 n) h x) ≠ 0 :=
      (sphereTangentEquiv x).map_ne_zero_iff.mpr hne
    have hF₂_pos : 0 < F₂ x :=
      mul_pos zero_lt_two (mul_pos (hh_pos x) (hT_comp_pos x hw_ne))
    have hx0 : F₁ x + F₂ x = 0 := hall_zero x
    linarith [hF₁_nn x]
  exact eq_closedBall_of_mgradient_innerSupportFun_eq_zero hn hK h0 hgrad_zero

/-- **Counterexample at `k = 0` when `1 ≤ k` is omitted**: for every `1 ≤ n` (`0 < n`), there
exist an origin-symmetric `C²_+` convex body `K` in $\mathbb{R}^{n+1}$ with smooth (`C^∞`) support
function on $\mathbb{R}^{n+1} \setminus \{0\}$ and `0 ∈ interior K`, together with a `C^∞` function
$\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (`\varphi(x, y) = x`) positive on
$(0, \infty)^2$ satisfying $0 - 1 + x \partial_1(\log \varphi)(x, y) \ge 0$,
$\partial_2 \varphi(x, y) \ge 0$, and $h(x) \sigma_0(x) = \varphi(h(x), \|Dh(x)\|)$ on
$\mathbb{S}^n$, such that `K` is not an origin-centered Euclidean ball of any radius. -/
theorem sigma_k_soliton_zero_counterexample (hn : 1 ≤ n) :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) (φ : ℝ → ℝ → ℝ),
      K.IsC2Plus ∧
        ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        K.IsOriginSymmetric ∧
        ContDiffOn ℝ ∞ (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
        (∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y) ∧
        (∀ x y : ℝ, 0 < x → 0 < y →
          0 ≤ ((0 : ℕ) : ℝ) - 1 + x * deriv (fun t ↦ Real.log (φ t y)) x) ∧
        (∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y) ∧
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.innerSupportFun x.1 * principalRadiiSymm 0 K x =
            φ (K.innerSupportFun x.1) ‖gradient K.innerSupportFun x.1‖) ∧
        ¬ ∃ r : ℝ, 0 < r ∧
          (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = Metric.closedBall 0 r := by
  obtain ⟨K, hK, hK_inf, h0, hsym, -, -, hnotball⟩ := exists_unimodular_ellipsoid_not_ball hn
  refine ⟨K, Function.const ℝ, hK, hK_inf, h0, hsym, contDiff_fst.contDiffOn,
    fun x _ hx _ ↦ hx, fun x y hx _ ↦ ?_, fun x y _ _ ↦ ?_, fun x ↦ ?_, hnotball⟩
  · have hd : deriv (fun t ↦ Real.log (Function.const ℝ t y)) x = x⁻¹ :=
      (Real.hasDerivAt_log hx.ne').deriv
    rw [hd, mul_inv_cancel₀ hx.ne']
    norm_num
  · simp [Function.const_apply]
  · rw [principalRadiiSymm_zero, mul_one, Function.const_apply]

end NonlinearSigmaK

/-! ### Section 3: Concrete `[Nontrivial]` active positive witnesses (`1 ≤ n`) -/

section Witnesses

variable {n k : ℕ}

private lemma contDiffOn_three_innerSupportFun_unitBall (n : ℕ) :
    ContDiffOn ℝ 3 (unitBall (n + 1)).innerSupportFun ({0}ᶜ : Set (Euc n)) := by
  rw [show (unitBall (n + 1)).innerSupportFun = fun z : Euc n ↦ ‖z‖ from
    funext (innerSupportFun_unitBall (n + 1))]
  exact fun z hz ↦ (contDiffAt_norm ℝ hz).contDiffWithinAt

private lemma isOriginSymmetric_unitBall (n : ℕ) : (unitBall (n + 1)).IsOriginSymmetric :=
  (isOriginSymmetric_def (unitBall (n + 1))).mpr fun z hz ↦ by
    rw [coe_unitBall, Metric.mem_closedBall, dist_zero_right] at hz ⊢
    rwa [norm_neg]

private lemma barycenter_unitBall_eq_zero (n : ℕ) :
    Convex.barycenter ((unitBall (n + 1) : ConvexBody (Euc n)) : Set (Euc n)) = 0 :=
  Convex.barycenter_eq_zero_of_neg_eq (isOriginSymmetric_unitBall n).neg_coe

private lemma norm_gradient_innerSupportFun_unitBall (x : Sph n) :
    ‖gradient (unitBall (n + 1)).innerSupportFun x.1‖ = 1 := by
  have hnorm_fd : HasFDerivAt (fun z : Euc n ↦ ‖z‖) (innerSL ℝ x.1) x.1 := by
    have hcomp := (Real.hasDerivAt_sqrt (by rw [norm_eq_of_mem_sphere x]; norm_num :
        ‖x.1‖ ^ 2 ≠ 0)).comp_hasFDerivAt x.1 (hasStrictFDerivAt_norm_sq x.1).hasFDerivAt
    change HasFDerivAt (fun z : Euc n ↦ Real.sqrt (‖z‖ ^ 2)) _ x.1 at hcomp
    rw [show (fun z : Euc n ↦ Real.sqrt (‖z‖ ^ 2)) = fun z : Euc n ↦ ‖z‖ from
      funext fun z ↦ Real.sqrt_sq (norm_nonneg z), norm_eq_of_mem_sphere x, one_pow,
      Real.sqrt_one] at hcomp
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [innerSL_apply_apply])
  have hgrad : gradient (unitBall (n + 1)).innerSupportFun x.1 = x.1 := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    rw [show (unitBall (n + 1)).innerSupportFun = fun z : Euc n ↦ ‖z‖ from
      funext (innerSupportFun_unitBall (n + 1))]
    exact hnorm_fd.congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply])
  rw [hgrad, norm_eq_of_mem_sphere x]

/-- **Active positive witness (`1 ≤ n`)** for
`eq_closedBall_of_mul_gaussCurvature_eq_pow`: `unitBall (n + 1)` and
$\varphi(x, y) = x^{n+1} y$ satisfy every hypothesis on `[Nontrivial]`
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem unitBall_mul_gaussCurvature_eq_pow_witness (hn : 1 ≤ n) :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) (φ : ℝ → ℝ → ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) ∧
        K.IsC2Plus ∧
        ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 ∧
        ContDiffOn ℝ 1 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
        (∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y) ∧
        (∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ t y) x) ∧
        (∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y) ∧
        (∀ x y : ℝ, 0 < x → 0 < y →
          0 < deriv (fun t ↦ φ t y) x ∨ 0 < deriv (fun t ↦ φ x t) y) ∧
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          φ (K.innerSupportFun x.1) ‖gradient K.innerSupportFun x.1‖ * K.gaussCurvature x =
            K.innerSupportFun x.1 ^ (n + 2) := by
  have hnt : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.finrank_pos_iff.mp this
  refine ⟨unitBall (n + 1), fun x y ↦ x ^ (n + 1) * y, hnt, isC2Plus_unitBall (n + 1),
    contDiffOn_three_innerSupportFun_unitBall n, zero_mem_interior_unitBall (n + 1),
    barycenter_unitBall_eq_zero n,
    ((contDiff_fst.pow (n + 1)).mul contDiff_snd).contDiffOn,
    fun x y hx hy ↦ mul_pos (pow_pos hx (n + 1)) hy,
    fun x y hx hy ↦ ?_, fun x y hx _ ↦ ?_, fun x y hx _ ↦ Or.inr ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [((hasDerivAt_pow (n + 1) x).mul_const y).deriv]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_pos hx n).le) hy.le
  · dsimp only
    have hd : HasDerivAt (fun t : ℝ ↦ x ^ (n + 1) * t) (x ^ (n + 1)) y := by
      simpa using (hasDerivAt_id y).const_mul (x ^ (n + 1))
    rw [hd.deriv]; exact (pow_pos hx (n + 1)).le
  · dsimp only
    have hd : HasDerivAt (fun t : ℝ ↦ x ^ (n + 1) * t) (x ^ (n + 1)) y := by
      simpa using (hasDerivAt_id y).const_mul (x ^ (n + 1))
    rw [hd.deriv]; exact pow_pos hx (n + 1)
  · rw [innerSupportFun_unitBall, norm_eq_of_mem_sphere x,
      norm_gradient_innerSupportFun_unitBall x, gaussCurvature_unitBall]
    norm_num

/-- **Active positive witness (`1 ≤ n`)** for
`eq_closedBall_of_exp_mul_gaussCurvature_eq_one`: `unitBall (n + 1)` with
$c = \exp(-1/2) > 0$ satisfies every hypothesis on `[Nontrivial]`
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem unitBall_exp_mul_gaussCurvature_eq_one_witness (hn : 1 ≤ n) :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) (c : ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) ∧
        K.IsC2Plus ∧
        ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 ∧
        0 < c ∧
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          c * Real.exp (2⁻¹ * ‖gradient K.innerSupportFun x.1‖ ^ 2) * K.gaussCurvature x = 1 := by
  have hnt : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.finrank_pos_iff.mp this
  refine ⟨unitBall (n + 1), Real.exp (-(2⁻¹ : ℝ)), hnt, isC2Plus_unitBall (n + 1),
    contDiffOn_three_innerSupportFun_unitBall n, zero_mem_interior_unitBall (n + 1),
    barycenter_unitBall_eq_zero n, Real.exp_pos _, fun x ↦ ?_⟩
  rw [norm_gradient_innerSupportFun_unitBall x, gaussCurvature_unitBall, one_pow, mul_one,
    mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **Active positive witness (`1 ≤ n`)** for
`eq_closedBall_of_rpow_mul_gaussCurvature_eq`: `unitBall (n + 1)` with
$p = 1$, $q = 0$, $c = 1$ satisfies every hypothesis on `[Nontrivial]`
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem unitBall_rpow_mul_gaussCurvature_eq_witness (hn : 1 ≤ n) :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) (p q c : ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) ∧
        K.IsC2Plus ∧
        ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 ∧
        -(n + 1 : ℝ) ≤ p ∧ q ≤ (n + 1 : ℝ) ∧
        (-(n + 1 : ℝ) < p ∨ q < (n + 1 : ℝ)) ∧ 0 < c ∧
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.innerSupportFun x.1 ^ (p - 1) *
            ‖gradient K.innerSupportFun x.1‖ ^ ((n + 1 : ℝ) - q) * K.gaussCurvature x = c := by
  have hnt : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.finrank_pos_iff.mp this
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  refine ⟨unitBall (n + 1), 1, 0, 1, hnt, isC2Plus_unitBall (n + 1),
    contDiffOn_three_innerSupportFun_unitBall n, zero_mem_interior_unitBall (n + 1),
    barycenter_unitBall_eq_zero n, by linarith, hn_pos.le, Or.inr hn_pos, zero_lt_one, fun x ↦ ?_⟩
  rw [innerSupportFun_unitBall, norm_eq_of_mem_sphere x, norm_gradient_innerSupportFun_unitBall x,
    gaussCurvature_unitBall, Real.one_rpow, Real.one_rpow, mul_one, mul_one]

/-- **Active positive witness (`1 ≤ k < n`)** for
`eq_closedBall_of_mul_principalRadiiSymm_eq`: `unitBall (n + 1)` with
$\varphi(x, y) = \binom{n}{k} x y$ satisfies every hypothesis on `[Nontrivial]`
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem unitBall_mul_principalRadiiSymm_eq_witness (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) (φ : ℝ → ℝ → ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) ∧
        K.IsC2Plus ∧
        ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          interior (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        K.IsOriginSymmetric ∧
        ContDiffOn ℝ 1 (Function.uncurry φ) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
        (∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y) ∧
        (∀ x y : ℝ, 0 < x → 0 < y →
          0 ≤ (k : ℝ) - 1 + x * deriv (fun t ↦ Real.log (φ t y)) x) ∧
        (∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y) ∧
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          K.innerSupportFun x.1 * principalRadiiSymm k K x =
            φ (K.innerSupportFun x.1) ‖gradient K.innerSupportFun x.1‖ := by
  have hnt : Nontrivial (Euc n) := by
    have : 0 < Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.finrank_pos_iff.mp this
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn.le)
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  refine ⟨unitBall (n + 1), fun x y ↦ (n.choose k : ℝ) * x * y, hnt, isC2Plus_unitBall (n + 1),
    contDiffOn_three_innerSupportFun_unitBall n, zero_mem_interior_unitBall (n + 1),
    isOriginSymmetric_unitBall n,
    (((contDiff_const.mul contDiff_fst).mul contDiff_snd)).contDiffOn,
    fun x y hx hy ↦ mul_pos (mul_pos hch_pos hx) hy,
    fun x y hx hy ↦ ?_, fun x y hx _ ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    have hlin : HasDerivAt (fun t : ℝ ↦ (n.choose k : ℝ) * t * y)
        ((n.choose k : ℝ) * y) x := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hasDerivAt_id x).const_mul ((n.choose k : ℝ) * y)
    have hlog := hlin.log (mul_pos (mul_pos hch_pos hx) hy).ne'
    rw [hlog.deriv]
    have hsimp : x * ((n.choose k : ℝ) * y / ((n.choose k : ℝ) * x * y)) = 1 := by
      field_simp [hch_pos.ne', hx.ne', hy.ne']
    rw [hsimp]; linarith
  · dsimp only
    have hd : HasDerivAt (fun t : ℝ ↦ (n.choose k : ℝ) * x * t) ((n.choose k : ℝ) * x) y := by
      simpa [mul_assoc] using (hasDerivAt_id y).const_mul ((n.choose k : ℝ) * x)
    rw [hd.deriv]
    exact (mul_pos hch_pos hx).le
  · rw [innerSupportFun_unitBall, norm_eq_of_mem_sphere x, principalRadiiSymm_unitBall,
      norm_gradient_innerSupportFun_unitBall x]
    ring

end Witnesses

end Papers.arxiv_2304_12839

end
