/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.DirectionalStationarity
public import PaperLib.Optimization.Convex.FenchelRockafellar

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Multigrid Proximal Gradient Foundations: Prolongation, Restriction, and Subdifferential Calculus

This module establishes the foundational Hilbert-space and convex-analytic infrastructure for
multigrid proximal-gradient optimization (`MGProx`) from Ang, De Sterck, and Vavasis
(`arXiv:2302.04077`):

1. **Galerkin prolongation and coarse-grid objective restriction** (`1intro.tex:89–93`,
   `2mgprox.tex:25–32`): the scaled adjoint prolongation operator $P = c R^\top$
   (`mgproxProlongation`), coarse-grid composition $F_1 = F_0 \circ M$ for real and
   extended-real objectives (`mgproxCoarseObj`, `mgproxCoarseERealObj`),
   preservation of convexity, $L$-smoothness (`L * ‖M‖ ^ 2`), continuity, and lower
   semicontinuity, and unique attainment with quadratic growth for the strongly convex composite
   problem $\min_x f_0(x) + g_0(x)$.
2. **Hilbert-space Moreau–Rockafellar sum and linear-composition rules** (`2mgprox.tex:95–165`):
   Riesz identification between `TauCeti.subdifferential (innerₗ H)` and
   `TauCeti.subdifferential TauCeti.strongDualPairing`, the coarse subdifferential chain rule
   $\partial(F \circ M)(u) = M^\ast \partial F(M u)$, and the qualification-free smooth-plus-convex
   composite sum rule $\partial(f + \psi)(x) = \nabla f(x) + \partial \psi(x)$.
3. **Strong convexity under boundedly-invertible linear maps and Erratum 2 counterexample**
   (`2mgprox.tex:171–209`): strong monotonicity of $\partial F$, preservation of strong convexity
   with modulus $\mu \sigma^2$ under the lower singular-value bound $\sigma \|u\| \le \|M u\|$, and
   compiling counterexamples refuting strong convexity whenever $\ker M \neq \{0\}$ — in
   particular for every fine-to-coarse restriction map
   $M : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2) \to_L
   \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;1)$.
4. **Compact convex composite subdifferentials, support-function directional derivatives, and
   boundary indicator counterexample** (`2mgprox.tex:612–659`): closedness, convexity,
   nonemptiness, norm-boundedness, finite-dimensional compactness, and directional-derivative
   support-function attainment for $\partial(f + g)(x)$, contrasted with the non-compact
   unbounded ray $(-\infty, 0]$ of the nonnegative indicator $\iota_{[0, \infty)}$ at $0$.

## Main declarations

* `mgproxProlongation`, `mgproxCoarseObj`,
  `mgproxCoarseERealObj`, `hasLipschitzGrad_mgproxCoarseObj`,
  `strongConvexOn_add_of_convexOn`, `existsUnique_isMinOn_composite`,
  `half_mul_norm_sub_sq_le_composite_sub`: Galerkin prolongation, coarse restriction,
  and Problem `(1)` well-posedness.
* `mem_subdifferential_innerₗ_iff_toDual`,
  `subdifferential_mgproxCoarseObj_coe`,
  `subdifferential_erealCompositeObj_eq`,
  `subdifferential_composite_coe_eq`: Hilbert-space subdifferential chain and sum
  rules.
* `subdifferential_strong_monotone_of_strongConvexOn`,
  `strongConvexOn_mgproxCoarseObj`,
  `not_strongConvexOn_mgproxCoarseObj_of_ker_ne_bot`,
  `not_exists_strongConvexOn_comp_fin2_to_fin1`: strong convexity under injective
  coarse maps and Erratum 2 dimensional counterexample.
* `isClosed_subdifferential_composite_coe`,
  `convex_subdifferential_composite_coe`,
  `nonempty_subdifferential_composite_coe`,
  `isBounded_subdifferential_composite_coe`,
  `isCompact_subdifferential_composite_coe`,
  `isGreatest_inner_subdifferential_composite`,
  `nonnegIndicator`, `subdifferential_nonnegIndicator_zero_eq_Iic`,
  `not_isCompact_subdifferential_nonnegIndicator_zero`: compact convex subdifferential
  support-function calculus and boundary indicator non-compactness.

## Source correspondence

Read against `arXiv:2302.04077`:

* `1intro.tex` (`\label{prob:minfg}`, lines 1–19, 89–93) and `2mgprox.tex`
  (`\label{def:restriction}`, lines 25–32): `mgproxProlongation`,
  `mgproxCoarseObj`, `mgproxCoarseERealObj`,
  `convexOn_mgproxCoarseObj`, `hasLipschitzGrad_mgproxCoarseObj`,
  `strongConvexOn_add_of_convexOn`, `existsUnique_isMinOn_composite`,
  `half_mul_norm_sub_sq_le_composite_sub`.
* `2mgprox.tex` (`\label{fact:subgrad_sum_rule}`, lines 95–165):
  `mem_subdifferential_innerₗ_iff_toDual`,
  `subdifferential_mgproxCoarseObj_coe`,
  `subdifferential_erealCompositeObj_eq`,
  `subdifferential_composite_coe_eq`.
* `2mgprox.tex` (`\label{lem:strcvx_linearmap}`, lines 171–209):
  `subdifferential_strong_monotone_of_strongConvexOn`,
  `strongConvexOn_mgproxCoarseObj`,
  `not_strongConvexOn_mgproxCoarseObj_of_ker_ne_bot`,
  `not_exists_strongConvexOn_comp_fin2_to_fin1`.
* `2mgprox.tex` (`\label{remark:compact}`, lines 612–659):
  `isClosed_subdifferential_composite_coe`,
  `convex_subdifferential_composite_coe`,
  `nonempty_subdifferential_composite_coe`,
  `isBounded_subdifferential_composite_coe`,
  `isCompact_subdifferential_composite_coe`,
  `isGreatest_inner_subdifferential_composite`,
  `isGreatest_inner_subdifferential_composite_rightDirectionalDeriv`,
  `nonnegIndicator`, `subdifferential_nonnegIndicator_zero_eq_Iic`,
  `not_isCompact_subdifferential_nonnegIndicator_zero`.

## Formalization Notes

* **Erratum (`2mgprox.tex:27`, Definition 2.1 and `2mgprox.tex:171–209`, Lemma 2.2)**:
  Definition 2.1 writes $f_{\ell+1}(x_{\ell+1}) \coloneqq f_\ell(R x_\ell)$ with restriction
  $R : \mathbb{R}^{n_\ell} \to \mathbb{R}^{n_{\ell+1}}$ ($n_{\ell+1} < n_\ell$), whereas composing
  a fine function $F : \mathbb{R}^{n_\ell} \to \mathbb{R}$ on the coarse space
  $\mathbb{R}^{n_{\ell+1}}$ requires a coarse-to-fine prolongation/embedding
  $M : \mathbb{R}^{n_{\ell+1}} \to \mathbb{R}^{n_\ell}$ with trivial kernel ($n_{\ell+1} \le n_\ell$
  and $\sigma_{\min}(M) > 0$). Conversely, if a map $M : \mathbb{R}^{2} \to \mathbb{R}^{1}$ has
  nontrivial kernel, $F \circ M$ cannot be $\mu$-strongly convex for any $\mu > 0$, proved in
  `not_strongConvexOn_mgproxCoarseObj_of_ker_ne_bot` and
  `not_exists_strongConvexOn_comp_fin2_to_fin1`, alongside the sharp repaired theorem
  `strongConvexOn_mgproxCoarseObj`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_04077

/-! ### 1. Galerkin prolongation, coarse restriction, and Problem (1) well-posedness -/

section ProlongationAndCoarse

section Prolongation

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- Scaled Galerkin prolongation operator `P = c • R.adjoint` associated with a continuous linear
restriction operator `R : H₀ →L[ℝ] H₁` and scalar `c : ℝ`. -/
def mgproxProlongation (c : ℝ) (R : H₀ →L[ℝ] H₁) : H₁ →L[ℝ] H₀ :=
  c • ContinuousLinearMap.adjoint R

/-- Defining formula for `mgproxProlongation`. -/
theorem mgproxProlongation_def (c : ℝ) (R : H₀ →L[ℝ] H₁) :
    mgproxProlongation c R = c • ContinuousLinearMap.adjoint R := rfl

@[simp, grind =]
theorem mgproxProlongation_apply (c : ℝ) (R : H₀ →L[ℝ] H₁) (w : H₁) :
    mgproxProlongation c R w = c • ContinuousLinearMap.adjoint R w := rfl

@[simp, grind =]
theorem adjoint_mgproxProlongation (c : ℝ) (R : H₀ →L[ℝ] H₁) :
    ContinuousLinearMap.adjoint (mgproxProlongation c R) = c • R := by
  rw [mgproxProlongation_def, map_smulₛₗ, RCLike.conj_to_real, ContinuousLinearMap.adjoint_adjoint]

/-- Adjoint pairing identity `⟪v, mgproxProlongation c R w⟫_ℝ = c * ⟪R v, w⟫_ℝ`. -/
theorem inner_mgproxProlongation_right (c : ℝ) (R : H₀ →L[ℝ] H₁) (v : H₀) (w : H₁) :
    ⟪v, mgproxProlongation c R w⟫_ℝ = c * ⟪R v, w⟫_ℝ := by
  rw [mgproxProlongation_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]

/-- Adjoint pairing identity on the left: `⟪mgproxProlongation c R w, v⟫_ℝ = c * ⟪w, R v⟫_ℝ`. -/
theorem inner_mgproxProlongation_left (c : ℝ) (R : H₀ →L[ℝ] H₁) (w : H₁) (v : H₀) :
    ⟪mgproxProlongation c R w, v⟫_ℝ = c * ⟪w, R v⟫_ℝ := by
  rw [real_inner_comm, inner_mgproxProlongation_right, real_inner_comm]

@[simp, grind =]
theorem mgproxProlongation_zero_left (R : H₀ →L[ℝ] H₁) :
    mgproxProlongation 0 R = 0 := by
  rw [mgproxProlongation_def, zero_smul]

@[simp, grind =]
theorem mgproxProlongation_zero_right (c : ℝ) :
    mgproxProlongation c (0 : H₀ →L[ℝ] H₁) = 0 := by
  rw [mgproxProlongation_def, map_zero, smul_zero]

end Prolongation

section CoarseObj

variable {E₀ E₁ : Type*} [SeminormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- Real-valued coarse-grid objective `F₁(u) = F(M u)` induced by a continuous linear map
`M : E₁ →L[ℝ] E₀`. -/
def mgproxCoarseObj (M : E₁ →L[ℝ] E₀) (F : E₀ → ℝ) : E₁ → ℝ :=
  fun u ↦ F (M u)

/-- Defining formula for `mgproxCoarseObj`. -/
theorem mgproxCoarseObj_def (M : E₁ →L[ℝ] E₀) (F : E₀ → ℝ) :
    mgproxCoarseObj M F = fun u ↦ F (M u) := rfl

@[simp, grind =]
theorem mgproxCoarseObj_apply (M : E₁ →L[ℝ] E₀) (F : E₀ → ℝ) (u : E₁) :
    mgproxCoarseObj M F u = F (M u) := rfl

/-- Extended-real coarse-grid objective `F₁(u) = F(M u)` induced by a continuous linear map
`M : E₁ →L[ℝ] E₀`. -/
def mgproxCoarseERealObj (M : E₁ →L[ℝ] E₀) (F : E₀ → EReal) : E₁ → EReal :=
  fun u ↦ F (M u)

/-- Defining formula for `mgproxCoarseERealObj`. -/
theorem mgproxCoarseERealObj_def (M : E₁ →L[ℝ] E₀) (F : E₀ → EReal) :
    mgproxCoarseERealObj M F = fun u ↦ F (M u) := rfl

@[simp, grind =]
theorem mgproxCoarseERealObj_apply (M : E₁ →L[ℝ] E₀) (F : E₀ → EReal) (u : E₁) :
    mgproxCoarseERealObj M F u = F (M u) := rfl

/-- Composition with a continuous linear map `M` preserves global convexity. -/
theorem convexOn_mgproxCoarseObj (M : E₁ →L[ℝ] E₀) {F : E₀ → ℝ}
    (hF : ConvexOn ℝ univ F) : ConvexOn ℝ univ (mgproxCoarseObj M F) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [mgproxCoarseObj_apply, map_add, map_smul]
  exact hF.2 (mem_univ (M u)) (mem_univ (M v)) ha hb hab

/-- Composition with a continuous linear map `M` preserves continuity. -/
theorem continuous_mgproxCoarseObj (M : E₁ →L[ℝ] E₀) {F : E₀ → ℝ}
    (hF : Continuous F) : Continuous (mgproxCoarseObj M F) :=
  hF.comp M.continuous

/-- Composition with a continuous linear map `M` preserves lower semicontinuity of real-valued
objectives. -/
theorem lowerSemicontinuous_mgproxCoarseObj (M : E₁ →L[ℝ] E₀) {F : E₀ → ℝ}
    (hF : LowerSemicontinuous F) : LowerSemicontinuous (mgproxCoarseObj M F) :=
  hF.comp M.continuous

/-- Composition with a continuous linear map `M` preserves lower semicontinuity of extended-real
objectives. -/
theorem lowerSemicontinuous_mgproxCoarseERealObj (M : E₁ →L[ℝ] E₀) {F : E₀ → EReal}
    (hF : LowerSemicontinuous F) : LowerSemicontinuous (mgproxCoarseERealObj M F) :=
  hF.comp M.continuous

end CoarseObj

section CoarseSmoothness

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- Coarse restriction of an `L`-smooth function `f : H₀ → ℝ` along `M : H₁ →L[ℝ] H₀` is
`(L * ‖M‖ ^ 2)`-smooth with gradient `u ↦ M.adjoint (grad_f (M u))`. -/
theorem hasLipschitzGrad_mgproxCoarseObj (M : H₁ →L[ℝ] H₀) {L : ℝ} {f : H₀ → ℝ} {grad_f : H₀ → H₀}
    (hf : TauCeti.HasLipschitzGrad L f grad_f) :
    TauCeti.HasLipschitzGrad (L * ‖M‖ ^ 2) (mgproxCoarseObj M f)
      (fun u ↦ M.adjoint (grad_f (M u))) := by
  refine ⟨mul_nonneg hf.nonneg (sq_nonneg ‖M‖), fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hcomp : HasFDerivAt (mgproxCoarseObj M f) ((innerSL ℝ (grad_f (M u))).comp M) u :=
      (hf.hasFDerivAt (M u)).comp u M.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  · calc
      ‖M.adjoint (grad_f (M u)) - M.adjoint (grad_f (M v))‖
          = ‖M.adjoint (grad_f (M u) - grad_f (M v))‖ := by rw [← map_sub]
      _ ≤ ‖M.adjoint‖ * ‖grad_f (M u) - grad_f (M v)‖ := M.adjoint.le_opNorm _
      _ = ‖M‖ * ‖grad_f (M u) - grad_f (M v)‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖M‖ * (L * ‖M u - M v‖) :=
          mul_le_mul_of_nonneg_left (hf.lipschitz (M u) (M v)) (norm_nonneg M)
      _ = ‖M‖ * (L * ‖M (u - v)‖) := by rw [← map_sub]
      _ ≤ ‖M‖ * (L * (‖M‖ * ‖u - v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (M.le_opNorm (u - v)) hf.nonneg) (norm_nonneg M)
      _ = L * ‖M‖ ^ 2 * ‖u - v‖ := by ring

end CoarseSmoothness

section CompositeMinimization

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- Adding a globally convex function `g` to a `μ`-strongly convex function `f` preserves
`μ`-strong convexity. -/
theorem strongConvexOn_add_of_convexOn {μ : ℝ} {f g : H₀ → ℝ}
    (hf : StrongConvexOn univ μ f) (hg : ConvexOn ℝ univ g) :
    StrongConvexOn univ μ (fun x ↦ f x + g x) := by
  rw [strongConvexOn_iff_convex] at hf ⊢
  have hconv := hf.add hg
  refine hconv.congr fun x _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Quadratic growth `μ / 2 * ‖x - xStar‖ ^ 2 ≤ (f x + g x) - (f xStar + g xStar)` around any
global minimizer `xStar` of a strongly convex composite objective `f + g`. -/
theorem half_mul_norm_sub_sq_le_composite_sub {μ : ℝ} {f g : H₀ → ℝ}
    (hf : StrongConvexOn univ μ f) (hg : ConvexOn ℝ univ g)
    {xStar : H₀} (hmin : IsMinOn (fun x ↦ f x + g x) univ xStar) (x : H₀) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ (f x + g x) - (f xStar + g xStar) :=
  (strongConvexOn_add_of_convexOn hf hg).half_mul_norm_sub_sq_le_of_isMin hmin x

/-- Existence and uniqueness of the global minimizer of Problem (1) `min_x f(x) + g(x)` on a
complete real Hilbert space when `f` is `μ`-strongly convex (`0 < μ`) and lower semicontinuous
(in particular when `f` is continuous) and `g` is convex and lower semicontinuous. -/
theorem existsUnique_isMinOn_composite_of_lsc [CompleteSpace H₀] {μ : ℝ} {f g : H₀ → ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hf_lsc : LowerSemicontinuous f)
    (hg : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g) :
    ∃! xStar : H₀, IsMinOn (fun x ↦ f x + g x) univ xStar := by
  let F : H₀ → ℝ := fun x ↦ f x + g x
  let h : H₀ → ℝ := fun x ↦ (f x - μ / 2 * ‖x‖ ^ 2) + g x
  have hh_conv : ConvexOn ℝ univ h := (strongConvexOn_iff_convex.1 hf).add hg
  have hh_lsc : LowerSemicontinuous h := by
    have hq_cont : Continuous (fun x : H₀ ↦ -(μ / 2 * ‖x‖ ^ 2)) :=
      ((continuous_norm.pow 2).const_mul (μ / 2)).neg
    have h1 : LowerSemicontinuous (fun x : H₀ ↦ f x + -(μ / 2 * ‖x‖ ^ 2)) :=
      hf_lsc.add hq_cont.lowerSemicontinuous
    have heq : h = fun x : H₀ ↦ (f x + -(μ / 2 * ‖x‖ ^ 2)) + g x := by
      ext x; dsimp only [h]; ring
    rw [heq]
    exact h1.add hg_lsc
  let φ : H₀ → EReal := fun x ↦ (h x : EReal)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_coe h
  have hφ_conv : Convex ℝ {p : H₀ × ℝ | φ p.1 ≤ p.2} := by
    simpa only [φ, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hh_conv
  have hφ_lsc : LowerSemicontinuous φ :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hh_lsc EReal.coe_strictMono.monotone
  let τ : ℝ≥0 := ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 (inv_pos.2 hμ)
  have hτ_coe : (τ : ℝ) = μ⁻¹ := rfl
  obtain ⟨xStar, hxStar, huniq⟩ :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hτ (0 : H₀)
  have hobj_eq : ∀ z : H₀,
      φ z + (edist (0 : H₀) z ^ 2 / (2 * (τ : ENNReal)) : ENNReal) = ((F z : ℝ) : EReal) := by
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left, hτ_coe]
    simp only [φ, h, F, ← EReal.coe_add]
    congr 1
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp
    ring
  have hres_iff : ∀ y : H₀, y ∈ TauCeti.moreauYosidaResolvent φ τ 0 ↔ IsMinOn F univ y := by
    intro y
    rw [TauCeti.mem_moreauYosidaResolvent_iff, isMinOn_univ_iff]
    simp only [hobj_eq, EReal.coe_le_coe_iff]
    exact ⟨fun hy x ↦ hy.2 x (edist_lt_top 0 x).ne,
      fun hy ↦ ⟨(edist_lt_top 0 y).ne, fun x _ ↦ hy x⟩⟩
  refine ⟨xStar, (hres_iff xStar).1 hxStar, fun y hy ↦ huniq y ((hres_iff y).2 hy)⟩

/-- Existence and uniqueness of the global minimizer of Problem (1) `min_x f(x) + g(x)` on a
complete real Hilbert space when `f` is `μ`-strongly convex (`0 < μ`) and continuous, and `g` is
convex and lower semicontinuous. -/
theorem existsUnique_isMinOn_composite [CompleteSpace H₀] {μ : ℝ} {f g : H₀ → ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hf_cont : Continuous f)
    (hg : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g) :
    ∃! xStar : H₀, IsMinOn (fun x ↦ f x + g x) univ xStar :=
  existsUnique_isMinOn_composite_of_lsc hμ hf hf_cont.lowerSemicontinuous hg hg_lsc

end CompositeMinimization

end ProlongationAndCoarse

/-! ### 2. Hilbert subdifferential Riesz bridge, linear chain rule, and composite sum rule -/

section SubdifferentialCalculus

section RieszBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz representation bridge between `TauCeti.subdifferential (innerₗ H)` and
`TauCeti.subdifferential TauCeti.strongDualPairing` for arbitrary extended-real functionals
`ψ : H → EReal`. -/
theorem mem_subdifferential_innerₗ_iff_toDual {ψ : H → EReal} {x q : H} :
    q ∈ TauCeti.subdifferential (innerₗ H) ψ x ↔
      InnerProductSpace.toDual ℝ H q ∈ TauCeti.subdifferential TauCeti.strongDualPairing ψ x := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  simp only [innerₗ_apply_apply, TauCeti.strongDualPairing_def, LinearMap.flip_apply,
    topDualPairing_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]

end RieszBridge

section ChainRule

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- **Coarse-grid subdifferential chain rule** (`2mgprox.tex`):
for any globally convex continuous function `F : H₀ → ℝ` and continuous linear map
`M : H₁ →L[ℝ] H₀`, `∂(F ∘ M)(u) = M.adjoint '' ∂F(M u)`. -/
theorem subdifferential_mgproxCoarseObj_coe (M : H₁ →L[ℝ] H₀) {F : H₀ → ℝ}
    (hF_conv : ConvexOn ℝ univ F) (hF_cont : Continuous F) (u : H₁) :
    TauCeti.subdifferential (innerₗ H₁) (fun w ↦ (mgproxCoarseObj M F w : EReal)) u =
      M.adjoint '' TauCeti.subdifferential (innerₗ H₀) (fun x ↦ (F x : EReal)) (M u) := by
  let f₀ : H₁ → EReal := fun _ ↦ (0 : EReal)
  let g₀ : H₀ → EReal := fun x ↦ (F x : EReal)
  have hf₀_epi : Convex ℝ {p : H₁ × ℝ | f₀ p.1 ≤ p.2} := by
    have heq : {p : H₁ × ℝ | f₀ p.1 ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
      ext ⟨w, r⟩; simp [f₀]
    rw [heq]
    exact convex_univ.prod (convex_Ici 0)
  have hg₀_epi : Convex ℝ {p : H₀ × ℝ | g₀ p.1 ≤ p.2} := by
    simpa only [g₀, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hF_conv
  have hqual : TauCeti.HasFenchelQualification f₀ g₀ M := by
    rw [TauCeti.hasFenchelQualification_def]
    have hlt : F (M u) < F (M u) + 1 := lt_add_one _
    refine ⟨fun _ ↦ EReal.coe_ne_bot 0, fun x ↦ EReal.coe_ne_bot (F x),
      u, F ⁻¹' Iio (F (M u) + 1), F (M u) + 1, ?_, EReal.coe_ne_top 0, ?_⟩
    · exact (isOpen_Iio.preimage hF_cont).mem_nhds hlt
    · intro y hy
      exact EReal.coe_le_coe_iff.2 (le_of_lt hy)
  have hcomp := hqual.subdifferential_add_comp_eq hf₀_epi hg₀_epi u
  have hsub_zero : TauCeti.subdifferential TauCeti.strongDualPairing f₀ u = {0} := by
    ext xStar
    rw [mem_singleton_iff, TauCeti.mem_subdifferential_iff]
    simp only [f₀, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add,
      TauCeti.strongDualPairing_def, LinearMap.flip_apply, topDualPairing_apply, EReal.coe_nonpos,
      true_and]
    refine ⟨fun h ↦ ?_, fun h z ↦ by simp [h]⟩
    ext v
    have h1 : xStar v ≤ 0 := by simpa only [add_sub_cancel_left] using h (u + v)
    have h2 : -xStar v ≤ 0 := by simpa only [sub_sub_cancel_left, map_neg] using h (u - v)
    simp only [zero_apply]
    linarith
  ext q
  rw [mem_subdifferential_innerₗ_iff_toDual]
  have hfun : (fun w ↦ (mgproxCoarseObj M F w : EReal)) = fun w ↦ f₀ w + g₀ (M w) := by
    ext w; simp [f₀, g₀, mgproxCoarseObj_apply]
  rw [hfun, hcomp]
  simp only [hsub_zero, mem_singleton_iff, exists_eq_left, zero_add, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨yStar, hyStar, hq_eq⟩
    refine ⟨(InnerProductSpace.toDual ℝ H₀).symm yStar, ?_, ?_⟩
    · rw [mem_subdifferential_innerₗ_iff_toDual, LinearIsometryEquiv.apply_symm_apply]
      exact hyStar
    · apply (InnerProductSpace.toDual ℝ H₁).injective
      ext w
      have hw := congr_arg (fun ℓ : StrongDual ℝ H₁ ↦ ℓ w) hq_eq
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.adjoint_inner_left] at hw ⊢
      rw [hw]
      exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H₀) (x := M w) (y := yStar)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨InnerProductSpace.toDual ℝ H₀ p, mem_subdifferential_innerₗ_iff_toDual.1 hp, ?_⟩
    ext w
    simp [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]

end ChainRule

section CompositeSumRule

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- **Smooth-plus-convex subdifferential sum rule** (`2mgprox.tex`):
for globally convex `f : H₀ → ℝ` with Fréchet gradient `grad_f x` at `x` and any convex
extended-real functional `ψ : H₀ → EReal` avoiding `⊥`,
`∂(f + ψ)(x) = (grad_f x + ·) '' ∂ψ(x)` without any interiority or continuity assumption on `ψ`. -/
theorem subdifferential_erealCompositeObj_eq {f : H₀ → ℝ} {grad_f : H₀ → H₀} {ψ : H₀ → EReal}
    {x : H₀} (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hψ_bot : ∀ y, ψ y ≠ ⊥) (hψ_conv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) :
    TauCeti.subdifferential (innerₗ H₀) (TauCeti.erealCompositeObj f ψ) x =
      (fun q ↦ grad_f x + q) '' TauCeti.subdifferential (innerₗ H₀) ψ x := by
  ext s
  simp only [mem_image]
  constructor
  · intro hs
    have hx_top : ψ x ≠ ⊤ := by
      have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₀) hs
      rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff] at htop
    refine ⟨s - grad_f x, ?_, by abel⟩
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₀) hψ_bot hx_top).2
      fun y hy_top ↦ ?_
    rw [innerₗ_apply_apply, inner_sub_right]
    have hcomm_s : ⟪y - x, s⟫_ℝ = ⟪s, y - x⟫_ℝ := real_inner_comm _ _
    have hcomm_g : ⟪y - x, grad_f x⟫_ℝ = ⟪grad_f x, y - x⟫_ℝ := real_inner_comm _ _
    rw [hcomm_s, hcomm_g]
    let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
    have hφ_deriv : HasDerivAt φ ⟪grad_f x, y - x⟫_ℝ 0 := by
      have hd : HasFDerivAt f (innerSL ℝ (grad_f x))
          (AffineMap.lineMap (k := ℝ) x y (0 : ℝ)) := by
        rw [AffineMap.lineMap_apply_zero]; exact hf_deriv
      exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H₀) (E := ℝ) (0 : ℝ)
        hd AffineMap.hasDerivAt_lineMap
    have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪grad_f x, y - x⟫_ℝ) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ_deriv.hasDerivWithinAt
    have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ⟪s, y - x⟫_ℝ - ((ψ y).toReal - (ψ x).toReal) ≤ slope φ 0 t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set w := AffineMap.lineMap (k := ℝ) x y t
      have hw_epi := TauCeti.le_coe_of_convex_epigraph hψ_conv hx_top hy_top
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← AffineMap.lineMap_apply_module (k := ℝ) x y t] at hw_epi
      have hw_top : ψ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
      have hw_real := EReal.toReal_le_toReal hw_epi (hψ_bot w) (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at hw_real
      have hsub_w := TauCeti.add_le_of_mem_subdifferential (innerₗ H₀) hs w
      have hwx : w - x = t • (y - x) := by
        dsimp only [w]
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ_bot x) hx_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ_bot w) hw_top,
        innerₗ_apply_apply, hwx, real_inner_smul_left,
        ← EReal.coe_add, EReal.coe_le_coe_iff, TauCeti.compositeObj_def,
        TauCeti.compositeObj_def] at hsub_w
      have hcomm_sw : ⟪y - x, s⟫_ℝ = ⟪s, y - x⟫_ℝ := real_inner_comm _ _
      rw [hcomm_sw] at hsub_w
      simp only [slope_def_field, φ, Function.comp_apply, AffineMap.lineMap_apply_zero, sub_zero]
      rw [le_div_iff₀ ht.1]
      nlinarith
    linarith [ge_of_tendsto hslope_lim hslope_ge]
  · rintro ⟨q, hq, rfl⟩
    have hx_top : ψ x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₀) hq
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨TauCeti.erealCompositeObj_ne_bot hψ_bot x,
      by rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff], fun z ↦ ?_⟩
    rcases eq_or_ne (ψ z) ⊤ with hz_top | hz_top
    · rw [(TauCeti.erealCompositeObj_eq_top_iff (f := f) (ψ := ψ) (x := z)).2 hz_top]
      exact le_top
    · have hf_le : f x + ⟪grad_f x, z - x⟫_ℝ ≤ f z :=
        hf_conv.add_inner_le_of_hasFDerivAt hf_deriv z
      have hψ_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₀) hq hz_top
      rw [innerₗ_apply_apply] at hψ_le
      have hcomm_q : ⟪z - x, q⟫_ℝ = ⟪q, z - x⟫_ℝ := real_inner_comm _ _
      rw [hcomm_q] at hψ_le
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ_bot x) hx_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ_bot z) hz_top,
        innerₗ_apply_apply, inner_add_right, ← EReal.coe_add, EReal.coe_le_coe_iff,
        TauCeti.compositeObj_def, TauCeti.compositeObj_def]
      have hcomm_g : ⟪z - x, grad_f x⟫_ℝ = ⟪grad_f x, z - x⟫_ℝ := real_inner_comm _ _
      rw [hcomm_g, hcomm_q]
      linarith

/-- Real-valued regularizer specialization of `subdifferential_erealCompositeObj_eq`:
for convex `f, g : H₀ → ℝ` with `HasFDerivAt f (innerSL ℝ (grad_f x)) x`,
`∂(f + g)(x) = (grad_f x + ·) '' ∂g(x)`. -/
theorem subdifferential_composite_coe_eq {f g : H₀ → ℝ} {grad_f : H₀ → H₀} {x : H₀}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hg_conv : ConvexOn ℝ univ g) :
    TauCeti.subdifferential (innerₗ H₀)
        (TauCeti.erealCompositeObj f (fun y ↦ (g y : EReal))) x =
      (fun q ↦ grad_f x + q) ''
        TauCeti.subdifferential (innerₗ H₀) (fun y ↦ (g y : EReal)) x := by
  refine subdifferential_erealCompositeObj_eq hf_conv hf_deriv (fun y ↦ EReal.coe_ne_bot (g y)) ?_
  simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg_conv

end CompositeSumRule

end SubdifferentialCalculus

/-! ### 3. Strong convexity under injective linear maps and Erratum 2 counterexample -/

section StrongConvexLinearMap

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Subdifferential strong monotonicity (`2mgprox.tex`):
for any `μ`-strongly convex function `F : H₀ → ℝ`, subgradients `qx ∈ ∂F(x)` and `qy ∈ ∂F(y)`
satisfy `μ * ‖x - y‖ ^ 2 ≤ ⟪qx - qy, x - y⟫_ℝ`. -/
theorem subdifferential_strong_monotone_of_strongConvexOn {μ : ℝ} {F : H₀ → ℝ}
    (hF : StrongConvexOn univ μ F) {x y qx qy : H₀}
    (hqx : qx ∈ TauCeti.subdifferential (innerₗ H₀) (fun z ↦ (F z : EReal)) x)
    (hqy : qy ∈ TauCeti.subdifferential (innerₗ H₀) (fun z ↦ (F z : EReal)) y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪qx - qy, x - y⟫_ℝ := by
  let h : H₀ → ℝ := fun z ↦ F z - μ / 2 * ‖z‖ ^ 2
  have hh_conv : ConvexOn ℝ univ h := strongConvexOn_iff_convex.1 hF
  have htangent : ∀ {u v qu : H₀},
      qu ∈ TauCeti.subdifferential (innerₗ H₀) (fun z ↦ (F z : EReal)) u →
      F u + ⟪qu, v - u⟫_ℝ + μ / 2 * ‖v - u‖ ^ 2 ≤ F v := by
    intro u v qu hqu
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H₀) F).1 hqu
    have hline : ∀ t ∈ Ioo (0 : ℝ) 1,
        ⟪qu, v - u⟫_ℝ ≤ (F v - F u) - (1 - t) * (μ / 2 * ‖v - u‖ ^ 2) := by
      intro t ht
      set w := (1 - t) • u + t • v
      have hconv_w := hF.2 (mem_univ u) (mem_univ v)
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hsub_w := hsub w
      have hwu : w - u = t • (v - u) := by
        dsimp only [w]
        module
      rw [innerₗ_apply_apply, hwu, real_inner_smul_left] at hsub_w
      have hcomm : ⟪v - u, qu⟫_ℝ = ⟪qu, v - u⟫_ℝ := real_inner_comm _ _
      rw [hcomm] at hsub_w
      simp only [smul_eq_mul, norm_sub_rev u v] at hconv_w
      have hdiv : t * ⟪qu, v - u⟫_ℝ ≤
          t * (F v - F u) - t * ((1 - t) * (μ / 2 * ‖v - u‖ ^ 2)) := by
        change F w ≤ (1 - t) * F u + t * F v - (1 - t) * t * (μ / 2 * ‖v - u‖ ^ 2) at hconv_w
        nlinarith
      have hmul : t * ⟪qu, v - u⟫_ℝ ≤
          t * ((F v - F u) - (1 - t) * (μ / 2 * ‖v - u‖ ^ 2)) := by linarith
      exact le_of_mul_le_mul_left hmul ht.1
    have hlim : Tendsto (fun t : ℝ ↦ (F v - F u) - (1 - t) * (μ / 2 * ‖v - u‖ ^ 2))
        (𝓝[>] 0) (𝓝 ((F v - F u) - (1 - 0) * (μ / 2 * ‖v - u‖ ^ 2))) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hle := ge_of_tendsto hlim
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hline)
    linarith
  have h1 := htangent hqx (v := y)
  have h2 := htangent hqy (v := x)
  rw [norm_sub_rev y x] at h1
  have hin : ⟪qx - qy, x - y⟫_ℝ = -⟪qx, y - x⟫_ℝ - ⟪qy, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

/-- **Repaired Lemma 2.2** (`2mgprox.tex`): if `F : H₀ → ℝ` is
`μ`-strongly convex (`0 ≤ μ`) and `M : H₁ →L[ℝ] H₀` satisfies the lower singular-value bound
`σ * ‖u‖ ≤ ‖M u‖` (`0 ≤ σ`) for all `u : H₁`, then `mgproxCoarseObj M F` is `(μ * σ ^ 2)`-strongly
convex. -/
theorem strongConvexOn_mgproxCoarseObj (M : H₁ →L[ℝ] H₀) {μ σ : ℝ} {F : H₀ → ℝ}
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (hF : StrongConvexOn univ μ F)
    (hM : ∀ u : H₁, σ * ‖u‖ ≤ ‖M u‖) :
    StrongConvexOn univ (μ * σ ^ 2) (mgproxCoarseObj M F) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [mgproxCoarseObj_apply, map_add, map_smul]
  have hstep := hF.2 (mem_univ (M u)) (mem_univ (M v)) ha hb hab
  rw [← map_sub M u v] at hstep
  have hnorm_sq : (σ * ‖u - v‖) ^ 2 ≤ ‖M (u - v)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hσ (norm_nonneg _)) (hM (u - v)) 2
  have hmul : a * b * (μ * σ ^ 2 / 2 * ‖u - v‖ ^ 2) ≤
      a * b * (μ / 2 * ‖M (u - v)‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hb)
    have heq : μ * σ ^ 2 / 2 * ‖u - v‖ ^ 2 = μ / 2 * (σ * ‖u - v‖) ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hnorm_sq (div_nonneg hμ zero_le_two)
  linarith

/-- **Erratum 2 general obstruction**: if `M : H₁ →L[ℝ] H₀` has a nonzero kernel vector
`v ≠ 0` with `M v = 0`, then `mgproxCoarseObj M F` is not `μ`-strongly convex for any `μ > 0`
(even when `F` is strongly convex). -/
theorem not_strongConvexOn_mgproxCoarseObj_of_ker_ne_bot (M : H₁ →L[ℝ] H₀) (F : H₀ → ℝ)
    (hker : ∃ v : H₁, v ≠ 0 ∧ M v = 0) :
    ¬ ∃ μ > 0, StrongConvexOn univ μ (mgproxCoarseObj M F) := by
  rintro ⟨μ, hμ, hsc⟩
  obtain ⟨v, hv_ne, hv0⟩ := hker
  have hmid := hsc.2 (mem_univ v) (mem_univ (0 : H₁))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [mgproxCoarseObj_apply, smul_zero, add_zero, map_smul, hv0, map_zero, sub_zero,
    smul_eq_mul] at hmid
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
  nlinarith

/-- **Erratum 2 concrete counterexample (`Fin 2 → Fin 1`)**: although
`F(y) = (1 / 2) * ‖y‖ ^ 2` is `1`-strongly convex on `EuclideanSpace ℝ (Fin 1)`, for *every*
continuous linear map `M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)`, the
composition `mgproxCoarseObj M F` fails to be `μ`-strongly convex for all `μ > 0`. -/
theorem not_exists_strongConvexOn_comp_fin2_to_fin1 :
    StrongConvexOn univ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
      ∀ M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1),
        ¬ ∃ μ > 0, StrongConvexOn univ μ
          (mgproxCoarseObj M (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)) := by
  refine ⟨?_, fun M ↦ not_strongConvexOn_mgproxCoarseObj_of_ker_ne_bot M _ ?_⟩
  · rw [strongConvexOn_iff_convex]
    simpa only [one_div, sub_self] using convexOn_const (0 : ℝ) convex_univ
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let a : ℝ := M e₀ 0
    let b : ℝ := M e₁ 0
    by_cases hb : b = 0
    · refine ⟨e₁, ?_, ?_⟩
      · intro h0
        have h1 : (e₁ : Fin 2 → ℝ) 1 = 0 := by simp [h0]
        simp [e₁] at h1
      · ext i
        fin_cases i
        exact hb
    · refine ⟨b • e₀ - a • e₁, ?_, ?_⟩
      · intro h0
        have hcoord : b = 0 := by
          simpa [e₀, e₁] using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
        exact hb hcoord
      · ext i
        fin_cases i
        simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply]
        change b * a - a * b = 0
        ring

end StrongConvexLinearMap

/-! ### 4. Compact convex composite subdifferentials, support functions, and indicator ray -/

section CompactSubdifferential

section InnerSpaceBounds

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- Closedness of the Hilbert subdifferential of a composite objective `f + g` at any `x : H₀`. -/
theorem isClosed_subdifferential_composite_coe (f g : H₀ → ℝ) (x : H₀) :
    IsClosed (TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f (fun y ↦ (g y : EReal))) x) :=
  TauCeti.isClosed_subdifferential (innerₗ H₀)
    (fun z ↦ by
      have hfun : (innerₗ H₀ z : H₀ → ℝ) = fun t ↦ ⟪z, t⟫_ℝ := rfl
      rw [hfun]
      exact continuous_const.inner continuous_id) _ x

/-- Convexity of the Hilbert subdifferential of a composite objective `f + g` at any `x : H₀`. -/
theorem convex_subdifferential_composite_coe (f g : H₀ → ℝ) (x : H₀) :
    Convex ℝ (TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f (fun y ↦ (g y : EReal))) x) :=
  TauCeti.convex_subdifferential (innerₗ H₀) _ x

/-- Boundedness of `∂g(x)` whenever `g : H₀ → ℝ` is continuous at `x`. -/
theorem isBounded_subdifferential_coe_of_continuousAt {g : H₀ → ℝ} {x : H₀}
    (hcont : ContinuousAt g x) :
    Bornology.IsBounded
      (TauCeti.subdifferential (innerₗ H₀) (fun y ↦ (g y : EReal)) x) := by
  have hnhds : g ⁻¹' Iio (g x + 1) ∈ 𝓝 x :=
    hcont (isOpen_Iio.mem_nhds (lt_add_one (g x)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 / δ, fun q hq ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hq0 : q = 0
  · rw [hq0, norm_zero]; positivity
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq0
    set z : H₀ := x + (δ / (2 * ‖q‖)) • q
    have hz_mem : z ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [z, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ δ / (2 * ‖q‖))]
      have : δ / (2 * ‖q‖) * ‖q‖ = δ / 2 := by field_simp
      rw [this]
      linarith
    have hgz : g z < g x + 1 := hball hz_mem
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H₀) g).1 hq z
    rw [innerₗ_apply_apply] at hsub
    have hz_sub : z - x = (δ / (2 * ‖q‖)) • q := by simp [z]
    rw [hz_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hsub
    have hsimp : δ / (2 * ‖q‖) * ‖q‖ ^ 2 = δ * ‖q‖ / 2 := by field_simp
    rw [hsimp] at hsub
    have hlt : δ * ‖q‖ / 2 < 1 := by linarith
    rw [le_div_iff₀ hδ, mul_comm]
    linarith

/-- Boundedness of the composite subdifferential `∂(f + g)(x)` when `f` is convex with Fréchet
gradient `grad_f x` at `x`, `g` is convex, and `g` is continuous at `x`. -/
theorem isBounded_subdifferential_composite_coe {f g : H₀ → ℝ} {grad_f : H₀ → H₀} {x : H₀}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : ContinuousAt g x) :
    Bornology.IsBounded (TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f (fun y ↦ (g y : EReal))) x) := by
  rw [subdifferential_composite_coe_eq hf_conv hf_deriv hg_conv]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (isBounded_subdifferential_coe_of_continuousAt hg_cont)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖grad_f x‖ + R, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hqR : ‖q‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hq
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le (grad_f x) q).trans (by linarith)

/-- Compactness of the composite subdifferential `∂(f + g)(x)` on any finite-dimensional real
inner product space (`2mgprox.tex`). -/
theorem isCompact_subdifferential_composite_coe [FiniteDimensional ℝ H₀]
    {f g : H₀ → ℝ} {grad_f : H₀ → H₀} {x : H₀}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : ContinuousAt g x) :
    IsCompact (TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f (fun y ↦ (g y : EReal))) x) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_subdifferential_composite_coe f g x)
    (isBounded_subdifferential_composite_coe hf_conv hf_deriv hg_conv hg_cont)

end InnerSpaceBounds

section HilbertSupport

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]

/-- Nonemptiness of the composite subdifferential `∂(f + g)(x)` on a Hilbert space when `f` is
convex with Fréchet gradient `grad_f x` at `x` and `g` is convex and continuous at `x`. -/
theorem nonempty_subdifferential_composite_coe {f g : H₀ → ℝ} {grad_f : H₀ → H₀} {x : H₀}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : ContinuousAt g x) :
    (TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f (fun y ↦ (g y : EReal))) x).Nonempty := by
  rw [subdifferential_composite_coe_eq hf_conv hf_deriv hg_conv]
  exact (PaperLib.Optimization.nonempty_subdifferential_innerₗ_coe hg_conv hg_cont).image _

/-- **Support-function directional derivative formula for `∂(f + g)(x)`** (`2mgprox.tex:613–636`):
on a real Hilbert space, `⟪grad_f x, d⟫_ℝ + rightDirDeriv g x d` is the greatest element of
`(fun s ↦ ⟪s, d⟫_ℝ) '' ∂(f + g)(x)`. -/
theorem isGreatest_inner_subdifferential_composite {f g : H₀ → ℝ} {grad_f : H₀ → H₀} {x : H₀}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : ContinuousAt g x) (d : H₀) :
    IsGreatest ((fun s : H₀ ↦ ⟪s, d⟫_ℝ) '' TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f (fun y ↦ (g y : EReal))) x)
      (⟪grad_f x, d⟫_ℝ + TauCeti.rightDirDeriv g x d) := by
  rw [subdifferential_composite_coe_eq hf_conv hf_deriv hg_conv]
  obtain ⟨⟨q₀, hq₀, hq₀_eq⟩, hmax⟩ :=
    PaperLib.Optimization.isGreatest_inner_subdifferential_coe hg_conv hg_cont d
  dsimp only at hq₀_eq
  refine ⟨⟨grad_f x + q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [inner_add_left, hq₀_eq]
  · rintro _ ⟨s, ⟨q, hq, rfl⟩, rfl⟩
    have hle : ⟪q, d⟫_ℝ ≤ TauCeti.rightDirDeriv g x d := hmax ⟨q, hq, rfl⟩
    dsimp only
    rw [inner_add_left]
    linarith

/-- Identification of the support-function maximum of `∂(f + g)(x)` along `d` with
`PaperLib.Optimization.rightDirectionalDeriv (fun y ↦ f y + g y) x d`. -/
theorem isGreatest_inner_subdifferential_composite_rightDirectionalDeriv
    {f g : H₀ → ℝ} {grad_f : H₀ → H₀} {x : H₀}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : ContinuousAt g x) (d : H₀) :
    IsGreatest ((fun s : H₀ ↦ ⟪s, d⟫_ℝ) '' TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f (fun y ↦ (g y : EReal))) x)
      (PaperLib.Optimization.rightDirectionalDeriv (fun y ↦ f y + g y) x d) := by
  have hg_wc : PaperLib.Optimization.IsWeaklyConvexOn 0 g univ := by
    rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨le_rfl, ?_⟩
    simpa only [zero_div, zero_mul, add_zero] using hg_conv
  rw [PaperLib.Optimization.rightDirectionalDeriv_composite hf_deriv hg_wc d]
  simp only [zero_div, zero_mul, add_zero, sub_zero]
  exact isGreatest_inner_subdifferential_composite hf_conv hf_deriv hg_conv hg_cont d

end HilbertSupport

section BoundaryIndicatorCounterexample

/-- Extended-real characteristic indicator `ι_{[0, ∞)}(t)` on `ℝ`, equal to `0` for `0 ≤ t` and
`⊤` for `t < 0`. -/
def nonnegIndicator (t : ℝ) : EReal :=
  if 0 ≤ t then 0 else ⊤

/-- Defining formula for `nonnegIndicator`. -/
theorem nonnegIndicator_def (t : ℝ) :
    nonnegIndicator t = if 0 ≤ t then 0 else ⊤ := rfl

@[simp, grind =]
theorem nonnegIndicator_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    nonnegIndicator t = 0 := by
  simp [nonnegIndicator_def, ht]

@[simp, grind =]
theorem nonnegIndicator_of_neg {t : ℝ} (ht : t < 0) :
    nonnegIndicator t = ⊤ := by
  simp [nonnegIndicator_def, not_le.2 ht]

/-- At the boundary point `0`, the subdifferential of `nonnegIndicator` is the unbounded nonpositive
ray `Iic 0 = (-∞, 0]` (`2mgprox.tex`, Remark `\label{remark:compact}`, line 642). -/
theorem subdifferential_nonnegIndicator_zero_eq_Iic :
    TauCeti.subdifferential (innerₗ ℝ) nonnegIndicator 0 = Iic (0 : ℝ) := by
  ext q
  rw [TauCeti.mem_subdifferential_iff, mem_Iic]
  simp only [nonnegIndicator_of_nonneg le_rfl, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
    EReal.zero_ne_top, zero_add, sub_zero, innerₗ_apply_apply, RCLike.inner_apply,
    RCLike.conj_to_real, true_and]
  constructor
  · intro h
    have h1 := h 1
    rw [nonnegIndicator_of_nonneg zero_le_one, mul_one, EReal.coe_nonpos] at h1
    exact h1
  · intro hq z
    by_cases hz : 0 ≤ z
    · rw [nonnegIndicator_of_nonneg hz, EReal.coe_nonpos]
      exact mul_nonpos_of_nonpos_of_nonneg hq hz
    · rw [nonnegIndicator_of_neg (lt_of_not_ge hz)]
      exact le_top

/-- **Boundary non-compactness witness** (`2mgprox.tex:642`): the subdifferential of the convex
indicator `nonnegIndicator` at the boundary point `0` is *not* compact. -/
theorem not_isCompact_subdifferential_nonnegIndicator_zero :
    ¬ IsCompact (TauCeti.subdifferential (innerₗ ℝ) nonnegIndicator 0) := by
  rw [subdifferential_nonnegIndicator_zero_eq_Iic]
  intro hcomp
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hcomp.isBounded
  have hmem : -(|R| + 1) ∈ Iic (0 : ℝ) := by
    rw [mem_Iic]
    linarith [abs_nonneg R]
  have hb := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ |R| + 1)] at hb
  linarith [le_abs_self R]

end BoundaryIndicatorCounterexample

end CompactSubdifferential

end Papers.arxiv_2302_04077

end

end
