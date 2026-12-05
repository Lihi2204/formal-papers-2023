module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Projection onto the Epigraph of a Parabola

This module formalizes Section 6 ("Projection onto epigraph of a parabola") of Heinz H. Bauschke,
Manish Krishan Lal, and Xianfu Wang, *Real roots of real cubics and optimization*
(`arXiv:2302.10731v1`).

Given $\alpha > 0$ and the quadratic function $h \colon \mathbb{R}^n \to \mathbb{R}$,
$h(x) = \alpha \|x\|^2$, we work in the Euclidean $L^2$ product space
`ParabolaSpace n := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)` and define its epigraph
$E = \mathrm{epi}\, h$. We prove that $E$ is nonempty, closed, and convex, hence admits a unique
Euclidean nearest point everywhere, and we derive the closed-form cubic/trigonometric formula for
the nearest-point projection $P_E(\mathbf{y}, \eta)$ verified directly via the Hilbert-space
variational inequality.

## Main declarations

- **Ambient space, quadratic objective, and epigraph**:
  `Papers.arxiv_2302_10731.ParabolaSpace`, `Papers.arxiv_2302_10731.parabolaQuadratic`,
  `Papers.arxiv_2302_10731.parabolaQuadratic_def`,
  `Papers.arxiv_2302_10731.parabolaEpigraph`, `Papers.arxiv_2302_10731.parabolaEpigraph_def`,
  `Papers.arxiv_2302_10731.mem_parabolaEpigraph_iff`,
  `Papers.arxiv_2302_10731.toLp_mem_parabolaEpigraph_iff`,
  `Papers.arxiv_2302_10731.nonempty_parabolaEpigraph`,
  `Papers.arxiv_2302_10731.isClosed_parabolaEpigraph`,
  `Papers.arxiv_2302_10731.convex_parabolaEpigraph`,
  `Papers.arxiv_2302_10731.unpSet_parabolaEpigraph`.
- **Scaled proximal mapping of $x h$**:
  `Papers.arxiv_2302_10731.parabolaProx`, `Papers.arxiv_2302_10731.parabolaProx_def`,
  `Papers.arxiv_2302_10731.parabolaProx_zero`, `Papers.arxiv_2302_10731.parabolaProx_zero_vec`,
  `Papers.arxiv_2302_10731.isMinOn_parabolaProx`,
  `Papers.arxiv_2302_10731.eq_parabolaProx_of_isMinOn`.
- **Secular function, cubic reduction, and Cardano/trigonometric parameter**:
  `Papers.arxiv_2302_10731.parabolaCubicP`, `Papers.arxiv_2302_10731.parabolaCubicP_def`,
  `Papers.arxiv_2302_10731.parabolaCubicP_nonpos`, `Papers.arxiv_2302_10731.parabolaCubicQ`,
  `Papers.arxiv_2302_10731.parabolaCubicQ_def`, `Papers.arxiv_2302_10731.parabolaCubicDelta`,
  `Papers.arxiv_2302_10731.parabolaCubicDelta_def`,
  `Papers.arxiv_2302_10731.parabolaCubicDelta_eq_radicand`,
  `Papers.arxiv_2302_10731.parabolaCubicDelta_eq`,
  `Papers.arxiv_2302_10731.parabolaCubicPoly`, `Papers.arxiv_2302_10731.parabolaCubicPoly_def`,
  `Papers.arxiv_2302_10731.parabolaCubicPoly_eq_factor`,
  `Papers.arxiv_2302_10731.parabolaCubicPoly_eq_depressedCubic`,
  `Papers.arxiv_2302_10731.parabolaProjPhi`, `Papers.arxiv_2302_10731.parabolaProjPhi_def`,
  `Papers.arxiv_2302_10731.parabolaCubicPoly_eq_neg_mul_parabolaProjPhi`,
  `Papers.arxiv_2302_10731.parabolaProjPhi_eq_zero_iff_parabolaCubicPoly_eq_zero`,
  `Papers.arxiv_2302_10731.strictAntiOn_parabolaProjPhi`,
  `Papers.arxiv_2302_10731.parabolaProjPhi_zero_pos`,
  `Papers.arxiv_2302_10731.parabolaProjParam`, `Papers.arxiv_2302_10731.parabolaProjParam_def`,
  `Papers.arxiv_2302_10731.parabolaProjParam_of_nonneg`,
  `Papers.arxiv_2302_10731.parabolaProjParam_of_neg`,
  `Papers.arxiv_2302_10731.parabolaProjParam_eq_cardanoRoot_of_nonneg`,
  `Papers.arxiv_2302_10731.parabolaCubicPoly_parabolaProjParam`,
  `Papers.arxiv_2302_10731.parabolaProjParam_pos`,
  `Papers.arxiv_2302_10731.parabolaProjPhi_parabolaProjParam`,
  `Papers.arxiv_2302_10731.parabolaProjPhi_eq_zero_iff_eq_parabolaProjParam`,
  `Papers.arxiv_2302_10731.existsUnique_pos_parabolaProjPhi_eq_zero`,
  `Papers.arxiv_2302_10731.parabolaCubicPoly_eq_zero_iff_eq_parabolaProjParam`,
  `Papers.arxiv_2302_10731.existsUnique_pos_parabolaCubicPoly_eq_zero`.
- **Main projection theorems**:
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph_of_mem`,
  `Papers.arxiv_2302_10731.mem_metricProjSet_parabolaEpigraph_of_lt`,
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph_of_lt`,
  `Papers.arxiv_2302_10731.metricProjSet_parabolaEpigraph_of_lt`,
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph_of_notMem`,
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph`.
- **Concrete non-vacuity witnesses (`n = 2`, `α = 1 / 2`)**:
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph_witness_mem`,
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph_witness_delta_pos`,
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph_witness_delta_zero_of_zero`,
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph_witness_delta_zero_of_ne_zero`,
  `Papers.arxiv_2302_10731.nearestPointProj_parabolaEpigraph_witness_delta_neg`.

## Source correspondence

- `230220.tex` (`arXiv:2302.10731v1`), Section
  `\label{sec:projepipar}` (lines 1738–1861):
  - Equation (lines 1745–1749): `parabolaQuadratic`, `parabolaEpigraph`.
  - Theorem `\label{t:projepipar}` (lines 1752–1781): `parabolaCubicP`, `parabolaCubicQ`,
    `parabolaCubicDelta`, `parabolaCubicDelta_eq`, `parabolaProjParam`,
    `nearestPointProj_parabolaEpigraph_of_mem`, `nearestPointProj_parabolaEpigraph_of_lt`,
    `nearestPointProj_parabolaEpigraph_of_notMem`, `nearestPointProj_parabolaEpigraph`.
  - Proof of `\label{t:projepipar}` (lines 1782–1850): `parabolaProx`, `isMinOn_parabolaProx`,
    `parabolaProjPhi`, `strictAntiOn_parabolaProjPhi`, `parabolaCubicPoly`,
    `parabolaCubicPoly_eq_depressedCubic`, `parabolaCubicPoly_parabolaProjParam`,
    `parabolaProjParam_pos`, `existsUnique_pos_parabolaProjPhi_eq_zero`,
    `existsUnique_pos_parabolaCubicPoly_eq_zero`, `mem_metricProjSet_parabolaEpigraph_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_10731

/-! ### Ambient Euclidean space and epigraph of `x ↦ α * ‖x‖ ^ 2` -/

section Epigraph

/-- The Euclidean $L^2$ product space $\mathbb{R}^n \times \mathbb{R}$ equipped with its standard
Hilbert space inner product and $L^2$ norm. -/
abbrev ParabolaSpace (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

/-- The scaled squared Euclidean norm $h(x) = \alpha \|x\|^2$ on $\mathbb{R}^n$. -/
noncomputable def parabolaQuadratic (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α * ‖x‖ ^ 2

/-- Definitional expansion of `parabolaQuadratic`. -/
lemma parabolaQuadratic_def (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    parabolaQuadratic n α x = α * ‖x‖ ^ 2 := rfl

/-- The epigraph $E = \{(x, t) \in \mathbb{R}^n \times \mathbb{R} \mid \alpha \|x\|^2 \le t\}$ of
$x \mapsto \alpha \|x\|^2$ in `ParabolaSpace n`. -/
noncomputable def parabolaEpigraph (n : ℕ) (α : ℝ) : Set (ParabolaSpace n) :=
  {p | α * ‖(WithLp.ofLp p).1‖ ^ 2 ≤ (WithLp.ofLp p).2}

/-- Definitional expansion of `parabolaEpigraph`. -/
lemma parabolaEpigraph_def (n : ℕ) (α : ℝ) :
    parabolaEpigraph n α = {p | α * ‖(WithLp.ofLp p).1‖ ^ 2 ≤ (WithLp.ofLp p).2} := rfl

/-- Membership characterization for `parabolaEpigraph`. -/
@[simp, grind =]
lemma mem_parabolaEpigraph_iff {n : ℕ} {α : ℝ} {p : ParabolaSpace n} :
    p ∈ parabolaEpigraph n α ↔ α * ‖(WithLp.ofLp p).1‖ ^ 2 ≤ (WithLp.ofLp p).2 :=
  Iff.rfl

/-- Membership characterization for `WithLp.toLp 2 (y, η)` in `parabolaEpigraph`. -/
lemma toLp_mem_parabolaEpigraph_iff {n : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin n)} {η : ℝ} :
    WithLp.toLp 2 (y, η) ∈ parabolaEpigraph n α ↔ α * ‖y‖ ^ 2 ≤ η :=
  Iff.rfl

/-- The epigraph `parabolaEpigraph n α` is always nonempty, as it contains the origin `0`. -/
theorem nonempty_parabolaEpigraph (n : ℕ) (α : ℝ) : (parabolaEpigraph n α).Nonempty := by
  refine ⟨0, ?_⟩
  simp [parabolaEpigraph_def]

/-- The epigraph `parabolaEpigraph n α` is closed in `ParabolaSpace n`. -/
theorem isClosed_parabolaEpigraph (n : ℕ) (α : ℝ) : IsClosed (parabolaEpigraph n α) := by
  have hcont₁ : Continuous (fun p : ParabolaSpace n ↦
      α * ‖WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ p‖ ^ 2) := by
    fun_prop
  have hcont₂ : Continuous (fun p : ParabolaSpace n ↦
      WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ p) := by
    fun_prop
  simpa [parabolaEpigraph_def] using isClosed_le hcont₁ hcont₂

/-- For any `0 ≤ α`, the epigraph `parabolaEpigraph n α` is a convex subset of `ParabolaSpace n`.
-/
theorem convex_parabolaEpigraph {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ (parabolaEpigraph n α) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_parabolaEpigraph_iff] at hp₁ hp₂ ⊢
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
  have hnorm_sum :
      ‖a • (WithLp.ofLp p₁).1 + b • (WithLp.ofLp p₂).1‖ ≤
        a * ‖(WithLp.ofLp p₁).1‖ + b * ‖(WithLp.ofLp p₂).1‖ := by
    calc ‖a • (WithLp.ofLp p₁).1 + b • (WithLp.ofLp p₂).1‖
      _ ≤ ‖a • (WithLp.ofLp p₁).1‖ + ‖b • (WithLp.ofLp p₂).1‖ := norm_add_le _ _
      _ = a * ‖(WithLp.ofLp p₁).1‖ + b * ‖(WithLp.ofLp p₂).1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq_le :
      ‖a • (WithLp.ofLp p₁).1 + b • (WithLp.ofLp p₂).1‖ ^ 2 ≤
        (a * ‖(WithLp.ofLp p₁).1‖ + b * ‖(WithLp.ofLp p₂).1‖) ^ 2 := by
    gcongr
  have hconv_sq :
      (a * ‖(WithLp.ofLp p₁).1‖ + b * ‖(WithLp.ofLp p₂).1‖) ^ 2 ≤
        a * ‖(WithLp.ofLp p₁).1‖ ^ 2 + b * ‖(WithLp.ofLp p₂).1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖(WithLp.ofLp p₁).1‖ - ‖(WithLp.ofLp p₂).1‖), mul_nonneg ha hb]
  have hmul :
      α * (a * ‖(WithLp.ofLp p₁).1‖ ^ 2 + b * ‖(WithLp.ofLp p₂).1‖ ^ 2) ≤
        a * (WithLp.ofLp p₁).2 + b * (WithLp.ofLp p₂).2 := by
    nlinarith
  have hleft :
      α * ‖a • (WithLp.ofLp p₁).1 + b • (WithLp.ofLp p₂).1‖ ^ 2 ≤
        α * (a * ‖(WithLp.ofLp p₁).1‖ ^ 2 + b * ‖(WithLp.ofLp p₂).1‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hsq_le.trans hconv_sq) hα
  simpa using hleft.trans hmul

/-- For `0 ≤ α`, every point of `ParabolaSpace n` has a unique nearest point in
`parabolaEpigraph n α`. -/
theorem unpSet_parabolaEpigraph {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Metric.unpSet (parabolaEpigraph n α) = Set.univ :=
  Metric.unpSet_eq_univ_of_isClosed_convex
    (nonempty_parabolaEpigraph n α) (isClosed_parabolaEpigraph n α) (convex_parabolaEpigraph hα)

end Epigraph

/-! ### Proximal map of `x • parabolaQuadratic` -/

section ProximalMap

/-- The proximal map $\mathrm{Prox}_{x h}(y) = (1 + 2\alpha x)^{-1} y$ of
$x \cdot (\alpha \|\cdot\|^2)$ for $x \ge 0$ and $\alpha > 0$. -/
noncomputable def parabolaProx (α x : ℝ) {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 + 2 * α * x)⁻¹ • y

/-- Definitional expansion of `parabolaProx`. -/
lemma parabolaProx_def (α x : ℝ) {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    parabolaProx α x y = (1 + 2 * α * x)⁻¹ • y := rfl

/-- At parameter `x = 0`, `parabolaProx` reduces to the identity. -/
@[simp]
lemma parabolaProx_zero (α : ℝ) {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    parabolaProx α 0 y = y := by
  simp [parabolaProx_def]

/-- At `y = 0`, `parabolaProx` returns `0`. -/
@[simp]
lemma parabolaProx_zero_vec (α x : ℝ) {n : ℕ} :
    parabolaProx α x (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [parabolaProx_def]

private lemma parabola_prox_obj_diff {n : ℕ} {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (y u : EuclideanSpace ℝ (Fin n)) :
    (x * parabolaQuadratic n α u + (1 / 2 : ℝ) * ‖u - y‖ ^ 2) -
      (x * parabolaQuadratic n α (parabolaProx α x y) +
        (1 / 2 : ℝ) * ‖parabolaProx α x y - y‖ ^ 2) =
      (α * x + 1 / 2) * ‖u - parabolaProx α x y‖ ^ 2 := by
  set p := parabolaProx α x y
  have hc : 1 + 2 * α * x ≠ 0 := by positivity
  have hpy : p - y = -((2 * α * x) • p) := by
    have hcoeff : (1 + 2 * α * x)⁻¹ - 1 = -((2 * α * x) * (1 + 2 * α * x)⁻¹) := by
      field_simp [hc]
      ring
    calc p - y
      _ = (1 + 2 * α * x)⁻¹ • y - (1 : ℝ) • y := by simp [p, parabolaProx_def]
      _ = ((1 + 2 * α * x)⁻¹ - 1) • y := by rw [sub_smul]
      _ = (-((2 * α * x) * (1 + 2 * α * x)⁻¹)) • y := by rw [hcoeff]
      _ = -(((2 * α * x) * (1 + 2 * α * x)⁻¹) • y) := by rw [neg_smul]
      _ = -((2 * α * x) • p) := by rw [mul_smul, ← parabolaProx_def]
  have hu : u = p + (u - p) := by abel
  have huy : u - y = (p - y) + (u - p) := by abel
  have hnorm_u : ‖u‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, u - p⟫ + ‖u - p‖ ^ 2 := by
    conv_lhs => rw [hu]
    rw [norm_add_sq_real]
  have hnorm_uy : ‖u - y‖ ^ 2 = ‖p - y‖ ^ 2 - 2 * (2 * α * x) * ⟪p, u - p⟫ + ‖u - p‖ ^ 2 := by
    rw [huy, norm_add_sq_real, hpy, inner_neg_left, real_inner_smul_left]
    ring
  rw [parabolaQuadratic_def, parabolaQuadratic_def, hnorm_u, hnorm_uy]
  ring

/-- Variational optimality of `parabolaProx`: for `0 < α` and `0 ≤ x`, `parabolaProx α x y`
globally minimizes `u ↦ x * (α * ‖u‖ ^ 2) + (1 / 2) * ‖u - y‖ ^ 2`. -/
theorem isMinOn_parabolaProx {n : ℕ} {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u ↦ x * parabolaQuadratic n α u + (1 / 2 : ℝ) * ‖u - y‖ ^ 2)
      Set.univ (parabolaProx α x y) := by
  rw [isMinOn_iff]
  intro u _
  have hdiff := parabola_prox_obj_diff hα hx y u
  have hnonneg : 0 ≤ (α * x + 1 / 2) * ‖u - parabolaProx α x y‖ ^ 2 := by positivity
  exact sub_nonneg.mp (hdiff ▸ hnonneg)

/-- Uniqueness of the proximal minimizer: any global minimizer of
`u ↦ x * (α * ‖u‖ ^ 2) + (1 / 2) * ‖u - y‖ ^ 2` equals `parabolaProx α x y`. -/
theorem eq_parabolaProx_of_isMinOn {n : ℕ} {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    {y u : EuclideanSpace ℝ (Fin n)}
    (hu : IsMinOn (fun w ↦ x * parabolaQuadratic n α w + (1 / 2 : ℝ) * ‖w - y‖ ^ 2)
      Set.univ u) :
    u = parabolaProx α x y := by
  have hle :
      x * parabolaQuadratic n α u + (1 / 2 : ℝ) * ‖u - y‖ ^ 2 ≤
        x * parabolaQuadratic n α (parabolaProx α x y) +
          (1 / 2 : ℝ) * ‖parabolaProx α x y - y‖ ^ 2 :=
    hu (Set.mem_univ _)
  have hdiff := parabola_prox_obj_diff hα hx y u
  have hcoeff_pos : 0 < α * x + 1 / 2 := by positivity
  have hnorm_sq : ‖u - parabolaProx α x y‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm_zero : ‖u - parabolaProx α x y‖ = 0 := by
    nlinarith [norm_nonneg (u - parabolaProx α x y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

end ProximalMap

/-! ### Cubic reduction, discriminant, and positive root formula -/

section CubicReduction

/-- Depressed cubic linear coefficient $p = -(2\alpha\eta - 1)^2 / (12\alpha^2)$. -/
noncomputable def parabolaCubicP (α η : ℝ) : ℝ :=
  -((2 * α * η - 1) ^ 2) / (12 * α ^ 2)

/-- Definitional expansion of `parabolaCubicP`. -/
lemma parabolaCubicP_def (α η : ℝ) :
    parabolaCubicP α η = -((2 * α * η - 1) ^ 2) / (12 * α ^ 2) := rfl

/-- The coefficient `parabolaCubicP α η` is always nonpositive. -/
theorem parabolaCubicP_nonpos (α η : ℝ) : parabolaCubicP α η ≤ 0 := by
  rw [parabolaCubicP_def]
  have hnum : 0 ≤ (2 * α * η - 1) ^ 2 := sq_nonneg _
  have hden : 0 ≤ 12 * α ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden

/-- Depressed cubic constant term
$q = ((2\alpha\eta - 1)^3 - 27\alpha^2\nu^2) / (108\alpha^3)$. -/
noncomputable def parabolaCubicQ (α ν η : ℝ) : ℝ :=
  ((2 * α * η - 1) ^ 3 - 27 * α ^ 2 * ν ^ 2) / (108 * α ^ 3)

/-- Definitional expansion of `parabolaCubicQ`. -/
lemma parabolaCubicQ_def (α ν η : ℝ) :
    parabolaCubicQ α ν η = ((2 * α * η - 1) ^ 3 - 27 * α ^ 2 * ν ^ 2) / (108 * α ^ 3) := rfl

/-- Cardano discriminant quantity $\Delta = (p / 3)^3 + (q / 2)^2$. -/
noncomputable def parabolaCubicDelta (α ν η : ℝ) : ℝ :=
  (parabolaCubicP α η / 3) ^ 3 + (parabolaCubicQ α ν η / 2) ^ 2

/-- Definitional expansion of `parabolaCubicDelta`. -/
lemma parabolaCubicDelta_def (α ν η : ℝ) :
    parabolaCubicDelta α ν η =
      (parabolaCubicP α η / 3) ^ 3 + (parabolaCubicQ α ν η / 2) ^ 2 := rfl

/-- `parabolaCubicDelta α ν η` coincides with `Real.depressedCubicRadicand` at
`(parabolaCubicP α η, parabolaCubicQ α ν η)`. -/
theorem parabolaCubicDelta_eq_radicand (α ν η : ℝ) :
    parabolaCubicDelta α ν η =
      Real.depressedCubicRadicand (parabolaCubicP α η) (parabolaCubicQ α ν η) := by
  rw [parabolaCubicDelta_def, Real.depressedCubicRadicand_def]
  ring

/-- Simplified factored formula for `parabolaCubicDelta`:
$\Delta = (27\alpha^2\nu^2 - 2(2\alpha\eta - 1)^3)\nu^2 / (1728\alpha^4)$. -/
theorem parabolaCubicDelta_eq {α : ℝ} (hα : α ≠ 0) (ν η : ℝ) :
    parabolaCubicDelta α ν η =
      (27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3) * ν ^ 2 / (1728 * α ^ 4) := by
  rw [parabolaCubicDelta_def, parabolaCubicP_def, parabolaCubicQ_def]
  field_simp [hα]
  ring

/-- The general cubic polynomial
$f(x) = 4\alpha^2 x^3 + 4\alpha(\alpha\eta + 1)x^2 + (4\alpha\eta + 1)x + (\eta - \alpha\nu^2)$. -/
def parabolaCubicPoly (α ν η x : ℝ) : ℝ :=
  4 * α ^ 2 * x ^ 3 + 4 * α * (α * η + 1) * x ^ 2 + (4 * α * η + 1) * x + (η - α * ν ^ 2)

/-- Definitional expansion of `parabolaCubicPoly`. -/
lemma parabolaCubicPoly_def (α ν η x : ℝ) :
    parabolaCubicPoly α ν η x =
      4 * α ^ 2 * x ^ 3 + 4 * α * (α * η + 1) * x ^ 2 + (4 * α * η + 1) * x +
        (η - α * ν ^ 2) := rfl

/-- Factored form `parabolaCubicPoly α ν η x = (x + η) * (1 + 2 * α * x) ^ 2 - α * ν ^ 2`. -/
theorem parabolaCubicPoly_eq_factor (α ν η x : ℝ) :
    parabolaCubicPoly α ν η x = (x + η) * (1 + 2 * α * x) ^ 2 - α * ν ^ 2 := by
  rw [parabolaCubicPoly_def]
  ring

/-- Depressed-cubic reduction:
`parabolaCubicPoly α ν η x = 4 * α ^ 2 * Real.depressedCubic p q (x + (α * η + 1) / (3 * α))`. -/
theorem parabolaCubicPoly_eq_depressedCubic {α : ℝ} (hα : α ≠ 0) (ν η x : ℝ) :
    parabolaCubicPoly α ν η x =
      4 * α ^ 2 * Real.depressedCubic (parabolaCubicP α η) (parabolaCubicQ α ν η)
        (x + (α * η + 1) / (3 * α)) := by
  rw [parabolaCubicPoly_def, Real.depressedCubic_def, parabolaCubicP_def, parabolaCubicQ_def]
  field_simp [hα]
  ring

/-- The secular function $\varphi(x) = \alpha \nu^2 / (1 + 2\alpha x)^2 - x - \eta$. -/
noncomputable def parabolaProjPhi (α ν η x : ℝ) : ℝ :=
  α * ν ^ 2 / (1 + 2 * α * x) ^ 2 - x - η

/-- Definitional expansion of `parabolaProjPhi`. -/
lemma parabolaProjPhi_def (α ν η x : ℝ) :
    parabolaProjPhi α ν η x = α * ν ^ 2 / (1 + 2 * α * x) ^ 2 - x - η := rfl

/-- Exact algebraic relation `f(x) = -(1 + 2 * α * x) ^ 2 * φ(x)` whenever `1 + 2 * α * x ≠ 0`. -/
theorem parabolaCubicPoly_eq_neg_mul_parabolaProjPhi {α ν η x : ℝ} (hx : 1 + 2 * α * x ≠ 0) :
    parabolaCubicPoly α ν η x = -(1 + 2 * α * x) ^ 2 * parabolaProjPhi α ν η x := by
  have hx2 : (1 + 2 * α * x) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [parabolaCubicPoly_eq_factor, parabolaProjPhi_def, mul_sub, mul_sub, neg_mul,
    mul_div_cancel₀ _ hx2]
  ring

/-- On `0 ≤ x` with `0 < α`, `parabolaProjPhi α ν η x = 0` is equivalent to
`parabolaCubicPoly α ν η x = 0`. -/
theorem parabolaProjPhi_eq_zero_iff_parabolaCubicPoly_eq_zero {α ν η x : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) :
    parabolaProjPhi α ν η x = 0 ↔ parabolaCubicPoly α ν η x = 0 := by
  have hpos : 0 < 1 + 2 * α * x := by positivity
  rw [parabolaCubicPoly_eq_neg_mul_parabolaProjPhi hpos.ne']
  have hsq : -(1 + 2 * α * x) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
  rw [mul_eq_zero]
  simp [hsq]

/-- For `0 < α`, the secular function `parabolaProjPhi α ν η` is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_parabolaProjPhi {α ν η : ℝ} (hα : 0 < α) :
    StrictAntiOn (parabolaProjPhi α ν η) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [Set.mem_Ici] at hx₁ hx₂
  rw [parabolaProjPhi_def, parabolaProjPhi_def]
  have hc₁ : 0 < 1 + 2 * α * x₁ := by positivity
  have hc₂ : 1 + 2 * α * x₁ < 1 + 2 * α * x₂ := by nlinarith
  have hsq₁ : 0 < (1 + 2 * α * x₁) ^ 2 := sq_pos_of_pos hc₁
  have hsq_lt : (1 + 2 * α * x₁) ^ 2 < (1 + 2 * α * x₂) ^ 2 := by nlinarith
  have hnum : 0 ≤ α * ν ^ 2 := by positivity
  have hdiv : α * ν ^ 2 / (1 + 2 * α * x₂) ^ 2 ≤ α * ν ^ 2 / (1 + 2 * α * x₁) ^ 2 :=
    div_le_div_of_nonneg_left hnum hsq₁ hsq_lt.le
  linarith

/-- When $\eta < \alpha \nu^2$, the secular function satisfies $\varphi(0) > 0$. -/
theorem parabolaProjPhi_zero_pos {α ν η : ℝ} (hη : η < α * ν ^ 2) :
    0 < parabolaProjPhi α ν η 0 := by
  rw [parabolaProjPhi_def]
  simpa using sub_pos.mpr hη

/-- Closed-form positive root parameter $x$ for projecting $(\mathbf{y}, \eta)$ onto
$E = \mathrm{epi}(\alpha \|\cdot\|^2)$, with $\nu = \|\mathbf{y}\|$. -/
noncomputable def parabolaProjParam (α ν η : ℝ) : ℝ :=
  if 0 ≤ parabolaCubicDelta α ν η then
    -(α * η + 1) / (3 * α) +
      Real.signedCbrt (-parabolaCubicQ α ν η / 2 + √(parabolaCubicDelta α ν η)) +
      Real.signedCbrt (-parabolaCubicQ α ν η / 2 - √(parabolaCubicDelta α ν η))
  else
    -(α * η + 1) / (3 * α) +
      |2 * α * η - 1| / (3 * α) *
        Real.cos ((1 / 3 : ℝ) *
          Real.arccos ((-parabolaCubicQ α ν η / 2) /
            ((-parabolaCubicP α η / 3) ^ ((3 : ℝ) / 2))))

/-- Definitional expansion of `parabolaProjParam`. -/
lemma parabolaProjParam_def (α ν η : ℝ) :
    parabolaProjParam α ν η =
      if 0 ≤ parabolaCubicDelta α ν η then
        -(α * η + 1) / (3 * α) +
          Real.signedCbrt (-parabolaCubicQ α ν η / 2 + √(parabolaCubicDelta α ν η)) +
          Real.signedCbrt (-parabolaCubicQ α ν η / 2 - √(parabolaCubicDelta α ν η))
      else
        -(α * η + 1) / (3 * α) +
          |2 * α * η - 1| / (3 * α) *
            Real.cos ((1 / 3 : ℝ) *
              Real.arccos ((-parabolaCubicQ α ν η / 2) /
                ((-parabolaCubicP α η / 3) ^ ((3 : ℝ) / 2)))) := rfl

/-- Explicit Cardano branch formula for `parabolaProjParam` when `0 ≤ parabolaCubicDelta α ν η`.
-/
lemma parabolaProjParam_of_nonneg {α ν η : ℝ} (hΔ : 0 ≤ parabolaCubicDelta α ν η) :
    parabolaProjParam α ν η =
      -(α * η + 1) / (3 * α) +
        Real.signedCbrt (-parabolaCubicQ α ν η / 2 + √(parabolaCubicDelta α ν η)) +
        Real.signedCbrt (-parabolaCubicQ α ν η / 2 - √(parabolaCubicDelta α ν η)) :=
  ite_eq_left hΔ

/-- Explicit trigonometric branch formula for `parabolaProjParam` when
`parabolaCubicDelta α ν η < 0`. -/
lemma parabolaProjParam_of_neg {α ν η : ℝ} (hΔ : parabolaCubicDelta α ν η < 0) :
    parabolaProjParam α ν η =
      -(α * η + 1) / (3 * α) +
        |2 * α * η - 1| / (3 * α) *
          Real.cos ((1 / 3 : ℝ) *
            Real.arccos ((-parabolaCubicQ α ν η / 2) /
              ((-parabolaCubicP α η / 3) ^ ((3 : ℝ) / 2)))) :=
  ite_eq_right (not_le_of_gt hΔ)

/-- When `0 ≤ parabolaCubicDelta α ν η`, `parabolaProjParam α ν η` equals
`-(α * η + 1) / (3 * α) + Real.cardanoRoot (parabolaCubicP α η) (parabolaCubicQ α ν η)`. -/
theorem parabolaProjParam_eq_cardanoRoot_of_nonneg {α ν η : ℝ}
    (hΔ : 0 ≤ parabolaCubicDelta α ν η) :
    parabolaProjParam α ν η =
      -(α * η + 1) / (3 * α) +
        Real.cardanoRoot (parabolaCubicP α η) (parabolaCubicQ α ν η) := by
  rw [parabolaProjParam_of_nonneg hΔ, Real.cardanoRoot_def, parabolaCubicDelta_eq_radicand]
  ring

private lemma neg_p_div_three_eq_sq {α : ℝ} (hα : 0 < α) (η : ℝ) :
    -parabolaCubicP α η / 3 = (|2 * α * η - 1| / (6 * α)) ^ 2 := by
  rw [parabolaCubicP_def, div_pow, sq_abs]
  field_simp [hα.ne']
  ring

private lemma neg_p_div_three_rpow_three_halves {α : ℝ} (hα : 0 < α) (η : ℝ) :
    (-parabolaCubicP α η / 3) ^ ((3 : ℝ) / 2) = (|2 * α * η - 1| / (6 * α)) ^ 3 := by
  set A := |2 * α * η - 1| / (6 * α)
  have hA : 0 ≤ A := by positivity
  rw [neg_p_div_three_eq_sq hα η, ← Real.rpow_natCast A 2, ← Real.rpow_mul hA]
  norm_num

private lemma arccos_arg_abs_lt_one_of_delta_neg {α ν η : ℝ} (hα : 0 < α)
    (hΔ : parabolaCubicDelta α ν η < 0) :
    |(-parabolaCubicQ α ν η / 2) / ((-parabolaCubicP α η / 3) ^ ((3 : ℝ) / 2))| < 1 := by
  set p := parabolaCubicP α η
  set q := parabolaCubicQ α ν η
  have hp_cube_neg : (p / 3) ^ 3 < 0 := by
    rw [parabolaCubicDelta_def] at hΔ
    nlinarith [sq_nonneg (q / 2)]
  have hp_neg : p < 0 := by
    by_contra hp_nonneg
    push Not at hp_nonneg
    have hcube_nonneg : 0 ≤ (p / 3) ^ 3 := pow_nonneg (div_nonneg hp_nonneg (by norm_num)) 3
    linarith
  have htwo : 2 * α * η - 1 ≠ 0 := by
    intro hzero
    dsimp [p] at hp_neg
    rw [parabolaCubicP_def, hzero] at hp_neg
    norm_num at hp_neg
  set A := |2 * α * η - 1| / (6 * α)
  have hA_pos : 0 < A := by positivity
  have hden : (-p / 3) ^ ((3 : ℝ) / 2) = A ^ 3 := neg_p_div_three_rpow_three_halves hα η
  have hq_lt : (q / 2) ^ 2 < (A ^ 3) ^ 2 := by
    have hp_cube : (p / 3) ^ 3 = -((A ^ 3) ^ 2) := by
      have hsq : -p / 3 = A ^ 2 := neg_p_div_three_eq_sq hα η
      have hdiv : p / 3 = -(A ^ 2) := by linarith
      rw [hdiv]
      ring
    rw [parabolaCubicDelta_def] at hΔ
    linarith
  rw [hden, abs_div, abs_of_pos (pow_pos hA_pos 3), div_lt_one (pow_pos hA_pos 3),
    ← sq_lt_sq₀ (abs_nonneg _) (pow_pos hA_pos 3).le, sq_abs]
  have hnegq : (-q / 2) ^ 2 = (q / 2) ^ 2 := by ring
  rw [hnegq]
  exact hq_lt

/-- For every `0 < α` and all `ν, η ∈ ℝ`, `parabolaProjParam α ν η` is a real root of the
cubic `parabolaCubicPoly α ν η`. -/
theorem parabolaCubicPoly_parabolaProjParam {α ν η : ℝ} (hα : 0 < α) :
    parabolaCubicPoly α ν η (parabolaProjParam α ν η) = 0 := by
  set p := parabolaCubicP α η
  set q := parabolaCubicQ α ν η
  set Δ := parabolaCubicDelta α ν η
  rw [parabolaCubicPoly_eq_depressedCubic hα.ne']
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · rw [parabolaProjParam_eq_cardanoRoot_of_nonneg hΔ]
    have hshift : -(α * η + 1) / (3 * α) + Real.cardanoRoot p q + (α * η + 1) / (3 * α) =
        Real.cardanoRoot p q := by
      ring
    have hdisc : Real.depressedCubicDiscriminant p q ≤ 0 :=
      (Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos p q).mp
        (parabolaCubicDelta_eq_radicand α ν η ▸ hΔ)
    rw [hshift, Real.depressedCubic_cardanoRoot hdisc, mul_zero]
  · rw [parabolaProjParam_of_neg hΔ]
    set A := |2 * α * η - 1| / (6 * α)
    have hden : (-p / 3) ^ ((3 : ℝ) / 2) = A ^ 3 := neg_p_div_three_rpow_three_halves hα η
    set u := (-q / 2) / ((-p / 3) ^ ((3 : ℝ) / 2))
    have hu_abs : |u| < 1 := arccos_arg_abs_lt_one_of_delta_neg hα hΔ
    have hu_bounds : -1 ≤ u ∧ u ≤ 1 := abs_lt.mp hu_abs |>.elim fun h1 h2 ↦ ⟨h1.le, h2.le⟩
    set θ := Real.arccos u
    have hcos_three : Real.cos (3 * ((1 / 3 : ℝ) * θ)) = u := by
      rw [show 3 * ((1 / 3 : ℝ) * θ) = θ by ring]
      exact Real.cos_arccos hu_bounds.1 hu_bounds.2
    have hcos_cube : 4 * Real.cos ((1 / 3 : ℝ) * θ) ^ 3 - 3 * Real.cos ((1 / 3 : ℝ) * θ) = u := by
      rw [← Real.cos_three_mul, hcos_three]
    have hp_eq : p = -3 * A ^ 2 := by
      have hsq : -p / 3 = A ^ 2 := neg_p_div_three_eq_sq hα η
      linarith
    have hA_pos : 0 < A := by
      by_contra hA0
      have hA_zero : A = 0 := le_antisymm (not_lt.mp hA0) (by positivity)
      have hsq : -p / 3 = A ^ 2 := neg_p_div_three_eq_sq hα η
      rw [hA_zero, sq, zero_mul] at hsq
      have hp0 : p = 0 := by linarith
      dsimp [Δ] at hΔ
      rw [parabolaCubicDelta_def] at hΔ
      have hq2 : 0 ≤ (q / 2) ^ 2 := sq_nonneg _
      nlinarith [show (p / 3) ^ 3 = 0 by rw [hp0]; norm_num]
    have hshift :
        -(α * η + 1) / (3 * α) + |2 * α * η - 1| / (3 * α) * Real.cos ((1 / 3 : ℝ) * θ) +
            (α * η + 1) / (3 * α) =
          2 * A * Real.cos ((1 / 3 : ℝ) * θ) := by
      have hcoeff : |2 * α * η - 1| / (3 * α) = 2 * A := by
        dsimp [A]
        ring
      rw [hcoeff]
      ring
    have hu_mul : 2 * A ^ 3 * u = -q := by
      dsimp [u]
      rw [hden]
      field_simp [hA_pos.ne']
    rw [hshift, Real.depressedCubic_def]
    change 4 * α ^ 2 * ((2 * A * Real.cos ((1 / 3 : ℝ) * θ)) ^ 3 +
        p * (2 * A * Real.cos ((1 / 3 : ℝ) * θ)) + q) = 0
    rw [hp_eq]
    have hdep :
        (2 * A * Real.cos ((1 / 3 : ℝ) * θ)) ^ 3 +
            -3 * A ^ 2 * (2 * A * Real.cos ((1 / 3 : ℝ) * θ)) + q =
          2 * A ^ 3 * (4 * Real.cos ((1 / 3 : ℝ) * θ) ^ 3 - 3 * Real.cos ((1 / 3 : ℝ) * θ)) +
            q := by
      ring
    rw [hdep, hcos_cube, hu_mul]
    ring

private lemma parabolaCubicPoly_shift_neg_inv_two_alpha {α : ℝ} (hα : α ≠ 0)
    (ν η s : ℝ) :
    parabolaCubicPoly α ν η (s - 1 / (2 * α)) =
      4 * α ^ 2 * s ^ 3 + 2 * α * (2 * α * η - 1) * s ^ 2 - α * ν ^ 2 := by
  rw [parabolaCubicPoly_def]
  field_simp [hα]
  ring

private lemma parabolaCubicPoly_neg_of_delta_pos {α ν η t : ℝ} (hα : 0 < α)
    (hη : η < α * ν ^ 2) (hΔ : 0 < parabolaCubicDelta α ν η) (ht : t ≤ 0) :
    parabolaCubicPoly α ν η t < 0 := by
  have hΔ_eq := parabolaCubicDelta_eq hα.ne' ν η
  rw [hΔ_eq] at hΔ
  have hden : 0 < 1728 * α ^ 4 := by positivity
  have hnum_pos : 0 < (27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3) * ν ^ 2 :=
    (div_pos_iff_of_pos_right hden).mp hΔ
  have hν_sq_pos : 0 < ν ^ 2 := by
    by_contra hle
    have hzero : ν ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg ν)
    rw [hzero, mul_zero] at hnum_pos
    exact lt_irrefl 0 hnum_pos
  have hdiff_pos : 0 < 27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3 :=
    pos_of_mul_pos_left hnum_pos hν_sq_pos.le
  rw [parabolaCubicPoly_eq_factor]
  have hαν_pos : 0 < α * ν ^ 2 := mul_pos hα hν_sq_pos
  rcases le_or_gt (t + η) 0 with htu | htu
  · have hmul : (t + η) * (1 + 2 * α * t) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg htu (sq_nonneg _)
    linarith
  · rcases le_or_gt 0 (1 + 2 * α * t) with hw | hw
    · have h1 : 1 + 2 * α * t ≤ 1 := by nlinarith
      have hsq_le : (1 + 2 * α * t) ^ 2 ≤ 1 := by nlinarith
      have htu_le : t + η ≤ η := by linarith
      have hprod : (t + η) * (1 + 2 * α * t) ^ 2 ≤ η := by nlinarith
      linarith
    · have hid :
          4 * (2 * α * η - 1) ^ 3 - 54 * α * (t + η) * (1 + 2 * α * t) ^ 2 =
            (4 * α * (t + η) + (1 + 2 * α * t)) ^ 2 *
              (2 * α * (t + η) - 4 * (1 + 2 * α * t)) := by
        ring
      have hpos_factor : 0 < 2 * α * (t + η) - 4 * (1 + 2 * α * t) := by nlinarith
      have hrhs_nonneg : 0 ≤
          (4 * α * (t + η) + (1 + 2 * α * t)) ^ 2 *
            (2 * α * (t + η) - 4 * (1 + 2 * α * t)) :=
        mul_nonneg (sq_nonneg _) hpos_factor.le
      have hineq : 54 * α * (t + η) * (1 + 2 * α * t) ^ 2 ≤ 4 * (2 * α * η - 1) ^ 3 := by
        linarith
      nlinarith

/-- Whenever `0 < α` and `η < α * ν ^ 2`, the projection parameter `parabolaProjParam α ν η` is
strictly positive. -/
theorem parabolaProjParam_pos {α ν η : ℝ} (hα : 0 < α) (hη : η < α * ν ^ 2) :
    0 < parabolaProjParam α ν η := by
  set x := parabolaProjParam α ν η
  set Δ := parabolaCubicDelta α ν η
  have hΔ_eq : Δ = (27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3) * ν ^ 2 / (1728 * α ^ 4) :=
    parabolaCubicDelta_eq hα.ne' ν η
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · have hden : 0 < 1728 * α ^ 4 := by positivity
    have hΔ_expr :
        (27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3) * ν ^ 2 / (1728 * α ^ 4) < 0 :=
      hΔ_eq ▸ hΔ_neg
    have hnum_neg : (27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3) * ν ^ 2 < 0 := by
      rcases div_neg_iff.mp hΔ_expr with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have hν_sq_pos : 0 < ν ^ 2 := by
      by_contra hle
      have hzero : ν ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg ν)
      rw [hzero, mul_zero] at hnum_neg
      exact lt_irrefl 0 hnum_neg
    have hdiff_neg : 27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3 < 0 :=
      neg_of_mul_neg_left hnum_neg (sq_nonneg ν)
    have hcube_pos : 0 < (2 * α * η - 1) ^ 3 := by
      have hpos_term : 0 < 27 * α ^ 2 * ν ^ 2 := by positivity
      linarith
    have htwo_pos : 0 < 2 * α * η - 1 := by
      by_contra hle
      push Not at hle
      have hpow : (2 * α * η - 1) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) hle
      linarith
    have hroot : parabolaCubicPoly α ν η x = 0 := parabolaCubicPoly_parabolaProjParam hα
    set u := (-parabolaCubicQ α ν η / 2) / ((-parabolaCubicP α η / 3) ^ ((3 : ℝ) / 2))
    set θ := Real.arccos u
    have hu_abs : |u| < 1 := arccos_arg_abs_lt_one_of_delta_neg hα hΔ_neg
    have hu_bounds := abs_lt.mp hu_abs
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hu_bounds.2
    have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hu_bounds.1
    have hphi_mem : (1 / 3 : ℝ) * θ ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcos_gt : 1 / 2 < Real.cos ((1 / 3 : ℝ) * θ) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos hphi_mem hpi3_mem (by linarith)
    have habs_eq : |2 * α * η - 1| = 2 * α * η - 1 := abs_of_pos htwo_pos
    have hx_gt : -(1 / (2 * α)) < x := by
      have hcoeff_pos : 0 < (2 * α * η - 1) / (3 * α) := by positivity
      have hmul_gt :
          (2 * α * η - 1) / (3 * α) * (1 / 2) <
            (2 * α * η - 1) / (3 * α) * Real.cos ((1 / 3 : ℝ) * θ) :=
        mul_lt_mul_of_pos_left hcos_gt hcoeff_pos
      have hlow : -(α * η + 1) / (3 * α) + (2 * α * η - 1) / (3 * α) * (1 / 2) =
          -(1 / (2 * α)) := by
        field_simp [hα.ne']
        ring
      dsimp [x]
      rw [parabolaProjParam_of_neg hΔ_neg, habs_eq]
      linarith
    by_contra hx_le
    push Not at hx_le
    set s := x + 1 / (2 * α)
    set s₀ := (0 : ℝ) + 1 / (2 * α)
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_le : s ≤ s₀ := by dsimp [s, s₀]; linarith
    have hfx_eq : parabolaCubicPoly α ν η x =
        4 * α ^ 2 * s ^ 3 + 2 * α * (2 * α * η - 1) * s ^ 2 - α * ν ^ 2 := by
      have hx_s : x = s - 1 / (2 * α) := by dsimp [s]; ring
      rw [hx_s, parabolaCubicPoly_shift_neg_inv_two_alpha hα.ne']
    have hf0_eq : parabolaCubicPoly α ν η 0 =
        4 * α ^ 2 * s₀ ^ 3 + 2 * α * (2 * α * η - 1) * s₀ ^ 2 - α * ν ^ 2 := by
      have h0_s : (0 : ℝ) = s₀ - 1 / (2 * α) := by dsimp [s₀]; ring
      rw [h0_s, parabolaCubicPoly_shift_neg_inv_two_alpha hα.ne']
    have hf0_neg : parabolaCubicPoly α ν η 0 < 0 := by
      rw [parabolaCubicPoly_def]
      linarith
    have hs3 : s ^ 3 ≤ s₀ ^ 3 := by gcongr
    have hs2 : s ^ 2 ≤ s₀ ^ 2 := by gcongr
    have hfx_le_f0 : parabolaCubicPoly α ν η x ≤ parabolaCubicPoly α ν η 0 := by
      rw [hfx_eq, hf0_eq]
      nlinarith [show 0 < 4 * α ^ 2 by positivity, show 0 < 2 * α * (2 * α * η - 1) by positivity]
    linarith
  · have hrad : √Δ = 0 := by rw [hΔ_zero, Real.sqrt_zero]
    have hden : 1728 * α ^ 4 ≠ 0 := by positivity
    have hΔ_expr :
        (27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3) * ν ^ 2 / (1728 * α ^ 4) = 0 :=
      hΔ_eq ▸ hΔ_zero
    have hnum_zero : (27 * α ^ 2 * ν ^ 2 - 2 * (2 * α * η - 1) ^ 3) * ν ^ 2 = 0 :=
      (div_eq_zero_iff.mp hΔ_expr).resolve_right hden
    dsimp [x]
    rw [parabolaProjParam_of_nonneg hΔ_zero.ge, hrad, add_zero, sub_zero]
    rcases mul_eq_zero.mp hnum_zero with hdiff_zero | hν_zero
    · have htwo_cube : 2 * (2 * α * η - 1) ^ 3 = 27 * α ^ 2 * ν ^ 2 := by linarith
      have hν_sq_pos : 0 < ν ^ 2 := by
        by_contra hle
        have hzero : ν ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg ν)
        rw [hzero, mul_zero] at htwo_cube
        have htwo_zero : 2 * α * η - 1 = 0 := by
          by_contra hne
          have hpow : (2 * α * η - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hne
          exact hpow (by linarith)
        have hhalf : α * η = 1 / 2 := by linarith
        have hν0 : α * ν ^ 2 = 0 := by rw [hzero, mul_zero]
        nlinarith
      have hq_val : -parabolaCubicQ α ν η / 2 = ((2 * α * η - 1) / (6 * α)) ^ 3 := by
        rw [parabolaCubicQ_def]
        have hsub : (2 * α * η - 1) ^ 3 - 27 * α ^ 2 * ν ^ 2 = -((2 * α * η - 1) ^ 3) := by
          linarith
        rw [hsub]
        field_simp [hα.ne']
        ring
      rw [hq_val, Real.signedCbrt_cube]
      have hx_simp : -(α * η + 1) / (3 * α) + (2 * α * η - 1) / (6 * α) +
          (2 * α * η - 1) / (6 * α) = (α * η - 2) / (3 * α) := by
        field_simp [hα.ne']
        ring
      rw [hx_simp]
      have h1 : 27 * α * η < 27 * α ^ 2 * ν ^ 2 := by nlinarith
      have h2 : 0 < 4 * (2 * α * η - 1) ^ 3 - 27 * (2 * α * η) := by linarith
      have hfac : 4 * (2 * α * η - 1) ^ 3 - 27 * (2 * α * η) =
          (2 * α * η - 4) * (4 * α * η + 1) ^ 2 := by
        ring
      rw [hfac] at h2
      have h2_pos : 0 < 2 * α * η - 4 := pos_of_mul_pos_left h2 (sq_nonneg _)
      exact div_pos (by linarith) (by positivity)
    · have hη_neg : η < 0 := by
        rw [hν_zero, mul_zero] at hη
        exact hη
      have hq_val : -parabolaCubicQ α ν η / 2 = ((1 - 2 * α * η) / (6 * α)) ^ 3 := by
        rw [parabolaCubicQ_def, hν_zero]
        field_simp [hα.ne']
        ring
      rw [hq_val, Real.signedCbrt_cube]
      have hx_simp : -(α * η + 1) / (3 * α) + (1 - 2 * α * η) / (6 * α) +
          (1 - 2 * α * η) / (6 * α) = -η := by
        field_simp [hα.ne']
        ring
      rw [hx_simp]
      linarith
  · have hroot : parabolaCubicPoly α ν η x = 0 := parabolaCubicPoly_parabolaProjParam hα
    by_contra hx_le
    push Not at hx_le
    exact (parabolaCubicPoly_neg_of_delta_pos hα hη hΔ_pos hx_le).ne hroot

/-- Whenever `0 < α` and `η < α * ν ^ 2`, `parabolaProjParam α ν η` is a positive root of the
secular equation `parabolaProjPhi α ν η x = 0`. -/
theorem parabolaProjPhi_parabolaProjParam {α ν η : ℝ} (hα : 0 < α) (hη : η < α * ν ^ 2) :
    parabolaProjPhi α ν η (parabolaProjParam α ν η) = 0 :=
  (parabolaProjPhi_eq_zero_iff_parabolaCubicPoly_eq_zero hα
      (parabolaProjParam_pos hα hη).le).mpr
    (parabolaCubicPoly_parabolaProjParam hα)

/-- Characterization of the unique nonnegative root of `parabolaProjPhi α ν η`: for `0 < α`,
`η < α * ν ^ 2`, and `0 ≤ x`, `parabolaProjPhi α ν η x = 0 ↔ x = parabolaProjParam α ν η`. -/
theorem parabolaProjPhi_eq_zero_iff_eq_parabolaProjParam {α ν η : ℝ}
    (hα : 0 < α) (hη : η < α * ν ^ 2) (x : ℝ) (hx : 0 ≤ x) :
    parabolaProjPhi α ν η x = 0 ↔ x = parabolaProjParam α ν η := by
  constructor
  · intro hfx
    have hroot := parabolaProjPhi_parabolaProjParam hα hη
    exact (strictAntiOn_parabolaProjPhi hα).injOn hx (parabolaProjParam_pos hα hη).le
      (hfx.trans hroot.symm)
  · rintro rfl
    exact parabolaProjPhi_parabolaProjParam hα hη

/-- Existence and uniqueness of a positive root of the secular equation `φ(x) = 0`. -/
theorem existsUnique_pos_parabolaProjPhi_eq_zero {α ν η : ℝ} (hα : 0 < α)
    (hη : η < α * ν ^ 2) :
    ∃! x : ℝ, 0 < x ∧ parabolaProjPhi α ν η x = 0 :=
  ⟨parabolaProjParam α ν η,
    ⟨parabolaProjParam_pos hα hη, parabolaProjPhi_parabolaProjParam hα hη⟩,
    fun x ⟨hx_pos, hfx⟩ ↦
      (parabolaProjPhi_eq_zero_iff_eq_parabolaProjParam hα hη x hx_pos.le).mp hfx⟩

/-- On `[0, ∞)`, `parabolaProjParam α ν η` is the unique root of the cubic
`parabolaCubicPoly α ν η`. -/
theorem parabolaCubicPoly_eq_zero_iff_eq_parabolaProjParam {α ν η : ℝ}
    (hα : 0 < α) (hη : η < α * ν ^ 2) (x : ℝ) (hx : 0 ≤ x) :
    parabolaCubicPoly α ν η x = 0 ↔ x = parabolaProjParam α ν η := by
  rw [← parabolaProjPhi_eq_zero_iff_parabolaCubicPoly_eq_zero hα hx]
  exact parabolaProjPhi_eq_zero_iff_eq_parabolaProjParam hα hη x hx

/-- Existence and uniqueness of a positive root of the cubic `parabolaCubicPoly α ν η x = 0`. -/
theorem existsUnique_pos_parabolaCubicPoly_eq_zero {α ν η : ℝ} (hα : 0 < α)
    (hη : η < α * ν ^ 2) :
    ∃! x : ℝ, 0 < x ∧ parabolaCubicPoly α ν η x = 0 :=
  ⟨parabolaProjParam α ν η,
    ⟨parabolaProjParam_pos hα hη, parabolaCubicPoly_parabolaProjParam hα⟩,
    fun x ⟨hx_pos, hfx⟩ ↦
      (parabolaCubicPoly_eq_zero_iff_eq_parabolaProjParam hα hη x hx_pos.le).mp hfx⟩

end CubicReduction

/-! ### Projection onto the epigraph of a parabola -/

section ProjectionTheorem

/-- On-epigraph case: if `z ∈ parabolaEpigraph n α`, then
`Metric.nearestPointProj (parabolaEpigraph n α) z = z`. -/
theorem nearestPointProj_parabolaEpigraph_of_mem {n : ℕ} {α : ℝ} {z : ParabolaSpace n}
    (hz : z ∈ parabolaEpigraph n α) :
    Metric.nearestPointProj (parabolaEpigraph n α) z = z :=
  Metric.nearestPointProj_of_mem hz

/-- Off-epigraph variational certificate: for `0 < α` and `η < α * ‖y‖ ^ 2`, the closed-form
target point belongs to `Metric.metricProjSet (parabolaEpigraph n α) (WithLp.toLp 2 (y, η))`. -/
theorem mem_metricProjSet_parabolaEpigraph_of_lt {n : ℕ} {α : ℝ} (hα : 0 < α)
    (y : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : η < α * ‖y‖ ^ 2) :
    WithLp.toLp 2
        ((1 + 2 * α * parabolaProjParam α ‖y‖ η)⁻¹ • y,
          η + parabolaProjParam α ‖y‖ η) ∈
      Metric.metricProjSet (parabolaEpigraph n α) (WithLp.toLp 2 (y, η)) := by
  set x := parabolaProjParam α ‖y‖ η
  set c := 1 + 2 * α * x
  set u := c⁻¹ • y
  set p₀ : ParabolaSpace n := WithLp.toLp 2 (u, η + x)
  set z : ParabolaSpace n := WithLp.toLp 2 (y, η)
  have hx_pos : 0 < x := parabolaProjParam_pos hα hη
  have hc_pos : 0 < c := by positivity
  have hphi : α * ‖y‖ ^ 2 / c ^ 2 - x - η = 0 := by
    simpa [parabolaProjPhi_def, x, c] using parabolaProjPhi_parabolaProjParam hα hη
  have hnorm_u : α * ‖u‖ ^ 2 = η + x := by
    have h1 : ‖u‖ ^ 2 = (c⁻¹) ^ 2 * ‖y‖ ^ 2 := by
      rw [show u = c⁻¹ • y by rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        mul_pow]
    have h2 : α * ((c⁻¹) ^ 2 * ‖y‖ ^ 2) = α * ‖y‖ ^ 2 / c ^ 2 := by
      rw [inv_pow, div_eq_mul_inv]
      ring
    rw [h1, h2]
    linarith
  have hp₀_mem : p₀ ∈ parabolaEpigraph n α := by
    rw [toLp_mem_parabolaEpigraph_iff]
    exact hnorm_u.le
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_parabolaEpigraph hα.le)]
  refine ⟨hp₀_mem, fun q₀ hq₀ ↦ ?_⟩
  rw [mem_parabolaEpigraph_iff] at hq₀
  set w := (WithLp.ofLp q₀).1
  set ζ := (WithLp.ofLp q₀).2
  have hyu : y - u = (2 * α * x) • u := by
    have hcoeff : 1 - c⁻¹ = (2 * α * x) * c⁻¹ := by
      calc 1 - c⁻¹
        _ = c * c⁻¹ - c⁻¹ := by rw [mul_inv_cancel₀ hc_pos.ne']
        _ = (c - 1) * c⁻¹ := by ring
        _ = (2 * α * x) * c⁻¹ := by dsimp [c]; ring
    calc y - u
      _ = (1 : ℝ) • y - c⁻¹ • y := by simp [u]
      _ = (1 - c⁻¹) • y := by rw [sub_smul]
      _ = ((2 * α * x) * c⁻¹) • y := by rw [hcoeff]
      _ = (2 * α * x) • u := by rw [mul_smul]
  have hinner_prod : ⟪z - p₀, q₀ - p₀⟫ =
      ⟪y - u, w - u⟫ + (η - (η + x)) * (ζ - (η + x)) := by
    rw [WithLp.prod_inner_apply]
    simp [z, p₀, w, ζ]
    ring
  have hinner_main : ⟪y - u, w - u⟫ = (2 * α * x) * ⟪u, w - u⟫ := by
    rw [hyu, real_inner_smul_left]
  have hsq_wu : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪u, w⟫ + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner_wu : ⟪u, w - u⟫ = ⟪u, w⟫ - ‖u‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hbound_ζ : x * (α * ‖w‖ ^ 2 - α * ‖u‖ ^ 2) ≤ x * (ζ - (η + x)) := by
    refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
    linarith [hq₀, hnorm_u]
  have hcombine :
      2 * α * x * (⟪u, w⟫ - ‖u‖ ^ 2) - x * (α * ‖w‖ ^ 2 - α * ‖u‖ ^ 2) =
        -(α * x * ‖w - u‖ ^ 2) := by
    rw [hsq_wu]
    ring
  have hnonneg : 0 ≤ α * x * ‖w - u‖ ^ 2 := by positivity
  rw [hinner_prod, hinner_main, hinner_wu]
  linarith

/-- Off-epigraph case (coordinate form): for `0 < α` and `η < α * ‖y‖ ^ 2`, the nearest-point
projection of `WithLp.toLp 2 (y, η)` onto `parabolaEpigraph n α` equals
`WithLp.toLp 2 ((1 + 2 * α * x)⁻¹ • y, η + x)` with `x = parabolaProjParam α ‖y‖ η`. -/
theorem nearestPointProj_parabolaEpigraph_of_lt {n : ℕ} {α : ℝ} (hα : 0 < α)
    (y : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : η < α * ‖y‖ ^ 2) :
    Metric.nearestPointProj (parabolaEpigraph n α) (WithLp.toLp 2 (y, η)) =
      WithLp.toLp 2
        ((1 + 2 * α * parabolaProjParam α ‖y‖ η)⁻¹ • y,
          η + parabolaProjParam α ‖y‖ η) := by
  have hunp : WithLp.toLp 2 (y, η) ∈ Metric.unpSet (parabolaEpigraph n α) := by
    rw [unpSet_parabolaEpigraph hα.le]
    exact Set.mem_univ _
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp
    (mem_metricProjSet_parabolaEpigraph_of_lt hα y hη)).symm

/-- Off-epigraph metric projection set: for `0 < α` and `η < α * ‖y‖ ^ 2`,
`Metric.metricProjSet (parabolaEpigraph n α) (WithLp.toLp 2 (y, η))` is the singleton containing
the explicit projection point. -/
theorem metricProjSet_parabolaEpigraph_of_lt {n : ℕ} {α : ℝ} (hα : 0 < α)
    (y : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : η < α * ‖y‖ ^ 2) :
    Metric.metricProjSet (parabolaEpigraph n α) (WithLp.toLp 2 (y, η)) =
      {WithLp.toLp 2
        ((1 + 2 * α * parabolaProjParam α ‖y‖ η)⁻¹ • y,
          η + parabolaProjParam α ‖y‖ η)} := by
  have hunp : WithLp.toLp 2 (y, η) ∈ Metric.unpSet (parabolaEpigraph n α) := by
    rw [unpSet_parabolaEpigraph hα.le]
    exact Set.mem_univ _
  rw [Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp,
    nearestPointProj_parabolaEpigraph_of_lt hα y hη]

/-- Off-epigraph case for an arbitrary point `z ∉ parabolaEpigraph n α` in `ParabolaSpace n`. -/
theorem nearestPointProj_parabolaEpigraph_of_notMem {n : ℕ} {α : ℝ} (hα : 0 < α)
    {z : ParabolaSpace n} (hz : z ∉ parabolaEpigraph n α) :
    Metric.nearestPointProj (parabolaEpigraph n α) z =
      WithLp.toLp 2
        ((1 + 2 * α * parabolaProjParam α ‖(WithLp.ofLp z).1‖ (WithLp.ofLp z).2)⁻¹ •
            (WithLp.ofLp z).1,
          (WithLp.ofLp z).2 +
            parabolaProjParam α ‖(WithLp.ofLp z).1‖ (WithLp.ofLp z).2) := by
  have hη : (WithLp.ofLp z).2 < α * ‖(WithLp.ofLp z).1‖ ^ 2 := by
    simpa [mem_parabolaEpigraph_iff] using hz
  have hz_eq : WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) = z := rfl
  conv_lhs => rw [← hz_eq]
  exact nearestPointProj_parabolaEpigraph_of_lt hα (WithLp.ofLp z).1 hη

/-- Complete piecewise characterization of the Euclidean nearest-point projection onto
`parabolaEpigraph n α` for all `0 < α` and all `z : ParabolaSpace n`. -/
theorem nearestPointProj_parabolaEpigraph {n : ℕ} {α : ℝ} (hα : 0 < α) (z : ParabolaSpace n) :
    Metric.nearestPointProj (parabolaEpigraph n α) z =
      if α * ‖(WithLp.ofLp z).1‖ ^ 2 ≤ (WithLp.ofLp z).2 then z
      else
        WithLp.toLp 2
          ((1 + 2 * α * parabolaProjParam α ‖(WithLp.ofLp z).1‖ (WithLp.ofLp z).2)⁻¹ •
              (WithLp.ofLp z).1,
            (WithLp.ofLp z).2 +
              parabolaProjParam α ‖(WithLp.ofLp z).1‖ (WithLp.ofLp z).2) := by
  by_cases hz : z ∈ parabolaEpigraph n α
  · have hle : α * ‖(WithLp.ofLp z).1‖ ^ 2 ≤ (WithLp.ofLp z).2 :=
      mem_parabolaEpigraph_iff.mp hz
    rw [ite_eq_left hle]
    exact nearestPointProj_parabolaEpigraph_of_mem hz
  · have hnot : ¬(α * ‖(WithLp.ofLp z).1‖ ^ 2 ≤ (WithLp.ofLp z).2) := by
      simpa [mem_parabolaEpigraph_iff] using hz
    rw [ite_eq_right hnot]
    exact nearestPointProj_parabolaEpigraph_of_notMem hα hz

end ProjectionTheorem

/-! ### Concrete non-vacuity witnesses (`n = 2`, `α = 1 / 2`) -/

section Witnesses

private lemma witness_vec_norm_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma witness_proj_param_one {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (hη : η < (1 / 2 : ℝ) * ‖y‖ ^ 2)
    (hroot : (1 + η) * (1 + 2 * (1 / 2 : ℝ) * 1) ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 = 0) :
    parabolaProjParam (1 / 2) ‖y‖ η = 1 := by
  refine ((parabolaCubicPoly_eq_zero_iff_eq_parabolaProjParam
    (by norm_num) hη 1 (by norm_num)).mp ?_).symm
  rw [parabolaCubicPoly_eq_factor]
  exact hroot

private lemma witness_smul_half_eq (a b c d : ℝ) (hc : c = a / 2) (hd : d = b / 2) :
    (1 + 2 * (1 / 2 : ℝ) * 1)⁻¹ • (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![c, d] := by
  have hcoeff : (1 + 2 * (1 / 2 : ℝ) * 1)⁻¹ = 1 / 2 := by norm_num
  rw [hcoeff]
  ext i
  fin_cases i
  · simp [hc]; ring
  · simp [hd]; ring

/-- Non-vacuity witness (on-epigraph regime, `z ∈ E`): for `n = 2`, `α = 1 / 2`,
`y = (1, 1)`, `η = 2`, the projection fixes `z`. -/
theorem nearestPointProj_parabolaEpigraph_witness_mem :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    Metric.nearestPointProj (parabolaEpigraph 2 (1 / 2)) (WithLp.toLp 2 (y, 2)) =
      WithLp.toLp 2 (y, 2) := by
  intro y
  have hmem : WithLp.toLp 2 (y, (2 : ℝ)) ∈ parabolaEpigraph 2 (1 / 2) := by
    rw [toLp_mem_parabolaEpigraph_iff, witness_vec_norm_sq]
    norm_num
  exact nearestPointProj_parabolaEpigraph_of_mem hmem

/-- Non-vacuity witness (`Δ > 0` regime): for `n = 2`, `α = 1 / 2`, `y = (2, 2)`, `η = 0`, we
have `z ∉ E`, `parabolaCubicDelta > 0`, `parabolaProjParam = 1`, and
`P_E((2, 2), 0) = ((1, 1), 1)`. -/
theorem nearestPointProj_parabolaEpigraph_witness_delta_pos :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    0 < parabolaCubicDelta (1 / 2) ‖y‖ 0 ∧
      parabolaProjParam (1 / 2) ‖y‖ 0 = 1 ∧
      Metric.nearestPointProj (parabolaEpigraph 2 (1 / 2)) (WithLp.toLp 2 (y, 0)) =
        WithLp.toLp 2 (p, 1) := by
  intro y p
  have hy2 : ‖y‖ ^ 2 = 8 := by
    rw [witness_vec_norm_sq]
    norm_num
  have hη : (0 : ℝ) < (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    rw [hy2]
    norm_num
  have hΔ : 0 < parabolaCubicDelta (1 / 2) ‖y‖ 0 := by
    rw [parabolaCubicDelta_eq (by norm_num), hy2]
    norm_num
  have hx : parabolaProjParam (1 / 2) ‖y‖ 0 = 1 :=
    witness_proj_param_one y 0 hη (by rw [hy2]; norm_num)
  refine ⟨hΔ, hx, ?_⟩
  rw [nearestPointProj_parabolaEpigraph_of_lt (by norm_num) y hη, hx]
  congr 2
  · exact witness_smul_half_eq 2 2 1 1 (by norm_num) (by norm_num)
  · norm_num

/-- Non-vacuity witness (`Δ = 0` with `y = 0`): for `n = 2`, `α = 1 / 2`, `y = 0`, `η = -1`,
we have `z ∉ E`, `parabolaCubicDelta = 0`, `parabolaProjParam = 1`, and
`P_E(0, -1) = (0, 0)`. -/
theorem nearestPointProj_parabolaEpigraph_witness_delta_zero_of_zero :
    parabolaCubicDelta (1 / 2) ‖(0 : EuclideanSpace ℝ (Fin 2))‖ (-1) = 0 ∧
      parabolaProjParam (1 / 2) ‖(0 : EuclideanSpace ℝ (Fin 2))‖ (-1) = 1 ∧
      Metric.nearestPointProj (parabolaEpigraph 2 (1 / 2))
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), -1)) =
        WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), 0) := by
  have hη : (-1 : ℝ) < (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    simp
  have hΔ : parabolaCubicDelta (1 / 2) ‖(0 : EuclideanSpace ℝ (Fin 2))‖ (-1) = 0 := by
    rw [parabolaCubicDelta_eq (by norm_num)]
    simp
  have hx : parabolaProjParam (1 / 2) ‖(0 : EuclideanSpace ℝ (Fin 2))‖ (-1) = 1 :=
    witness_proj_param_one (0 : EuclideanSpace ℝ (Fin 2)) (-1) hη (by simp)
  refine ⟨hΔ, hx, ?_⟩
  rw [nearestPointProj_parabolaEpigraph_of_lt (by norm_num) 0 hη, hx]
  simp

/-- Non-vacuity witness (`Δ = 0` with `y ≠ 0`): for `n = 2`, `α = 1 / 2`, `y = (8, 0)`, `η = 7`,
we have `z ∉ E`, `parabolaCubicDelta = 0`, `parabolaProjParam = 1`, and
`P_E((8, 0), 7) = ((4, 0), 8)`. -/
theorem nearestPointProj_parabolaEpigraph_witness_delta_zero_of_ne_zero :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8, 0]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
    parabolaCubicDelta (1 / 2) ‖y‖ 7 = 0 ∧
      parabolaProjParam (1 / 2) ‖y‖ 7 = 1 ∧
      Metric.nearestPointProj (parabolaEpigraph 2 (1 / 2)) (WithLp.toLp 2 (y, 7)) =
        WithLp.toLp 2 (p, 8) := by
  intro y p
  have hy2 : ‖y‖ ^ 2 = 64 := by
    rw [witness_vec_norm_sq]
    norm_num
  have hη : (7 : ℝ) < (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    rw [hy2]
    norm_num
  have hΔ : parabolaCubicDelta (1 / 2) ‖y‖ 7 = 0 := by
    rw [parabolaCubicDelta_eq (by norm_num), hy2]
    norm_num
  have hx : parabolaProjParam (1 / 2) ‖y‖ 7 = 1 :=
    witness_proj_param_one y 7 hη (by rw [hy2]; norm_num)
  refine ⟨hΔ, hx, ?_⟩
  rw [nearestPointProj_parabolaEpigraph_of_lt (by norm_num) y hη, hx]
  congr 2
  · exact witness_smul_half_eq 8 0 4 0 (by norm_num) (by norm_num)
  · norm_num

/-- Non-vacuity witness (`Δ < 0` trigonometric regime): for `n = 2`, `α = 1 / 2`, `y = (6, 6)`,
`η = 8`, we have `z ∉ E`, `parabolaCubicDelta < 0`, `parabolaProjParam = 1`, and
`P_E((6, 6), 8) = ((3, 3), 9)`. -/
theorem nearestPointProj_parabolaEpigraph_witness_delta_neg :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 6]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    parabolaCubicDelta (1 / 2) ‖y‖ 8 < 0 ∧
      parabolaProjParam (1 / 2) ‖y‖ 8 = 1 ∧
      Metric.nearestPointProj (parabolaEpigraph 2 (1 / 2)) (WithLp.toLp 2 (y, 8)) =
        WithLp.toLp 2 (p, 9) := by
  intro y p
  have hy2 : ‖y‖ ^ 2 = 72 := by
    rw [witness_vec_norm_sq]
    norm_num
  have hη : (8 : ℝ) < (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    rw [hy2]
    norm_num
  have hΔ : parabolaCubicDelta (1 / 2) ‖y‖ 8 < 0 := by
    rw [parabolaCubicDelta_eq (by norm_num), hy2]
    norm_num
  have hx : parabolaProjParam (1 / 2) ‖y‖ 8 = 1 :=
    witness_proj_param_one y 8 hη (by rw [hy2]; norm_num)
  refine ⟨hΔ, hx, ?_⟩
  rw [nearestPointProj_parabolaEpigraph_of_lt (by norm_num) y hη, hx]
  congr 2
  · exact witness_smul_half_eq 6 6 3 3 (by norm_num) (by norm_num)
  · norm_num

end Witnesses

end Papers.arxiv_2302_10731
