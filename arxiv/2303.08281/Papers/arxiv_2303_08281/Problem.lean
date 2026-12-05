module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinten A. Graham, Frederic Marazzato,
   Peter R. Wolenski, "A Bisection Method to Solve The Elvis Problem With Convex Bounded
   Velocity Sets", arXiv:2303.08281v1, https://arxiv.org/abs/2303.08281v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Optimization.VariationalAnalysis.MinimalTime
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Generalized Elvis Problem and Optimality Conditions

Formalization of Sections 1 and 2 of Graham–Marazzato–Wolenski (*A bisection method to solve
the Elvis problem with convex bounded velocity sets*, `arXiv:2303.08281`).

## Main declarations

- `Papers.arxiv_2303_08281.EuclideanPlane`, `Papers.arxiv_2303_08281.lowerHalfPlane`,
  `Papers.arxiv_2303_08281.upperHalfPlane`, `Papers.arxiv_2303_08281.xAxisInterface`,
  `Papers.arxiv_2303_08281.horizontalSubspace`, `Papers.arxiv_2303_08281.elvisCost`,
  `Papers.arxiv_2303_08281.IsElvisSolution`, `Papers.arxiv_2303_08281.isotropicBall`.
- `Papers.arxiv_2303_08281.dualNormalCone_horizontalSubspace`,
  `Papers.arxiv_2303_08281.isAdmissibleDynamics_polar`,
  `Papers.arxiv_2303_08281.exists_isElvisSolution`,
  `Papers.arxiv_2303_08281.isElvisSolution_iff_exists_subgradient` (`\label{thm: Main}`),
  `Papers.arxiv_2303_08281.isElvisSolution_unique_of_strictConvex`,
  `Papers.arxiv_2303_08281.optimalVelocity_props`,
  `Papers.arxiv_2303_08281.snellsLaw_of_isotropic` (`\eqref{eq: Snell}`).

## Source correspondence

- Section 1 (`Algorithm.tex:64–164`): `lowerHalfPlane`, `upperHalfPlane`, `xAxisInterface`,
  `snellsLaw_of_isotropic` (`\eqref{eq: Snell}`).
- Section 2 (`Algorithm.tex:165–212`): `VariationalAnalysis.IsAdmissibleDynamics` ($\mathcal{C}_0$),
  `elvisCost`, `IsElvisSolution` (`\ref{eq: gen CA}` / `(P)`),
  `isElvisSolution_iff_exists_subgradient` (`\label{thm: Main}`, `\eqref{eq: polar0}`–
  `\eqref{eq: gen Snell}`), `isElvisSolution_unique_of_strictConvex` (Remark 2.2),
  `isAdmissibleDynamics_polar`, `optimalVelocity_props` (`\eqref{eq: opt cond}`).
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2303_08281

/-! ### Planar domains and horizontal subspace in `ℝⁿ` -/

/-- The 2D Euclidean plane $\mathbb{R}^2$. -/
abbrev EuclideanPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- Open lower half-plane $\mathcal{M}_0 = \{(x, y) \in \mathbb{R}^2 \mid y < 0\}$. -/
def lowerHalfPlane : Set EuclideanPlane := {z | z 1 < 0}

/-- Definitional unfolding of `lowerHalfPlane`. -/
theorem lowerHalfPlane_def : lowerHalfPlane = {z : EuclideanPlane | z 1 < 0} := rfl

/-- Membership criterion for `lowerHalfPlane`. -/
@[simp, grind =]
theorem mem_lowerHalfPlane_iff {z : EuclideanPlane} : z ∈ lowerHalfPlane ↔ z 1 < 0 := Iff.rfl

/-- Open upper half-plane $\mathcal{M}_1 = \{(x, y) \in \mathbb{R}^2 \mid y > 0\}$. -/
def upperHalfPlane : Set EuclideanPlane := {z | 0 < z 1}

/-- Definitional unfolding of `upperHalfPlane`. -/
theorem upperHalfPlane_def : upperHalfPlane = {z : EuclideanPlane | 0 < z 1} := rfl

/-- Membership criterion for `upperHalfPlane`. -/
@[simp, grind =]
theorem mem_upperHalfPlane_iff {z : EuclideanPlane} : z ∈ upperHalfPlane ↔ 0 < z 1 := Iff.rfl

/-- Interface $\Sigma = \overline{\mathcal{M}_0} \cap \overline{\mathcal{M}_1}$, i.e., the
$x$-axis $\{(x, 0) \mid x \in \mathbb{R}\} \subseteq \mathbb{R}^2$. -/
def xAxisInterface : Set EuclideanPlane := {z | z 1 = 0}

/-- Definitional unfolding of `xAxisInterface`. -/
theorem xAxisInterface_def : xAxisInterface = {z : EuclideanPlane | z 1 = 0} := rfl

/-- Membership criterion for `xAxisInterface`. -/
@[simp, grind =]
theorem mem_xAxisInterface_iff {z : EuclideanPlane} : z ∈ xAxisInterface ↔ z 1 = 0 := Iff.rfl

/-- `closure lowerHalfPlane = {z | z 1 ≤ 0}`. -/
theorem closure_lowerHalfPlane : closure lowerHalfPlane = {z : EuclideanPlane | z 1 ≤ 0} := by
  have hcont : Continuous (fun z : EuclideanPlane ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine Subset.antisymm
    (closure_minimal (fun z (hz : z ∈ lowerHalfPlane) ↦ le_of_lt (mem_lowerHalfPlane_iff.1 hz))
      (isClosed_le hcont continuous_const))
    fun z (hz : z 1 ≤ 0) ↦ ?_
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact subset_closure hlt
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let w : EuclideanPlane := z - (ε / 2) • EuclideanSpace.single 1 1
    refine ⟨w, ?_, ?_⟩
    · rw [mem_lowerHalfPlane_iff]
      have hw : w 1 = z 1 - ε / 2 := by simp [w]
      linarith
    · have hn : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
        simp [EuclideanSpace.single]
      rw [dist_eq_norm, show z - w = (ε / 2) • EuclideanSpace.single 1 1 by simp [w], norm_smul,
        Real.norm_of_nonneg (half_pos hε).le, hn, mul_one]
      exact half_lt_self hε

/-- `closure upperHalfPlane = {z | 0 ≤ z 1}`. -/
theorem closure_upperHalfPlane : closure upperHalfPlane = {z : EuclideanPlane | 0 ≤ z 1} := by
  have hcont : Continuous (fun z : EuclideanPlane ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine Subset.antisymm
    (closure_minimal (fun z (hz : z ∈ upperHalfPlane) ↦ le_of_lt (mem_upperHalfPlane_iff.1 hz))
      (isClosed_le continuous_const hcont))
    fun z (hz : 0 ≤ z 1) ↦ ?_
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact subset_closure hlt
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let w : EuclideanPlane := z + (ε / 2) • EuclideanSpace.single 1 1
    refine ⟨w, ?_, ?_⟩
    · rw [mem_upperHalfPlane_iff]
      have hw : w 1 = z 1 + ε / 2 := by simp [w]
      linarith
    · have hn : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
        simp [EuclideanSpace.single]
      rw [dist_eq_norm, show z - w = -((ε / 2) • EuclideanSpace.single 1 1) by simp [w],
        norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hε).le, hn, mul_one]
      exact half_lt_self hε

/-- The $x$-axis interface equals `closure lowerHalfPlane ∩ closure upperHalfPlane`. -/
theorem closure_lowerHalfPlane_inter_closure_upperHalfPlane :
    closure lowerHalfPlane ∩ closure upperHalfPlane = xAxisInterface := by
  ext z
  rw [mem_inter_iff, closure_lowerHalfPlane, closure_upperHalfPlane, mem_xAxisInterface_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ le_antisymm h0 h1, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- In any Euclidean space `EuclideanSpace ℝ (Fin n)`, the coordinate hyperplane
`{z | z k = 0}` generalizes the $x$-axis interface `xAxisInterface`. -/
def horizontalSubspace {n : ℕ} (k : Fin n) : Set (EuclideanSpace ℝ (Fin n)) := {z | z k = 0}

/-- Definitional unfolding of `horizontalSubspace`. -/
theorem horizontalSubspace_def {n : ℕ} (k : Fin n) :
    horizontalSubspace k = {z : EuclideanSpace ℝ (Fin n) | z k = 0} := rfl

/-- Membership criterion for `horizontalSubspace`. -/
@[simp, grind =]
theorem mem_horizontalSubspace_iff {n : ℕ} {k : Fin n} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ horizontalSubspace k ↔ z k = 0 := Iff.rfl

/-- `xAxisInterface` is `horizontalSubspace (1 : Fin 2)`. -/
theorem xAxisInterface_eq_horizontalSubspace :
    xAxisInterface = horizontalSubspace (1 : Fin 2) := rfl

/-- `horizontalSubspace k` is closed. -/
theorem isClosed_horizontalSubspace {n : ℕ} (k : Fin n) : IsClosed (horizontalSubspace k) :=
  isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k) continuous_const

/-- `horizontalSubspace k` is convex. -/
theorem convex_horizontalSubspace {n : ℕ} (k : Fin n) : Convex ℝ (horizontalSubspace k) := by
  intro x hx y hy a b _ _ _
  rw [mem_horizontalSubspace_iff] at hx hy ⊢
  simp [hx, hy]

/-- Dual normal cone to `horizontalSubspace k` at `y ∈ horizontalSubspace k` consists of the
functionals vanishing on `horizontalSubspace k` (for `n = 2`, `k = 1`, the $y$-axis). -/
theorem dualNormalCone_horizontalSubspace {n : ℕ} {k : Fin n} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ horizontalSubspace k) (ζ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    ζ ∈ VariationalAnalysis.dualNormalCone (horizontalSubspace k) y ↔
      ∀ j : Fin n, j ≠ k → ζ (EuclideanSpace.single j 1) = 0 := by
  rw [VariationalAnalysis.mem_dualNormalCone_iff]
  refine ⟨fun ⟨_, h⟩ j hj ↦ ?_, fun h ↦ ⟨hy, fun z hz ↦ ?_⟩⟩
  · have hpos : y + EuclideanSpace.single j 1 ∈ horizontalSubspace k := by
      simp [mem_horizontalSubspace_iff, mem_horizontalSubspace_iff.1 hy,
        EuclideanSpace.single, hj.symm]
    have hneg : y - EuclideanSpace.single j 1 ∈ horizontalSubspace k := by
      simp [mem_horizontalSubspace_iff, mem_horizontalSubspace_iff.1 hy,
        EuclideanSpace.single, hj.symm]
    have h1 := h _ hpos
    have h2 := h _ hneg
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel_left, map_neg] at h2
    linarith
  · have hdecomp : z - y = ∑ j : Fin n, (z j - y j) • EuclideanSpace.single j 1 := by
      ext i
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    rw [hdecomp, map_sum]
    have hsum0 : ∑ j : Fin n, ζ ((z j - y j) • EuclideanSpace.single j 1) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk
        rw [mem_horizontalSubspace_iff] at hy hz
        simp [hy, hz]
      · simp [h j hjk]
    exact hsum0.le

/-- In the plane, `-ζ ∈ dualNormalCone xAxisInterface y` iff `ζ !₂[1, 0] = 0`. -/
theorem neg_mem_dualNormalCone_xAxisInterface_iff {y : EuclideanPlane} (hy : y ∈ xAxisInterface)
    (ζ : StrongDual ℝ EuclideanPlane) :
    -ζ ∈ VariationalAnalysis.dualNormalCone xAxisInterface y ↔
      ζ (EuclideanSpace.single 0 1) = 0 := by
  rw [xAxisInterface_eq_horizontalSubspace] at hy ⊢
  rw [dualNormalCone_horizontalSubspace hy (-ζ)]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    simpa using h0
  · intro h j hj
    fin_cases j
    · simp [h]
    · exact False.elim (hj rfl)

/-! ### Generalized Elvis problem (P), existence, and Theorem `thm: Main` -/

/-- Elvis objective cost $\gamma_{F_0}(y - x_0) + \gamma_{F_1}(x_1 - y)$ for a crossing point
`y` relative to endpoints `x₀`, `x₁` and velocity sets `F₀`, `F₁`. -/
noncomputable def elvisCost {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F₀ F₁ : Set E) (x₀ x₁ y : E) : ℝ :=
  gauge F₀ (y - x₀) + gauge F₁ (x₁ - y)

/-- Definitional unfolding of `elvisCost`. -/
theorem elvisCost_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F₀ F₁ : Set E) (x₀ x₁ y : E) :
    elvisCost F₀ F₁ x₀ x₁ y = gauge F₀ (y - x₀) + gauge F₁ (x₁ - y) := rfl

/-- Convexity of `elvisCost F₀ F₁ x₀ x₁` under `VariationalAnalysis.IsAdmissibleDynamics`. -/
theorem convexOn_elvisCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₀ F₁ : Set E} (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁) (x₀ x₁ : E) :
    ConvexOn ℝ univ (elvisCost F₀ F₁ x₀ x₁) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
  simp only [elvisCost_def, smul_eq_mul]
  have hsub0 : a • y + b • z - x₀ = a • (y - x₀) + b • (z - x₀) := by
    calc a • y + b • z - x₀ = a • y + b • z - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (y - x₀) + b • (z - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hsub1 : x₁ - (a • y + b • z) = a • (x₁ - y) + b • (x₁ - z) := by
    calc x₁ - (a • y + b • z) = (a + b) • x₁ - (a • y + b • z) := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₁ - z) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hg0 : gauge F₀ (a • y + b • z - x₀) ≤ a * gauge F₀ (y - x₀) + b * gauge F₀ (z - x₀) := by
    rw [hsub0]
    exact (VariationalAnalysis.convexOn_gauge hF₀).2 trivial trivial ha hb hab
  have hg1 : gauge F₁ (x₁ - (a • y + b • z)) ≤ a * gauge F₁ (x₁ - y) + b * gauge F₁ (x₁ - z) := by
    rw [hsub1]
    exact (VariationalAnalysis.convexOn_gauge hF₁).2 trivial trivial ha hb hab
  linarith

/-- Continuity of `elvisCost F₀ F₁ x₀ x₁` under `VariationalAnalysis.IsAdmissibleDynamics`. -/
theorem continuous_elvisCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₀ F₁ : Set E} (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁) (x₀ x₁ : E) :
    Continuous (elvisCost F₀ F₁ x₀ x₁) := by
  obtain ⟨K₀, hK₀⟩ := VariationalAnalysis.exists_lipschitzWith_gauge hF₀
  obtain ⟨K₁, hK₁⟩ := VariationalAnalysis.exists_lipschitzWith_gauge hF₁
  have hc0 : Continuous (fun y ↦ gauge F₀ (y - x₀)) :=
    hK₀.continuous.comp (continuous_id.sub continuous_const)
  have hc1 : Continuous (fun y ↦ gauge F₁ (x₁ - y)) :=
    hK₁.continuous.comp (continuous_const.sub continuous_id)
  change Continuous (fun y ↦ gauge F₀ (y - x₀) + gauge F₁ (x₁ - y))
  exact hc0.add hc1

/-- `y` solves the generalized Elvis problem `(P)` over interface `Interface` iff `y ∈ Interface`
and `y` minimizes `elvisCost F₀ F₁ x₀ x₁` on `Interface`. -/
def IsElvisSolution {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F₀ F₁ Interface : Set E) (x₀ x₁ y : E) : Prop :=
  y ∈ Interface ∧ IsMinOn (elvisCost F₀ F₁ x₀ x₁) Interface y

/-- Definitional unfolding of `IsElvisSolution`. -/
theorem isElvisSolution_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F₀ F₁ Interface : Set E) (x₀ x₁ y : E) :
    IsElvisSolution F₀ F₁ Interface x₀ x₁ y ↔
      y ∈ Interface ∧ IsMinOn (elvisCost F₀ F₁ x₀ x₁) Interface y := Iff.rfl

/-- Logical characterization of `IsElvisSolution`. -/
@[simp, grind =]
theorem isElvisSolution_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F₀ F₁ Interface : Set E} {x₀ x₁ y : E} :
    IsElvisSolution F₀ F₁ Interface x₀ x₁ y ↔
      y ∈ Interface ∧ IsMinOn (elvisCost F₀ F₁ x₀ x₁) Interface y := Iff.rfl

/-- Existence of a solution to `(P)` in `ℝⁿ` whenever `Interface` is closed and nonempty and
`F₀, F₁` are admissible dynamics sets (e.g. `Interface = horizontalSubspace k` or
`xAxisInterface`). -/
theorem exists_isElvisSolution {n : ℕ} {F₀ F₁ Interface : Set (EuclideanSpace ℝ (Fin n))}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (hIcl : IsClosed Interface) (hIne : Interface.Nonempty)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    ∃ y, IsElvisSolution F₀ F₁ Interface x₀ x₁ y := by
  obtain ⟨y₀, hy₀⟩ := hIne
  obtain ⟨R₀, hR₀⟩ :=
    (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₀).2.1.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n))
  let M : ℝ := max R₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hF₀M : F₀ ⊆ Metric.closedBall 0 M :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hF₀abs : Absorbent ℝ F₀ :=
    absorbent_nhds_zero
      (mem_interior_iff_mem_nhds.1 (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₀).2.2.2)
  have hcoercive :
      ∀ᶠ y in Bornology.cobounded (EuclideanSpace ℝ (Fin n)),
        elvisCost F₀ F₁ x₀ x₁ y₀ ≤ elvisCost F₀ F₁ x₀ x₁ y := by
    let B : ℝ := M * elvisCost F₀ F₁ x₀ x₁ y₀ + ‖x₀‖ + 1
    refine Filter.eventually_iff_exists_mem.2
      ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) B)ᶜ,
      Bornology.isBounded_compl_iff.1 (by simpa using Metric.isBounded_closedBall), fun y hy ↦ ?_⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    have hnorm : M * elvisCost F₀ F₁ x₀ x₁ y₀ ≤ ‖y - x₀‖ := by
      have h1 : ‖y‖ - ‖x₀‖ ≤ ‖y - x₀‖ := norm_sub_norm_le y x₀
      dsimp [B] at hy
      linarith
    have hle : elvisCost F₀ F₁ x₀ x₁ y₀ ≤ gauge F₀ (y - x₀) := by
      have hdiv := (div_le_div_of_nonneg_right hnorm hMpos.le).trans
        (le_gauge_of_subset_closedBall hF₀abs hMpos.le hF₀M)
      rwa [mul_div_cancel_left₀ _ hMpos.ne'] at hdiv
    exact hle.trans (le_add_of_nonneg_right (gauge_nonneg _))
  have hcocomp : (Filter.cocompact (EuclideanSpace ℝ (Fin n)) ⊓ Filter.principal Interface) ≤
      Bornology.cobounded (EuclideanSpace ℝ (Fin n)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact inf_le_left
  obtain ⟨y, hyI, hymin⟩ :=
    (continuous_elvisCost hF₀ hF₁ x₀ x₁).continuousOn.exists_isMinOn' hIcl hy₀
      (hcoercive.filter_mono hcocomp)
  exact ⟨y, hyI, hymin⟩

private lemma convex_epigraph_gauge_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : VariationalAnalysis.IsAdmissibleDynamics F) (x₀ : E) :
    Convex ℝ {p : E × ℝ | ((gauge F (p.1 - x₀) : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  have hconv : ConvexOn ℝ univ (fun y : E ↦ gauge F (y - x₀)) := by
    refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
    have hsub : a • y + b • z - x₀ = a • (y - x₀) + b • (z - x₀) := by
      calc a • y + b • z - x₀ = a • y + b • z - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (y - x₀) + b • (z - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    change gauge F (a • y + b • z - x₀) ≤ a • gauge F (y - x₀) + b • gauge F (z - x₀)
    rw [hsub]
    exact (VariationalAnalysis.convexOn_gauge hF).2 trivial trivial ha hb hab
  simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv

private lemma convex_epigraph_gauge_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : VariationalAnalysis.IsAdmissibleDynamics F) (x₁ : E) :
    Convex ℝ {p : E × ℝ | ((gauge F (x₁ - p.1) : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  have hconv : ConvexOn ℝ univ (fun y : E ↦ gauge F (x₁ - y)) := by
    refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
    have hsub : x₁ - (a • y + b • z) = a • (x₁ - y) + b • (x₁ - z) := by
      calc x₁ - (a • y + b • z) = (a + b) • x₁ - (a • y + b • z) := by rw [hab, one_smul]
        _ = a • (x₁ - y) + b • (x₁ - z) := by rw [add_smul, smul_sub, smul_sub]; abel
    change gauge F (x₁ - (a • y + b • z)) ≤ a • gauge F (x₁ - y) + b • gauge F (x₁ - z)
    rw [hsub]
    exact (VariationalAnalysis.convexOn_gauge hF).2 trivial trivial ha hb hab
  simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv

private lemma mem_subdifferential_gauge_sub_left_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Set E) (x₀ y : E) (ζ : StrongDual ℝ E) :
    ζ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (gauge F (z - x₀) : EReal)) y ↔
      ζ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (gauge F z : EReal)) (y - x₀) := by
  simp only [TauCeti.mem_subdifferential_coe_iff, LinearMap.flip_apply, topDualPairing_apply]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · have h' := h (z + x₀)
    simpa [add_sub_cancel_right, show z + x₀ - y = z - (y - x₀) by abel] using h'
  · have h' := h (z - x₀)
    simpa [show z - x₀ - (y - x₀) = z - y by abel] using h'

private lemma neg_mem_subdifferential_gauge_sub_right_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Set E) (x₁ y : E) (ζ : StrongDual ℝ E) :
    -ζ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (gauge F (x₁ - z) : EReal)) y ↔
      ζ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (gauge F z : EReal)) (x₁ - y) := by
  simp only [TauCeti.mem_subdifferential_coe_iff, LinearMap.flip_apply, topDualPairing_apply,
    neg_apply]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · have h' := h (x₁ - z)
    rw [sub_sub_cancel] at h'
    rw [show x₁ - z - y = -(z - (x₁ - y)) by abel, map_neg, neg_neg] at h'
    exact h'
  · have h' := h (x₁ - z)
    rw [show x₁ - z - (x₁ - y) = -(z - y) by abel, map_neg] at h'
    exact h'

/-- **Optimality conditions for the generalized Elvis problem**: for a convex `Interface` and
admissible dynamics sets `F₀`, `F₁` in a real normed space `E`, `y` solves `IsElvisSolution` iff
`y ∈ Interface` and there exist `ζ₀, ζ₁ ∈ E*` such that `ζ₀ ∈ ∂γ_{F₀}(y - x₀)`,
`-ζ₁ ∈ ∂γ_{F₁}(x₁ - y)`, and `ζ₀ + ζ₁ ∈ -N_Interface(y)`. -/
theorem isElvisSolution_iff_exists_subgradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₀ F₁ Interface : Set E} (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁) (hI : Convex ℝ Interface) (x₀ x₁ y : E) :
    IsElvisSolution F₀ F₁ Interface x₀ x₁ y ↔
      y ∈ Interface ∧ ∃ ζ₀ ζ₁ : StrongDual ℝ E,
        ζ₀ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
          (fun z ↦ (gauge F₀ z : EReal)) (y - x₀) ∧
        -ζ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
          (fun z ↦ (gauge F₁ z : EReal)) (x₁ - y) ∧
        ζ₀ + ζ₁ ∈ -VariationalAnalysis.dualNormalCone Interface y := by
  rw [isElvisSolution_iff]
  constructor
  · rintro ⟨hyI, hmin⟩
    refine ⟨hyI, ?_⟩
    have hfermat :
        (0 : StrongDual ℝ E) ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
          (fun z ↦ (elvisCost F₀ F₁ x₀ x₁ z : EReal) +
            VariationalAnalysis.charIndicator Interface z) y :=
      (VariationalAnalysis.isMinOn_coe_iff_zero_mem_subdifferential_add_charIndicator
        (topDualPairing ℝ E).flip hyI).1 hmin
    have hind_prop : TauCeti.IsProper (VariationalAnalysis.charIndicator Interface) :=
      TauCeti.isProper_iff.2 ⟨fun z ↦ VariationalAnalysis.charIndicator_ne_bot Interface z,
        ⟨y, by rw [VariationalAnalysis.charIndicator_of_mem hyI]; exact EReal.zero_ne_top⟩⟩
    have hind_conv :
        Convex ℝ {p : E × ℝ | VariationalAnalysis.charIndicator Interface p.1 ≤ (p.2 : EReal)} :=
      VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hI
    have hsum1 :
        TauCeti.subdifferential (topDualPairing ℝ E).flip
            (fun z ↦ VariationalAnalysis.charIndicator Interface z +
              (elvisCost F₀ F₁ x₀ x₁ z : EReal)) y =
          TauCeti.subdifferential (topDualPairing ℝ E).flip
              (VariationalAnalysis.charIndicator Interface) y +
            TauCeti.subdifferential (topDualPairing ℝ E).flip
              (fun z ↦ (elvisCost F₀ F₁ x₀ x₁ z : EReal)) y :=
      TauCeti.subdifferential_add_coe_of_continuous hind_prop hind_conv
        (convexOn_elvisCost hF₀ hF₁ x₀ x₁) (continuous_elvisCost hF₀ hF₁ x₀ x₁) y
    have hcomm :
        (fun z ↦ (elvisCost F₀ F₁ x₀ x₁ z : EReal) +
            VariationalAnalysis.charIndicator Interface z) =
          (fun z ↦ VariationalAnalysis.charIndicator Interface z +
            (elvisCost F₀ F₁ x₀ x₁ z : EReal)) := by
      ext z
      exact add_comm _ _
    rw [hcomm, hsum1, Set.mem_add] at hfermat
    rcases hfermat with ⟨η, hη_ind, ξ, hξ_cost, hsum0⟩
    have hf0_prop : TauCeti.IsProper (fun z ↦ (gauge F₀ (z - x₀) : EReal)) :=
      TauCeti.isProper_iff.2 ⟨fun z ↦ EReal.coe_ne_bot _, ⟨y, EReal.coe_ne_top _⟩⟩
    have hg1_conv : ConvexOn ℝ univ (fun z : E ↦ gauge F₁ (x₁ - z)) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      have hsub : x₁ - (a • u + b • v) = a • (x₁ - u) + b • (x₁ - v) := by
        calc x₁ - (a • u + b • v) = (a + b) • x₁ - (a • u + b • v) := by rw [hab, one_smul]
          _ = a • (x₁ - u) + b • (x₁ - v) := by rw [add_smul, smul_sub, smul_sub]; abel
      change gauge F₁ (x₁ - (a • u + b • v)) ≤ a • gauge F₁ (x₁ - u) + b • gauge F₁ (x₁ - v)
      rw [hsub]
      exact (VariationalAnalysis.convexOn_gauge hF₁).2 trivial trivial ha hb hab
    obtain ⟨K₁, hK₁⟩ := VariationalAnalysis.exists_lipschitzWith_gauge hF₁
    have hg1_cont : Continuous (fun z : E ↦ gauge F₁ (x₁ - z)) :=
      hK₁.continuous.comp (continuous_const.sub continuous_id)
    have hcost_eq :
        (fun z : E ↦ (elvisCost F₀ F₁ x₀ x₁ z : EReal)) =
          (fun z ↦ (gauge F₀ (z - x₀) : EReal) + (gauge F₁ (x₁ - z) : EReal)) := by
      ext z
      rw [elvisCost_def, EReal.coe_add]
    have hsum2 :
        TauCeti.subdifferential (topDualPairing ℝ E).flip
            (fun z ↦ (gauge F₀ (z - x₀) : EReal) + (gauge F₁ (x₁ - z) : EReal)) y =
          TauCeti.subdifferential (topDualPairing ℝ E).flip
              (fun z ↦ (gauge F₀ (z - x₀) : EReal)) y +
            TauCeti.subdifferential (topDualPairing ℝ E).flip
              (fun z ↦ (gauge F₁ (x₁ - z) : EReal)) y :=
      TauCeti.subdifferential_add_coe_of_continuous hf0_prop (convex_epigraph_gauge_sub hF₀ x₀)
        hg1_conv hg1_cont y
    rw [hcost_eq, hsum2, Set.mem_add] at hξ_cost
    rcases hξ_cost with ⟨ζ₀, hζ₀, w₁, hw₁, rfl⟩
    refine ⟨ζ₀, w₁, (mem_subdifferential_gauge_sub_left_iff F₀ x₀ y ζ₀).1 hζ₀, ?_, ?_⟩
    · exact (neg_mem_subdifferential_gauge_sub_right_iff F₁ x₁ y (-w₁)).1 (by simpa using hw₁)
    · rw [Set.mem_neg, VariationalAnalysis.dualNormalCone_eq_subdifferential_charIndicator,
        ← eq_neg_of_add_eq_zero_left hsum0]
      exact hη_ind
  · rintro ⟨hyI, ζ₀, ζ₁, hζ₀, hζ₁, hN⟩
    refine ⟨hyI, ?_⟩
    rw [VariationalAnalysis.isMinOn_coe_iff_zero_mem_subdifferential_add_charIndicator
      (topDualPairing ℝ E).flip hyI]
    have hζ₀' : ζ₀ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (gauge F₀ (z - x₀) : EReal)) y :=
      (mem_subdifferential_gauge_sub_left_iff F₀ x₀ y ζ₀).2 hζ₀
    have hζ₁' : ζ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (gauge F₁ (x₁ - z) : EReal)) y := by
      simpa using (neg_mem_subdifferential_gauge_sub_right_iff F₁ x₁ y (-ζ₁)).2 (by simpa using hζ₁)
    have hη : -(ζ₀ + ζ₁) ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (VariationalAnalysis.charIndicator Interface) y := by
      rw [← VariationalAnalysis.dualNormalCone_eq_subdifferential_charIndicator]
      simpa using hN
    have hsum_cost : ζ₀ + ζ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (elvisCost F₀ F₁ x₀ x₁ z : EReal)) y := by
      have hsub := TauCeti.subdifferential_add_subset (topDualPairing ℝ E).flip
        (fun z ↦ (gauge F₀ (z - x₀) : EReal)) (fun z ↦ (gauge F₁ (x₁ - z) : EReal)) y
        (Set.add_mem_add hζ₀' hζ₁')
      convert hsub using 2
      ext z
      simp [elvisCost_def]
    have hsub2 := TauCeti.subdifferential_add_subset (topDualPairing ℝ E).flip
      (fun z ↦ (elvisCost F₀ F₁ x₀ x₁ z : EReal)) (VariationalAnalysis.charIndicator Interface) y
      (Set.add_mem_add hsum_cost hη)
    simpa using hsub2

/-! ### Uniqueness under strict convexity and optimal velocity / polar identities -/

/-- Under strict convexity of `F₀` and `x₀ ∈ lowerHalfPlane`, any solution to the generalized
Elvis problem on `xAxisInterface` is unique. -/
theorem isElvisSolution_unique_of_strictConvex {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (hF₀sc : StrictConvex ℝ F₀)
    {x₀ x₁ : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane)
    {y₁ y₂ : EuclideanPlane}
    (hy₁ : IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ y₁)
    (hy₂ : IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ y₂) :
    y₁ = y₂ := by
  by_contra hne
  let ymid : EuclideanPlane := ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂)
  have hymid_mem : ymid ∈ xAxisInterface :=
    convex_horizontalSubspace 1 hy₁.1 hy₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hcost_eq : elvisCost F₀ F₁ x₀ x₁ y₁ = elvisCost F₀ F₁ x₀ x₁ y₂ :=
    le_antisymm (hy₁.2 hy₂.1) (hy₂.2 hy₁.1)
  have hmin_mid : elvisCost F₀ F₁ x₀ x₁ y₁ ≤ elvisCost F₀ F₁ x₀ x₁ ymid := hy₁.2 hymid_mem
  have hg₀_pos₁ : 0 < gauge F₀ (y₁ - x₀) :=
    (VariationalAnalysis.gauge_pos_iff hF₀ _).2 fun h0 ↦ by
      have hsub := congrArg (fun z : EuclideanPlane ↦ z 1) h0
      have hy1_z : y₁ 1 = 0 := hy₁.1
      have hx0_neg : x₀ 1 < 0 := hx₀
      simp only [PiLp.sub_apply, hy1_z, zero_sub, PiLp.zero_apply] at hsub
      linarith
  have hg₀_pos₂ : 0 < gauge F₀ (y₂ - x₀) :=
    (VariationalAnalysis.gauge_pos_iff hF₀ _).2 fun h0 ↦ by
      have hsub := congrArg (fun z : EuclideanPlane ↦ z 1) h0
      have hy2_z : y₂ 1 = 0 := hy₂.1
      have hx0_neg : x₀ 1 < 0 := hx₀
      simp only [PiLp.sub_apply, hy2_z, zero_sub, PiLp.zero_apply] at hsub
      linarith
  let u₁ : EuclideanPlane := (gauge F₀ (y₁ - x₀))⁻¹ • (y₁ - x₀)
  let u₂ : EuclideanPlane := (gauge F₀ (y₂ - x₀))⁻¹ • (y₂ - x₀)
  have hu₁_mem : u₁ ∈ F₀ := by
    obtain ⟨w, hw, hweq⟩ := VariationalAnalysis.mem_gauge_smul_self hF₀ (y₁ - x₀)
    have hweq' : gauge F₀ (y₁ - x₀) • w = y₁ - x₀ := hweq
    have hu_eq : u₁ = w := by
      dsimp only [u₁]
      conv_lhs => rhs; rw [← hweq']
      rw [smul_smul, inv_mul_cancel₀ hg₀_pos₁.ne', one_smul]
    rwa [hu_eq]
  have hu₂_mem : u₂ ∈ F₀ := by
    obtain ⟨w, hw, hweq⟩ := VariationalAnalysis.mem_gauge_smul_self hF₀ (y₂ - x₀)
    have hweq' : gauge F₀ (y₂ - x₀) • w = y₂ - x₀ := hweq
    have hu_eq : u₂ = w := by
      dsimp only [u₂]
      conv_lhs => rhs; rw [← hweq']
      rw [smul_smul, inv_mul_cancel₀ hg₀_pos₂.ne', one_smul]
    rwa [hu_eq]
  have hu_ne : u₁ ≠ u₂ := fun heq ↦ by
    have h1 : u₁ 1 = (gauge F₀ (y₁ - x₀))⁻¹ * (-x₀ 1) := by
      have hy1_z : y₁ 1 = 0 := hy₁.1
      simp [u₁, hy1_z]
    have h2 : u₂ 1 = (gauge F₀ (y₂ - x₀))⁻¹ * (-x₀ 1) := by
      have hy2_z : y₂ 1 = 0 := hy₂.1
      simp [u₂, hy2_z]
    have hx0_ne : -x₀ 1 ≠ 0 := by
      have hx0_neg : x₀ 1 < 0 := hx₀
      linarith
    have hinv_eq : (gauge F₀ (y₁ - x₀))⁻¹ = (gauge F₀ (y₂ - x₀))⁻¹ :=
      mul_right_cancel₀ hx0_ne (by rw [← h1, ← h2, heq])
    have hg_eq : gauge F₀ (y₁ - x₀) = gauge F₀ (y₂ - x₀) := inv_injective hinv_eq
    have h0 : u₁ 0 = (gauge F₀ (y₁ - x₀))⁻¹ * (y₁ 0 - x₀ 0) := by simp [u₁]
    have h0' : u₂ 0 = (gauge F₀ (y₂ - x₀))⁻¹ * (y₂ 0 - x₀ 0) := by simp [u₂]
    rw [heq, h0'] at h0
    rw [← hg_eq] at h0
    have hy0_eq : y₁ 0 = y₂ 0 := by
      have hm := mul_left_cancel₀ (inv_ne_zero hg₀_pos₁.ne') h0
      linarith
    apply hne
    ext i
    fin_cases i
    · exact hy0_eq
    · have hy1_z : y₁ 1 = 0 := hy₁.1
      have hy2_z : y₂ 1 = 0 := hy₂.1
      simp [hy1_z, hy2_z]
  let S : ℝ := gauge F₀ (y₁ - x₀) + gauge F₀ (y₂ - x₀)
  have hSpos : 0 < S := add_pos hg₀_pos₁ hg₀_pos₂
  let a : ℝ := gauge F₀ (y₁ - x₀) / S
  let b : ℝ := gauge F₀ (y₂ - x₀) / S
  have ha_pos : 0 < a := div_pos hg₀_pos₁ hSpos
  have hb_pos : 0 < b := div_pos hg₀_pos₂ hSpos
  have hab : a + b = 1 := by
    dsimp [a, b, S]
    field_simp
  have hint_mem : a • u₁ + b • u₂ ∈ interior F₀ := hF₀sc hu₁_mem hu₂_mem hu_ne ha_pos hb_pos hab
  have hcomb : ymid - x₀ = (S / 2) • (a • u₁ + b • u₂) := by
    have h1 : (S / 2) * a * (gauge F₀ (y₁ - x₀))⁻¹ = 1 / 2 := by
      dsimp [a, S]
      field_simp [hg₀_pos₁.ne', hSpos.ne']
    have h2 : (S / 2) * b * (gauge F₀ (y₂ - x₀))⁻¹ = 1 / 2 := by
      dsimp [b, S]
      field_simp [hg₀_pos₂.ne', hSpos.ne']
    calc ymid - x₀ = (1 / 2 : ℝ) • (y₁ - x₀) + (1 / 2 : ℝ) • (y₂ - x₀) := by
          dsimp [ymid]; rw [smul_sub, smul_sub]; module
      _ = ((S / 2) * a * (gauge F₀ (y₁ - x₀))⁻¹) • (y₁ - x₀) +
            ((S / 2) * b * (gauge F₀ (y₂ - x₀))⁻¹) • (y₂ - x₀) := by rw [h1, h2]
      _ = (S / 2) • (a • u₁ + b • u₂) := by
          dsimp only [u₁, u₂]
          rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hlt1 : gauge F₀ (a • u₁ + b • u₂) < 1 := by
    rw [gauge_lt_one_iff_mem_interior hF₀.2.2.1 (mem_interior_iff_mem_nhds.1 hF₀.2.2.2)]
    exact hint_mem
  have hg₀_strict : gauge F₀ (ymid - x₀) <
      (1 / 2 : ℝ) * gauge F₀ (y₁ - x₀) + (1 / 2 : ℝ) * gauge F₀ (y₂ - x₀) := by
    rw [hcomb, gauge_smul_of_nonneg (half_pos hSpos).le, smul_eq_mul]
    calc (S / 2) * gauge F₀ (a • u₁ + b • u₂) < (S / 2) * 1 :=
          mul_lt_mul_of_pos_left hlt1 (half_pos hSpos)
      _ = (1 / 2 : ℝ) * gauge F₀ (y₁ - x₀) + (1 / 2 : ℝ) * gauge F₀ (y₂ - x₀) := by
          dsimp [S]; ring
  have hsub1 : x₁ - ymid = (1 / 2 : ℝ) • (x₁ - y₁) + (1 / 2 : ℝ) • (x₁ - y₂) := by
    dsimp [ymid]
    module
  have hg₁_le : gauge F₁ (x₁ - ymid) ≤
      (1 / 2 : ℝ) * gauge F₁ (x₁ - y₁) + (1 / 2 : ℝ) * gauge F₁ (x₁ - y₂) := by
    rw [hsub1]
    exact (VariationalAnalysis.convexOn_gauge hF₁).2 trivial trivial (by norm_num) (by norm_num)
      (by norm_num)
  have hcost_lt : elvisCost F₀ F₁ x₀ x₁ ymid < elvisCost F₀ F₁ x₀ x₁ y₁ := by
    rw [elvisCost_def]
    have hc1 : elvisCost F₀ F₁ x₀ x₁ y₁ = gauge F₀ (y₁ - x₀) + gauge F₁ (x₁ - y₁) := rfl
    have hc2 : elvisCost F₀ F₁ x₀ x₁ y₂ = gauge F₀ (y₂ - x₀) + gauge F₁ (x₁ - y₂) := rfl
    linarith [hcost_eq]
  linarith

/-- The one-sided polar $F^\circ = \{\zeta \in E^* \mid \forall v \in F,\ \zeta(v) \le 1\}$ of an
admissible dynamics set `F ∈ C₀` is again an admissible dynamics set in `StrongDual ℝ E`. -/
theorem isAdmissibleDynamics_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : VariationalAnalysis.IsAdmissibleDynamics F) :
    VariationalAnalysis.IsAdmissibleDynamics (VariationalAnalysis.oneSidedPolar F) := by
  have hcl : IsClosed (VariationalAnalysis.oneSidedPolar F) := by
    have heq : VariationalAnalysis.oneSidedPolar F =
        ⋂ v ∈ F, (fun ζ : StrongDual ℝ E ↦ ζ v) ⁻¹' Set.Iic 1 := by
      ext ζ
      simp [VariationalAnalysis.mem_oneSidedPolar_iff]
    rw [heq]
    exact isClosed_biInter fun v _ ↦
      isClosed_Iic.preimage (ContinuousLinearMap.apply ℝ ℝ v).continuous
  have hconv : Convex ℝ (VariationalAnalysis.oneSidedPolar F) := by
    intro ζ₁ h₁ ζ₂ h₂ a b ha hb hab v hv
    change a * ζ₁ v + b * ζ₂ v ≤ 1
    rw [VariationalAnalysis.mem_oneSidedPolar_iff] at h₁ h₂
    nlinarith [h₁ v hv, h₂ v hv]
  obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hF.2.2.2)
  have hbdd : Bornology.IsBounded (VariationalAnalysis.oneSidedPolar F) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).2
      ⟨(r / 2)⁻¹, fun ζ hζ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 (half_pos hrpos).le) fun v ↦ ?_
    rw [le_inv_mul_iff₀ (half_pos hrpos)]
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hscale : ((r / 2) / ‖v‖) • v ∈ F := by
        refine hr ?_
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (by field_simp [hvpos.ne'] : ((r / 2) / ‖v‖) * ‖v‖ = r / 2).trans_lt
          (half_lt_self hrpos)
      have h1 := VariationalAnalysis.mem_oneSidedPolar_iff.1 hζ _ hscale
      rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_le_one hvpos] at h1
      have hscale_neg : -(((r / 2) / ‖v‖) • v) ∈ F := by
        refine hr ?_
        rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (by field_simp [hvpos.ne'] : ((r / 2) / ‖v‖) * ‖v‖ = r / 2).trans_lt
          (half_lt_self hrpos)
      have h2 := VariationalAnalysis.mem_oneSidedPolar_iff.1 hζ _ hscale_neg
      rw [map_neg, map_smul, smul_eq_mul, div_mul_eq_mul_div, ← neg_div,
        div_le_one hvpos] at h2
      rw [Real.norm_eq_abs]
      rcases abs_cases (ζ v) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> [rw [habs]; rw [habs, mul_neg]] <;>
        linarith
  obtain ⟨R, hR⟩ := hF.2.1.subset_closedBall (0 : E)
  let M : ℝ := max R 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hFM : F ⊆ Metric.closedBall (0 : E) M :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hint : (0 : StrongDual ℝ E) ∈ interior (VariationalAnalysis.oneSidedPolar F) := by
    refine interior_mono (s := Metric.ball (0 : StrongDual ℝ E) M⁻¹) (fun ζ hζ ↦ ?_) ?_
    · rw [mem_ball_zero_iff] at hζ
      rw [VariationalAnalysis.mem_oneSidedPolar_iff]
      intro v hv
      have hvM : ‖v‖ ≤ M := mem_closedBall_zero_iff.1 (hFM hv)
      calc ζ v ≤ ‖ζ v‖ := le_abs_self _
        _ ≤ ‖ζ‖ * ‖v‖ := ζ.le_opNorm v
        _ ≤ M⁻¹ * M := mul_le_mul hζ.le hvM (norm_nonneg v) (inv_nonneg.2 hMpos.le)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    · rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self (inv_pos.2 hMpos)
  exact (VariationalAnalysis.isAdmissibleDynamics_iff).2 ⟨hcl, hbdd, hconv, hint⟩

/-- Optimal velocity characterization: if `F` is an admissible dynamics set, `w ≠ 0`, and
`ζ ∈ ∂γ_F(w)`, then for `v := (gauge F w)⁻¹ • w` we have `v ∈ F`, `ζ ∈ N_F(v)`,
`γ_{F^\circ}(ζ) = 1`, and `u ↦ ζ(u)` attains its maximum over `F` at `v`. -/
theorem optimalVelocity_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    {w : E} (hw : w ≠ 0) {ζ : StrongDual ℝ E}
    (hζ : ζ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (gauge F z : EReal)) w) :
    let v : E := (gauge F w)⁻¹ • w
    v ∈ F ∧ ζ ∈ VariationalAnalysis.dualNormalCone F v ∧
      gauge (VariationalAnalysis.oneSidedPolar F) ζ = 1 ∧
      (∀ u ∈ F, ζ u ≤ ζ v) := by
  have hgpos : 0 < gauge F w := (VariationalAnalysis.gauge_pos_iff hF w).2 hw
  have hsub := VariationalAnalysis.mem_subdifferential_gauge_iff hF |>.1 hζ
  rw [VariationalAnalysis.subdifferential_gauge_of_ne_zero hF hw, mem_ofPred_eq] at hζ
  let v : E := (gauge F w)⁻¹ • w
  have hv_mem : v ∈ F := by
    obtain ⟨u, hu, hueq⟩ := VariationalAnalysis.mem_gauge_smul_self hF w
    have hueq' : gauge F w • u = w := hueq
    have hv_eq : v = u := by
      dsimp only [v]
      conv_lhs => rhs; rw [← hueq']
      rw [smul_smul, inv_mul_cancel₀ hgpos.ne', one_smul]
    rwa [hv_eq]
  have hζv : ζ v = 1 := by
    rw [show v = (gauge F w)⁻¹ • w from rfl, map_smul, smul_eq_mul, hζ.2,
      inv_mul_cancel₀ hgpos.ne']
  have hmax : ∀ u ∈ F, ζ u ≤ ζ v := by
    intro u hu
    rw [hζv]
    exact VariationalAnalysis.mem_oneSidedPolar_iff.1 hsub.1 u hu
  have hN : ζ ∈ VariationalAnalysis.dualNormalCone F v := by
    rw [VariationalAnalysis.mem_dualNormalCone_iff]
    refine ⟨hv_mem, fun u hu ↦ ?_⟩
    rw [map_sub]
    linarith [hmax u hu]
  have hdual : gauge (VariationalAnalysis.oneSidedPolar F) ζ = 1 := by
    rw [VariationalAnalysis.gauge_oneSidedPolar_eq_realSupportFun hF, hζ.1]
  exact ⟨hv_mem, hN, hdual, hmax⟩

/-- Isotropic velocity ball of radius `r > 0` in `EuclideanPlane`. -/
noncomputable def isotropicBall (r : ℝ) : Set EuclideanPlane := Metric.closedBall 0 r

/-- Definitional unfolding of `isotropicBall`. -/
theorem isotropicBall_def (r : ℝ) :
    isotropicBall r = Metric.closedBall (0 : EuclideanPlane) r := rfl

/-- Membership criterion for `isotropicBall`. -/
@[simp, grind =]
theorem mem_isotropicBall_iff {r : ℝ} {v : EuclideanPlane} :
    v ∈ isotropicBall r ↔ ‖v‖ ≤ r := mem_closedBall_zero_iff

/-- For `r > 0`, `isotropicBall r` is an admissible dynamics set in `C₀`. -/
theorem isAdmissibleDynamics_isotropicBall {r : ℝ} (hr : 0 < r) :
    VariationalAnalysis.IsAdmissibleDynamics (isotropicBall r) := by
  rw [VariationalAnalysis.isAdmissibleDynamics_iff, isotropicBall_def]
  refine ⟨Metric.isClosed_closedBall, Metric.isBounded_closedBall, convex_closedBall 0 r, ?_⟩
  rw [interior_closedBall 0 hr.ne']
  exact Metric.mem_ball_self hr

/-- **Classical Snell's Law**: when $F_0 = r_0 \overline{B}$ and $F_1 = r_1 \overline{B}$
($r_0, r_1 > 0$), for any optimal crossing point $\mathbf{y} \in \Sigma$ with
$\mathbf{x}_0 \in \mathcal{M}_0$ and $\mathbf{x}_1 \in \mathcal{M}_1$, the incidence angles
$\theta_0, \theta_1$ (measured from the vertical interface normal) satisfy
$\sin(\theta_0) / r_0 = \sin(\theta_1) / r_1$. -/
theorem snellsLaw_of_isotropic {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    {x₀ x₁ y : EuclideanPlane} (hx₀ : x₀ ∈ lowerHalfPlane) (hx₁ : x₁ ∈ upperHalfPlane)
    (hsol : IsElvisSolution (isotropicBall r₀) (isotropicBall r₁) xAxisInterface x₀ x₁ y) :
    (y 0 - x₀ 0) / (r₀ * ‖y - x₀‖) = (x₁ 0 - y 0) / (r₁ * ‖x₁ - y‖) ∧
      ∃ θ₀ θ₁ : ℝ,
        Real.sin θ₀ = (y 0 - x₀ 0) / ‖y - x₀‖ ∧
        Real.cos θ₀ = (y 1 - x₀ 1) / ‖y - x₀‖ ∧
        Real.sin θ₁ = (x₁ 0 - y 0) / ‖x₁ - y‖ ∧
        Real.cos θ₁ = (x₁ 1 - y 1) / ‖x₁ - y‖ ∧
        Real.sin θ₀ / r₀ = Real.sin θ₁ / r₁ := by
  have hF₀ := isAdmissibleDynamics_isotropicBall hr₀
  have hF₁ := isAdmissibleDynamics_isotropicBall hr₁
  obtain ⟨hyI, ζ₀, ζ₁, hζ₀, hζ₁, hN⟩ :=
    (isElvisSolution_iff_exists_subgradient hF₀ hF₁ (convex_horizontalSubspace 1) x₀ x₁ y).1 hsol
  have hne₀ : y - x₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : EuclideanPlane ↦ z 1) h0
    have hy1 : y 1 = 0 := hyI
    have hx01 : x₀ 1 < 0 := hx₀
    simp only [PiLp.sub_apply, hy1, zero_sub, PiLp.zero_apply] at h1
    linarith
  have hne₁ : x₁ - y ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : EuclideanPlane ↦ z 1) h0
    have hy1 : y 1 = 0 := hyI
    have hx11 : 0 < x₁ 1 := hx₁
    simp only [PiLp.sub_apply, hy1, sub_zero, PiLp.zero_apply] at h1
    linarith
  have hnorm₀_pos : 0 < ‖y - x₀‖ := norm_pos_iff.2 hne₀
  have hnorm₁_pos : 0 < ‖x₁ - y‖ := norm_pos_iff.2 hne₁
  have hg₀_eq : ∀ z : EuclideanPlane, gauge (isotropicBall r₀) z = ‖z‖ / r₀ := fun z ↦
    gauge_closedBall hr₀.le z
  have hg₁_eq : ∀ z : EuclideanPlane, gauge (isotropicBall r₁) z = ‖z‖ / r₁ := fun z ↦
    gauge_closedBall hr₁.le z
  have hdual_ball (r : ℝ) (hr : 0 < r) (ζ : StrongDual ℝ EuclideanPlane) :
      VariationalAnalysis.realSupportFun (isotropicBall r) ζ = r * ‖ζ‖ := by
    have himg : (fun x : EuclideanPlane ↦ ζ x) '' isotropicBall r =
        (r • (fun x : EuclideanPlane ↦ ζ x) '' Metric.closedBall (0 : EuclideanPlane) 1) := by
      ext t
      simp only [mem_image, isotropicBall_def, mem_closedBall_zero_iff, mem_smul_set, smul_eq_mul]
      refine ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨ζ (r⁻¹ • x), ⟨r⁻¹ • x, ?_, rfl⟩, ?_⟩,
        fun ⟨s, ⟨x, hx, hs⟩, hst⟩ ↦ ⟨r • x, ?_, ?_⟩⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr, mul_one]
        exact hx
      · rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, hxt]
      · rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hx
      · rw [map_smul, smul_eq_mul, hs, hst]
    rw [VariationalAnalysis.realSupportFun_def, himg, Real.sSup_smul_of_nonneg hr.le, smul_eq_mul,
      ← VariationalAnalysis.realSupportFun_def, VariationalAnalysis.realSupportFun_closedBall_one]
  rw [VariationalAnalysis.subdifferential_gauge_of_ne_zero hF₀ hne₀, mem_ofPred_eq] at hζ₀
  rw [VariationalAnalysis.subdifferential_gauge_of_ne_zero hF₁ hne₁, mem_ofPred_eq] at hζ₁
  have hz₀_norm : ‖ζ₀‖ = r₀⁻¹ := by
    have h1 := hζ₀.1
    rw [hdual_ball r₀ hr₀ ζ₀] at h1
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hz₁_norm : ‖-ζ₁‖ = r₁⁻¹ := by
    have h1 := hζ₁.1
    rw [hdual_ball r₁ hr₁ (-ζ₁)] at h1
    exact eq_inv_of_mul_eq_one_right (by linarith)
  let z₀ : EuclideanPlane := (InnerProductSpace.toDual ℝ EuclideanPlane).symm ζ₀
  let z₁ : EuclideanPlane := (InnerProductSpace.toDual ℝ EuclideanPlane).symm (-ζ₁)
  have hz₀_apply (u : EuclideanPlane) : inner ℝ z₀ u = ζ₀ u :=
    InnerProductSpace.toDual_symm_apply
  have hz₁_apply (u : EuclideanPlane) : inner ℝ z₁ u = (-ζ₁) u :=
    InnerProductSpace.toDual_symm_apply
  have hz₀_nrm : ‖z₀‖ = r₀⁻¹ := by
    rw [LinearIsometryEquiv.norm_map, hz₀_norm]
  have hz₁_nrm : ‖z₁‖ = r₁⁻¹ := by
    rw [LinearIsometryEquiv.norm_map, hz₁_norm]
  have hin₀ : inner ℝ z₀ (y - x₀) = ‖z₀‖ * ‖y - x₀‖ := by
    rw [hz₀_apply, hζ₀.2, hg₀_eq, hz₀_nrm, div_eq_inv_mul, mul_comm]
  have hin₁ : inner ℝ z₁ (x₁ - y) = ‖z₁‖ * ‖x₁ - y‖ := by
    rw [hz₁_apply, hζ₁.2, hg₁_eq, hz₁_nrm, div_eq_inv_mul, mul_comm]
  have hdir₀ : (‖y - x₀‖) • z₀ = r₀⁻¹ • (y - x₀) := by
    have hpar := (inner_eq_norm_mul_iff_real).1 hin₀
    simpa [hz₀_nrm] using hpar
  have hdir₁ : (‖x₁ - y‖) • z₁ = r₁⁻¹ • (x₁ - y) := by
    have hpar := (inner_eq_norm_mul_iff_real).1 hin₁
    simpa [hz₁_nrm] using hpar
  have hz₀_comp (i : Fin 2) : z₀ i = (y i - x₀ i) / (r₀ * ‖y - x₀‖) := by
    have hi := congrArg (fun u : EuclideanPlane ↦ u i) hdir₀
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hi
    calc z₀ i = (‖y - x₀‖ * z₀ i) / ‖y - x₀‖ := by field_simp [hnorm₀_pos.ne']
      _ = (r₀⁻¹ * (y i - x₀ i)) / ‖y - x₀‖ := by rw [hi]
      _ = (y i - x₀ i) / (r₀ * ‖y - x₀‖) := by field_simp [hr₀.ne', hnorm₀_pos.ne']
  have hz₁_comp (i : Fin 2) : z₁ i = (x₁ i - y i) / (r₁ * ‖x₁ - y‖) := by
    have hi := congrArg (fun u : EuclideanPlane ↦ u i) hdir₁
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hi
    calc z₁ i = (‖x₁ - y‖ * z₁ i) / ‖x₁ - y‖ := by field_simp [hnorm₁_pos.ne']
      _ = (r₁⁻¹ * (x₁ i - y i)) / ‖x₁ - y‖ := by rw [hi]
      _ = (x₁ i - y i) / (r₁ * ‖x₁ - y‖) := by field_simp [hr₁.ne', hnorm₁_pos.ne']
  have hsnell_x : ζ₀ (EuclideanSpace.single 0 1) + ζ₁ (EuclideanSpace.single 0 1) = 0 := by
    have h0 := (neg_mem_dualNormalCone_xAxisInterface_iff hyI (ζ₀ + ζ₁)).1 (Set.mem_neg.1 hN)
    simpa using h0
  have hz_eq0 : z₀ 0 = z₁ 0 := by
    have h1 : inner ℝ z₀ (EuclideanSpace.single 0 1) = ζ₀ (EuclideanSpace.single 0 1) := hz₀_apply _
    have h2 : inner ℝ z₁ (EuclideanSpace.single 0 1) = (-ζ₁) (EuclideanSpace.single 0 1) :=
      hz₁_apply _
    have hs₀ : inner ℝ z₀ (EuclideanSpace.single 0 1) = z₀ 0 := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    have hs₁ : inner ℝ z₁ (EuclideanSpace.single 0 1) = z₁ 0 := by
      simp [PiLp.inner_apply, EuclideanSpace.single]
    linarith [h1, h2, hs₀, hs₁, hsnell_x, show (-ζ₁) (EuclideanSpace.single 0 1) =
      -ζ₁ (EuclideanSpace.single 0 1) from rfl]
  have hsnell : (y 0 - x₀ 0) / (r₀ * ‖y - x₀‖) = (x₁ 0 - y 0) / (r₁ * ‖x₁ - y‖) := by
    rw [← hz₀_comp 0, ← hz₁_comp 0, hz_eq0]
  have hsq_sum (u : EuclideanPlane) (hu0 : 0 < ‖u‖) :
      (u 0 / ‖u‖) ^ 2 + (u 1 / ‖u‖) ^ 2 = 1 := by
    have hn : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      have hnorm := EuclideanSpace.norm_sq_eq u
      rw [Fin.sum_univ_two] at hnorm
      simpa [Real.norm_eq_abs, sq_abs] using hnorm.symm
    field_simp [hu0.ne']
    linarith
  have habs_le_one (u : EuclideanPlane) (hu0 : 0 < ‖u‖) : |u 0 / ‖u‖| ≤ 1 := by
    have hsq : (u 0 / ‖u‖) ^ 2 ≤ 1 := by linarith [hsq_sum u hu0, sq_nonneg (u 1 / ‖u‖)]
    exact (sq_le_one_iff_abs_le_one _).1 hsq
  have hsin₀_bdd := abs_le.1 (habs_le_one (y - x₀) hnorm₀_pos)
  have hsin₁_bdd := abs_le.1 (habs_le_one (x₁ - y) hnorm₁_pos)
  have hcos₀_nonneg : 0 ≤ (y 1 - x₀ 1) / ‖y - x₀‖ := by
    have hy1 : y 1 = 0 := hyI
    have hx01 : x₀ 1 < 0 := hx₀
    exact div_nonneg (by linarith) hnorm₀_pos.le
  have hcos₁_nonneg : 0 ≤ (x₁ 1 - y 1) / ‖x₁ - y‖ := by
    have hy1 : y 1 = 0 := hyI
    have hx11 : 0 < x₁ 1 := hx₁
    exact div_nonneg (by linarith) hnorm₁_pos.le
  refine ⟨hsnell, Real.arcsin ((y 0 - x₀ 0) / ‖y - x₀‖),
    Real.arcsin ((x₁ 0 - y 0) / ‖x₁ - y‖), ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.sin_arcsin (by simpa using hsin₀_bdd.1) (by simpa using hsin₀_bdd.2)
  · rw [Real.cos_arcsin]
    have hsq := hsq_sum (y - x₀) hnorm₀_pos
    have h0 : (y - x₀) 0 = y 0 - x₀ 0 := rfl
    have h1 : (y - x₀) 1 = y 1 - x₀ 1 := rfl
    rw [h0, h1] at hsq
    have hsub : 1 - ((y 0 - x₀ 0) / ‖y - x₀‖) ^ 2 = ((y 1 - x₀ 1) / ‖y - x₀‖) ^ 2 := by
      linarith
    rw [hsub, Real.sqrt_sq hcos₀_nonneg]
  · exact Real.sin_arcsin (by simpa using hsin₁_bdd.1) (by simpa using hsin₁_bdd.2)
  · rw [Real.cos_arcsin]
    have hsq := hsq_sum (x₁ - y) hnorm₁_pos
    have h0 : (x₁ - y) 0 = x₁ 0 - y 0 := rfl
    have h1 : (x₁ - y) 1 = x₁ 1 - y 1 := rfl
    rw [h0, h1] at hsq
    have hsub : 1 - ((x₁ 0 - y 0) / ‖x₁ - y‖) ^ 2 = ((x₁ 1 - y 1) / ‖x₁ - y‖) ^ 2 := by
      linarith
    rw [hsub, Real.sqrt_sq hcos₁_nonneg]
  · rw [Real.sin_arcsin (by simpa using hsin₀_bdd.1) (by simpa using hsin₀_bdd.2),
      Real.sin_arcsin (by simpa using hsin₁_bdd.1) (by simpa using hsin₁_bdd.2)]
    calc ((y 0 - x₀ 0) / ‖y - x₀‖) / r₀ = (y 0 - x₀ 0) / (r₀ * ‖y - x₀‖) := by ring
      _ = (x₁ 0 - y 0) / (r₁ * ‖x₁ - y‖) := hsnell
      _ = ((x₁ 0 - y 0) / ‖x₁ - y‖) / r₁ := by ring

end Papers.arxiv_2303_08281
