module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.SphericalCoordinates
public import Papers.arxiv_2311_18474.MeanValueCoordinates
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two-Dimensional Subspace Trust-Region Subproblem, Procrustes Alignment, and Beltrami Distortion

Formalizes the 2D subspace trust-region subproblem, $\mathrm{SO}(3)$ Procrustes alignment and
iteration error, and intrinsic triangle/face Beltrami distortion on closed triangulated surfaces.

## Main declarations
* `subspaceTrFeasible`, `trQuadModel_eq_half_quad`, `unhalvedTrModel`,
  `isCompact_subspaceTrFeasible`, `exists_isMinOn_subspaceTrFeasible`,
  `isCauchyDecrease_of_isMinOn_subspaceTrFeasible`, `isMinOn_newton_step_subspaceTrFeasible`,
  `not_isMinOn_newton_step_unhalvedTrModel`, `local_qQuadratic_and_qSuperlinear_subspace_tr`.
* `isCompact_specialOrthogonalGroup_fin3`, `exists_min_so3_weighted_dist_sq`, `procrustesError`,
  `exists_eq_procrustesError`, `procrustesError_eq_zero_iff`, `procrustesError_symm`,
  `procrustesError_rotateMap`, `procrustesError_sphCoordMap_add_two_pi`.
* `triBeltramiNorm`, `faceBeltramiNorm`, `planarEmbed`, `triBeltramiNorm_planar_complex_dilatation`,
  `forall_vertexAvgBeltramiNorm_eq_zero_iff_discreteConformalEnergy`.

## Source correspondence
Corresponds to `manuscript_article.tex` (`arXiv:2311.18474v1`):
Section 4 (`\label{opt:subtr2D}`, lines 920–928; `\label{eq:error}`, lines 931–934), Section 5.1
(lines 1078–1090), and Section 6 (`\label{eq:landmarkbase}`, lines 1411–1434).

## Formalization notes
See `Papers/arxiv-2311.18474/README.md` (`## Formalization Notes` §5) on the omitted factor
$\frac{1}{2}$ in `\eqref{opt:subtr2D}` (`not_isMinOn_newton_step_unhalvedTrModel`,
`unhalvedTrModel_quadratic_iterates_qLinear_not_qSuperlinear` below).
-/

public section

namespace Papers.arxiv_2311_18474

open Filter Matrix Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Two-Dimensional Subspace Trust-Region Subproblem and Local Quadratic Convergence -/

section SubspaceTrustRegion
/-- The negative gradient `-g` lies in `Submodule.span ℝ {s, g}`. -/
theorem neg_grad_mem_span {ι : Type*} (s g : ι → ℝ) :
    -g ∈ Submodule.span ℝ ({s, g} : Set (ι → ℝ)) := neg_mem (Submodule.subset_span (by simp))
variable {ι : Type*} [Fintype ι]
/-- Feasible set $\{d \in \mathrm{span}(s, g) \mid \|d\|_2 \le \Delta\}$ of the 2D subspace TR. -/
def subspaceTrFeasible (s g : ι → ℝ) (Δ : ℝ) : Set (ι → ℝ) :=
  {d | ‖WithLp.toLp 2 d‖ ≤ Δ ∧ d ∈ Submodule.span ℝ ({s, g} : Set (ι → ℝ))}
/-- Definitional unfolding of `subspaceTrFeasible`. -/
theorem subspaceTrFeasible_def (s g : ι → ℝ) (Δ : ℝ) : subspaceTrFeasible s g Δ =
    {d | ‖WithLp.toLp 2 d‖ ≤ Δ ∧ d ∈ Submodule.span ℝ ({s, g} : Set (ι → ℝ))} := by rfl
/-- Membership characterization for `subspaceTrFeasible`. -/
@[simp, grind =] theorem mem_subspaceTrFeasible_iff {s g d : ι → ℝ} {Δ : ℝ} :
    d ∈ subspaceTrFeasible s g Δ ↔
      ‖WithLp.toLp 2 d‖ ≤ Δ ∧ d ∈ Submodule.span ℝ ({s, g} : Set (ι → ℝ)) := by rfl
/-- The zero step belongs to `subspaceTrFeasible s g Δ` whenever `0 ≤ Δ`. -/
theorem zero_mem_subspaceTrFeasible (s g : ι → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (0 : ι → ℝ) ∈ subspaceTrFeasible s g Δ := ⟨by simpa using hΔ, Submodule.zero_mem _⟩
/-- Reordered quadratic-plus-linear form of `Optimization.trQuadModel`. -/
theorem trQuadModel_eq_half_quad (H : Matrix ι ι ℝ) (g d : ι → ℝ) :
    (1 / 2 : ℝ) * (d ⬝ᵥ H *ᵥ d) + g ⬝ᵥ d = Optimization.trQuadModel H g d := by
  rw [Optimization.trQuadModel_def]; ring
/-- Unhalved quadratic trust-region objective $d \mapsto d^\top H d + g^\top d$. -/
noncomputable def unhalvedTrModel (H : Matrix ι ι ℝ) (g d : ι → ℝ) : ℝ := d ⬝ᵥ (H *ᵥ d) + g ⬝ᵥ d
/-- Definitional unfolding of `unhalvedTrModel`. -/
theorem unhalvedTrModel_def (H : Matrix ι ι ℝ) (g d : ι → ℝ) :
    unhalvedTrModel H g d = d ⬝ᵥ (H *ᵥ d) + g ⬝ᵥ d := by rfl
/-- `unhalvedTrModel` vanishes at the zero step. -/
@[simp, grind =] theorem unhalvedTrModel_zero (H : Matrix ι ι ℝ) (g : ι → ℝ) :
    unhalvedTrModel H g 0 = 0 := by simp [unhalvedTrModel]
/-- `unhalvedTrModel H g` coincides with `Optimization.trQuadModel ((2 : ℝ) • H) g`. -/
theorem unhalvedTrModel_eq_trQuadModel_two_smul (H : Matrix ι ι ℝ) (g d : ι → ℝ) :
    unhalvedTrModel H g d = Optimization.trQuadModel ((2 : ℝ) • H) g d := by
  simp only [unhalvedTrModel_def, Optimization.trQuadModel_def, smul_mulVec, dotProduct_smul,
    smul_eq_mul]; ring
private lemma continuous_trQuadModel (H : Matrix ι ι ℝ) (g : ι → ℝ) :
    Continuous (Optimization.trQuadModel H g) := by
  have heq : Optimization.trQuadModel H g = fun d : ι → ℝ ↦
      (∑ i : ι, g i * d i) + (1 / 2 : ℝ) * ∑ i : ι, d i * ∑ j : ι, H i j * d j := by
    ext d; simp [Optimization.trQuadModel_def, dotProduct, mulVec]
  rw [heq]; fun_prop
/-- The feasible set `subspaceTrFeasible s g Δ` is compact in `ι → ℝ`. -/
theorem isCompact_subspaceTrFeasible (s g : ι → ℝ) (Δ : ℝ) :
    IsCompact (subspaceTrFeasible s g Δ) := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let W := (Submodule.span ℝ ({s, g} : Set (ι → ℝ))).comap e.toLinearMap
  have hK := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) Δ).inter_right
    W.isClosed_of_finiteDimensional
  have himg : e '' (Metric.closedBall 0 Δ ∩ (W : Set _)) = subspaceTrFeasible s g Δ := by
    ext d; simp only [Set.mem_image, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      SetLike.mem_coe, mem_subspaceTrFeasible_iff]
    exact ⟨fun ⟨u, ⟨hn, hs⟩, hdu⟩ ↦ ⟨hdu ▸ hn, hdu ▸ hs⟩,
      fun ⟨hn, hs⟩ ↦ ⟨WithLp.toLp 2 d, ⟨hn, hs⟩, rfl⟩⟩
  exact himg ▸ hK.image e.continuous
/-- Global minimizer attainment for `Optimization.trQuadModel` on `subspaceTrFeasible s g Δ`. -/
theorem exists_isMinOn_subspaceTrFeasible (H : Matrix ι ι ℝ) (s g : ι → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ d ∈ subspaceTrFeasible s g Δ,
      IsMinOn (Optimization.trQuadModel H g) (subspaceTrFeasible s g Δ) d :=
  (isCompact_subspaceTrFeasible s g Δ).exists_isMinOn
    ⟨0, zero_mem_subspaceTrFeasible s g hΔ⟩ (continuous_trQuadModel H g).continuousOn
/-- Global minimizer attainment for `unhalvedTrModel H g` on `subspaceTrFeasible s g Δ`. -/
theorem exists_isMinOn_unhalvedTrModel (H : Matrix ι ι ℝ) (s g : ι → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ d ∈ subspaceTrFeasible s g Δ, IsMinOn (unhalvedTrModel H g) (subspaceTrFeasible s g Δ) d := by
  rw [funext (unhalvedTrModel_eq_trQuadModel_two_smul H g)]
  exact exists_isMinOn_subspaceTrFeasible ((2 : ℝ) • H) s g hΔ
/-- Negative-gradient ray steps `(-t) • g` of norm at most `Δ` belong to `subspaceTrFeasible`. -/
theorem neg_smul_grad_mem_subspaceTrFeasible (s g : ι → ℝ) {Δ t : ℝ}
    (ht : ‖(-t) • WithLp.toLp 2 g‖ ≤ Δ) : (-t) • g ∈ subspaceTrFeasible s g Δ :=
  ⟨by simpa using ht, Submodule.smul_mem _ (-t) (Submodule.subset_span (by simp))⟩
private lemma quadraticModel_toEuclideanLin_eq [DecidableEq ι] (H : Matrix ι ι ℝ) (g d : ι → ℝ) :
    Optimization.quadraticModel 0 (WithLp.toLp 2 g)
        ((Matrix.toEuclideanLin H).toContinuousLinearMap) 0 (WithLp.toLp 2 d) =
      Optimization.trQuadModel H g d := by
  rw [Optimization.quadraticModel_def, Optimization.trQuadModel_def, sub_zero, zero_add]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, dotProduct_comm d g,
    dotProduct_comm (H *ᵥ d) d]
/-- Global minimizers of `Optimization.trQuadModel` on `subspaceTrFeasible` satisfy Cauchy
decrease. -/
theorem isCauchyDecrease_of_isMinOn_subspaceTrFeasible [DecidableEq ι] (H : Matrix ι ι ℝ)
    {s g d : ι → ℝ} {Δ : ℝ} (hd : d ∈ subspaceTrFeasible s g Δ)
    (hmin : IsMinOn (Optimization.trQuadModel H g) (subspaceTrFeasible s g Δ) d) :
    Optimization.IsCauchyDecrease ((Matrix.toEuclideanLin H).toContinuousLinearMap)
      (WithLp.toLp 2 g) Δ (WithLp.toLp 2 d) := by
  refine ⟨hd.1, fun t _ htΔ ↦ ?_⟩
  have hle := isMinOn_iff.mp hmin ((-t) • g) (neg_smul_grad_mem_subspaceTrFeasible s g htΔ)
  change _ ≤ Optimization.quadraticModel 0 _ _ 0 (WithLp.toLp 2 ((-t) • g))
  rwa [quadraticModel_toEuclideanLin_eq, quadraticModel_toEuclideanLin_eq]
/-- Strict model decrease of `Optimization.trQuadModel H g` when `g ≠ 0` and `0 < Δ`. -/
theorem trQuadModel_lt_zero_of_isMinOn_subspaceTrFeasible (H : Matrix ι ι ℝ) (s : ι → ℝ)
    {g d : ι → ℝ} {Δ : ℝ} (hg : g ≠ 0) (hΔ : 0 < Δ)
    (hmin : IsMinOn (Optimization.trQuadModel H g) (subspaceTrFeasible s g Δ) d) :
    Optimization.trQuadModel H g d < 0 := by
  let gLp : EuclideanSpace ℝ ι := WithLp.toLp 2 g
  have hgnorm : 0 < ‖gLp‖ := norm_pos_iff.mpr fun h ↦ hg (congrArg WithLp.ofLp h)
  have hgsq : g ⬝ᵥ g = ‖gLp‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [gLp, dotProduct, sq]
  let κ : ℝ := g ⬝ᵥ (H *ᵥ g); let t : ℝ := min (Δ / ‖gLp‖) (‖gLp‖ ^ 2 / (|κ| + 1))
  have ht_pos : 0 < t := lt_min (div_pos hΔ hgnorm) (div_pos (sq_pos_of_pos hgnorm) (by positivity))
  have ht_norm : ‖(-t) • gLp‖ ≤ Δ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le]
    exact (le_div_iff₀ hgnorm).mp (min_le_left _ _)
  have hmul_le : t * (|κ| + 1) ≤ ‖gLp‖ ^ 2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hle := isMinOn_iff.mp hmin ((-t) • g) (neg_smul_grad_mem_subspaceTrFeasible s g ht_norm)
  have hval : Optimization.trQuadModel H g ((-t) • g) = t * (-‖gLp‖ ^ 2 + (1 / 2 : ℝ) * t * κ) := by
    rw [Optimization.trQuadModel_smul, hgsq]; ring
  have hneg : -‖gLp‖ ^ 2 + (1 / 2 : ℝ) * t * κ < 0 := by
    nlinarith [le_abs_self κ, abs_nonneg κ, ht_pos, hmul_le]
  exact hle.trans_lt (hval ▸ mul_neg_of_pos_of_neg ht_pos hneg)
/-- Strict model decrease of `unhalvedTrModel H g` when `g ≠ 0` and `0 < Δ`. -/
theorem unhalvedTrModel_lt_zero_of_isMinOn_subspaceTrFeasible (H : Matrix ι ι ℝ) (s : ι → ℝ)
    {g d : ι → ℝ} {Δ : ℝ} (hg : g ≠ 0) (hΔ : 0 < Δ)
    (hmin : IsMinOn (unhalvedTrModel H g) (subspaceTrFeasible s g Δ) d) :
    unhalvedTrModel H g d < 0 := by
  rw [funext (unhalvedTrModel_eq_trQuadModel_two_smul H g)] at hmin ⊢
  exact trQuadModel_lt_zero_of_isMinOn_subspaceTrFeasible ((2 : ℝ) • H) s hg hΔ hmin
/-- Unique Newton step selection for `Optimization.trQuadModel` when `‖s‖₂ ≤ Δ`. -/
theorem isMinOn_newton_step_subspaceTrFeasible {H : Matrix ι ι ℝ} {s g : ι → ℝ} {Δ : ℝ}
    (hSymm : H.IsSymm) (hNewton : H *ᵥ s = -g) (hs_norm : ‖WithLp.toLp 2 s‖ ≤ Δ)
    (hPos : ∀ v ∈ Submodule.span ℝ ({s, g} : Set (ι → ℝ)), v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)) :
    s ∈ subspaceTrFeasible s g Δ ∧
      Optimization.trQuadModel H g s = -(1 / 2 : ℝ) * (s ⬝ᵥ (H *ᵥ s)) ∧
      IsMinOn (Optimization.trQuadModel H g) (subspaceTrFeasible s g Δ) s ∧
      ∀ d ∈ subspaceTrFeasible s g Δ,
        IsMinOn (Optimization.trQuadModel H g) (subspaceTrFeasible s g Δ) d → d = s := by
  have hs_span : s ∈ Submodule.span ℝ ({s, g} : Set (ι → ℝ)) := Submodule.subset_span (by simp)
  have hs_feas : s ∈ subspaceTrFeasible s g Δ := ⟨hs_norm, hs_span⟩
  have hg_eq : g = -(H *ᵥ s) := by rw [hNewton, neg_neg]
  have hval : Optimization.trQuadModel H g s = -(1 / 2 : ℝ) * (s ⬝ᵥ (H *ᵥ s)) := by
    rw [Optimization.trQuadModel_def, hg_eq, neg_dotProduct, dotProduct_comm (H *ᵥ s) s]; ring
  have hHerm : H.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSymm.eq
  have hstrict : ∀ d ∈ subspaceTrFeasible s g Δ, d ≠ s →
      Optimization.trQuadModel H g s < Optimization.trQuadModel H g d := fun d hd hne ↦ by
    have hdiff := Optimization.trQuadModel_sub_eq_of_isHermitian hHerm g s d
    rw [hNewton, neg_add_cancel, zero_dotProduct, zero_add] at hdiff
    linarith [hPos (d - s) (sub_mem hd.2 hs_span) (sub_ne_zero.mpr hne)]
  refine ⟨hs_feas, hval, isMinOn_iff.mpr fun d hd ↦ ?_, fun d hd hd_min ↦ ?_⟩
  · exact if hds : d = s then hds ▸ le_rfl else (hstrict d hd hds).le
  · by_contra hne; linarith [hstrict d hd hne, isMinOn_iff.mp hd_min s hs_feas]
/-- Half-step `(1 / 2) • s` strictly beats Newton step `s` under `unhalvedTrModel`. -/
theorem not_isMinOn_newton_step_unhalvedTrModel {H : Matrix ι ι ℝ} {s g : ι → ℝ} {Δ : ℝ}
    (hNewton : H *ᵥ s = -g) (hCurv : 0 < s ⬝ᵥ (H *ᵥ s)) (hs_norm : ‖WithLp.toLp 2 s‖ ≤ Δ) :
    unhalvedTrModel H g s = 0 ∧ (1 / 2 : ℝ) • s ∈ subspaceTrFeasible s g Δ ∧
      unhalvedTrModel H g ((1 / 2 : ℝ) • s) = -(1 / 4 : ℝ) * (s ⬝ᵥ (H *ᵥ s)) ∧
      unhalvedTrModel H g ((1 / 2 : ℝ) • s) < 0 ∧
      ¬ IsMinOn (unhalvedTrModel H g) (subspaceTrFeasible s g Δ) s := by
  have hg_eq : g = -(H *ᵥ s) := by rw [hNewton, neg_neg]
  have hg_dot : g ⬝ᵥ s = -(s ⬝ᵥ (H *ᵥ s)) := by rw [hg_eq, neg_dotProduct, dotProduct_comm]
  have hval_s : unhalvedTrModel H g s = 0 := by rw [unhalvedTrModel_def, hg_dot]; ring
  have hhalf_norm : ‖WithLp.toLp 2 ((1 / 2 : ℝ) • s)‖ ≤ Δ := by
    change ‖(1 / 2 : ℝ) • WithLp.toLp 2 s‖ ≤ Δ
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_nonneg (WithLp.toLp 2 s)]
  have hhalf_feas : (1 / 2 : ℝ) • s ∈ subspaceTrFeasible s g Δ :=
    ⟨hhalf_norm, Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
  have hval_half : unhalvedTrModel H g ((1 / 2 : ℝ) • s) = -(1 / 4 : ℝ) * (s ⬝ᵥ (H *ᵥ s)) := by
    simp only [unhalvedTrModel_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hg_dot]; ring
  exact ⟨hval_s, hhalf_feas, hval_half, by linarith,
    fun hmin ↦ by linarith [isMinOn_iff.mp hmin _ hhalf_feas]⟩
/-- Iterates of `unhalvedTrModel` on $x^\top H x / 2$ converge Q-linearly (`1 / 2`), not
Q-superlinearly. -/
theorem unhalvedTrModel_quadratic_iterates_qLinear_not_qSuperlinear {H : Matrix ι ι ℝ}
    (hH : H.PosDef) {x₀ : ι → ℝ} (hx₀ : x₀ ≠ 0) :
    (∀ v : ι → ℝ, IsMinOn (unhalvedTrModel H (H *ᵥ v)) Set.univ (-(1 / 2 : ℝ) • v) ∧
      ∀ d : ι → ℝ, IsMinOn (unhalvedTrModel H (H *ᵥ v)) Set.univ d → d = -(1 / 2 : ℝ) • v) ∧
    (∀ (v : ι → ℝ) (Δ : ℝ), (1 / 2 : ℝ) * ‖WithLp.toLp 2 v‖ ≤ Δ →
      -(1 / 2 : ℝ) • v ∈ subspaceTrFeasible (-v) (H *ᵥ v) Δ ∧
      IsMinOn (unhalvedTrModel H (H *ᵥ v)) (subspaceTrFeasible (-v) (H *ᵥ v) Δ)
        (-(1 / 2 : ℝ) • v)) ∧
    Optimization.ConvergesQLinearlyTo
      (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • WithLp.toLp 2 x₀) 0 (1 / 2) ∧
    ¬ Optimization.ConvergesQSuperlinearlyTo
      (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • WithLp.toLp 2 x₀) 0 := by
  have h2Herm : ((2 : ℝ) • H).IsHermitian := by
    ext i j; simpa [Matrix.conjTranspose_apply, smul_eq_mul] using
      congrArg ((2 : ℝ) * ·) (congrFun (congrFun hH.isHermitian i) j)
  have hexcess : ∀ v d : ι → ℝ,
      unhalvedTrModel H (H *ᵥ v) d - unhalvedTrModel H (H *ᵥ v) (-(1 / 2 : ℝ) • v) =
        (d - (-(1 / 2 : ℝ) • v)) ⬝ᵥ (H *ᵥ (d - (-(1 / 2 : ℝ) • v))) := fun v d ↦ by
    rw [unhalvedTrModel_eq_trQuadModel_two_smul, unhalvedTrModel_eq_trQuadModel_two_smul,
      Optimization.trQuadModel_sub_eq_of_isHermitian h2Herm (H *ᵥ v) (-(1 / 2 : ℝ) • v) d]
    have hstat : ((2 : ℝ) • H) *ᵥ (-(1 / 2 : ℝ) • v) + H *ᵥ v = 0 := by
      rw [smul_mulVec, mulVec_smul, smul_smul]; norm_num
    rw [hstat, zero_dotProduct, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  have hmin_u : ∀ v, IsMinOn (unhalvedTrModel H (H *ᵥ v)) Set.univ (-(1 / 2 : ℝ) • v) := fun v ↦
    isMinOn_iff.mpr fun d _ ↦ by
      linarith [hexcess v d, show 0 ≤ (d - (-(1 / 2 : ℝ) • v)) ⬝ᵥ (H *ᵥ (d - (-(1 / 2 : ℝ) • v)))
        by simpa using hH.posSemidef.dotProduct_mulVec_nonneg (d - (-(1 / 2 : ℝ) • v))]
  refine ⟨fun v ↦ ⟨hmin_u v, fun d hd ↦ ?_⟩, fun v Δ hΔ ↦ ?_, ?_, ?_⟩
  · by_contra hne; linarith [hexcess v d, isMinOn_iff.mp hd (-(1 / 2 : ℝ) • v) (Set.mem_univ _),
      show 0 < (d - (-(1 / 2 : ℝ) • v)) ⬝ᵥ (H *ᵥ (d - (-(1 / 2 : ℝ) • v))) by
        simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)]
  · refine ⟨⟨?_, ?_⟩, isMinOn_iff.mpr fun d _ ↦ isMinOn_iff.mp (hmin_u v) d (Set.mem_univ d)⟩
    · change ‖(-(1 / 2 : ℝ)) • WithLp.toLp 2 v‖ ≤ Δ
      rwa [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
    · simpa [neg_smul, smul_neg] using Submodule.smul_mem _ (1 / 2 : ℝ)
        (Submodule.subset_span (by simp : -v ∈ ({-v, H *ᵥ v} : Set (ι → ℝ))))
  · refine ⟨by norm_num, by norm_num, Filter.Eventually.of_forall fun k ↦ ?_⟩
    rw [dist_zero_right, dist_zero_right, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), pow_succ', mul_assoc]
  · intro hsup
    have hxLp : 0 < ‖WithLp.toLp 2 x₀‖ := norm_pos_iff.mpr fun h ↦ hx₀ (congrArg WithLp.ofLp h)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsup (1 / 4) (by norm_num)); have hstep := hN N le_rfl
    rw [dist_zero_right, dist_zero_right, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), pow_succ'] at hstep
    nlinarith [mul_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ N) hxLp]
private lemma segment_mem_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {xStar x y : E} {r : ℝ} (hx : x ∈ Metric.ball xStar r) (hy : y ∈ Metric.ball xStar r)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : x + τ • (y - x) ∈ Metric.ball xStar r := by
  have heq : x + τ • (y - x) = (1 - τ) • x + τ • y := by rw [smul_sub, sub_smul, one_smul]; abel
  exact heq ▸ (convex_ball xStar r) hx hy (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
private lemma existsUnique_coercive_apply {T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {μ : ℝ} (hμ : 0 < μ) (hCoerc : ∀ v : EuclideanSpace ℝ ι, μ * ‖v‖ ^ 2 ≤ ⟪v, T v⟫_ℝ)
    (w : EuclideanSpace ℝ ι) : ∃! s : EuclideanSpace ℝ ι, T s = w := by
  have hbound : ∀ v : EuclideanSpace ℝ ι, μ * ‖v‖ ≤ ‖T v‖ := fun v ↦ by
    by_cases hv : v = 0; · simp [hv]
    · have h1 := (hCoerc v).trans ((le_abs_self _).trans (abs_real_inner_le_norm v (T v)))
      nlinarith [norm_pos_iff.mpr hv]
  have hinj : Function.Injective (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; change T v = 0 at hv
    exact norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right ((hbound v).trans_eq (by rw [hv, norm_zero])) hμ)
  have hbij : Function.Bijective T := ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  obtain ⟨s, hs⟩ := hbij.2 w; exact ⟨s, hs, fun _ hs' ↦ hbij.1 (hs'.trans hs.symm)⟩
private lemma quadratic_newton_remainder_le {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {B : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    {xStar y : EuclideanSpace ℝ ι} {r : ℝ} {K : NNReal}
    (hStar : xStar ∈ Metric.ball xStar r) (hy : y ∈ Metric.ball xStar r)
    (hDiffG : ∀ z ∈ Metric.ball xStar r, HasFDerivAt G (B z) z)
    (hLip : LipschitzOnWith K B (Metric.ball xStar r)) :
    ‖G xStar - G y - B y (xStar - y)‖ ≤ (1 / 2 : ℝ) * (K : ℝ) * ‖y - xStar‖ ^ 2 := by
  let p := xStar - y; let φ := fun t : ℝ ↦ G (y + t • p) - G y - t • B y p
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ ((B (y + t • p) - B y) p) t := fun t ht ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • p) p t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add y
    have h1 := (hDiffG (y + t • p) (segment_mem_ball hy hStar ht)).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ • B y p) (B y p) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (B y p)
    exact ((h1.sub_const (G y)).sub h2).congr_deriv (by simp)
  let Ψ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2 * t ^ 2
  have hΨ : ∀ t : ℝ, HasDerivAt Ψ ((K : ℝ) * ‖p‖ ^ 2 * t) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2)) using 1; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖(B (y + t • p) - B y) p‖ ≤ (K : ℝ) * ‖p‖ ^ 2 * t :=
    fun t ht ↦ by
      have ht_cc := Set.Ico_subset_Icc_self ht
      have hdist := hLip.dist_le_mul (y + t • p) (segment_mem_ball hy hStar ht_cc) y hy
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_cc.1] at hdist
      exact (ContinuousLinearMap.le_opNorm _ p).trans
        ((mul_le_mul_of_nonneg_right hdist (norm_nonneg p)).trans_eq (by ring))
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, Ψ]) hΨ hbound (Set.right_mem_Icc.mpr zero_le_one)
  have h1 : φ 1 = G xStar - G y - B y (xStar - y) := by simp [φ, p]
  have h2 : Ψ 1 = (1 / 2 : ℝ) * (K : ℝ) * ‖y - xStar‖ ^ 2 := by
    dsimp [Ψ, p]; rw [norm_sub_rev, one_pow, mul_one]
  rwa [h1, h2] at hres
/-- Local Q-quadratic and Q-superlinear convergence of inactive-radius 2D-subspace trust-region
and Newton iterations near `xStar` (`G xStar = 0`) with `K`-Lipschitz, `μ`-coercive Hessian `B`. -/
theorem local_qQuadratic_and_qSuperlinear_subspace_tr
    {F : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {B : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    {xStar : EuclideanSpace ℝ ι} {r μ Δ_min : ℝ} {K : NNReal}
    (hr : 0 < r) (hμ : 0 < μ) (hΔ_min : 0 < Δ_min) (hCrit : G xStar = 0)
    (hDiff : ∀ y ∈ Metric.ball xStar r, HasGradientAt F (G y) y ∧ HasFDerivAt G (B y) y)
    (hLip : LipschitzOnWith K B (Metric.ball xStar r))
    (hCoerc : ∀ y ∈ Metric.ball xStar r, ∀ v : EuclideanSpace ℝ ι, μ * ‖v‖ ^ 2 ≤ ⟪v, B y v⟫_ℝ) :
    ∃ δ > 0, δ ≤ r ∧ (∀ y ∈ Metric.ball xStar δ, ∃! s : EuclideanSpace ℝ ι, B y s = -G y) ∧
      ∀ (x s : ℕ → EuclideanSpace ℝ ι) (Δ : ℕ → ℝ),
        x 0 ∈ Metric.ball xStar δ → (∀ k : ℕ, Δ_min ≤ Δ k) →
        (∀ k : ℕ, B (x k) (s k) = -G (x k)) →
        (∀ k : ℕ, ∃ d : EuclideanSpace ℝ ι,
          ‖d‖ ≤ Δ k ∧ d ∈ Submodule.span ℝ ({s k, G (x k)} : Set (EuclideanSpace ℝ ι)) ∧
          IsMinOn (Optimization.quadraticModel 0 (G (x k)) (B (x k)) 0)
            {u | ‖u‖ ≤ Δ k ∧ u ∈ Submodule.span ℝ ({s k, G (x k)} : Set _)} d ∧
          x (k + 1) = x k + d) →
        (∀ k : ℕ, x (k + 1) = x k + s k) ∧ (∀ k : ℕ, x k ∈ Metric.ball xStar δ) ∧
        (∀ k : ℕ, x k ≠ xStar → F (x (k + 1)) < F (x k)) ∧
        (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖x k - xStar‖ ^ 2) ∧
        Optimization.ConvergesQSuperlinearlyTo x xStar := by
  let δ : ℝ := min (min (r / 2) (μ / (3 * ((K : ℝ) + 1)))) ((2 / 3 : ℝ) * Δ_min)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr) (div_pos hμ (by positivity))) (by positivity)
  have hδ_r : δ ≤ r := ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
  have hδ_desc : δ ≤ μ / (3 * ((K : ℝ) + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_tr : δ ≤ (2 / 3 : ℝ) * Δ_min := min_le_right _ _
  have hStar_ball : xStar ∈ Metric.ball xStar r := Metric.mem_ball_self hr
  have hgrad_eq : ∀ z ∈ Metric.ball xStar r, ∇ F z = G z := fun z hz ↦ (hDiff z hz).1.gradient
  have hfderiv_grad : ∀ z ∈ Metric.ball xStar r, HasFDerivAt (gradient F) (B z) z := fun z hz ↦
    (hDiff z hz).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ hgrad_eq w hw)
  have hSymmB : ∀ z ∈ Metric.ball xStar r,
      (B z : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := fun z hz ↦ by
    rw [← Optimization.gradHessian_eq_of_hasFDerivAt (hfderiv_grad z hz)]
    exact Optimization.isSymmetric_gradHessian_of_eventually
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
        fun w hw ↦ (hDiff w hw).1.differentiableAt)
  refine ⟨δ, hδ_pos, hδ_r,
    fun y hy ↦ existsUnique_coercive_apply hμ (hCoerc y (Metric.ball_subset_ball hδ_r hy)) (-G y),
    fun x s Δ hx0 hΔ hs hd_step ↦ ?_⟩
  have hstep : ∀ k : ℕ, x k ∈ Metric.ball xStar δ →
      x (k + 1) = x k + s k ∧ x (k + 1) ∈ Metric.ball xStar δ ∧
      (x k ≠ xStar → F (x (k + 1)) < F (x k)) ∧
      ‖x (k + 1) - xStar‖ ≤ (1 / 2 : ℝ) * ‖x k - xStar‖ ∧
      ‖x (k + 1) - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖x k - xStar‖ ^ 2 := fun k hy ↦ by
    set y := x k; set sk := s k; have hΔk := hΔ k; have hsk := hs k
    have hy_r := Metric.ball_subset_ball hδ_r hy
    have hy_dist : ‖y - xStar‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy
    have hnorm_inv : ∀ v : EuclideanSpace ℝ ι, μ * ‖v‖ ≤ ‖B y v‖ := fun v ↦ by
      by_cases hv : v = 0; · simp [hv]
      · have h1 := (hCoerc y hy_r v).trans ((le_abs_self _).trans (abs_real_inner_le_norm v _))
        nlinarith [norm_pos_iff.mpr hv]
    have hquad_step : ‖y + sk - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖y - xStar‖ ^ 2 := by
      have hBy_eq : B y (y + sk - xStar) = G xStar - G y - B y (xStar - y) := by
        rw [show y + sk - xStar = sk - (xStar - y) by abel, map_sub, hsk, hCrit]; abel
      have hrem := quadratic_newton_remainder_le hStar_ball hy_r (fun z hz ↦ (hDiff z hz).2) hLip
      have h1 : μ * ‖y + sk - xStar‖ ≤ (1 / 2 : ℝ) * (K : ℝ) * ‖y - xStar‖ ^ 2 :=
        (hnorm_inv _).trans (by rw [hBy_eq]; exact hrem)
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos hμ)]; linarith
    have hK_le : 3 * ((K : ℝ) + 1) * ‖y - xStar‖ ≤ μ :=
      (le_div_iff₀' (by positivity)).mp (hy_dist.le.trans hδ_desc)
    have hhalf_step : ‖y + sk - xStar‖ ≤ (1 / 2 : ℝ) * ‖y - xStar‖ := by
      have hfrac : ((K : ℝ) / (2 * μ)) * ‖y - xStar‖ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos two_pos hμ) two_pos]
        nlinarith [K.coe_nonneg, norm_nonneg (y - xStar)]
      calc ‖y + sk - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖y - xStar‖ ^ 2 := hquad_step
        _ = (((K : ℝ) / (2 * μ)) * ‖y - xStar‖) * ‖y - xStar‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖y - xStar‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
    have hs_three_halves : ‖sk‖ ≤ (3 / 2 : ℝ) * ‖y - xStar‖ := by
      linarith [show ‖sk‖ ≤ ‖y + sk - xStar‖ + ‖y - xStar‖ by
        simpa only [show (y + sk - xStar) - (y - xStar) = sk by abel] using
          norm_sub_le (y + sk - xStar) (y - xStar)]
    have hs_le_Δ : ‖sk‖ ≤ Δ k := by linarith [hy_dist, hδ_tr, hΔk]
    have hys_ball : y + sk ∈ Metric.ball xStar δ := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [hy_dist, norm_nonneg (y - xStar)]
    obtain ⟨d, _, _, hd_min, hxeq⟩ := hd_step k
    have hds : d = sk := by
      by_contra hne
      have hdiff_q := Optimization.quadraticModel_diff_eq 0 (G y) (hSymmB y hy_r) 0 d sk
      rw [sub_zero, hsk, add_neg_cancel, inner_zero_left, zero_add] at hdiff_q
      have hs_mem : sk ∈ {u : EuclideanSpace ℝ ι |
          ‖u‖ ≤ Δ k ∧ u ∈ Submodule.span ℝ ({sk, G y} : Set _)} :=
        ⟨hs_le_Δ, Submodule.subset_span (by simp)⟩
      linarith [isMinOn_iff.mp hd_min sk hs_mem, hdiff_q, lt_of_lt_of_le
        (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))
        (hCoerc y hy_r (d - sk))]
    rw [hds] at hxeq
    have hstrict_F : y ≠ xStar → F (y + sk) < F y := fun hy_ne ↦ by
      have hs_ne : sk ≠ 0 := fun hs0 ↦ hy_ne <| sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
        have h0 := hhalf_step; rw [hs0, add_zero] at h0; linarith [norm_nonneg (y - xStar)]
      have hys_r := Metric.ball_subset_ball hδ_r hys_ball
      have hbdd := Optimization.bddAbove_image_segmentOscillation_of_convex
        (convex_ball xStar r) hy_r hys_r hLip.continuousOn
      have htaylor := Optimization.abs_sub_quadraticModel_le_half_segmentOscillation_of_bddAbove
        (L := F) (A := B) (x := y) (p := sk) hbdd
        (fun τ hτ ↦ (hDiff _ (by simpa using segment_mem_ball hy_r hys_r hτ)).1.differentiableAt)
        (fun τ hτ ↦ hfderiv_grad _ (by simpa using segment_mem_ball hy_r hys_r hτ))
      have hosc_s := Optimization.segmentOscillation_le_of_lipschitzOnWith
        (convex_ball xStar r) hy_r hys_r hLip
      have hGs : ⟪G y, sk⟫_ℝ = -⟪sk, B y sk⟫_ℝ := by
        rw [← neg_neg (G y), ← hsk, inner_neg_left, real_inner_comm]
      rw [hgrad_eq y hy_r, Optimization.quadraticModel_add, hGs] at htaylor
      have hrem_F : F (y + sk) - F y ≤
          -(1 / 2 : ℝ) * ⟪sk, B y sk⟫_ℝ + (1 / 2 : ℝ) * (K : ℝ) * ‖sk‖ ^ 3 := by
        have h2 : (1 / 2 : ℝ) * Optimization.segmentOscillation B y sk * ‖sk‖ ^ 2 ≤
            (1 / 2 : ℝ) * ((K : ℝ) * ‖sk‖) * ‖sk‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hosc_s (by norm_num)) (sq_nonneg _)
        linarith [(le_abs_self _).trans htaylor, h2, show (1 / 2 : ℝ) * ((K : ℝ) * ‖sk‖) *
          ‖sk‖ ^ 2 = (1 / 2 : ℝ) * (K : ℝ) * ‖sk‖ ^ 3 by ring]
      have hs_small : (K : ℝ) * ‖sk‖ ≤ μ / 2 := by nlinarith [K.coe_nonneg, norm_nonneg sk]
      have hs_sq_pos : 0 < ‖sk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
      have h3_le : (K : ℝ) * ‖sk‖ ^ 3 ≤ (μ / 2) * ‖sk‖ ^ 2 :=
        (show (K : ℝ) * ‖sk‖ ^ 3 = ((K : ℝ) * ‖sk‖) * ‖sk‖ ^ 2 by ring) ▸
          mul_le_mul_of_nonneg_right hs_small hs_sq_pos.le
      nlinarith [hCoerc y hy_r sk]
    exact ⟨hxeq, hxeq.symm ▸ hys_ball, fun hne ↦ hxeq.symm ▸ hstrict_F hne,
      hxeq.symm ▸ hhalf_step, hxeq.symm ▸ hquad_step⟩
  have hball : ∀ k : ℕ, x k ∈ Metric.ball xStar δ := fun k ↦ by
    induction k with | zero => exact hx0 | succ k ih => exact (hstep k ih).2.1
  have hlin : Optimization.ConvergesQLinearlyTo x xStar (1 / 2) :=
    ⟨by norm_num, by norm_num, Filter.Eventually.of_forall fun k ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact (hstep k (hball k)).2.2.2.1⟩
  exact ⟨fun k ↦ (hstep k (hball k)).1, hball, fun k ↦ (hstep k (hball k)).2.2.1,
    fun k ↦ (hstep k (hball k)).2.2.2.2,
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq hlin.tendsto
      (Filter.Eventually.of_forall fun k ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact (hstep k (hball k)).2.2.2.2)⟩
end SubspaceTrustRegion

/-! ### Procrustes $\mathrm{SO}(3)$ Rotation Alignment and Error -/

section ProcrustesError
/-- The special orthogonal group $\mathrm{SO}(3)$ is compact in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem isCompact_specialOrthogonalGroup_fin3 :
    IsCompact (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  let box : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    have heq : (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
        {R : Matrix (Fin 3) (Fin 3) ℝ | Rᵀ * R = 1 ∧ R.det = 1} := by
      ext R; simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    have hc1 : Continuous (fun R : Matrix (Fin 3) (Fin 3) ℝ ↦ Rᵀ * R) :=
      continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
    have hc2 : Continuous (fun R : Matrix (Fin 3) (Fin 3) ℝ ↦ R.det) := by
      simp only [Matrix.det_fin_three]; fun_prop
    exact heq ▸ (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  refine hbox.of_isClosed_subset hclosed fun R hR i _ j _ ↦ ?_
  have hdiag : (Rᵀ * R) j j = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1]; simp
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hdiag
  have hsq : R i j ^ 2 ≤ 1 := by
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) i with rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (R 0 j), sq_nonneg (R 1 j), sq_nonneg (R 2 j)]
  exact ⟨by nlinarith, by nlinarith⟩
/-- Attainment of the minimum of a landmark-subset Procrustes objective over $\mathrm{SO}(3)$. -/
theorem exists_min_so3_weighted_dist_sq {V : Type*} (S : Finset V)
    (f₁ f₂ : V → EuclideanSpace ℝ (Fin 3)) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      IsMinOn (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦
        ∑ i ∈ S, ‖f₁ i - Matrix.toEuclideanLin Q (f₂ i)‖ ^ 2)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ) R := by
  have hterm : ∀ i : V, Continuous (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦
      ‖f₁ i - Matrix.toEuclideanLin Q (f₂ i)‖ ^ 2) := fun i ↦ by
    have hlin : Continuous (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.toEuclideanLin Q (f₂ i)) := by
      have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.toEuclideanLin Q (f₂ i)) =
          fun Q ↦ WithLp.toLp 2 (fun c : Fin 3 ↦ ∑ d : Fin 3, Q c d * f₂ i d) := by
        ext Q c; simp [Matrix.toLpLin_apply, mulVec, dotProduct]
      rw [heq]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun _ ↦ by fun_prop)
    exact ((continuous_const.sub hlin).norm).pow 2
  have hcont : Continuous (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦
      ∑ i ∈ S, ‖f₁ i - Matrix.toEuclideanLin Q (f₂ i)‖ ^ 2) := by
    induction S using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | cons a s _ ih => simp only [Finset.sum_cons]; exact (hterm a).add ih
  exact isCompact_specialOrthogonalGroup_fin3.exists_isMinOn
    ⟨1, OneMemClass.one_mem _⟩ hcont.continuousOn
variable {V : Type*} [Fintype V]
/-- Optimal $\mathrm{SO}(3)$-aligned squared vertex distance between `fNext` and `fCurr`. -/
noncomputable def procrustesError (fNext fCurr : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf ((fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
    ∑ i : V, ‖fNext i - rotateMap R.1 fCurr i‖ ^ 2) '' Set.univ)
/-- Definitional unfolding of `procrustesError`. -/
theorem procrustesError_def (fNext fCurr : V → EuclideanSpace ℝ (Fin 3)) :
    procrustesError fNext fCurr = sInf ((fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      ∑ i : V, ‖fNext i - rotateMap R.1 fCurr i‖ ^ 2) '' Set.univ) := by rfl
private lemma procrustesError_le_of_so3 (fNext fCurr : V → EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    procrustesError fNext fCurr ≤ ∑ i : V, ‖fNext i - rotateMap R.1 fCurr i‖ ^ 2 := by
  rw [procrustesError_def]; refine csInf_le ⟨0, ?_⟩ ⟨R, Set.mem_univ R, rfl⟩
  rintro _ ⟨_, -, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- There exists a rotation $R \in \mathrm{SO}(3)$ attaining `procrustesError fNext fCurr`. -/
theorem exists_eq_procrustesError (fNext fCurr : V → EuclideanSpace ℝ (Fin 3)) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      procrustesError fNext fCurr = ∑ i : V, ‖fNext i - rotateMap R.1 fCurr i‖ ^ 2 := by
  obtain ⟨R₀, hR₀, hmin⟩ := exists_min_so3_weighted_dist_sq Finset.univ fNext fCurr
  refine ⟨⟨R₀, hR₀⟩, le_antisymm (procrustesError_le_of_so3 fNext fCurr ⟨R₀, hR₀⟩) ?_⟩
  rw [procrustesError_def]; refine le_csInf ⟨_, ⟨1, Set.mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨Q, -, rfl⟩; exact isMinOn_iff.mp hmin Q.1 Q.2
/-- `procrustesError` is always non-negative. -/
theorem procrustesError_nonneg (fNext fCurr : V → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ procrustesError fNext fCurr := by
  obtain ⟨R, hR⟩ := exists_eq_procrustesError fNext fCurr
  exact hR ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
private lemma rotateMap_so3_one {W : Type*} (f : W → EuclideanSpace ℝ (Fin 3)) :
    rotateMap (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 f = f := by ext i c; simp
/-- `procrustesError fNext fCurr` is bounded above by `∑ i, ‖fNext i - fCurr i‖ ^ 2`. -/
theorem procrustesError_le_dist_sq (fNext fCurr : V → EuclideanSpace ℝ (Fin 3)) :
    procrustesError fNext fCurr ≤ ∑ i : V, ‖fNext i - fCurr i‖ ^ 2 :=
  (procrustesError_le_of_so3 fNext fCurr 1).trans_eq (by rw [rotateMap_so3_one])
/-- `procrustesError` vanishes iff `fNext` and `fCurr` differ by a rotation in $\mathrm{SO}(3)$. -/
theorem procrustesError_eq_zero_iff (fNext fCurr : V → EuclideanSpace ℝ (Fin 3)) :
    procrustesError fNext fCurr = 0 ↔
      ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, fNext = rotateMap R.1 fCurr := by
  refine ⟨fun h0 ↦ ?_, fun ⟨R, hR⟩ ↦ ?_⟩
  · obtain ⟨R, hR⟩ := exists_eq_procrustesError fNext fCurr
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (h0 ▸ hR).symm
    exact ⟨R, funext fun i ↦ sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i))))⟩
  · subst hR
    exact le_antisymm ((procrustesError_le_of_so3 _ fCurr R).trans_eq (by simp))
      (procrustesError_nonneg _ _)
private def so3Transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨R.1ᵀ, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr
    (by simpa using (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1),
    by rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2⟩⟩
omit [Fintype V] in
private lemma rotateMap_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (f : V → EuclideanSpace ℝ (Fin 3)) :
    rotateMap A (rotateMap B f) = rotateMap (A * B) f := by
  ext i c; simp [Matrix.toLpLin_apply, mulVec_mulVec]
omit [Fintype V] in
private lemma rotateMap_transpose_cancel (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (f : V → EuclideanSpace ℝ (Fin 3)) : rotateMap (so3Transpose R).1 (rotateMap R.1 f) = f := by
  rw [rotateMap_mul]
  have h1 : (so3Transpose R).1 * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2.1
  ext i c; simp [h1]
/-- Independent left-right $\mathrm{SO}(3)$ bi-invariance of `procrustesError`. -/
theorem procrustesError_rotateMap (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (fNext fCurr : V → EuclideanSpace ℝ (Fin 3)) :
    procrustesError (rotateMap Q₁.1 fNext) (rotateMap Q₂.1 fCurr) =
      procrustesError fNext fCurr := by
  have hle : ∀ (A B : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (g₁ g₂ : V → EuclideanSpace ℝ (Fin 3)),
      procrustesError (rotateMap A.1 g₁) (rotateMap B.1 g₂) ≤ procrustesError g₁ g₂ := by
    intro A B g₁ g₂; obtain ⟨R, hR⟩ := exists_eq_procrustesError g₁ g₂
    let Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ := A * R * so3Transpose B
    have hQB : Q.1 * B.1 = A.1 * R.1 := by
      have hBB : B.1ᵀ * B.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp B.2.1
      change A.1 * R.1 * B.1ᵀ * B.1 = A.1 * R.1; rw [Matrix.mul_assoc (A.1 * R.1), hBB, mul_one]
    rw [hR]; refine (procrustesError_le_of_so3 _ _ Q).trans_eq ?_
    rw [rotateMap_mul, hQB, ← rotateMap_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let U := orthogonalLinearIsometry A.1 A.2.1
    have hU : rotateMap A.1 g₁ i - rotateMap A.1 (rotateMap R.1 g₂) i =
        U (g₁ i - rotateMap R.1 g₂ i) := by simp [U, map_sub]
    rw [hU, U.norm_map]
  refine le_antisymm (hle Q₁ Q₂ fNext fCurr) ?_
  have hrev := hle (so3Transpose Q₁) (so3Transpose Q₂) (rotateMap Q₁.1 fNext) (rotateMap Q₂.1 fCurr)
  rwa [rotateMap_transpose_cancel, rotateMap_transpose_cancel] at hrev
/-- Symmetry of `procrustesError` in its two arguments. -/
theorem procrustesError_symm (fNext fCurr : V → EuclideanSpace ℝ (Fin 3)) :
    procrustesError fNext fCurr = procrustesError fCurr fNext := by
  have hle : ∀ g₁ g₂ : V → EuclideanSpace ℝ (Fin 3),
      procrustesError g₂ g₁ ≤ procrustesError g₁ g₂ := fun g₁ g₂ ↦ by
    obtain ⟨R, hR⟩ := exists_eq_procrustesError g₁ g₂
    rw [← procrustesError_rotateMap R 1 g₂ g₁, rotateMap_so3_one, hR]
    exact (procrustesError_le_dist_sq _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ congrArg (· ^ 2) (norm_sub_rev _ _))
  exact le_antisymm (hle fCurr fNext) (hle fNext fCurr)
/-- Integer multiples of $2\pi$ added to $(\theta, \phi)$ give zero `procrustesError`. -/
theorem procrustesError_sphCoordMap_add_two_pi (θ φ : V → ℝ) (k m : V → ℤ) :
    procrustesError (sphCoordMap (fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi))
        (fun i ↦ φ i + (m i : ℝ) * (2 * Real.pi))) (sphCoordMap θ φ) = 0 := by
  rw [procrustesError_eq_zero_iff]; refine ⟨1, funext fun i ↦ ?_⟩
  rw [rotateMap_so3_one, sphCoordMap_apply, sphCoordMap_apply]
  ext c; fin_cases c <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
/-- A uniform azimuthal shift $\theta_i \mapsto \theta_i + c$ produces zero `procrustesError`. -/
theorem procrustesError_sphCoordMap_add_const_theta (θ φ : V → ℝ) (c : ℝ) :
    procrustesError (sphCoordMap (fun i ↦ θ i + c) φ) (sphCoordMap θ φ) = 0 :=
  (procrustesError_eq_zero_iff _ _).mpr ⟨rotZSO3 c, sphCoordMap_add_const_theta θ φ c⟩
end ProcrustesError

/-! ### Intrinsic Triangle and Face Beltrami Distortion -/

section BeltramiDistortion
/-- Intrinsic Beltrami distortion norm $\sqrt{(E_D - A) / (E_D + A)}$ of a triangle map. -/
noncomputable def triBeltramiNorm (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((triDirichletEnergy v_i v_j v_k f_i f_j f_k - triArea f_i f_j f_k) /
    (triDirichletEnergy v_i v_j v_k f_i f_j f_k + triArea f_i f_j f_k))
/-- Definitional unfolding of `triBeltramiNorm`. -/
theorem triBeltramiNorm_def (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) :
    triBeltramiNorm v_i v_j v_k f_i f_j f_k =
      Real.sqrt ((triDirichletEnergy v_i v_j v_k f_i f_j f_k - triArea f_i f_j f_k) /
        (triDirichletEnergy v_i v_j v_k f_i f_j f_k + triArea f_i f_j f_k)) := by rfl
/-- Transposition invariance of `triBeltramiNorm` in the first two vertices. -/
theorem triBeltramiNorm_swap_left (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) :
    triBeltramiNorm v_j v_i v_k f_j f_i f_k = triBeltramiNorm v_i v_j v_k f_i f_j f_k := by
  have hd : triDirichletEnergy v_j v_i v_k f_j f_i f_k =
      triDirichletEnergy v_i v_j v_k f_i f_j f_k := by
    simp only [triDirichletEnergy_def, triCotOpp_swap, norm_sub_rev]; ring
  simp only [triBeltramiNorm_def, hd, triArea_swap_left]
/-- Cyclic $3$-permutation invariance of `triBeltramiNorm`. -/
theorem triBeltramiNorm_cycle (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) :
    triBeltramiNorm v_j v_k v_i f_j f_k f_i = triBeltramiNorm v_i v_j v_k f_i f_j f_k := by
  have hd : triDirichletEnergy v_j v_k v_i f_j f_k f_i =
      triDirichletEnergy v_i v_j v_k f_i f_j f_k := by simp only [triDirichletEnergy_def]; ring
  simp only [triBeltramiNorm_def, hd, triArea_cycle]
/-- Transposition invariance of `triBeltramiNorm` in the last two vertices. -/
theorem triBeltramiNorm_swap_right (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) :
    triBeltramiNorm v_i v_k v_j f_i f_k f_j = triBeltramiNorm v_i v_j v_k f_i f_j f_k := by
  rw [← triBeltramiNorm_swap_left v_i v_k v_j f_i f_k f_j, ← triBeltramiNorm_cycle,
    triBeltramiNorm_cycle]
/-- Full $S_3$ permutation invariance of `triBeltramiNorm`. -/
theorem triBeltramiNorm_perm (v_f f_f : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (σ : Equiv.Perm (Fin 3)) :
    triBeltramiNorm (v_f (σ 0)) (v_f (σ 1)) (v_f (σ 2)) (f_f (σ 0)) (f_f (σ 1)) (f_f (σ 2)) =
      triBeltramiNorm (v_f 0) (v_f 1) (v_f 2) (f_f 0) (f_f 1) (f_f 2) :=
  DiscreteConformal.face_symmetric_eq (f := Finset.univ)
    (fun a b c : Fin 3 ↦ triBeltramiNorm (v_f a) (v_f b) (v_f c) (f_f a) (f_f b) (f_f c))
    (fun _ _ _ ↦ (triBeltramiNorm_swap_left _ _ _ _ _ _).symm)
    (fun _ _ _ ↦ (triBeltramiNorm_swap_right _ _ _ _ _ _).symm)
    σ.toEmbedding (Function.Embedding.refl (Fin 3)) (by ext; simp) (by ext; simp)
/-- `triBeltramiNorm` is unconditionally non-negative. -/
theorem triBeltramiNorm_nonneg (v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ triBeltramiNorm v_i v_j v_k f_i f_j f_k := Real.sqrt_nonneg _
/-- For non-degenerate source and target triangles, `triBeltramiNorm` is strictly less than `1`. -/
theorem triBeltramiNorm_lt_one {v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateTri v_i v_j v_k) (hf : IsNonDegenerateTri f_i f_j f_k) :
    triBeltramiNorm v_i v_j v_k f_i f_j f_k < 1 := by
  have hle := triArea_le_triDirichletEnergy hv f_i f_j f_k; have hAf : 0 < triArea f_i f_j f_k := hf
  have hden : 0 < triDirichletEnergy v_i v_j v_k f_i f_j f_k + triArea f_i f_j f_k := by linarith
  rw [triBeltramiNorm_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) hden.le) ((div_lt_one hden).mpr (by linarith))
/-- For non-degenerate triangles, `triBeltramiNorm = 0` iff all corner cotangents coincide. -/
theorem triBeltramiNorm_eq_zero_iff {v_i v_j v_k f_i f_j f_k : EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateTri v_i v_j v_k) (hf : IsNonDegenerateTri f_i f_j f_k) :
    triBeltramiNorm v_i v_j v_k f_i f_j f_k = 0 ↔
      triCotOpp f_j f_k f_i = triCotOpp v_j v_k v_i ∧
        triCotOpp f_k f_i f_j = triCotOpp v_k v_i v_j ∧
        triCotOpp f_i f_j f_k = triCotOpp v_i v_j v_k := by
  have hle := triArea_le_triDirichletEnergy hv f_i f_j f_k
  have hden : 0 < triDirichletEnergy v_i v_j v_k f_i f_j f_k + triArea f_i f_j f_k := by
    linarith [show 0 < triArea f_i f_j f_k from hf]
  rw [triBeltramiNorm_def, Real.sqrt_eq_zero (div_nonneg (by linarith) hden.le),
    div_eq_zero_iff, or_iff_left hden.ne', sub_eq_zero, eq_comm,
    triArea_eq_triDirichletEnergy_iff_cot hv hf]
/-- Horizontal isometric embedding $z \mapsto (\mathrm{Re}\, z, \mathrm{Im}\, z, 0)$ of `ℂ`. -/
noncomputable def planarEmbed (z : ℂ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![z.re, z.im, 0]
/-- Definitional unfolding of `planarEmbed`. -/
theorem planarEmbed_def (z : ℂ) : planarEmbed z = WithLp.toLp 2 ![z.re, z.im, 0] := by rfl
private lemma planarEmbed_sub (z w : ℂ) : planarEmbed z - planarEmbed w = planarEmbed (z - w) := by
  ext c; fin_cases c <;> simp [planarEmbed]
private lemma norm_euclideanCross_planarEmbed (z w : ℂ) :
    ‖EuclideanGeometry.euclideanCross (planarEmbed z) (planarEmbed w)‖ =
      |z.re * w.im - z.im * w.re| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, sq_abs]
  simp [EuclideanGeometry.euclideanCross_apply, cross_apply, planarEmbed]

/-- Planar complex dilatation bridge: for $L(z) = a z + b \bar{z}$ ($\|b\| < \|a\|$),
`triBeltramiNorm` on any non-degenerate planar triangle equals $\|b / a\|$. -/
theorem triBeltramiNorm_planar_complex_dilatation {a b z₁ z₂ z₃ : ℂ} (hab : ‖b‖ < ‖a‖)
    (hnd : IsNonDegenerateTri (planarEmbed z₁) (planarEmbed z₂) (planarEmbed z₃)) :
    triBeltramiNorm (planarEmbed z₁) (planarEmbed z₂) (planarEmbed z₃)
        (planarEmbed (a * z₁ + b * star z₁)) (planarEmbed (a * z₂ + b * star z₂))
        (planarEmbed (a * z₃ + b * star z₃)) = ‖b / a‖ := by
  set p₁ := planarEmbed z₁; set p₂ := planarEmbed z₂; set p₃ := planarEmbed z₃
  let L : ℂ → ℂ := fun z ↦ a * z + b * star z
  set q₁ := planarEmbed (L z₁); set q₂ := planarEmbed (L z₂); set q₃ := planarEmbed (L z₃)
  let u : ℂ := z₂ - z₃; let v : ℂ := z₃ - z₁
  have hL_sub : ∀ w₁ w₂ : ℂ, L w₁ - L w₂ = L (w₁ - w₂) := fun _ _ ↦ by dsimp [L]; rw [map_sub]; ring
  have hc_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have ha_sq := hc_sq a; have hb_sq := hc_sq b
  have hab_sq : 0 < ‖a‖ ^ 2 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg b) hab
  have hAv_pos : 0 < triArea p₁ p₂ p₃ := hnd
  have hAv_cross : 2 * triArea p₁ p₂ p₃ = |u.re * v.im - u.im * v.re| := by
    rw [← triArea_cycle p₁ p₂ p₃, triArea_eq_norm_cross, planarEmbed_sub, planarEmbed_sub,
      norm_euclideanCross_planarEmbed]; ring
  have hAf_eq : triArea q₁ q₂ q₃ = (‖a‖ ^ 2 - ‖b‖ ^ 2) * triArea p₁ p₂ p₃ := by
    have hq_cross : 2 * triArea q₁ q₂ q₃ = |(L u).re * (L v).im - (L u).im * (L v).re| := by
      rw [← triArea_cycle q₁ q₂ q₃, triArea_eq_norm_cross, planarEmbed_sub, planarEmbed_sub,
        hL_sub, hL_sub, norm_euclideanCross_planarEmbed]; ring
    have hdet : (L u).re * (L v).im - (L u).im * (L v).re =
        (‖a‖ ^ 2 - ‖b‖ ^ 2) * (u.re * v.im - u.im * v.re) := by
      rw [ha_sq, hb_sq]; simp only [L, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    linarith [show 2 * triArea q₁ q₂ q₃ = (‖a‖ ^ 2 - ‖b‖ ^ 2) * (2 * triArea p₁ p₂ p₃) by
      rw [hq_cross, hdet, abs_mul, abs_of_pos hab_sq, ← hAv_cross]]
  have hED_eq : triDirichletEnergy p₁ p₂ p₃ q₁ q₂ q₃ =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * triArea p₁ p₂ p₃ := by
    have h8 : 8 * triArea p₁ p₂ p₃ * triDirichletEnergy p₁ p₂ p₃ q₁ q₂ q₃ =
        2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * (2 * triArea p₁ p₂ p₃) ^ 2 := by
      rw [triDirichletEnergy_def, triCotOpp_def, triCotOpp_def, triCotOpp_def,
        triArea_cycle p₁ p₂ p₃, (triArea_cycle p₃ p₁ p₂).symm]
      have hnsq : ∀ w : ℂ, ‖planarEmbed w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [planarEmbed]
      have hinn : ∀ w₁ w₂ : ℂ, ⟪planarEmbed w₁, planarEmbed w₂⟫_ℝ =
          w₁.re * w₂.re + w₁.im * w₂.im := fun w₁ w₂ ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [planarEmbed, mul_comm]
      have hp12 : p₁ - p₂ = planarEmbed (-(u + v)) := by
        rw [planarEmbed_sub]; congr 1; dsimp [u, v]; ring
      have hq12 : q₁ - q₂ = planarEmbed (L (-(u + v))) := by
        rw [planarEmbed_sub, hL_sub]; congr 2; dsimp [u, v]; ring
      have hAv_sq : triArea p₁ p₂ p₃ ^ 2 = (u.re * v.im - u.im * v.re) ^ 2 / 4 := by
        have h := congrArg (· ^ 2) hAv_cross; rw [sq_abs] at h; linarith
      field_simp [hAv_pos.ne']
      rw [hAv_sq, ha_sq, hb_sq, hp12, planarEmbed_sub z₂ z₃, planarEmbed_sub z₃ z₁,
        hq12, planarEmbed_sub (L z₂) (L z₃), planarEmbed_sub (L z₃) (L z₁), hL_sub z₂ z₃,
        hL_sub z₃ z₁, hinn, hinn, hinn, hnsq, hnsq, hnsq]
      simp only [L, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    nlinarith [hAv_pos]
  rw [triBeltramiNorm_def, hED_eq, hAf_eq]
  have hquot : ((‖a‖ ^ 2 + ‖b‖ ^ 2) * triArea p₁ p₂ p₃ - (‖a‖ ^ 2 - ‖b‖ ^ 2) * triArea p₁ p₂ p₃) /
      ((‖a‖ ^ 2 + ‖b‖ ^ 2) * triArea p₁ p₂ p₃ + (‖a‖ ^ 2 - ‖b‖ ^ 2) * triArea p₁ p₂ p₃) =
      ‖b / a‖ ^ 2 := by rw [norm_div, div_pow]; field_simp [hAv_pos.ne', ha_pos.ne']; ring
  rw [hquot, Real.sqrt_sq (norm_nonneg _)]
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Intrinsic Beltrami distortion norm on face `F` of `T` (and `0` if `F ∉ T.faces`). -/
noncomputable def faceBeltramiNorm (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (F : Finset V) : ℝ :=
  if hF : F ∈ T.faces then let g := DiscreteConformal.faceVerts F (T.face_card F hF)
    triBeltramiNorm (v (g 0)) (v (g 1)) (v (g 2)) (f (g 0)) (f (g 1)) (f (g 2)) else 0
/-- Definitional unfolding of `faceBeltramiNorm`. -/
theorem faceBeltramiNorm_def (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (F : Finset V) : faceBeltramiNorm T v f F =
      if hF : F ∈ T.faces then let g := DiscreteConformal.faceVerts F (T.face_card F hF)
        triBeltramiNorm (v (g 0)) (v (g 1)) (v (g 2)) (f (g 0)) (f (g 1)) (f (g 2)) else 0 := by rfl
/-- Evaluation of `faceBeltramiNorm` on a face `F ∈ T.faces`. -/
theorem faceBeltramiNorm_of_mem (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) {F : Finset V} (hF : F ∈ T.faces) :
    faceBeltramiNorm T v f F = let g := DiscreteConformal.faceVerts F (T.face_card F hF)
      triBeltramiNorm (v (g 0)) (v (g 1)) (v (g 2)) (f (g 0)) (f (g 1)) (f (g 2)) := by
  simp only [faceBeltramiNorm_def, hF, ↓reduceDIte]
/-- `faceBeltramiNorm` vanishes outside `T.faces`. -/
@[simp, grind =] theorem faceBeltramiNorm_of_notMem (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) {F : Finset V} (hF : F ∉ T.faces) :
    faceBeltramiNorm T v f F = 0 := by simp only [faceBeltramiNorm_def, hF, ↓reduceDIte]
/-- Evaluation of `faceBeltramiNorm` on an unordered triple face `{i, j, k} ∈ T.faces`. -/
theorem faceBeltramiNorm_triple (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hF : ({i, j, k} : Finset V) ∈ T.faces) :
    faceBeltramiNorm T v f {i, j, k} = triBeltramiNorm (v i) (v j) (v k) (f i) (f j) (f k) := by
  rw [faceBeltramiNorm_of_mem T v f hF]
  let g : Fin 3 ↪ V := ⟨![i, j, k], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hg : Finset.univ.image g = {i, j, k} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false]; tauto
  exact DiscreteConformal.face_symmetric_eq
    (fun a b c ↦ triBeltramiNorm (v a) (v b) (v c) (f a) (f b) (f c))
    (fun _ _ _ ↦ (triBeltramiNorm_swap_left _ _ _ _ _ _).symm)
    (fun _ _ _ ↦ (triBeltramiNorm_swap_right _ _ _ _ _ _).symm)
    (DiscreteConformal.faceVerts {i, j, k} (T.face_card {i, j, k} hF)) g
    (DiscreteConformal.image_faceVerts {i, j, k} (T.face_card {i, j, k} hF)) hg
omit [Fintype V] in
private lemma face_eq_triple_of_distinct {F : Finset V} (hcard : F.card = 3) {i j k : V}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hi : i ∈ F) (hj : j ∈ F) (hk : k ∈ F) :
    F = {i, j, k} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · rcases Finset.mem_insert.mp hx with rfl | hx; · exact hi
    · rcases Finset.mem_insert.mp hx with rfl | hx; · exact hj
      · exact Finset.mem_singleton.mp hx ▸ hk
  · rw [hcard, Finset.card_insert_of_notMem (by simp [hij, hki.symm]), Finset.card_pair hkj.symm]
omit [DecidableEq V] in
private lemma sum_univ_eq_sum_of_support (s : Finset V) (φ : V → ℝ)
    (h0 : ∀ x : V, x ∉ s → φ x = 0) : (∑ x : V, φ x) = ∑ x ∈ s, φ x := by
  classical exact (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ h0 x hx).symm
/-- Face-by-face decomposition of `discreteConformalEnergy` over `F ∈ T.faces`. -/
theorem discreteConformalEnergy_eq_sum_faces (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    discreteConformalEnergy T v f = ∑ F ∈ T.faces.attach,
      (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
       triDirichletEnergy (v (g 0)) (v (g 1)) (v (g 2)) (f (g 0)) (f (g 1)) (f (g 2)) -
         faceArea T f F.1 F.2) := by
  let ψ : V → V → V → ℝ := fun i j k ↦ triCotOpp (v i) (v j) (v k) * ‖f i - f j‖ ^ 2
  have hψ : ∀ i j k : V, ψ i j k = ψ j i k := fun i j k ↦ by
    dsimp [ψ]; rw [triCotOpp_swap, norm_sub_rev]
  have hface_double : ∀ F (hF : F ∈ T.faces),
      (let g := DiscreteConformal.faceVerts F (T.face_card F hF)
       2 * (ψ (g 0) (g 1) (g 2) + ψ (g 1) (g 2) (g 0) + ψ (g 2) (g 0) (g 1))) =
      ∑ i : V, ∑ j : V, ∑ k : V,
        if i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ F = {i, j, k} then ψ i j k else 0 := by
    intro F hF; dsimp only; have hcard := T.face_card F hF
    have hrest : (∑ i : V, ∑ j : V, ∑ k : V,
          if i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ F = {i, j, k} then ψ i j k else 0) =
        ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ F, if i ≠ j ∧ k ≠ i ∧ k ≠ j then ψ i j k else 0 := by
      rw [sum_univ_eq_sum_of_support F _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr
          fun (h : i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ F = {i, j, k}) ↦ False.elim (hi (h.2.2.2 ▸ by simp))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [sum_univ_eq_sum_of_support F _ fun j hj ↦ Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_iff.mpr
          fun (h : i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ F = {i, j, k}) ↦ False.elim (hj (h.2.2.2 ▸ by simp))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sum_univ_eq_sum_of_support F _ fun k hk ↦ ite_eq_right_iff.mpr
        fun (h : i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ F = {i, j, k}) ↦ False.elim (hk (h.2.2.2 ▸ by simp))]
      exact Finset.sum_congr rfl fun k hk ↦ if_congr ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
        fun h ↦ ⟨h.1, h.2.1, h.2.2, face_eq_triple_of_distinct hcard h.1 h.2.1 h.2.2 hi hj hk⟩⟩
        rfl rfl
    rw [hrest, ← DiscreteConformal.sum_faceVerts_eq F hcard]
    simp_rw [← DiscreteConformal.sum_faceVerts_eq F hcard,
      (DiscreteConformal.faceVerts F hcard).injective.ne_iff, Fin.sum_univ_three]
    set g := DiscreteConformal.faceVerts F hcard
    simp only [Fin.isValue, ne_self_iff_false, false_and, and_false, ↓reduceIte]
    iterate 6 rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    rw [hψ (g 1) (g 0) (g 2), hψ (g 0) (g 2) (g 1), hψ (g 2) (g 1) (g 0)]; ring
  have hedge_sum : (∑ F ∈ T.faces.attach,
        (let g := DiscreteConformal.faceVerts F.1 (T.face_card F.1 F.2)
         2 * (ψ (g 0) (g 1) (g 2) + ψ (g 1) (g 2) (g 0) + ψ (g 2) (g 0) (g 1)))) =
      ∑ i : V, ∑ j : V, 2 * cotWeight T v i j * ‖f i - f j‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun F _ ↦ hface_double F.1 F.2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    have hinner_k : ∀ k : V,
        (∑ F ∈ T.faces.attach, if i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ F.1 = {i, j, k} then ψ i j k else 0) =
        if s(i, j) ∈ T.edges ∧ k ∈ T.oppositeVerts i j then ψ i j k else 0 := fun k ↦ by
      rw [Finset.sum_attach T.faces
        (fun F ↦ if i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ F = {i, j, k} then ψ i j k else 0)]
      by_cases hmem : s(i, j) ∈ T.edges ∧ k ∈ T.oppositeVerts i j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        obtain ⟨he, hk⟩ := hmem; have hij : i ≠ j := T.ne_of_mem_edges he
        rw [DiscreteConformal.TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion] at hk
        obtain ⟨F₀, hF₀_inc, hk_er⟩ := hk
        have hF₀ := (T.mem_incidentFaces_iff s(i, j) F₀).mp hF₀_inc
        have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk_er)
        have hkj := Finset.ne_of_mem_erase hk_er
        have hF₀_eq := face_eq_triple_of_distinct (T.face_card F₀ hF₀.1) hij hki hkj
          (hF₀.2 i (Sym2.mem_mk_left i j)) (hF₀.2 j (Sym2.mem_mk_right i j))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk_er))
        rw [← Finset.add_sum_erase _ _ (hF₀_eq ▸ hF₀.1),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hij, hki, hkj, rfl⟩ h,
          Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr
            fun h ↦ absurd h.2.2.2 (Finset.ne_of_mem_erase hx), add_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
        refine Finset.sum_eq_zero fun F hF ↦ ite_eq_right_iff.mpr fun ⟨hij, hki, hkj, hFeq⟩ ↦
          False.elim <| hmem ⟨T.edge_mem_of_face F hF i (hFeq ▸ by simp) j (hFeq ▸ by simp) hij, ?_⟩
        rw [DiscreteConformal.TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion]
        exact ⟨F, (T.mem_incidentFaces_iff s(i, j) F).mpr ⟨hF, fun u hu ↦ by
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp [hFeq]⟩,
          Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hFeq ▸ by simp⟩⟩⟩
    simp_rw [hinner_k, cotWeight_def]
    by_cases he : s(i, j) ∈ T.edges
    · simp only [he, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [ψ]; ring
    · simp [he]
  rw [discreteConformalEnergy_def, discreteDirichletEnergy_def, sum_cotLaplacian_inner,
    surfaceArea_def, Finset.sum_sub_distrib]; congr 1
  have hdir : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, cotWeight T v i j * ‖f i - f j‖ ^ 2) =
      (1 / 8 : ℝ) * ∑ i : V, ∑ j : V, 2 * cotWeight T v i j * ‖f i - f j‖ ^ 2 := by
    simp_rw [mul_assoc (2 : ℝ), ← Finset.mul_sum]; ring
  rw [hdir, ← hedge_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun F _ ↦ by dsimp only [ψ]; rw [triDirichletEnergy_def]; ring
/-- Surface conformal equivalence: vertex-averaged Beltrami norms vanish iff conformal energy is
zero. -/
theorem forall_vertexAvgBeltramiNorm_eq_zero_iff_discreteConformalEnergy
    (T : DiscreteConformal.TriangulatedSurface V) {v f : V → EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateEmbedding T v) (hf : IsNonDegenerateEmbedding T f) :
    (∀ i : V, vertexAvgBeltramiNorm T (fun F ↦ (faceBeltramiNorm T v f F : ℂ)) i = 0) ↔
      discreteConformalEnergy T v f = 0 := by
  simp_rw [vertexAvgBeltramiNorm_eq_zero_iff, Complex.ofReal_eq_zero]
  have hfaces : (∀ i : V, ∀ F ∈ T.facesAt i, faceBeltramiNorm T v f F = 0) ↔
      ∀ F ∈ T.faces, faceBeltramiNorm T v f F = 0 :=
    ⟨fun h F hF ↦ let ⟨i, hi⟩ := Finset.card_pos.mp (by rw [T.face_card F hF]; decide)
      h i F ((T.mem_facesAt_iff i F).mpr ⟨hF, hi⟩),
     fun h i F hm ↦ h F ((T.mem_facesAt_iff i F).mp hm).1⟩
  rw [hfaces, discreteConformalEnergy_eq_sum_faces,
    Finset.sum_eq_zero_iff_of_nonneg fun F _ ↦
      sub_nonneg.mpr (triArea_le_triDirichletEnergy (hv F.1 F.2) _ _ _)]
  refine ⟨fun h F _ ↦ ?_, fun h F hF ↦ ?_⟩
  · have hF0 := h F.1 F.2; rw [faceBeltramiNorm_of_mem T v f F.2] at hF0; dsimp only at hF0 ⊢
    rw [faceArea_def, (triArea_eq_triDirichletEnergy_iff_cot (hv F.1 F.2) (hf F.1 F.2)).mpr
      ((triBeltramiNorm_eq_zero_iff (hv F.1 F.2) (hf F.1 F.2)).mp hF0), sub_self]
  · have hsub := h ⟨F, hF⟩ (Finset.mem_attach _ _); dsimp only at hsub; rw [faceArea_def] at hsub
    rw [faceBeltramiNorm_of_mem T v f hF]; dsimp only
    rw [triBeltramiNorm_eq_zero_iff (hv F hF) (hf F hF),
      ← triArea_eq_triDirichletEnergy_iff_cot (hv F hF) (hf F hF)]; linarith
end BeltramiDistortion

end Papers.arxiv_2311_18474
