module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2306_07614.Algorithm
public import Papers.arxiv_2306_07614.BregmanGenerators

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Quadratic Fractional Programming and Pseudoconvex Splitting

This module formalizes the quadratic fractional programming model, domain-guarded splitting,
subproblem well-posedness and `Algorithm 3.1` bridges, and pseudoconvexity/pseudomonotonicity
analysis of Section 4.3 (lines 1039–1133) of Chenzheng Guo and Jing Zhao,
*"Two-step inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
nonsmooth problems"*, `arXiv:2306.07614v1`, under standard Lean axioms (five-dimensional Problem 1
and splitting counterexamples reside in `QuadraticFractionalProblem1.lean`):

- `Papers.arxiv_2306_07614.qfpHalfspace`, `Papers.arxiv_2306_07614.quadFracObj`,
  `Papers.arxiv_2306_07614.qfpRegX`, `Papers.arxiv_2306_07614.qfpCoupling`,
  `Papers.arxiv_2306_07614.qfpSplitObj`, `Papers.arxiv_2306_07614.isMinOn_qfpSplitObj_iff`,
  `Papers.arxiv_2306_07614.isProperPotential_qfpRegX`,
  `Papers.arxiv_2306_07614.lowerSemicontinuous_qfpRegX`,
  `Papers.arxiv_2306_07614.isCoercive_twoBlockObj_qfp`.
- `Papers.arxiv_2306_07614.qfpXSubObj`, `Papers.arxiv_2306_07614.qfpYSubObj`,
  `Papers.arxiv_2306_07614.IsQfpXSubproblemSol`, `Papers.arxiv_2306_07614.IsQfpYSubproblemSol`,
  `Papers.arxiv_2306_07614.exists_isQfpXSubproblemSol`,
  `Papers.arxiv_2306_07614.existsUnique_isQfpXSubproblemSol_of_convex`,
  `Papers.arxiv_2306_07614.existsUnique_isQfpYSubproblemSol`,
  `Papers.arxiv_2306_07614.isMinOn_tiBPALMXSubObj_qfp_iff`,
  `Papers.arxiv_2306_07614.isMinOn_tiBPALMYSubObj_qfp_iff`.
- `Papers.arxiv_2306_07614.IsPseudoconvexOn`,
  `Papers.arxiv_2306_07614.IsPseudoconvexOn.isPseudoMonotoneOperatorOn_gradient`,
  `Papers.arxiv_2306_07614.hasGradientAt_quadFracObj`,
  `Papers.arxiv_2306_07614.isPseudoconvexOn_quadFracObj`,
  `Papers.arxiv_2306_07614.not_isPseudoconvexOn_quadFracObj_neg_one`.
-/

public section

namespace Papers.arxiv_2306_07614

open Filter InnerProductSpace Matrix Set
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

/-- Open halfspace `E = {x ∈ ℝ^m | 0 < ⟪b, x⟫ + d}` of positive fractional denominator. -/
@[nolint defsWithUnderscore]
def qfpHalfspace {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) (d : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := {x | 0 < ⟪b, x⟫_ℝ + d}

/-- Definitional unfolding of `qfpHalfspace`. -/
theorem qfpHalfspace_def {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) (d : ℝ) :
    qfpHalfspace b d = {x : EuclideanSpace ℝ (Fin m) | 0 < ⟪b, x⟫_ℝ + d} := by rfl

@[simp, grind =] theorem mem_qfpHalfspace_iff {m : ℕ} {b : EuclideanSpace ℝ (Fin m)} {d : ℝ}
    {x : EuclideanSpace ℝ (Fin m)} : x ∈ qfpHalfspace b d ↔ 0 < ⟪b, x⟫_ℝ + d := by rfl

/-- `qfpHalfspace b d` is open. -/
theorem isOpen_qfpHalfspace {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) (d : ℝ) :
    IsOpen (qfpHalfspace b d) :=
  isOpen_lt continuous_const ((continuous_const.inner continuous_id).add continuous_const)

/-- `qfpHalfspace b d` is convex. -/
theorem convex_qfpHalfspace {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) (d : ℝ) :
    Convex ℝ (qfpHalfspace b d) := by
  intro x hx y hy α β hα hβ hαβ
  rw [mem_qfpHalfspace_iff] at hx hy ⊢
  have hd : ⟪b, α • x + β • y⟫_ℝ + d = α * (⟪b, x⟫_ℝ + d) + β * (⟪b, y⟫_ℝ + d) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination d * hαβ.symm
  rw [hd]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [zero_add] at hαβ; subst hαβ; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos hx) (mul_nonneg hβ hy.le)

/-- `qfpBox m = [1, 3]^m` is compact. -/
theorem isCompact_qfpBox (m : ℕ) : IsCompact (qfpBox m) := by
  have heq : qfpBox m = (WithLp.equiv 2 (Fin m → ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (1 : ℝ) 3) := by
    ext x; simp [qfpBox_def, forall_and, Pi.le_def]
  rw [heq]
  exact (PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- `qfpBox m = [1, 3]^m` is closed. -/
theorem isClosed_qfpBox (m : ℕ) : IsClosed (qfpBox m) := (isCompact_qfpBox m).isClosed

/-- `qfpBox m = [1, 3]^m` is nonempty. -/
theorem nonempty_qfpBox (m : ℕ) : (qfpBox m).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ 2), mem_qfpBox_iff.2 fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- `VariationalAnalysis.charIndicator (qfpBox m)` is proper and lower semicontinuous. -/
theorem isProperPotential_and_lsc_charIndicator_qfpBox (m : ℕ) :
    VariationalAnalysis.IsProperPotential
        (VariationalAnalysis.charIndicator (qfpBox m) : EuclideanSpace ℝ (Fin m) → EReal) ∧
      LowerSemicontinuous
        (VariationalAnalysis.charIndicator (qfpBox m) : EuclideanSpace ℝ (Fin m) → EReal) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_qfpBox m
  exact ⟨VariationalAnalysis.isProperPotential_iff.2
      ⟨fun z ↦ VariationalAnalysis.charIndicator_ne_bot _ z, x₀,
        by rw [VariationalAnalysis.charIndicator_of_mem hx₀]; exact EReal.coe_ne_top 0⟩,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (isClosed_qfpBox m)⟩

/-- Quadratic fractional objective `f(x) = (xᵀ M x + aᵀ x + c) / (bᵀ x + d)`. -/
@[nolint defsWithUnderscore]
noncomputable def quadFracObj {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (⟪x, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ + ⟪a, x⟫_ℝ + c) / (⟪b, x⟫_ℝ + d)

/-- Definitional unfolding of `quadFracObj`. -/
theorem quadFracObj_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    quadFracObj M a b c d x =
      (⟪x, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ + ⟪a, x⟫_ℝ + c) / (⟪b, x⟫_ℝ + d) := by rfl

@[simp, grind =] theorem quadFracObj_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) : quadFracObj M a b c d 0 = c / d := by
  simp [quadFracObj_def]

/-- `quadFracObj M a b c d` is continuous on the open halfspace `qfpHalfspace b d`. -/
theorem continuousOn_quadFracObj {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) :
    ContinuousOn (quadFracObj M a b c d) (qfpHalfspace b d) := by
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r u ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hnum : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
      ⟪x, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ + ⟪a, x⟫_ℝ + c) :=
    ((continuous_id.inner (LinearMap.toContinuousLinearMap T).continuous).add
      (continuous_const.inner continuous_id)).add continuous_const
  have hden : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪b, x⟫_ℝ + d) :=
    (continuous_const.inner continuous_id).add continuous_const
  exact fun x hx ↦ (hnum.continuousAt.div hden.continuousAt
    (ne_of_gt (mem_qfpHalfspace_iff.1 hx))).continuousWithinAt

/-- Domain-guarded `x`-block objective `ι_{C ∩ E}(x) + f(x)` in `EReal`, returning `⊤` outside
`qfpBox m ∩ qfpHalfspace b d` so `/ 0` and `-∞` blowup outside the feasible domain are excluded. -/
@[nolint defsWithUnderscore]
noncomputable def qfpRegX {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  VariationalAnalysis.charIndicator (qfpBox m ∩ qfpHalfspace b d) x +
    (quadFracObj M a b c d x : EReal)

theorem qfpRegX_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    qfpRegX M a b c d x =
      VariationalAnalysis.charIndicator (qfpBox m ∩ qfpHalfspace b d) x +
        (quadFracObj M a b c d x : EReal) := by rfl

@[simp, grind =] theorem qfpRegX_of_mem {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a b : EuclideanSpace ℝ (Fin m)} {c d : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ qfpBox m ∩ qfpHalfspace b d) :
    qfpRegX M a b c d x = (quadFracObj M a b c d x : EReal) := by
  rw [qfpRegX_def, VariationalAnalysis.charIndicator_of_mem hx, zero_add]

theorem qfpRegX_of_notMem {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a b : EuclideanSpace ℝ (Fin m)} {c d : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∉ qfpBox m ∩ qfpHalfspace b d) : qfpRegX M a b c d x = ⊤ := by
  rw [qfpRegX_def, VariationalAnalysis.charIndicator_of_notMem hx, EReal.top_add_coe]

theorem qfpRegX_ne_bot {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    qfpRegX M a b c d x ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot _ x, EReal.coe_ne_bot _⟩

/-- Whenever `qfpBox m ⊆ qfpHalfspace b d`, `qfpRegX` is proper. -/
theorem isProperPotential_qfpRegX {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) (hsub : qfpBox m ⊆ qfpHalfspace b d) :
    VariationalAnalysis.IsProperPotential (qfpRegX M a b c d) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_qfpBox m
  exact VariationalAnalysis.isProperPotential_iff.2
    ⟨qfpRegX_ne_bot M a b c d, x₀, by rw [qfpRegX_of_mem ⟨hx₀, hsub hx₀⟩]; exact EReal.coe_ne_top _⟩

/-- Whenever `qfpBox m ⊆ qfpHalfspace b d`, `qfpRegX` is lower semicontinuous everywhere. -/
theorem lowerSemicontinuous_qfpRegX {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) (hsub : qfpBox m ⊆ qfpHalfspace b d) :
    LowerSemicontinuous (qfpRegX M a b c d) := by
  intro x y hy
  cases y with
  | bot => exact Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.2 (qfpRegX_ne_bot M a b c d z)
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    by_cases hx : x ∈ qfpBox m
    · have hx_half : x ∈ qfpHalfspace b d := hsub hx
      rw [gt_iff_lt, qfpRegX_of_mem ⟨hx, hx_half⟩, EReal.coe_lt_coe_iff] at hy
      have hcontAt : ContinuousAt (quadFracObj M a b c d) x :=
        (continuousOn_quadFracObj M a b c d).continuousAt
          ((isOpen_qfpHalfspace b d).mem_nhds hx_half)
      filter_upwards [hcontAt.preimage_mem_nhds (Ioi_mem_nhds hy)] with z hz
      by_cases hz_dom : z ∈ qfpBox m ∩ qfpHalfspace b d
      · change (r : EReal) < qfpRegX M a b c d z
        rw [qfpRegX_of_mem hz_dom, EReal.coe_lt_coe_iff]; exact hz
      · change (r : EReal) < qfpRegX M a b c d z
        rw [qfpRegX_of_notMem hz_dom]; exact EReal.coe_lt_top r
    · filter_upwards [(isClosed_qfpBox m).isOpen_compl.mem_nhds hx] with z hz
      change (r : EReal) < qfpRegX M a b c d z
      rw [qfpRegX_of_notMem (fun h ↦ hz h.1)]
      exact EReal.coe_lt_top r

/-- Whenever `qfpBox m ⊆ qfpHalfspace b d`, `qfpRegX` is bounded below by a finite real. -/
theorem exists_real_lowerBound_qfpRegX {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) (hsub : qfpBox m ⊆ qfpHalfspace b d) :
    ∃ mf : ℝ, ∀ x : EuclideanSpace ℝ (Fin m), (mf : EReal) ≤ qfpRegX M a b c d x := by
  obtain ⟨xMin, hxMin, hmin⟩ := (isCompact_qfpBox m).exists_isMinOn (nonempty_qfpBox m)
    ((continuousOn_quadFracObj M a b c d).mono hsub)
  refine ⟨quadFracObj M a b c d xMin, fun x ↦ ?_⟩
  by_cases hx : x ∈ qfpBox m ∩ qfpHalfspace b d
  · rw [qfpRegX_of_mem hx, EReal.coe_le_coe_iff]; exact hmin hx.1
  · rw [qfpRegX_of_notMem hx]; exact le_top

/-- `qfpRegX` is coercive (`⊤` outside the compact box `qfpBox m`). -/
theorem isCoercive_qfpRegX {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) :
    VariationalAnalysis.IsCoercive (qfpRegX M a b c d) := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_qfpBox m).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro K
  refine ⟨max 0 R₀ + 1, fun x hx ↦ ?_⟩
  have hx_not : x ∉ qfpBox m := fun hmem ↦ by
    have hm := Metric.mem_closedBall.1 (hR₀ hmem)
    rw [dist_zero_right] at hm
    linarith [le_max_right 0 R₀]
  rw [qfpRegX_of_notMem (fun h ↦ hx_not h.1)]
  exact le_top

/-- Quadratic-penalty splitting coupling `Q(x, y) = (γ / 2) ‖x - y‖²` on `TwoBlockSpace`. -/
@[nolint defsWithUnderscore]
noncomputable def qfpCoupling {m : ℕ} (γ : ℝ)
    (z : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) : ℝ :=
  (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2

theorem qfpCoupling_def {m : ℕ} (γ : ℝ)
    (z : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) :
    qfpCoupling γ z = (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2 := by rfl

@[simp, grind =] theorem qfpCoupling_mk {m : ℕ} (γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    qfpCoupling γ (twoBlockMk x y) = (γ / 2) * ‖x - y‖ ^ 2 := by
  rw [qfpCoupling_def, twoBlockFst_mk, twoBlockSnd_mk]

private noncomputable def qfpSplitDiffCLM (m : ℕ) :
    TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :
    TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
  ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))).comp e) -
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))).comp e)

private lemma qfpSplitDiffCLM_apply {m : ℕ}
    (z : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) :
    qfpSplitDiffCLM m z = twoBlockFst z - twoBlockSnd z := by
  rw [twoBlockFst_def, twoBlockSnd_def]; rfl

/-- `qfpCoupling γ` is `C^∞`-smooth on `TwoBlockSpace`. -/
theorem contDiff_qfpCoupling {m : ℕ} (γ : ℝ) :
    ContDiff ℝ ∞ (qfpCoupling (m := m) γ) := by
  have hQ : qfpCoupling (m := m) γ = fun z ↦ (γ / 2) * ‖qfpSplitDiffCLM m z‖ ^ 2 := by
    ext z; rw [qfpCoupling_def, qfpSplitDiffCLM_apply]
  rw [hQ]
  exact contDiff_const.mul ((qfpSplitDiffCLM m).contDiff.norm_sq ℝ)

/-- Exact joint Hilbert gradient of `qfpCoupling γ` on `TwoBlockSpace`. -/
theorem hasGradientAt_qfpCoupling {m : ℕ} (γ : ℝ)
    (z : TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) :
    HasGradientAt (qfpCoupling γ)
      (twoBlockMk (γ • (twoBlockFst z - twoBlockSnd z))
        (γ • (twoBlockSnd z - twoBlockFst z))) z := by
  have hQ : qfpCoupling (m := m) γ = fun w ↦ γ * ((1 / 2 : ℝ) * ‖qfpSplitDiffCLM m w‖ ^ 2) := by
    ext w; rw [qfpCoupling_def, qfpSplitDiffCLM_apply]; ring
  rw [hQ, hasGradientAt_iff_hasFDerivAt]
  have hd := ((hasFDerivAt_half_norm_sq (qfpSplitDiffCLM m z)).comp z
    (qfpSplitDiffCLM m).hasFDerivAt).const_mul γ
  refine hd.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
  rw [qfpSplitDiffCLM_apply z, qfpSplitDiffCLM_apply v, ← twoBlockMk_eta v, inner_twoBlockMk,
    twoBlockFst_mk, twoBlockSnd_mk, inner_smul_left, inner_smul_left,
    inner_sub_right (twoBlockFst z - twoBlockSnd z) (twoBlockFst v) (twoBlockSnd v),
    ← neg_sub (twoBlockFst z) (twoBlockSnd z), inner_neg_left]
  simp only [conj_trivial]
  ring

/-- Partial Hilbert gradient of `qfpCoupling γ` in the first block `x`. -/
theorem blockGradX_qfpCoupling {m : ℕ} (γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    blockGradX (qfpCoupling γ) x y = γ • (x - y) := by
  have hg := (hasGradientAt_blockX
    (hasGradientAt_qfpCoupling γ (twoBlockMk x y)).differentiableAt).gradient
  rw [(hasGradientAt_qfpCoupling γ (twoBlockMk x y)).gradient, twoBlockFst_mk,
    twoBlockFst_mk, twoBlockSnd_mk] at hg
  simpa [blockGradX_apply] using hg

/-- Partial Hilbert gradient of `qfpCoupling γ` in the second block `y`. -/
theorem blockGradY_qfpCoupling {m : ℕ} (γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    blockGradY (qfpCoupling γ) x y = γ • (y - x) := by
  have hg := (hasGradientAt_blockY
    (hasGradientAt_qfpCoupling γ (twoBlockMk x y)).differentiableAt).gradient
  rw [(hasGradientAt_qfpCoupling γ (twoBlockMk x y)).gradient, twoBlockSnd_mk,
    twoBlockFst_mk, twoBlockSnd_mk] at hg
  simpa [blockGradY_apply] using hg

/-- Global block-Lipschitz-gradient property (`HasBlockLipschitzGrad`) of `qfpCoupling γ`
for `0 ≤ γ`. -/
theorem hasBlockLipschitzGrad_qfpCoupling {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    HasBlockLipschitzGrad (qfpCoupling (m := m) γ) (fun _ ↦ γ) (fun _ ↦ γ) := by
  refine hasBlockLipschitzGrad_iff.2 ⟨fun y x₁ x₂ ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
  · rw [blockGradX_qfpCoupling, blockGradX_qfpCoupling, ← smul_sub,
      show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel, norm_smul, Real.norm_of_nonneg hγ]
  · rw [blockGradY_qfpCoupling, blockGradY_qfpCoupling, ← smul_sub,
      show (y₁ - x) - (y₂ - x) = y₁ - y₂ by abel, norm_smul, Real.norm_of_nonneg hγ]

/-- Bounded-set Lipschitz continuity of `∇ (qfpCoupling γ)` for `0 < γ`. -/
theorem lipschitz_gradient_qfpCoupling {m : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ∀ s : Set (TwoBlockSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))),
      Bornology.IsBounded s →
        ∃ K > (0 : ℝ), ∀ z₁ ∈ s, ∀ z₂ ∈ s,
          ‖gradient (qfpCoupling γ) z₁ - gradient (qfpCoupling γ) z₂‖ ≤ K * ‖z₁ - z₂‖ :=
  fun _ _ ↦ by
  refine ⟨2 * γ, by positivity, fun z₁ _ z₂ _ ↦ ?_⟩
  rw [(hasGradientAt_qfpCoupling γ z₁).gradient, (hasGradientAt_qfpCoupling γ z₂).gradient,
    twoBlockMk_sub, ← smul_sub, ← smul_sub,
    show (twoBlockFst z₁ - twoBlockSnd z₁) - (twoBlockFst z₂ - twoBlockSnd z₂) =
      (twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂) by abel,
    show (twoBlockSnd z₁ - twoBlockFst z₁) - (twoBlockSnd z₂ - twoBlockFst z₂) =
      -((twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂)) by abel]
  have hsq : ‖twoBlockMk
      (γ • ((twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂)))
      (γ • (-((twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂))))‖ ^ 2 ≤
      (2 * γ * ‖z₁ - z₂‖) ^ 2 := by
    rw [norm_twoBlockMk_sq, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hγ.le]
    have hsub : ‖(twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂)‖ ^ 2 ≤
        2 * ‖z₁ - z₂‖ ^ 2 := by
      have htri : ‖(twoBlockFst z₁ - twoBlockFst z₂) - (twoBlockSnd z₁ - twoBlockSnd z₂)‖ ≤
          ‖twoBlockFst z₁ - twoBlockFst z₂‖ + ‖twoBlockSnd z₁ - twoBlockSnd z₂‖ := norm_sub_le _ _
      have hsq2 : (‖twoBlockFst z₁ - twoBlockFst z₂‖ + ‖twoBlockSnd z₁ - twoBlockSnd z₂‖) ^ 2 ≤
          2 * ‖z₁ - z₂‖ ^ 2 := by
        have hz : ‖z₁ - z₂‖ ^ 2 =
            ‖twoBlockFst z₁ - twoBlockFst z₂‖ ^ 2 + ‖twoBlockSnd z₁ - twoBlockSnd z₂‖ ^ 2 := by
          simpa only [twoBlockFst_sub, twoBlockSnd_sub] using norm_twoBlockSpace_sq (z₁ - z₂)
        nlinarith [sq_nonneg (‖twoBlockFst z₁ - twoBlockFst z₂‖ -
          ‖twoBlockSnd z₁ - twoBlockSnd z₂‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq2
    nlinarith [sq_nonneg γ]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

/-- Domain-guarded quadratic-penalty splitting objective
`ι_{C ∩ E}(x) + f(x) + (γ / 2) ‖x - y‖² + ι_C(y)` in `EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def qfpSplitObj {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) : EReal :=
  qfpRegX M a b c d x + (((γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (qfpBox m) y

/-- Definitional unfolding of `qfpSplitObj`. -/
theorem qfpSplitObj_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    qfpSplitObj M a b c d γ x y =
      qfpRegX M a b c d x + (((γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (qfpBox m) y := by rfl

@[simp, grind =] theorem qfpSplitObj_of_mem {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ qfpBox m ∩ qfpHalfspace b d) (hy : y ∈ qfpBox m) :
    qfpSplitObj M a b c d γ x y =
      ((quadFracObj M a b c d x + (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  rw [qfpSplitObj_def, qfpRegX_of_mem hx, VariationalAnalysis.charIndicator_of_mem hy, add_zero,
    ← EReal.coe_add]

/-- Outside `qfpBox m ∩ qfpHalfspace b d` in `x`, `qfpSplitObj` evaluates to `⊤`. -/
theorem qfpSplitObj_of_notMem_left {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∉ qfpBox m ∩ qfpHalfspace b d) (y : EuclideanSpace ℝ (Fin m)) :
    qfpSplitObj M a b c d γ x y = ⊤ := by
  rw [qfpSplitObj_def, qfpRegX_of_notMem hx, EReal.top_add_coe,
    EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ y)]

/-- Outside `qfpBox m` in `y`, `qfpSplitObj` evaluates to `⊤`. -/
theorem qfpSplitObj_of_notMem_right {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) (x : EuclideanSpace ℝ (Fin m))
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∉ qfpBox m) :
    qfpSplitObj M a b c d γ x y = ⊤ := by
  rw [qfpSplitObj_def, VariationalAnalysis.charIndicator_of_notMem hy,
    EReal.add_top_of_ne_bot
      (EReal.add_ne_bot_iff.2 ⟨qfpRegX_ne_bot M a b c d x, EReal.coe_ne_bot _⟩)]

/-- On the diagonal `y = x ∈ qfpBox m ∩ qfpHalfspace b d`, `qfpSplitObj` equals `quadFracObj`. -/
theorem qfpSplitObj_diag_of_mem {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ qfpBox m) (hx_half : x ∈ qfpHalfspace b d) :
    qfpSplitObj M a b c d γ x x = (quadFracObj M a b c d x : EReal) := by
  simp [qfpSplitObj_of_mem, hx, hx_half]

/-- `twoBlockObj` on `TwoBlockSpace` matches `qfpSplitObj`. -/
theorem twoBlockObj_qfpSplitObj {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    twoBlockObj (qfpRegX M a b c d) (qfpCoupling γ)
        (VariationalAnalysis.charIndicator (qfpBox m)) (twoBlockMk x y) =
      qfpSplitObj M a b c d γ x y := by
  rw [twoBlockObj_mk, qfpCoupling_mk, qfpSplitObj_def]

/-- Coercivity of the joint two-block QFP objective
`twoBlockObj (qfpRegX ...) (qfpCoupling γ) ι_C`. -/
theorem isCoercive_twoBlockObj_qfp {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) :
    VariationalAnalysis.IsCoercive (twoBlockObj (qfpRegX M a b c d) (qfpCoupling γ)
      (VariationalAnalysis.charIndicator (qfpBox m))) := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_qfpBox m).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro K
  refine ⟨2 * max 0 R₀ + 1, fun z hz ↦ ?_⟩
  have hnorm_ge : max 0 R₀ < ‖twoBlockFst z‖ ∨ max 0 R₀ < ‖twoBlockSnd z‖ := by
    by_contra hnot; push Not at hnot
    have hsq := norm_twoBlockSpace_sq z
    have hz2 : ‖z‖ ^ 2 ≤ 2 * (max 0 R₀) ^ 2 := by
      nlinarith [hnot.1, hnot.2, norm_nonneg (twoBlockFst z), norm_nonneg (twoBlockSnd z)]
    have hmax_nonneg : 0 ≤ max 0 R₀ := le_max_left 0 R₀
    nlinarith
  rw [twoBlockObj_def]
  rcases hnorm_ge with hfst | hsnd
  · have hx_not : twoBlockFst z ∉ qfpBox m := fun hx ↦ by
      have hm := Metric.mem_closedBall.1 (hR₀ hx)
      rw [dist_zero_right] at hm
      linarith [le_max_right 0 R₀]
    rw [qfpRegX_of_notMem (fun h ↦ hx_not h.1), EReal.top_add_coe,
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
    exact le_top
  · have hy_not : twoBlockSnd z ∉ qfpBox m := fun hy ↦ by
      have hm := Metric.mem_closedBall.1 (hR₀ hy)
      rw [dist_zero_right] at hm
      linarith [le_max_right 0 R₀]
    rw [VariationalAnalysis.charIndicator_of_notMem hy_not,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2
        ⟨qfpRegX_ne_bot M a b c d (twoBlockFst z), EReal.coe_ne_bot _⟩)]
    exact le_top

/-- Exact minimizer equivalence between the split objective `twoBlockObj` (`qfpSplitObj`) and the
original constrained QFP `min_{x ∈ qfpBox m} f(x)` when `0 < γ` and
`qfpBox m ⊆ qfpHalfspace b d`. -/
theorem isMinOn_qfpSplitObj_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hsub : qfpBox m ⊆ qfpHalfspace b d) (x y : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (twoBlockObj (qfpRegX M a b c d) (qfpCoupling γ)
        (VariationalAnalysis.charIndicator (qfpBox m))) Set.univ (twoBlockMk x y) ↔
      x = y ∧ x ∈ qfpBox m ∧ IsMinOn (quadFracObj M a b c d) (qfpBox m) x := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin
    obtain ⟨w₀, hw₀⟩ := nonempty_qfpBox m
    have hlt_top : twoBlockObj (qfpRegX M a b c d) (qfpCoupling γ)
        (VariationalAnalysis.charIndicator (qfpBox m)) (twoBlockMk x y) < ⊤ := by
      refine (hmin (twoBlockMk w₀ w₀) (mem_univ _)).trans_lt ?_
      rw [twoBlockObj_qfpSplitObj, qfpSplitObj_diag_of_mem _ _ _ _ _ _ hw₀ (hsub hw₀)]
      exact EReal.coe_lt_top _
    have hx_box : x ∈ qfpBox m := by
      by_contra hnot
      rw [twoBlockObj_qfpSplitObj,
        qfpSplitObj_of_notMem_left _ _ _ _ _ _ (fun h ↦ hnot h.1)] at hlt_top
      exact lt_irrefl (⊤ : EReal) hlt_top
    have hy_box : y ∈ qfpBox m := by
      by_contra hnot
      rw [twoBlockObj_qfpSplitObj, qfpSplitObj_of_notMem_right _ _ _ _ _ _ _ hnot] at hlt_top
      exact lt_irrefl (⊤ : EReal) hlt_top
    have hdiag := hmin (twoBlockMk x x) (mem_univ _)
    rw [twoBlockObj_qfpSplitObj, twoBlockObj_qfpSplitObj,
      qfpSplitObj_of_mem _ _ _ _ _ _ ⟨hx_box, hsub hx_box⟩ hy_box,
      qfpSplitObj_diag_of_mem _ _ _ _ _ _ hx_box (hsub hx_box), EReal.coe_le_coe_iff] at hdiag
    have hnorm0 : ‖x - y‖ = 0 := by
      by_contra hnz
      have hpos : 0 < (γ / 2) * ‖x - y‖ ^ 2 :=
        mul_pos (half_pos hγ) (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz)))
      linarith
    have hxy : x = y := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    subst hxy
    refine ⟨rfl, hx_box, fun u hu ↦ ?_⟩
    have hu_le := hmin (twoBlockMk u u) (mem_univ _)
    rw [twoBlockObj_qfpSplitObj, twoBlockObj_qfpSplitObj,
      qfpSplitObj_diag_of_mem _ _ _ _ _ _ hx_box (hsub hx_box),
      qfpSplitObj_diag_of_mem _ _ _ _ _ _ hu (hsub hu), EReal.coe_le_coe_iff] at hu_le
    exact hu_le
  · rintro ⟨rfl, hx_box, hf_min⟩ z _
    rw [← twoBlockMk_eta z, twoBlockObj_qfpSplitObj, twoBlockObj_qfpSplitObj,
      qfpSplitObj_diag_of_mem _ _ _ _ _ _ hx_box (hsub hx_box)]
    by_cases h1 : twoBlockFst z ∈ qfpBox m ∩ qfpHalfspace b d
    · by_cases h2 : twoBlockSnd z ∈ qfpBox m
      · rw [qfpSplitObj_of_mem _ _ _ _ _ _ h1 h2, EReal.coe_le_coe_iff]
        have hfx := hf_min (twoBlockFst z) h1.1
        have hpen : 0 ≤ (γ / 2) * ‖twoBlockFst z - twoBlockSnd z‖ ^ 2 :=
          mul_nonneg (half_pos hγ).le (sq_nonneg _)
        linarith
      · rw [qfpSplitObj_of_notMem_right _ _ _ _ _ _ _ h2]; exact le_top
    · rw [qfpSplitObj_of_notMem_left _ _ _ _ _ _ h1]; exact le_top

/-- Two-step inertial Bregman `x`-subproblem objective. -/
@[nolint defsWithUnderscore]
noncomputable def qfpXSubObj {m : ℕ} (f φ₁ : EuclideanSpace ℝ (Fin m) → ℝ)
    (γ α₁ α₂ : ℝ) (xCurr yCurr xPrev xPrev2 x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + ⟪x, γ • (xCurr - yCurr)⟫_ℝ + bregmanDivergence φ₁ x xCurr +
    α₁ * ⟪x, xPrev - xCurr⟫_ℝ + α₂ * ⟪x, xPrev2 - xPrev⟫_ℝ

/-- Definitional unfolding of `qfpXSubObj`. -/
theorem qfpXSubObj_def {m : ℕ} (f φ₁ : EuclideanSpace ℝ (Fin m) → ℝ)
    (γ α₁ α₂ : ℝ) (xCurr yCurr xPrev xPrev2 x : EuclideanSpace ℝ (Fin m)) :
    qfpXSubObj f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 x =
      f x + ⟪x, γ • (xCurr - yCurr)⟫_ℝ + bregmanDivergence φ₁ x xCurr +
        α₁ * ⟪x, xPrev - xCurr⟫_ℝ + α₂ * ⟪x, xPrev2 - xPrev⟫_ℝ := by rfl

@[simp, grind =] theorem qfpXSubObj_zero_params {m : ℕ} (f φ₁ : EuclideanSpace ℝ (Fin m) → ℝ)
    (xCurr yCurr xPrev xPrev2 x : EuclideanSpace ℝ (Fin m)) :
    qfpXSubObj f φ₁ 0 0 0 xCurr yCurr xPrev xPrev2 x = f x + bregmanDivergence φ₁ x xCurr := by
  simp [qfpXSubObj_def]

/-- Optimality predicate for the `x`-subproblem over `domX`. -/
@[nolint defsWithUnderscore]
def IsQfpXSubproblemSol {m : ℕ} (domX : Set (EuclideanSpace ℝ (Fin m)))
    (f φ₁ : EuclideanSpace ℝ (Fin m) → ℝ) (γ α₁ α₂ : ℝ)
    (xCurr yCurr xPrev xPrev2 xNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  xNext ∈ domX ∧ ∀ x ∈ domX,
    qfpXSubObj f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 xNext ≤
      qfpXSubObj f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 x

/-- Definitional unfolding of `IsQfpXSubproblemSol`. -/
theorem isQfpXSubproblemSol_def {m : ℕ} (domX : Set (EuclideanSpace ℝ (Fin m)))
    (f φ₁ : EuclideanSpace ℝ (Fin m) → ℝ) (γ α₁ α₂ : ℝ)
    (xCurr yCurr xPrev xPrev2 xNext : EuclideanSpace ℝ (Fin m)) :
    IsQfpXSubproblemSol domX f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 xNext =
      (xNext ∈ domX ∧ ∀ x ∈ domX,
        qfpXSubObj f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 xNext ≤
          qfpXSubObj f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 x) := by rfl

@[simp, grind =] theorem isQfpXSubproblemSol_iff {m : ℕ} {domX : Set (EuclideanSpace ℝ (Fin m))}
    {f φ₁ : EuclideanSpace ℝ (Fin m) → ℝ} {γ α₁ α₂ : ℝ}
    {xCurr yCurr xPrev xPrev2 xNext : EuclideanSpace ℝ (Fin m)} :
    IsQfpXSubproblemSol domX f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 xNext ↔
      xNext ∈ domX ∧ ∀ x ∈ domX,
        qfpXSubObj f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 xNext ≤
          qfpXSubObj f φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 x := by rfl

/-- When `qfpBox m ⊆ qfpHalfspace b d` and `φ₁` is continuous on `qfpBox m`, the `x`-subproblem
admits at least one global minimizer in `qfpBox m`. -/
theorem exists_isQfpXSubproblemSol {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a b : EuclideanSpace ℝ (Fin m)} {c d : ℝ} (hsub : qfpBox m ⊆ qfpHalfspace b d)
    {φ₁ : EuclideanSpace ℝ (Fin m) → ℝ} (hcont : ContinuousOn φ₁ (qfpBox m))
    (γ α₁ α₂ : ℝ) (xCurr yCurr xPrev xPrev2 : EuclideanSpace ℝ (Fin m)) :
    ∃ xNext, IsQfpXSubproblemSol (qfpBox m) (quadFracObj M a b c d) φ₁ γ α₁ α₂
      xCurr yCurr xPrev xPrev2 xNext := by
  let ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    toDual ℝ _ (γ • (xCurr - yCurr) + α₁ • (xPrev - xCurr) + α₂ • (xPrev2 - xPrev)) -
      fderiv ℝ φ₁ xCurr
  set c₀ : ℝ := -φ₁ xCurr + fderiv ℝ φ₁ xCurr xCurr
  have hobj : ∀ x, qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 x =
      quadFracObj M a b c d x + φ₁ x + ℓ x + c₀ := fun x ↦ by
    simp only [qfpXSubObj_def, bregmanDivergence_def, ℓ, c₀, sub_apply,
      toDual_apply_apply, map_sub, inner_add_left, real_inner_smul_right, real_inner_comm]
    ring
  have hcont_sub : ContinuousOn
      (qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2) (qfpBox m) :=
    ((((continuousOn_quadFracObj M a b c d).mono hsub).add hcont).add
      ℓ.continuous.continuousOn).add continuousOn_const |>.congr fun x _ ↦ hobj x
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (isCompact_qfpBox m).exists_isMinOn (nonempty_qfpBox m) hcont_sub
  exact ⟨xStar, hxStar, fun x hx ↦ hmin hx⟩

/-- When `qfpBox m ⊆ qfpHalfspace b d`, `quadFracObj M a b c d` is convex on `qfpBox m`, and `φ₁`
is continuous and `θ`-strongly convex on `qfpBox m` (`0 < θ`), the `x`-subproblem admits a unique
minimizer in `qfpBox m`. -/
theorem existsUnique_isQfpXSubproblemSol_of_convex {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a b : EuclideanSpace ℝ (Fin m)} {c d : ℝ} (hsub : qfpBox m ⊆ qfpHalfspace b d)
    (hf_conv : ConvexOn ℝ (qfpBox m) (quadFracObj M a b c d))
    {φ₁ : EuclideanSpace ℝ (Fin m) → ℝ} (hcont : ContinuousOn φ₁ (qfpBox m))
    {θ : ℝ} (hθ : 0 < θ) (hsc : StrongConvexOn (qfpBox m) θ φ₁)
    (γ α₁ α₂ : ℝ) (xCurr yCurr xPrev xPrev2 : EuclideanSpace ℝ (Fin m)) :
    ∃! xNext, IsQfpXSubproblemSol (qfpBox m) (quadFracObj M a b c d) φ₁ γ α₁ α₂
      xCurr yCurr xPrev xPrev2 xNext := by
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    exists_isQfpXSubproblemSol hsub hcont γ α₁ α₂ xCurr yCurr xPrev xPrev2
  refine ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, fun x' ⟨hx'_mem, hx'_min⟩ ↦ ?_⟩
  by_contra hne_x
  let ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    toDual ℝ _ (γ • (xCurr - yCurr) + α₁ • (xPrev - xCurr) + α₂ • (xPrev2 - xPrev)) -
      fderiv ℝ φ₁ xCurr
  set c₀ : ℝ := -φ₁ xCurr + fderiv ℝ φ₁ xCurr xCurr
  have hobj : ∀ x, qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 x =
      quadFracObj M a b c d x + φ₁ x + ℓ x + c₀ := fun x ↦ by
    simp only [qfpXSubObj_def, bregmanDivergence_def, ℓ, c₀, sub_apply,
      toDual_apply_apply, map_sub, inner_add_left, real_inner_smul_right, real_inner_comm]
    ring
  have hn : 0 < ‖x' - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_x))
  let mid := (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • xStar
  have hmid_mem : mid ∈ qfpBox m :=
    (convex_qfpBox m) hx'_mem hxStar_mem (by norm_num) (by norm_num) (by norm_num)
  have hmid_f := hf_conv.2 hx'_mem hxStar_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_φ := hsc.2 hx'_mem hxStar_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid_f hmid_φ
  have hle1 : qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 xStar ≤
      qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 mid :=
    hxStar_min mid hmid_mem
  have hle2 : qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 x' ≤
      qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 xStar :=
    hx'_min xStar hxStar_mem
  have hle3 : qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 xStar ≤
      qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁ α₂ xCurr yCurr xPrev xPrev2 x' :=
    hxStar_min x' hx'_mem
  rw [hobj xStar] at hle1 hle2 hle3
  rw [hobj x'] at hle2 hle3
  rw [hobj mid] at hle1
  simp only [mid, map_add, map_smul, smul_eq_mul] at hle1
  nlinarith

/-- Bridge identifying `tiBPALMXSubObj` on `qfpRegX` with `qfpXSubObj` when
`qfpBox m ⊆ qfpHalfspace b d`. -/
theorem isMinOn_tiBPALMXSubObj_qfp_iff {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a b : EuclideanSpace ℝ (Fin m)} {c d : ℝ} (hsub : qfpBox m ⊆ qfpHalfspace b d)
    {φ₁ : EuclideanSpace ℝ (Fin m) → ℝ} {γ α₁k α₂k : ℝ}
    {xCurr xPrev xPrev2 yCurr xNext : EuclideanSpace ℝ (Fin m)} :
    IsMinOn (tiBPALMXSubObj (qfpRegX M a b c d) (qfpCoupling γ) φ₁ α₁k α₂k
        xCurr xPrev xPrev2 yCurr) Set.univ xNext ↔
      IsQfpXSubproblemSol (qfpBox m) (quadFracObj M a b c d) φ₁ γ α₁k α₂k
        xCurr yCurr xPrev xPrev2 xNext := by
  have hobj_mem : ∀ x ∈ qfpBox m,
      tiBPALMXSubObj (qfpRegX M a b c d) (qfpCoupling γ) φ₁ α₁k α₂k
          xCurr xPrev xPrev2 yCurr x =
        (qfpXSubObj (quadFracObj M a b c d) φ₁ γ α₁k α₂k xCurr yCurr xPrev xPrev2 x : EReal) :=
    fun x hx ↦ by
      rw [tiBPALMXSubObj_apply, qfpRegX_of_mem ⟨hx, hsub hx⟩, blockGradX_qfpCoupling,
        qfpXSubObj_def, ← EReal.coe_add]
      congr 1; ring
  have hobj_not : ∀ x, x ∉ qfpBox m →
      tiBPALMXSubObj (qfpRegX M a b c d) (qfpCoupling γ) φ₁ α₁k α₂k
          xCurr xPrev xPrev2 yCurr x = ⊤ := fun x hx ↦ by
    rw [tiBPALMXSubObj_apply, qfpRegX_of_notMem (fun h ↦ hx h.1), EReal.top_add_coe]
  rw [isMinOn_iff, isQfpXSubproblemSol_iff]
  constructor
  · intro hmin
    obtain ⟨w₀, hw₀⟩ := nonempty_qfpBox m
    have hx_box : xNext ∈ qfpBox m := by
      by_contra hnot
      have hle := hmin w₀ (mem_univ w₀)
      rw [hobj_not xNext hnot, hobj_mem w₀ hw₀] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
    refine ⟨hx_box, fun x hx ↦ ?_⟩
    have hle := hmin x (mem_univ x)
    rwa [hobj_mem xNext hx_box, hobj_mem x hx, EReal.coe_le_coe_iff] at hle
  · rintro ⟨hx_box, hmin⟩ x _
    by_cases hx : x ∈ qfpBox m
    · rw [hobj_mem xNext hx_box, hobj_mem x hx, EReal.coe_le_coe_iff]; exact hmin x hx
    · rw [hobj_not x hx]; exact le_top

/-- Finite part of the two-step inertial Bregman `y`-subproblem objective on `qfpBox m`. -/
@[nolint defsWithUnderscore]
noncomputable def qfpYSubObj {m : ℕ} (φ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (γ β₁ β₂ : ℝ) (xNext yCurr yPrev yPrev2 y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪y, γ • (yCurr - xNext)⟫_ℝ + bregmanDivergence φ₂ y yCurr +
    β₁ * ⟪y, yPrev - yCurr⟫_ℝ + β₂ * ⟪y, yPrev2 - yPrev⟫_ℝ

/-- Definitional unfolding of `qfpYSubObj`. -/
theorem qfpYSubObj_def {m : ℕ} (φ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (γ β₁ β₂ : ℝ) (xNext yCurr yPrev yPrev2 y : EuclideanSpace ℝ (Fin m)) :
    qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 y =
      ⟪y, γ • (yCurr - xNext)⟫_ℝ + bregmanDivergence φ₂ y yCurr +
        β₁ * ⟪y, yPrev - yCurr⟫_ℝ + β₂ * ⟪y, yPrev2 - yPrev⟫_ℝ := by rfl

@[simp, grind =] theorem qfpYSubObj_zero_params {m : ℕ} (φ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext yCurr yPrev yPrev2 y : EuclideanSpace ℝ (Fin m)) :
    qfpYSubObj φ₂ 0 0 0 xNext yCurr yPrev yPrev2 y = bregmanDivergence φ₂ y yCurr := by
  simp [qfpYSubObj_def]

/-- Optimality predicate for the `y`-subproblem over `qfpBox m`. -/
@[nolint defsWithUnderscore]
def IsQfpYSubproblemSol {m : ℕ} (φ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (γ β₁ β₂ : ℝ) (xNext yCurr yPrev yPrev2 yNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  yNext ∈ qfpBox m ∧ ∀ y ∈ qfpBox m,
    qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yNext ≤
      qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 y

/-- Definitional unfolding of `IsQfpYSubproblemSol`. -/
theorem isQfpYSubproblemSol_def {m : ℕ} (φ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (γ β₁ β₂ : ℝ) (xNext yCurr yPrev yPrev2 yNext : EuclideanSpace ℝ (Fin m)) :
    IsQfpYSubproblemSol φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yNext =
      (yNext ∈ qfpBox m ∧ ∀ y ∈ qfpBox m,
        qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yNext ≤
          qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 y) := by rfl

@[simp, grind =] theorem isQfpYSubproblemSol_iff {m : ℕ} {φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {γ β₁ β₂ : ℝ} {xNext yCurr yPrev yPrev2 yNext : EuclideanSpace ℝ (Fin m)} :
    IsQfpYSubproblemSol φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yNext ↔
      yNext ∈ qfpBox m ∧ ∀ y ∈ qfpBox m,
        qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yNext ≤
          qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 y := by rfl

/-- When `φ₂` is continuous and `θ`-strongly convex on `qfpBox m` (`0 < θ`), the `y`-subproblem
admits a unique minimizer in `qfpBox m`. -/
theorem existsUnique_isQfpYSubproblemSol {m : ℕ} {φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ContinuousOn φ₂ (qfpBox m)) {θ : ℝ} (hθ : 0 < θ)
    (hsc : StrongConvexOn (qfpBox m) θ φ₂)
    (γ β₁ β₂ : ℝ) (xNext yCurr yPrev yPrev2 : EuclideanSpace ℝ (Fin m)) :
    ∃! yNext, IsQfpYSubproblemSol φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yNext := by
  set ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    toDual ℝ _ (γ • (yCurr - xNext) + β₁ • (yPrev - yCurr) + β₂ • (yPrev2 - yPrev)) -
      fderiv ℝ φ₂ yCurr
  set c₀ : ℝ := -φ₂ yCurr + fderiv ℝ φ₂ yCurr yCurr
  have hobj : ∀ y, qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 y = φ₂ y + ℓ y + c₀ := fun y ↦ by
    simp only [qfpYSubObj_def, bregmanDivergence_def, ℓ, c₀, sub_apply,
      toDual_apply_apply, map_sub, inner_add_left, real_inner_smul_right, real_inner_comm]
    ring
  have hcont_sub : ContinuousOn (qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2) (qfpBox m) :=
    ((hcont.add ℓ.continuous.continuousOn).add continuousOn_const).congr fun y _ ↦ hobj y
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ :=
    (isCompact_qfpBox m).exists_isMinOn (nonempty_qfpBox m) hcont_sub
  refine ⟨yStar, ⟨hyStar_mem, fun y hy ↦ hyStar_min hy⟩, fun y' ⟨hy'_mem, hy'_min⟩ ↦ ?_⟩
  by_contra hne_y
  have hn : 0 < ‖y' - yStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_y))
  let mid := (1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • yStar
  have hmid_mem : mid ∈ qfpBox m :=
    (convex_qfpBox m) hy'_mem hyStar_mem (by norm_num) (by norm_num) (by norm_num)
  have hmid_φ := hsc.2 hy'_mem hyStar_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid_φ
  have hle1 : qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yStar ≤
      qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 mid := hyStar_min hmid_mem
  have hle2 : qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 y' ≤
      qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yStar := hy'_min yStar hyStar_mem
  have hle3 : qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 yStar ≤
      qfpYSubObj φ₂ γ β₁ β₂ xNext yCurr yPrev yPrev2 y' := hyStar_min hy'_mem
  rw [hobj yStar] at hle1 hle2 hle3
  rw [hobj y'] at hle2 hle3
  rw [hobj mid] at hle1
  simp only [mid, map_add, map_smul, smul_eq_mul] at hle1
  nlinarith

/-- Bridge identifying `tiBPALMYSubObj` on `VariationalAnalysis.charIndicator (qfpBox m)` with
`IsQfpYSubproblemSol`. -/
theorem isMinOn_tiBPALMYSubObj_qfp_iff {m : ℕ} {φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {γ β₁k β₂k : ℝ} {xNext yCurr yPrev yPrev2 yNext : EuclideanSpace ℝ (Fin m)} :
    IsMinOn (tiBPALMYSubObj (VariationalAnalysis.charIndicator (qfpBox m)) (qfpCoupling γ)
        φ₂ β₁k β₂k xNext yCurr yPrev yPrev2) Set.univ yNext ↔
      IsQfpYSubproblemSol φ₂ γ β₁k β₂k xNext yCurr yPrev yPrev2 yNext := by
  have hobj_mem : ∀ y ∈ qfpBox m,
      tiBPALMYSubObj (VariationalAnalysis.charIndicator (qfpBox m)) (qfpCoupling γ)
          φ₂ β₁k β₂k xNext yCurr yPrev yPrev2 y =
        (qfpYSubObj φ₂ γ β₁k β₂k xNext yCurr yPrev yPrev2 y : EReal) := fun y hy ↦ by
    rw [tiBPALMYSubObj_apply, VariationalAnalysis.charIndicator_of_mem hy, zero_add,
      blockGradY_qfpCoupling, qfpYSubObj_def]
  have hobj_not : ∀ y, y ∉ qfpBox m →
      tiBPALMYSubObj (VariationalAnalysis.charIndicator (qfpBox m)) (qfpCoupling γ)
          φ₂ β₁k β₂k xNext yCurr yPrev yPrev2 y = ⊤ := fun y hy ↦ by
    rw [tiBPALMYSubObj_apply, VariationalAnalysis.charIndicator_of_notMem hy, EReal.top_add_coe]
  rw [isMinOn_iff, isQfpYSubproblemSol_iff]
  constructor
  · intro hmin
    obtain ⟨w₀, hw₀⟩ := nonempty_qfpBox m
    have hy_box : yNext ∈ qfpBox m := by
      by_contra hnot
      have hle := hmin w₀ (mem_univ w₀)
      rw [hobj_not yNext hnot, hobj_mem w₀ hw₀] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
    refine ⟨hy_box, fun y hy ↦ ?_⟩
    have hle := hmin y (mem_univ y)
    rwa [hobj_mem yNext hy_box, hobj_mem y hy, EReal.coe_le_coe_iff] at hle
  · rintro ⟨hy_box, hmin⟩ y _
    by_cases hy : y ∈ qfpBox m
    · rw [hobj_mem yNext hy_box, hobj_mem y hy, EReal.coe_le_coe_iff]; exact hmin y hy
    · rw [hobj_not y hy]; exact le_top


/-! ### Pseudoconvexity, exact QFP gradient, and gradient pseudomonotonicity -/

/-- A function `f : E → ℝ` is pseudoconvex on `S` if `0 ≤ Df(x)(y - x)` implies `f x ≤ f y` for all
`x, y ∈ S`. -/
@[nolint defsWithUnderscore]
def IsPseudoconvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, 0 ≤ fderiv ℝ f x (y - x) → f x ≤ f y

/-- Definitional unfolding of `IsPseudoconvexOn`. -/
theorem isPseudoconvexOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (f : E → ℝ) :
    IsPseudoconvexOn S f = (∀ x ∈ S, ∀ y ∈ S, 0 ≤ fderiv ℝ f x (y - x) → f x ≤ f y) := by rfl

@[simp, grind =] theorem isPseudoconvexOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} :
    IsPseudoconvexOn S f ↔ ∀ x ∈ S, ∀ y ∈ S, 0 ≤ fderiv ℝ f x (y - x) → f x ≤ f y := by rfl

/-- Pseudoconvexity is preserved under subset restriction. -/
theorem IsPseudoconvexOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set E} {f : E → ℝ} (h : IsPseudoconvexOn S₂ f) (hsub : S₁ ⊆ S₂) :
    IsPseudoconvexOn S₁ f := fun x hx y hy hxy ↦ h x (hsub hx) y (hsub hy) hxy

/-- If `f` is differentiable on a convex set `S` and `IsPseudoconvexOn S f` holds, then `∇ f` is
pseudo-monotone on `S`. -/
theorem IsPseudoconvexOn.isPseudoMonotoneOperatorOn_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hp : IsPseudoconvexOn S f) : GameTheory.IsPseudoMonotoneOperatorOn S (∇ f) := by
  intro x hx y hy hxy
  have hfx_deriv : 0 ≤ fderiv ℝ f x (y - x) := by rwa [← toDual_gradient, toDual_apply_apply]
  have hfxy : f x ≤ f y := hp x hx y hy hfx_deriv
  by_contra hneg
  have hfy_neg : fderiv ℝ f y (y - x) < 0 := by rw [← toDual_gradient, toDual_apply_apply]; linarith
  let γ : ℝ → E := AffineMap.lineMap x y
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) S := hS.mapsTo_lineMap hx hy
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (y - x)) t :=
    fun t ht ↦ by
      simpa using (hf (γ t) (hmaps ht)).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hγ_cont : ContinuousOn (f ∘ γ) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt
  have hback : HasDerivAt (fun u : ℝ ↦ f (γ (1 - u))) (-fderiv ℝ f y (y - x)) 0 := by
    have hsub : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have hγ1 : HasDerivAt (f ∘ γ) (fderiv ℝ f y (y - x)) ((1 : ℝ) - 0) := by
      simpa [γ, sub_zero] using hγ_deriv 1 (right_mem_Icc.mpr zero_le_one)
    exact (hγ1.comp (0 : ℝ) hsub).congr_deriv (by ring)
  have hev0 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hev2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < slope (fun u ↦ f (γ (1 - u))) 0 u :=
    ((hasDerivAt_iff_tendsto_slope.mp hback).eventually
      (Ioi_mem_nhds (by linarith))).filter_mono (nhdsWithin_mono 0 fun _ hu ↦ ne_of_gt hu)
  obtain ⟨u₀, hu₀_Ioo, hu₀_slope⟩ := (hev0.and hev2).exists
  rw [slope_def_field, sub_zero, sub_zero, div_pos_iff_of_pos_right hu₀_Ioo.1] at hu₀_slope
  simp only [γ, AffineMap.lineMap_apply_one, sub_pos] at hu₀_slope
  obtain ⟨tStar, htStar_Icc, htStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hγ_cont
  have hgt_y : f y < f (γ tStar) := lt_of_lt_of_le hu₀_slope
    (htStar_max ⟨by linarith [hu₀_Ioo.2], by linarith [hu₀_Ioo.1]⟩)
  have htStar_ne0 : tStar ≠ 0 := by
    rintro rfl; simp only [γ, AffineMap.lineMap_apply_zero] at hgt_y; linarith
  have htStar_ne1 : tStar ≠ 1 := by
    rintro rfl; simp only [γ, AffineMap.lineMap_apply_one] at hgt_y; exact lt_irrefl _ hgt_y
  have hloc : IsLocalMax (f ∘ γ) tStar := Filter.eventually_of_mem
    (Icc_mem_nhds (lt_of_le_of_ne htStar_Icc.1 htStar_ne0.symm)
      (lt_of_le_of_ne htStar_Icc.2 htStar_ne1)) htStar_max
  have hzero : fderiv ℝ f (γ tStar) (y - x) = 0 :=
    hloc.hasDerivAt_eq_zero (hγ_deriv tStar htStar_Icc)
  have hdir : y - γ tStar = (1 - tStar) • (y - x) := by
    simp only [γ, AffineMap.lineMap_apply_module]; module
  have hdir_deriv : 0 ≤ fderiv ℝ f (γ tStar) (y - γ tStar) := by
    rw [hdir, map_smul, smul_eq_mul, hzero, mul_zero]
  exact absurd (hp (γ tStar) (hmaps htStar_Icc) y hy hdir_deriv) (not_le.mpr hgt_y)

private lemma inner_toLp_mulVec_eq_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ = ∑ i : Fin m, ∑ j : Fin m, M i j * x i * y j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quad_form_diff {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ - ⟪x, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ =
      ⟪(2 : ℝ) • WithLp.toLp 2 (M *ᵥ x.ofLp), y - x⟫_ℝ +
        ⟪y - x, WithLp.toLp 2 (M *ᵥ (y - x).ofLp)⟫_ℝ := by
  have hsymm : ⟪x, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ = ⟪y, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ := by
    rw [inner_toLp_mulVec_eq_sum, inner_toLp_mulVec_eq_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hM.apply j i]; ring
  have hexp : ⟪y - x, WithLp.toLp 2 (M *ᵥ (y - x).ofLp)⟫_ℝ =
      ⟪y, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ - ⟪y, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ -
        ⟪x, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ + ⟪x, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ := by
    simp only [inner_toLp_mulVec_eq_sum, PiLp.sub_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, real_inner_smul_left, inner_sub_right,
    real_inner_comm y (WithLp.toLp 2 (M *ᵥ x.ofLp)),
    real_inner_comm x (WithLp.toLp 2 (M *ᵥ x.ofLp)), hsymm]; ring

private lemma hasFDerivAt_quad_num {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (a : EuclideanSpace ℝ (Fin m)) (c : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦
        ⟪z, WithLp.toLp 2 (M *ᵥ z.ofLp)⟫_ℝ + ⟪a, z⟫_ℝ + c)
      (toDual ℝ _ ((2 : ℝ) • WithLp.toLp 2 (M *ᵥ x.ofLp) + a)) x := by
  have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, WithLp.toLp 2 (M *ᵥ z.ofLp)⟫_ℝ)
      (toDual ℝ _ ((2 : ℝ) • WithLp.toLp 2 (M *ᵥ x.ofLp))) x := by
    have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, WithLp.toLp 2 (M *ᵥ z.ofLp)⟫_ℝ) =
        fun z ↦ ∑ i : Fin m, ∑ j : Fin m, M i j * z i * z j :=
      funext fun z ↦ inner_toLp_mulVec_eq_sum M z z
    rw [heq]
    have hproj_apply : ∀ (k : Fin m) (v : EuclideanSpace ℝ (Fin m)),
        (EuclideanSpace.proj (𝕜 := ℝ) k) v = v k := fun _ _ ↦ rfl
    have hterm : ∀ i j : Fin m, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ M i j * z i * z j)
        ((M i j * x j) • EuclideanSpace.proj (𝕜 := ℝ) i +
          (M i j * x i) • EuclideanSpace.proj (𝕜 := ℝ) j) x := fun i j ↦ by
      have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (M i j) (x := x)
      have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)
      refine (hi.fun_mul hj).congr_fderiv ?_
      ext v; simp [hproj_apply]; ring
    refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).congr_fderiv ?_
    ext v
    simp only [sum_apply, add_apply, smul_apply, hproj_apply, smul_eq_mul, toDual_apply_apply,
      real_inner_smul_left, Finset.sum_add_distrib]
    rw [real_inner_comm v (WithLp.toLp 2 (M *ᵥ x.ofLp)), inner_toLp_mulVec_eq_sum M v x,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ M i j * x i * v j)]
    have h2 : (∑ i : Fin m, ∑ j : Fin m, M j i * x j * v i) =
        ∑ i : Fin m, ∑ j : Fin m, M i j * x j * v i :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply j i]
    rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ((hquad.add (toDual ℝ _ a).hasFDerivAt).add_const c).congr_fderiv (by ext v; simp)

/-- Exact gradient of `quadFracObj M a b c d` on `qfpHalfspace b d` for symmetric `M`. -/
theorem hasGradientAt_quadFracObj {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ qfpHalfspace b d) :
    HasGradientAt (quadFracObj M a b c d)
      (((⟪b, x⟫_ℝ + d) ^ 2)⁻¹ •
        ((⟪b, x⟫_ℝ + d) • ((2 : ℝ) • WithLp.toLp 2 (M *ᵥ x.ofLp) + a) -
          (⟪x, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ + ⟪a, x⟫_ℝ + c) • b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hux : 0 < ⟪b, x⟫_ℝ + d := hx
  have hnum := hasFDerivAt_quad_num hM a c x
  have hden : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪b, z⟫_ℝ + d) (toDual ℝ _ b) x :=
    (toDual ℝ _ b).hasFDerivAt.add_const d
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (⟪b, z⟫_ℝ + d)⁻¹)
      (-((⟪b, x⟫_ℝ + d) ^ 2)⁻¹ • toDual ℝ _ b) x := by
    convert (hasDerivAt_inv hux.ne').comp_hasFDerivAt x hden using 1
    ext v; simp
  have hdiv : quadFracObj M a b c d =
      fun z ↦ (⟪z, WithLp.toLp 2 (M *ᵥ z.ofLp)⟫_ℝ + ⟪a, z⟫_ℝ + c) * (⟪b, z⟫_ℝ + d)⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [hdiv]
  refine (hnum.fun_mul hinv).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, toDual_apply_apply, smul_eq_mul,
    real_inner_smul_left, inner_sub_left]
  field_simp [hux.ne']; ring

/-- `quadFracObj M a b c d` is differentiable on `qfpHalfspace b d` whenever `M` is symmetric. -/
theorem differentiableOn_quadFracObj {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) :
    DifferentiableOn ℝ (quadFracObj M a b c d) (qfpHalfspace b d) :=
  fun _ hx ↦ (hasGradientAt_quadFracObj hM a b c d hx).differentiableAt.differentiableWithinAt

/-- When `M` is symmetric positive semidefinite, `quadFracObj M a b c d` is pseudoconvex on
`qfpHalfspace b d`. -/
theorem isPseudoconvexOn_quadFracObj {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) :
    IsPseudoconvexOn (qfpHalfspace b d) (quadFracObj M a b c d) := by
  have hsymm : M.IsSymm := by
    have hh := hM.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  intro x hx y hy hderiv
  have hux : 0 < ⟪b, x⟫_ℝ + d := hx
  have huy : 0 < ⟪b, y⟫_ℝ + d := hy
  rw [(hasGradientAt_quadFracObj hsymm a b c d hx).hasFDerivAt.fderiv] at hderiv
  simp only [toDual_apply_apply, real_inner_smul_left, inner_sub_left] at hderiv
  set qx : ℝ := ⟪x, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ + ⟪a, x⟫_ℝ + c
  set qy : ℝ := ⟪y, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ + ⟪a, y⟫_ℝ + c
  have hpsd : 0 ≤ ⟪y - x, WithLp.toLp 2 (M *ᵥ (y - x).ofLp)⟫_ℝ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hM.dotProduct_mulVec_nonneg (y - x).ofLp
  have hqdiff : qy - qx = ⟪(2 : ℝ) • WithLp.toLp 2 (M *ᵥ x.ofLp) + a, y - x⟫_ℝ +
      ⟪y - x, WithLp.toLp 2 (M *ᵥ (y - x).ofLp)⟫_ℝ := by
    dsimp only [qx, qy]
    have hqd := quad_form_diff hsymm x y
    have ha_sub : ⟪a, y⟫_ℝ - ⟪a, x⟫_ℝ = ⟪a, y - x⟫_ℝ := (inner_sub_right a y x).symm
    rw [inner_add_left]; linarith
  have hnum_nonneg : 0 ≤ (⟪b, x⟫_ℝ + d) * ⟪(2 : ℝ) • WithLp.toLp 2 (M *ᵥ x.ofLp) + a, y - x⟫_ℝ -
      qx * ⟪b, y - x⟫_ℝ :=
    nonneg_of_mul_nonneg_right hderiv (inv_pos.mpr (sq_pos_of_pos hux))
  rw [inner_sub_right b y x] at hnum_nonneg
  exact (div_le_div_iff₀ hux huy).mpr (by nlinarith [mul_nonneg hux.le hpsd])

/-- When `M` is symmetric positive semidefinite, `∇ (quadFracObj M a b c d)` is pseudo-monotone on
`qfpHalfspace b d`. -/
theorem isPseudoMonotoneOperatorOn_gradient_quadFracObj {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (a b : EuclideanSpace ℝ (Fin m)) (c d : ℝ) :
    GameTheory.IsPseudoMonotoneOperatorOn (qfpHalfspace b d) (∇ (quadFracObj M a b c d)) := by
  have hsymm : M.IsSymm := by
    have hh := hM.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  exact (isPseudoconvexOn_quadFracObj hM a b c d).isPseudoMonotoneOperatorOn_gradient
    (convex_qfpHalfspace b d)
    (fun _ hz ↦ (hasGradientAt_quadFracObj hsymm a b c d hz).differentiableAt)

/-- Without positive semidefiniteness of `M`, `quadFracObj` need not be pseudoconvex on
`qfpHalfspace b d`, even with `c = -2`, `d = 20`, and `qfpBox 1 ⊆ qfpHalfspace 0 20`. -/
theorem not_isPseudoconvexOn_quadFracObj_neg_one :
    qfpBox 1 ⊆ qfpHalfspace (0 : EuclideanSpace ℝ (Fin 1)) 20 ∧
      ¬ IsPseudoconvexOn (qfpHalfspace (0 : EuclideanSpace ℝ (Fin 1)) 20)
        (quadFracObj (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (-2) 20) := by
  refine ⟨fun _ _ ↦ by simp [mem_qfpHalfspace_iff], fun hp ↦ ?_⟩
  have hsymm : (-(1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hx : (0 : EuclideanSpace ℝ (Fin 1)) ∈ qfpHalfspace (0 : EuclideanSpace ℝ (Fin 1)) 20 := by
    simp [mem_qfpHalfspace_iff]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hy : y ∈ qfpHalfspace (0 : EuclideanSpace ℝ (Fin 1)) 20 := by simp [mem_qfpHalfspace_iff]
  have hf0 :
      fderiv ℝ (quadFracObj (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (-2) 20) 0 (y - 0) = 0 := by
    rw [(hasGradientAt_quadFracObj hsymm 0 0 (-2) 20 hx).hasFDerivAt.fderiv]; simp
  have hle := hp 0 hx y hy (by rw [hf0])
  have hval0 : quadFracObj (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (-2) 20 0 = -1 / 10 := by
    norm_num [quadFracObj_def]
  have hvaly : quadFracObj (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (-2) 20 y = -3 / 20 := by
    simp [quadFracObj_def, y, PiLp.inner_apply, mulVec, dotProduct]; norm_num
  linarith

end Papers.arxiv_2306_07614
