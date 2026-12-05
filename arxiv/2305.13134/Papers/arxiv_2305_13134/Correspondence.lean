module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "The Minimizer of the Sum of Two Strongly Convex Functions", arXiv:2305.13134 (v1),
   https://arxiv.org/abs/2305.13134, DOI: https://doi.org/10.1080/02331934.2024.2402923.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2305_13134.Defs
public import Papers.arxiv_2305_13134.Basic
public import Papers.arxiv_2305_13134.OuterLemmas
public import Papers.arxiv_2305_13134.QuadraticInner
public import Papers.arxiv_2305_13134.MeasureDiscussion

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Hausdorff

/-!
# Correspondence Cardinality, Parameter Monotonicity, One-Shot Point, and Unbounded-$L$ Limit

Formalizes Theorem 7.1 (`thm: correspondance`), Section 7.1 (eq. (37)), Section 7.6 (eq. (38)),
and Section 3.1 (unbounded-$L$ limit) of `arXiv:2305.13134v1` (Kuwaranancharoen and Sundaram,
*The Minimizer of the Sum of Two Strongly Convex Functions*).

## Main declarations

* Section 7.6: `oneShotPoint_mem_convexHull`, `oneShotPoint_canonical`,
  `oneShotPoint_eq_tangent_point`, `oneShotPoint_mem_solutionRegion`.
* Section 7.1: `solutionRegion_mono_L`, `solutionRegion_eq_empty_of_L_lt`,
  `solutionRegion_ssubset_of_L_lt`, `erratum_sec71_strict_inclusion_dim1_counterexample`.
* Section 3.1: `exteriorLineSet`, `mem_exteriorLineSet_iff`,
  `iUnion_solutionRegion_eq_compl_exteriorLineSet`, `volume_exteriorLineSet_eq_zero`.
* Theorem 7.1 & Appendix C: `quadPairs_subset_funcPairs`, `card_funcPairs_le_continuum`,
  `card_quadPairs_eq_continuum_of_mem`, `card_funcPairs_eq_continuum_of_mem`,
  `volume_varphiGap_zero_eq_zero`, `card_quadPairs_eq_continuum_ae`,
  `card_funcPairs_eq_continuum_ae`.

## Source correspondence

* `contents/sec-discussion.tex`: Sections 7.1, 7.4, 7.6.
* `contents/supp-discussion.tex`: Proof of Theorem 7.1.
* `contents/sec-problem.tex`: Section 3.1 unbounded-$L$ discussion.

## Formalization Notes

* `iUnion_solutionRegion_eq_compl_exteriorLineSet` proves the sharp unbounded-$L$ identity with
  excluded range $k \notin (0, 1)$, pairing with `erratum_sec31_unbounded_L_counterexample` in
  `MeasureDiscussion.lean` for the printed range $k \notin (-1, 1)$ in `sec-problem.tex`
  (`arXiv:2305.13134v1`).
* `erratum_sec71_strict_inclusion_dim1_counterexample` shows that in dimension $n = 1$, eq. (37)
  (`\eqref{eqn: L increase}`) achieves equality $\mathcal{M}(-1, 1, 1, 1, 3) =
  \mathcal{M}(-1, 1, 1, 1, 4)$ rather than strict containment $\subset$, whereas
  `solutionRegion_ssubset_of_L_lt` establishes strict containment for all $n \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2305_13134

open Set Metric Filter Topology InnerProductGeometry MeasureTheory
open scoped InnerProductSpace Matrix

section PrivateHelpers

private lemma norm_unitDir' {n : ℕ} {xStar x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ xStar) :
    ‖unitDir xStar x‖ = 1 := by
  have hd : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [unitDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']

private noncomputable def isoQuad {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  quadFun (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(σ • xStar)) 0

private lemma gradient_isoQuad {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : gradient (isoQuad xStar σ) x = σ • (x - xStar) := by
  have hQ : (σ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by simp [Matrix.IsSymm]
  rw [isoQuad, gradient_quadFun hQ, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
    smul_sub, sub_eq_add_neg]

private lemma isoQuad_mem_strongConvexClass {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n))
    {σ : ℝ} (hσ : 0 ≤ σ) : isoQuad xStar σ ∈ strongConvexClass xStar σ := by
  have hQ : (σ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by simp [Matrix.IsSymm]
  rw [strongConvexClass_iff_grad hσ]
  refine ⟨differentiable_quadFun hQ _ _, fun y z ↦ ?_,
    by rw [gradient_isoQuad, sub_self, smul_zero]⟩
  rw [gradient_isoQuad, gradient_isoQuad, ← smul_sub, sub_sub_sub_cancel_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq]

private lemma isoQuad_mem_quadClass {n : ℕ} [NeZero n] (xStar : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) : isoQuad xStar σ ∈ quadClass xStar σ := by
  let Q : Matrix (Fin n) (Fin n) ℝ := σ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hQ : Q.IsSymm := by simp [Q, Matrix.IsSymm]
  have hQu : ∀ u, Matrix.toEuclideanLin Q u = σ • u := fun u ↦ by
    simp only [Q, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
  have hmin : minEigenvalue Q hQ = σ := by
    rw [minEigenvalue_eq_iff_rayleigh hQ σ]
    refine ⟨fun u ↦ by rw [hQu, real_inner_smul_left, real_inner_self_eq_norm_sq],
      ⟨unitVecE1 n, fun h0 ↦ ?_, by rw [hQu, real_inner_smul_left, real_inner_self_eq_norm_sq]⟩⟩
    have h1 := norm_unitVecE1 n; rw [h0, norm_zero] at h1; norm_num at h1
  exact ⟨Q, hQ, -(σ • xStar), 0, rfl, hmin, by rw [hQu, neg_neg]⟩

private lemma oneShotPoint_sub_left {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    {σ₁ σ₂ : ℝ} (hsum : σ₁ + σ₂ ≠ 0) :
    oneShotPoint x₁Star x₂Star σ₁ σ₂ - x₁Star = (σ₂ / (σ₁ + σ₂)) • (x₂Star - x₁Star) := by
  ext i; simp [oneShotPoint_def]; field_simp [hsum]; ring

private lemma oneShotPoint_sub_right {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    {σ₁ σ₂ : ℝ} (hsum : σ₁ + σ₂ ≠ 0) :
    oneShotPoint x₁Star x₂Star σ₁ σ₂ - x₂Star = (-(σ₁ / (σ₁ + σ₂))) • (x₂Star - x₁Star) := by
  ext i; simp [oneShotPoint_def]; field_simp [hsum]; ring

private lemma dist_le_of_solutionRegion_nonempty {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hne : (solutionRegion x₁Star x₂Star σ₁ σ₂ L).Nonempty) :
    ‖x₂Star - x₁Star‖ ≤ L * (1 / σ₁ + 1 / σ₂) := by
  by_cases heq : x₁Star = x₂Star
  · subst heq; rw [sub_self, norm_zero]; positivity
  · rcases hne with ⟨x, hx⟩
    rcases mem_validDomain_iff.mp (solutionRegion_subset_outerApprox heq hσ₁ hσ₂ hL hx).1 with
      ⟨⟨hb1, hb2⟩, -, -⟩
    rw [mem_closedBall, dist_eq_norm] at hb1 hb2
    have htri : ‖x₂Star - x₁Star‖ ≤ ‖x - x₁Star‖ + ‖x - x₂Star‖ := by
      rw [show x₂Star - x₁Star = (x - x₁Star) - (x - x₂Star) by abel]; exact norm_sub_le _ _
    linarith [show L / σ₁ + L / σ₂ = L * (1 / σ₁ + 1 / σ₂) by ring]

private lemma oneShotPoint_mem_solutionRegion_of_dist_le {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hdist : ‖x₂Star - x₁Star‖ ≤ L * (1 / σ₁ + 1 / σ₂)) :
    oneShotPoint x₁Star x₂Star σ₁ σ₂ ∈ solutionRegion x₁Star x₂Star σ₁ σ₂ L := by
  have hsum : 0 < σ₁ + σ₂ := add_pos hσ₁ hσ₂
  let p := oneShotPoint x₁Star x₂Star σ₁ σ₂
  have hg1 : gradient (isoQuad x₁Star σ₁) p = (σ₁ * σ₂ / (σ₁ + σ₂)) • (x₂Star - x₁Star) := by
    rw [gradient_isoQuad, oneShotPoint_sub_left x₁Star x₂Star hsum.ne', smul_smul, mul_div_assoc']
  have hg2 : gradient (isoQuad x₂Star σ₂) p = -gradient (isoQuad x₁Star σ₁) p := by
    rw [gradient_isoQuad, oneShotPoint_sub_right x₁Star x₂Star hsum.ne', smul_smul, hg1, ← neg_smul]
    congr 1; ring
  refine ⟨isoQuad x₁Star σ₁, isoQuad_mem_strongConvexClass x₁Star hσ₁.le,
    isoQuad x₂Star σ₂, isoQuad_mem_strongConvexClass x₂Star hσ₂.le,
    by rw [hg2, neg_neg], by rw [hg2, norm_neg], ?_⟩
  rw [hg1, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ σ₁ * σ₂ / (σ₁ + σ₂))]
  exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq
    (by field_simp [hσ₁.ne', hσ₂.ne', hsum.ne']; ring)

private lemma exists_unit_orth {n : ℕ} (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 ∧ ⟪w, e⟫_ℝ = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hex : ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ ⟪w, u⟫_ℝ = 0 := by
    by_cases hw0 : w i0 = 0
    · exact ⟨EuclideanSpace.single i0 1, fun h ↦ by
          simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i0) h,
        by simp [EuclideanSpace.inner_single_right, hw0]⟩
    · refine ⟨w i1 • EuclideanSpace.single i0 1 - w i0 • EuclideanSpace.single i1 1, ?_, ?_⟩
      · intro h; simpa [hi.symm, hw0] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i1) h
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
        simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]; ring
  rcases hex with ⟨u, hu_ne, hu_orth⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  exact ⟨‖u‖⁻¹ • u, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne'], by rw [real_inner_smul_right, hu_orth, mul_zero]⟩

private lemma card_continuous_le_continuum (n : ℕ) :
    Cardinal.mk {f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f} ≤ Cardinal.continuum := by
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have hres_inj : Function.Injective
      (fun (f : {f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f}) (d : D) ↦ f.1 d.1) :=
    fun f g hfg ↦ Subtype.ext <| Continuous.ext_on hD_dense f.2 g.2 fun x hx ↦ congrFun hfg ⟨x, hx⟩
  have : Countable D := hD_count.to_subtype
  calc Cardinal.mk {f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f}
      ≤ Cardinal.mk (D → ℝ) := Cardinal.mk_le_of_injective hres_inj
    _ = Cardinal.continuum ^ Cardinal.mk D := by simp [Cardinal.mk_real]
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

end PrivateHelpers

section OneShotPoint

/-- Section 7.6 (eq. (38)): $\mathbf{p}$ lies in the convex hull of $\{x_1^*, x_2^*\}$. -/
theorem oneShotPoint_mem_convexHull {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    oneShotPoint x₁Star x₂Star σ₁ σ₂ ∈ convexHull ℝ {x₁Star, x₂Star} := by
  rw [convexHull_pair]
  exact ⟨σ₁ / (σ₁ + σ₂), σ₂ / (σ₁ + σ₂), by positivity, by positivity,
    by rw [← add_div, div_self (add_pos hσ₁ hσ₂).ne'], rfl⟩

/-- Section 7.6: canonical formula $\mathbf{p} = \frac{\sigma_2 - \sigma_1}{\sigma_1 + \sigma_2}
r \mathbf{e}_1$. -/
theorem oneShotPoint_canonical {n : ℕ} [NeZero n] {r σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    oneShotPoint (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ =
      ((σ₂ - σ₁) / (σ₁ + σ₂) * r) • unitVecE1 n := by
  rw [oneShotPoint_def, canonicalX1_def, canonicalX2_def, smul_smul, smul_smul, ← add_smul]
  congr 1; field_simp [(add_pos hσ₁ hσ₂).ne']; ring

/-- Section 7.6: at $r = \frac{L}{2} (1/\sigma_1 + 1/\sigma_2)$, $\mathbf{p}$ coincides with the
tangent point $\frac{L}{2} (1/\sigma_1 - 1/\sigma_2) \mathbf{e}_1$. -/
theorem oneShotPoint_eq_tangent_point {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hr : r = (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    oneShotPoint (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ =
      ((L / 2) * (1 / σ₁ - 1 / σ₂)) • unitVecE1 n := by
  rw [oneShotPoint_canonical hσ₁ hσ₂, hr]
  congr 1; field_simp [hσ₁.ne', hσ₂.ne', (add_pos hσ₁ hσ₂).ne']; ring

/-- Section 7.6: whenever $\mathcal{M}$ is nonempty, it contains $\mathbf{p}$. -/
theorem oneShotPoint_mem_solutionRegion {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hne : (solutionRegion x₁Star x₂Star σ₁ σ₂ L).Nonempty) :
    oneShotPoint x₁Star x₂Star σ₁ σ₂ ∈ solutionRegion x₁Star x₂Star σ₁ σ₂ L :=
  oneShotPoint_mem_solutionRegion_of_dist_le hσ₁ hσ₂
    (dist_le_of_solutionRegion_nonempty hσ₁ hσ₂ hL hne)

end OneShotPoint

section MonotonicityInL

/-- Section 7.1: $\mathcal{M}$ is monotone in the gradient-norm bound $L$. -/
theorem solutionRegion_mono_L {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    solutionRegion x₁Star x₂Star σ₁ σ₂ L₁ ⊆ solutionRegion x₁Star x₂Star σ₁ σ₂ L₂ :=
  fun _ ⟨f₁, hf₁, f₂, hf₂, hg, hn, hle⟩ ↦ ⟨f₁, hf₁, f₂, hf₂, hg, hn, hle.trans hL⟩

/-- Section 7.1 (eq. (37), second branch): if
$L < \|x_2^* - x_1^*\| (1/\sigma_1 + 1/\sigma_2)^{-1}$, then $\mathcal{M} = \emptyset$. -/
theorem solutionRegion_eq_empty_of_L_lt {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hLt : L < ‖x₂Star - x₁Star‖ * (1 / σ₁ + 1 / σ₂)⁻¹) :
    solutionRegion x₁Star x₂Star σ₁ σ₂ L = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hinv : 0 < 1 / σ₁ + 1 / σ₂ := by positivity
  have hlt := mul_lt_mul_of_pos_right hLt hinv
  rw [mul_assoc, inv_mul_cancel₀ hinv.ne', mul_one] at hlt
  linarith [dist_le_of_solutionRegion_nonempty hσ₁ hσ₂ hL ⟨x, hx⟩]

/-- Section 7.1 (eq. (37), first branch): for $n \ge 2$, $x_1^* \neq x_2^*$, and
$\|x_2^* - x_1^*\| (1/\sigma_1 + 1/\sigma_2)^{-1} \le L_1 < L_2$, $\mathcal{M}(L_1)$ is nonempty
and strictly contained in $\mathcal{M}(L_2)$. -/
theorem solutionRegion_ssubset_of_L_lt {n : ℕ} (hn : 2 ≤ n)
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L₁ L₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hL₁ : ‖x₂Star - x₁Star‖ * (1 / σ₁ + 1 / σ₂)⁻¹ ≤ L₁) (hL : L₁ < L₂) :
    (solutionRegion x₁Star x₂Star σ₁ σ₂ L₁).Nonempty ∧
      solutionRegion x₁Star x₂Star σ₁ σ₂ L₁ ⊂ solutionRegion x₁Star x₂Star σ₁ σ₂ L₂ := by
  have hinv : 0 < 1 / σ₁ + 1 / σ₂ := by positivity
  have hd_pos : 0 < ‖x₂Star - x₁Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (mul_pos hd_pos (inv_pos.mpr hinv)) hL₁
  have hL₂_pos : 0 < L₂ := hL₁_pos.trans hL
  have hdist : ‖x₂Star - x₁Star‖ ≤ L₁ * (1 / σ₁ + 1 / σ₂) := by
    have h1 := mul_le_mul_of_nonneg_right hL₁ hinv.le
    rwa [mul_assoc, inv_mul_cancel₀ hinv.ne', mul_one] at h1
  let p := oneShotPoint x₁Star x₂Star σ₁ σ₂
  have hp_mem := oneShotPoint_mem_solutionRegion_of_dist_le hσ₁ hσ₂ hdist
  refine ⟨⟨p, hp_mem⟩, solutionRegion_mono_L hL.le, fun hsub ↦ ?_⟩
  obtain ⟨e, he_norm, he_orth⟩ := exists_unit_orth hn (x₂Star - x₁Star)
  let ray : ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ p + h • e
  have hray_cont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have hsum : 0 < σ₁ + σ₂ := add_pos hσ₁ hσ₂
  have hray_sq : ∀ (xS : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      p - xS = c • (x₂Star - x₁Star) → ∀ h : ℝ, ‖ray h - xS‖ ^ 2 = ‖p - xS‖ ^ 2 + h ^ 2 := by
    intro xS c hc h
    have horth : ⟪p - xS, h • e⟫_ℝ = 0 := by
      rw [hc, real_inner_smul_left, real_inner_smul_right, he_orth, mul_zero, mul_zero]
    rw [show ray h - xS = (p - xS) + h • e by simp only [ray]; abel, norm_add_sq_real, horth,
      norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hray_ne : ∀ (xS : EuclideanSpace ℝ (Fin n)) (c : ℝ), c ≠ 0 →
      p - xS = c • (x₂Star - x₁Star) → ∀ h : ℝ, ray h ≠ xS := fun xS c hc hpc h heq ↦ by
    have hsq := hray_sq xS c hpc h
    have hp_pos : 0 < ‖p - xS‖ := by rw [hpc, norm_smul]; positivity
    rw [heq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
    nlinarith [sq_pos_of_pos hp_pos, sq_nonneg h]
  have hray1 := hray_sq x₁Star (σ₂ / (σ₁ + σ₂)) (oneShotPoint_sub_left x₁Star x₂Star hsum.ne')
  have hray_ne1 := hray_ne x₁Star _ (div_pos hσ₂ hsum).ne'
    (oneShotPoint_sub_left x₁Star x₂Star hsum.ne')
  have hray_ne2 := hray_ne x₂Star _ (neg_ne_zero.mpr (div_pos hσ₁ hsum).ne')
    (oneShotPoint_sub_right x₁Star x₂Star hsum.ne')
  let K : Set ℝ := ray ⁻¹' closedBall x₁Star (L₁ / σ₁) ∩ ray ⁻¹' closedBall x₂Star (L₁ / σ₂)
  let S : Set ℝ := {h : ℝ | ray h ∈ outerApprox x₁Star x₂Star σ₁ σ₂ L₁}
  have hK_sub : Set.MapsTo ray K (validDomain x₁Star x₂Star σ₁ σ₂ L₁) := fun h ⟨h1, h2⟩ ↦
    mem_validDomain_iff.mpr ⟨⟨h1, h2⟩, hray_ne1 h, hray_ne2 h⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S = K ∩ (fun h ↦ varphiGap x₁Star x₂Star σ₁ σ₂ L₁ (ray h)) ⁻¹' Set.Ici 0 := by
      ext h
      simp only [S, K, mem_inter_iff, mem_Ici, mem_preimage, mem_outerApprox_iff,
        mem_validDomain_iff, varphiGap_def, sub_nonneg, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, _, _⟩, hp⟩ ↦ ⟨⟨h1, h2⟩, hp⟩,
        fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨⟨h1, h2⟩, hray_ne1 h, hray_ne2 h⟩, hp⟩⟩
    rw [hS_eq]
    exact ((continuousOn_varphiGap hne σ₁ σ₂ L₁).comp hray_cont.continuousOn
      hK_sub).preimage_isClosed_of_isClosed ((isClosed_closedBall.preimage hray_cont).inter
        (isClosed_closedBall.preimage hray_cont)) isClosed_Ici
  have hS_ne : S.Nonempty := ⟨0, by
    simpa [S, ray] using solutionRegion_subset_outerApprox hne hσ₁ hσ₂ hL₁_pos hp_mem⟩
  have hS_bdd : BddAbove S := ⟨L₁ / σ₁, fun h hout ↦ by
    have hb1 : ‖ray h - x₁Star‖ ≤ L₁ / σ₁ := by
      simpa [mem_closedBall, dist_eq_norm] using (mem_validDomain_iff.mp hout.1).1.1
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb1 2, hray1 h, sq_nonneg ‖p - x₁Star‖,
      div_nonneg hL₁_pos.le hσ₁.le]⟩
  set hStar := sSup S
  have hhStar_out : ray hStar ∈ outerApprox x₁Star x₂Star σ₁ σ₂ L₁ := by
    have hmem : hStar ∈ S := by rw [← hS_closed.closure_eq]; exact csSup_mem_closure hS_ne hS_bdd
    exact hmem
  rcases mem_validDomain_iff.mp hhStar_out.1 with ⟨⟨hb1, hb2⟩, hne1, hne2⟩
  rw [mem_closedBall, dist_eq_norm] at hb1 hb2
  have hphi_inc : ∀ (xS : EuclideanSpace ℝ (Fin n)) (σ : ℝ), 0 < σ →
      0 < ‖ray hStar - xS‖ → ‖ray hStar - xS‖ ≤ L₁ / σ →
      phiTilde xS σ L₁ (ray hStar) < phiTilde xS σ L₂ (ray hStar) := fun xS σ hσ hd_p hd_le ↦ by
    have h1 : σ / L₁ * ‖ray hStar - xS‖ ≤ 1 := (mul_le_mul_of_nonneg_left hd_le
      (by positivity)).trans_eq (by field_simp [hσ.ne', hL₁_pos.ne'])
    have hlt := mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hσ hL₁_pos hL) hd_p
    exact Real.strictAntiOn_arccos
      ⟨by linarith [mul_nonneg (div_nonneg hσ.le hL₂_pos.le) hd_p.le], by linarith⟩
      ⟨by linarith [mul_nonneg (div_nonneg hσ.le hL₁_pos.le) hd_p.le], h1⟩ hlt
  have hgap_pos : 0 < varphiGap x₁Star x₂Star σ₁ σ₂ L₂ (ray hStar) := by
    have h1 := hphi_inc x₁Star σ₁ hσ₁ (norm_pos_iff.mpr (sub_ne_zero.mpr hne1)) hb1
    have h2 := hphi_inc x₂Star σ₂ hσ₂ (norm_pos_iff.mpr (sub_ne_zero.mpr hne2)) hb2
    rw [varphiGap_def]; linarith [hhStar_out.2]
  let U : Set ℝ := ray ⁻¹' ball x₁Star (L₂ / σ₁) ∩ ray ⁻¹' ball x₂Star (L₂ / σ₂)
  have hU_open : IsOpen U := (isOpen_ball.preimage hray_cont).inter (isOpen_ball.preimage hray_cont)
  have hhStar_U : hStar ∈ U :=
    ⟨by simpa [mem_ball, dist_eq_norm] using lt_of_le_of_lt hb1 (div_lt_div_of_pos_right hL hσ₁),
     by simpa [mem_ball, dist_eq_norm] using lt_of_le_of_lt hb2 (div_lt_div_of_pos_right hL hσ₂)⟩
  have hU_sub : Set.MapsTo ray U (validDomain x₁Star x₂Star σ₁ σ₂ L₂) := fun h ⟨h1, h2⟩ ↦
    mem_validDomain_iff.mpr ⟨⟨ball_subset_closedBall h1, ball_subset_closedBall h2⟩,
      hray_ne1 h, hray_ne2 h⟩
  have hev : ∀ᶠ h in 𝓝 hStar, h ∈ U ∧ 0 < varphiGap x₁Star x₂Star σ₁ σ₂ L₂ (ray h) :=
    Filter.inter_mem (hU_open.mem_nhds hhStar_U)
      ((((continuousOn_varphiGap hne σ₁ σ₂ L₂).comp hray_cont.continuousOn hU_sub).continuousAt
        (hU_open.mem_nhds hhStar_U)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hgap_pos))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball_ev⟩
  have hnext := hball_ev (y := hStar + δ / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have hmem_L₂ : ray (hStar + δ / 2) ∈ solutionRegion x₁Star x₂Star σ₁ σ₂ L₂ :=
    innerApprox_subset_solutionRegion hne hσ₁ hσ₂ hL₂_pos
      (Or.inl ⟨hU_sub hnext.1, by rw [varphiGap_def] at hnext; linarith [hnext.2]⟩)
  linarith [le_csSup hS_bdd (solutionRegion_subset_outerApprox hne hσ₁ hσ₂ hL₁_pos (hsub hmem_L₂))]

end MonotonicityInL

section UnboundedL

/-- Section 3.1: the exterior collinear rays $\{x : \exists k \notin (0, 1),\,
x - x_1^* = k (x_2^* - x_1^*)\}$ excluded from $\bigcup_{L > 0} \mathcal{M}(L)$. -/
def exteriorLineSet {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ k : ℝ, k ∉ Set.Ioo (0 : ℝ) 1 ∧ x - x₁Star = k • (x₂Star - x₁Star)}

@[simp]
theorem mem_exteriorLineSet_iff {n : ℕ} {x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)} :
    x ∈ exteriorLineSet x₁Star x₂Star ↔
      ∃ k : ℝ, k ∉ Set.Ioo (0 : ℝ) 1 ∧ x - x₁Star = k • (x₂Star - x₁Star) :=
  Iff.rfl

/-- Section 3.1 (repaired unbounded-$L$ characterization):
$\bigcup_{L > 0} \mathcal{M}(x_1^*, x_2^*, \sigma_1, \sigma_2, L) =
\mathcal{L}_{\mathrm{ext}}(x_1^*, x_2^*)^c$. -/
theorem iUnion_solutionRegion_eq_compl_exteriorLineSet {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (⋃ (L : ℝ) (_ : 0 < L), solutionRegion x₁Star x₂Star σ₁ σ₂ L) =
      (exteriorLineSet x₁Star x₂Star)ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_exteriorLineSet_iff]
  constructor
  · rintro ⟨L, hL, hx⟩ ⟨k, hk_not, heq⟩
    have hx1 : x ≠ x₁Star := fun h ↦ x₁Star_not_mem_solutionRegion hne hσ₁ hσ₂ hL (h ▸ hx)
    have hx2 : x ≠ x₂Star := fun h ↦ x₂Star_not_mem_solutionRegion hne hσ₁ hσ₂ hL (h ▸ hx)
    have hk0 : k ≠ 0 := fun h0 ↦ hx1 (by rw [h0, zero_smul, sub_eq_zero] at heq; exact heq)
    have hk1 : k ≠ 1 := fun h1 ↦ hx2 (by rw [h1, one_smul] at heq; exact sub_left_inj.mp heq)
    have hc_pos : 0 < (k - 1) / k := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hk_not
      rcases hk_not with hle | hge
      · exact div_pos_of_neg_of_neg (by linarith [lt_of_le_of_ne hle hk0]) (lt_of_le_of_ne hle hk0)
      · exact div_pos (by linarith [lt_of_le_of_ne hge hk1.symm])
          (by linarith [lt_of_le_of_ne hge hk1.symm])
    rcases hx with ⟨f₁, hf₁, f₂, hf₂, hgrad, -, -⟩
    have hi1 := inner_gradient_ge_of_mem_strongConvexClass hσ₁.le hf₁ x
    have hi2 := inner_gradient_ge_of_mem_strongConvexClass hσ₂.le hf₂ x
    have hd1 : 0 < σ₁ * ‖x - x₁Star‖ ^ 2 :=
      mul_pos hσ₁ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx1)))
    have hd2 : 0 < σ₂ * ‖x - x₂Star‖ ^ 2 :=
      mul_pos hσ₂ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx2)))
    have hcol : x - x₂Star = ((k - 1) / k) • (x - x₁Star) := by
      have hsub2 : x - x₂Star = (k - 1) • (x₂Star - x₁Star) := by
        rw [show x - x₂Star = (x - x₁Star) - (x₂Star - x₁Star) by abel, heq, sub_smul, one_smul]
      rw [heq, hsub2, smul_smul, div_mul_cancel₀ _ hk0]
    have hcontra : ⟪gradient f₂ x, x - x₂Star⟫_ℝ =
        -((k - 1) / k) * ⟪gradient f₁ x, x - x₁Star⟫_ℝ := by
      rw [show gradient f₂ x = -gradient f₁ x by rw [hgrad, neg_neg], hcol, inner_neg_left,
        real_inner_smul_right]; ring
    nlinarith
  · intro hnot
    have hx1 : x ≠ x₁Star := fun h ↦ hnot ⟨0, by simp, by simp [h]⟩
    have hx2 : x ≠ x₂Star := fun h ↦ hnot ⟨1, by simp, by simp [h]⟩
    have hd1_pos : 0 < ‖x - x₁Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hd2_pos : 0 < ‖x - x₂Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
    have hψ_mem := psiAngle_mem_Icc hne hx1 hx2
    have hψ_lt_pi : psiAngle x₁Star x₂Star x < Real.pi := by
      refine lt_of_le_of_ne hψ_mem.2 fun hpi ↦ hnot ?_
      rw [psiAngle_eq_angle_unitDir_neg hne hx1 hx2] at hpi
      have hu1 := norm_unitDir' hx1; have hu2 := norm_unitDir' hx2
      have hcos : Real.cos (angle (unitDir x₁Star x) (-unitDir x₂Star x)) = -1 := by
        rw [hpi, Real.cos_pi]
      rw [cos_angle, norm_neg, hu1, hu2, mul_one, div_one, inner_neg_right] at hcos
      have hu_eq : unitDir x₁Star x = unitDir x₂Star x := sub_eq_zero.mp <| norm_eq_zero.mp <|
        sq_eq_zero_iff.mp <| by rw [norm_sub_sq_real, hu1, hu2]; linarith
      have hd_ne : ‖x - x₁Star‖ ≠ ‖x - x₂Star‖ := fun hdeq ↦ hne <| sub_right_inj.mp <| by
        have h1 : ‖x - x₁Star‖ • unitDir x₁Star x = ‖x - x₂Star‖ • unitDir x₂Star x := by
          rw [hdeq, hu_eq]
        simpa only [unitDir_def, smul_smul, mul_inv_cancel₀ hd1_pos.ne',
          mul_inv_cancel₀ hd2_pos.ne', one_smul] using h1
      have hscale : ‖x - x₂Star‖ • (x - x₁Star) = ‖x - x₁Star‖ • (x - x₂Star) := by
        have h1 := congrArg ((‖x - x₁Star‖ * ‖x - x₂Star‖) • ·) hu_eq
        simp only [unitDir_def, smul_smul] at h1
        rwa [show ‖x - x₁Star‖ * ‖x - x₂Star‖ * ‖x - x₁Star‖⁻¹ = ‖x - x₂Star‖ by
            field_simp [hd1_pos.ne'],
          show ‖x - x₁Star‖ * ‖x - x₂Star‖ * ‖x - x₂Star‖⁻¹ = ‖x - x₁Star‖ by
            field_simp [hd2_pos.ne']] at h1
      refine ⟨‖x - x₁Star‖ / (‖x - x₁Star‖ - ‖x - x₂Star‖), ?_, ?_⟩
      · simp only [Set.mem_Ioo, not_and_or, not_lt]
        rcases lt_or_gt_of_ne hd_ne with hlt | hgt
        · exact Or.inl (div_neg_of_pos_of_neg hd1_pos (sub_neg.mpr hlt)).le
        · exact Or.inr ((le_div_iff₀ (sub_pos.mpr hgt)).mpr (by linarith))
      · have hlin : (‖x - x₁Star‖ - ‖x - x₂Star‖) • (x - x₁Star) =
            ‖x - x₁Star‖ • (x₂Star - x₁Star) := by
          rw [sub_smul, hscale, ← smul_sub]; congr 1; abel
        have h1 := congrArg ((‖x - x₁Star‖ - ‖x - x₂Star‖)⁻¹ • ·) hlin
        simp only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hd_ne), one_smul] at h1
        exact h1.trans (by rw [div_eq_inv_mul])
    set θ : ℝ := (Real.pi - psiAngle x₁Star x₂Star x) / 2
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
      (half_pos (sub_pos.mpr hψ_lt_pi)) (by dsimp only [θ]; linarith [hψ_mem.1, Real.pi_pos])
    set L : ℝ := max (σ₁ * ‖x - x₁Star‖) (σ₂ * ‖x - x₂Star‖) / Real.sin θ + 1
    have hL_pos : 0 < L := by positivity
    have hphi_gt : ∀ (xS : EuclideanSpace ℝ (Fin n)) (σ : ℝ), 0 < σ →
        σ * ‖x - xS‖ ≤ max (σ₁ * ‖x - x₁Star‖) (σ₂ * ‖x - x₂Star‖) →
        x ∈ closedBall xS (L / σ) ∧ psiAngle x₁Star x₂Star x / 2 < phiTilde xS σ L x := by
      intro xS σ hσ hle_max
      have hmul_lt : σ * ‖x - xS‖ < L * Real.sin θ := by
        have : L * Real.sin θ = max (σ₁ * ‖x - x₁Star‖) (σ₂ * ‖x - x₂Star‖) + Real.sin θ := by
          dsimp only [L]; field_simp [hsin_pos.ne']
        linarith
      refine ⟨by rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hσ]; nlinarith [Real.sin_le_one θ],
        ?_⟩
      have hcos_eq : Real.cos (psiAngle x₁Star x₂Star x / 2) = Real.sin θ := by
        rw [show psiAngle x₁Star x₂Star x / 2 = Real.pi / 2 - θ by dsimp only [θ]; ring,
          Real.cos_pi_div_two_sub]
      have harg_lt : σ / L * ‖x - xS‖ < Real.cos (psiAngle x₁Star x₂Star x / 2) := by
        rw [hcos_eq, div_mul_eq_mul_div, div_lt_iff₀ hL_pos]; linarith
      have harc := Real.strictAntiOn_arccos
        ⟨by linarith [mul_nonneg (div_nonneg hσ.le hL_pos.le) (norm_nonneg (x - xS))],
          by linarith [Real.cos_le_one (psiAngle x₁Star x₂Star x / 2)]⟩
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ harg_lt
      rwa [Real.arccos_cos (by linarith [hψ_mem.1]) (by linarith [hψ_mem.2, Real.pi_pos])] at harc
    obtain ⟨hb1, hgt1⟩ := hphi_gt x₁Star σ₁ hσ₁ (le_max_left _ _)
    obtain ⟨hb2, hgt2⟩ := hphi_gt x₂Star σ₂ hσ₂ (le_max_right _ _)
    exact ⟨L, hL_pos, innerApprox_subset_solutionRegion hne hσ₁ hσ₂ hL_pos
      (Or.inl ⟨mem_validDomain_iff.mpr ⟨⟨hb1, hb2⟩, hx1, hx2⟩, by linarith⟩)⟩

/-- Section 3.1: for $n \ge 2$, $\mathcal{L}_{\mathrm{ext}}$ has Lebesgue measure zero. -/
theorem volume_exteriorLineSet_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} :
    volume (exteriorLineSet x₁Star x₂Star) = 0 := by
  let dir : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {x₂Star - x₁Star}
  let aff : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' x₁Star dir
  have haff_ne : aff ≠ ⊤ := fun htop ↦ by
    have hdir_top : dir = ⊤ := by simpa [aff] using congrArg AffineSubspace.direction htop
    have hfin : Module.finrank ℝ dir ≤ 1 := by
      simpa using finrank_span_le_card ({x₂Star - x₁Star} : Set (EuclideanSpace ℝ (Fin n)))
    rw [hdir_top, finrank_top, finrank_euclideanSpace_fin] at hfin; omega
  have hsub : exteriorLineSet x₁Star x₂Star ⊆ (aff : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro x ⟨k, -, heq⟩
    change x ∈ AffineSubspace.mk' x₁Star dir
    rw [AffineSubspace.mem_mk', vsub_eq_sub, heq]
    exact Submodule.smul_mem dir k (Submodule.subset_span (Set.mem_singleton _))
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume aff haff_ne)

end UnboundedL

section CorrespondenceTheorem

/-- Inclusion of the quadratic correspondence fiber in the general strongly convex fiber. -/
theorem quadPairs_subset_funcPairs {n : ℕ} [NeZero n]
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (x : EuclideanSpace ℝ (Fin n)) :
    quadPairs x₁Star x₂Star σ₁ σ₂ L x ⊆ funcPairs x₁Star x₂Star σ₁ σ₂ L x := by
  rintro ⟨f₁, f₂⟩ ⟨⟨s₁, hs₁, hf₁⟩, ⟨s₂, hs₂, hf₂⟩, hgrad, hnorm, hle⟩
  exact ⟨strongConvexClass_mono hs₁ (quadClass_subset_strongConvexClass (hσ₁.trans hs₁) hf₁),
    strongConvexClass_mono hs₂ (quadClass_subset_strongConvexClass (hσ₂.trans hs₂) hf₂),
    hgrad, hnorm, hle⟩

/-- Upper bound: every correspondence fiber $\mathcal{F}_{\mathcal{S}}(x)$ has cardinality
$\le \mathfrak{c}$. -/
theorem card_funcPairs_le_continuum {n : ℕ}
    (x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Cardinal.mk (funcPairs x₁Star x₂Star σ₁ σ₂ L x) ≤ Cardinal.continuum := by
  let emb : funcPairs x₁Star x₂Star σ₁ σ₂ L x →
      {f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f} ×
        {f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f} :=
    fun p ↦ (⟨p.1.1, p.2.1.1.continuous⟩, ⟨p.1.2, p.2.2.1.1.continuous⟩)
  have hemb_inj : Function.Injective emb := fun p q hpq ↦
    Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) hpq) (congrArg (fun z ↦ z.2.1) hpq))
  calc Cardinal.mk (funcPairs x₁Star x₂Star σ₁ σ₂ L x)
      ≤ Cardinal.mk ({f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f} ×
          {f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f}) :=
        Cardinal.mk_le_of_injective hemb_inj
    _ = Cardinal.mk {f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f} *
          Cardinal.mk {f : EuclideanSpace ℝ (Fin n) → ℝ // Continuous f} := by
        simp [Cardinal.mk_prod]
    _ ≤ Cardinal.continuum * Cardinal.continuum :=
        mul_le_mul' (card_continuous_le_continuum n) (card_continuous_le_continuum n)
    _ = Cardinal.continuum := Cardinal.continuum_mul_self

/-- On the open strict core $\mathcal{A}_1 = \widetilde{\mathcal{T}} \cap (\mathcal{B}_1 \cap
\mathcal{B}_2)$, $\mathcal{F}_{\mathcal{Q}}(x)$ has cardinality $\mathfrak{c}$ (via 2D gradient
rotation for $n \ge 2$ and isotropic scaling for $n = 1$). -/
theorem card_quadPairs_eq_continuum_of_mem {n : ℕ} [NeZero n]
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ strictAngleSet x₁Star x₂Star σ₁ σ₂ L ∩
      (ball x₁Star (L / σ₁) ∩ ball x₂Star (L / σ₂))) :
    Cardinal.mk (quadPairs x₁Star x₂Star σ₁ σ₂ L x) = Cardinal.continuum := by
  apply le_antisymm ((Cardinal.mk_le_mk_of_subset
    (quadPairs_subset_funcPairs hσ₁.le hσ₂.le x)).trans
      (card_funcPairs_le_continuum x₁Star x₂Star σ₁ σ₂ L x))
  rcases hx with ⟨⟨hx_dom, hstrict⟩, hx_b1, hx_b2⟩
  rcases mem_validDomain_iff.mp hx_dom with ⟨⟨hx_cb1, hx_cb2⟩, hx1, hx2⟩
  rw [mem_ball, dist_eq_norm] at hx_b1 hx_b2
  have hd1 : 0 < ‖x - x₁Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hd2 : 0 < ‖x - x₂Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
  by_cases hn2 : 2 ≤ n
  · have hφ_pos : ∀ (xS : EuclideanSpace ℝ (Fin n)) (σ : ℝ), 0 < σ → ‖x - xS‖ < L / σ →
        0 < phiTilde xS σ L x := fun xS σ hσ hb ↦ by
      rw [phiTilde_def, Real.arccos_pos]
      exact (mul_lt_mul_of_pos_left hb (div_pos hσ hL)).trans_eq (by field_simp [hσ.ne', hL.ne'])
    obtain ⟨g, hg_norm, hang1, hang2⟩ := exists_grad_with_strict_angles hne hσ₁ hσ₂ hL hx_dom
      (hφ_pos x₁Star σ₁ hσ₁ hx_b1) (hφ_pos x₂Star σ₂ hσ₂ hx_b2) (by rw [varphiGap_def]; linarith)
    obtain ⟨e, he_norm, hge⟩ := exists_unit_orth hn2 g
    let gRot : ℝ → EuclideanSpace ℝ (Fin n) := fun δ ↦ Real.cos δ • g + (L * Real.sin δ) • e
    have hgRot_norm : ∀ δ : ℝ, ‖gRot δ‖ = L := fun δ ↦ by
      have hsq : ‖gRot δ‖ ^ 2 = L ^ 2 := by
        have horth : ⟪Real.cos δ • g, (L * Real.sin δ) • e⟫_ℝ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, hge, mul_zero, mul_zero]
        rw [norm_add_sq_real, horth, norm_smul, norm_smul, hg_norm, he_norm, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
        nlinarith [Real.cos_sq_add_sin_sq δ]
      nlinarith [norm_nonneg (gRot δ)]
    set d₁ : ℝ := (phiTilde x₁Star σ₁ L x - angle g (x - x₁Star)) / 2
    set d₂ : ℝ := (phiTilde x₂Star σ₂ L x - angle (-g) (x - x₂Star)) / 2
    set δ' : ℝ := min d₁ (min d₂ (Real.pi / 4))
    have hδ'_pos : 0 < δ' := lt_min (half_pos (sub_pos.mpr hang1))
      (lt_min (half_pos (sub_pos.mpr hang2)) (by positivity))
    have hδ'_le_pi : δ' ≤ Real.pi / 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith [Real.pi_pos])
    have hang_rot : ∀ δ ∈ Set.Icc (-δ') δ', angle (gRot δ) g = |δ| := fun δ ⟨hlo, hhi⟩ ↦ by
      have habs : |δ| ≤ Real.pi / 2 := (abs_le.mpr ⟨hlo, hhi⟩).trans hδ'_le_pi
      apply Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
        ⟨abs_nonneg δ, habs.trans (by linarith [Real.pi_pos])⟩
      rw [cos_angle, hgRot_norm δ, hg_norm, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hg_norm, real_inner_comm g e, hge,
        mul_zero, add_zero, Real.cos_abs]
      field_simp [hL.ne']
    have hex_pair : ∀ δ : Set.Icc (-δ') δ',
        ∃ p ∈ quadPairs x₁Star x₂Star σ₁ σ₂ L x, gradient p.1 x = gRot δ.1 := by
      intro ⟨δ, hδ⟩
      have habs : |δ| ≤ δ' := abs_le.mpr hδ
      have h1 : angle (gRot δ) (x - x₁Star) < phiTilde x₁Star σ₁ L x := by
        have htri := angle_le_angle_add_angle (gRot δ) g (x - x₁Star)
        have hle1 : δ' ≤ d₁ := min_le_left _ _
        rw [hang_rot δ hδ] at htri; dsimp only [d₁] at hle1; linarith
      have h2 : angle (-gRot δ) (x - x₂Star) < phiTilde x₂Star σ₂ L x := by
        have htri := angle_le_angle_add_angle (-gRot δ) (-g) (x - x₂Star)
        have hle2 : δ' ≤ d₂ := (min_le_right _ _).trans (min_le_left _ _)
        rw [angle_neg_neg, hang_rot δ hδ] at htri; dsimp only [d₂] at hle2; linarith
      obtain ⟨f₁, hf₁, hg₁⟩ := (exists_iUnion_quadClass_grad_iff hn2 hx1 hσ₁ hL (hgRot_norm δ)).mpr
        ⟨hx_cb1, Or.inr ⟨angle_nonneg _ _, by simpa [phiTilde_def] using h1⟩⟩
      obtain ⟨f₂, hf₂, hg₂⟩ := (exists_iUnion_quadClass_grad_iff hn2 hx2 hσ₂ hL
        (by rw [norm_neg]; exact hgRot_norm δ)).mpr
          ⟨hx_cb2, Or.inr ⟨angle_nonneg _ _, by simpa [phiTilde_def] using h2⟩⟩
      simp only [Set.mem_iUnion, exists_prop] at hf₁ hf₂
      exact ⟨(f₁, f₂), ⟨hf₁, hf₂, by rw [hg₁, hg₂, neg_neg], by rw [hg₁, hg₂, norm_neg],
        by rw [hg₁, hgRot_norm δ]⟩, hg₁⟩
    let Φ : Set.Icc (-δ') δ' → quadPairs x₁Star x₂Star σ₁ σ₂ L x :=
      fun δ ↦ ⟨Classical.choose (hex_pair δ), (Classical.choose_spec (hex_pair δ)).1⟩
    have hΦ_inj : Function.Injective Φ := fun δ₁ δ₂ hEq ↦ by
      have hgrad_eq : gRot δ₁.1 = gRot δ₂.1 := by
        rw [← (Classical.choose_spec (hex_pair δ₁)).2, ← (Classical.choose_spec (hex_pair δ₂)).2]
        exact congrArg (fun p : quadPairs x₁Star x₂Star σ₁ σ₂ L x ↦ gradient p.1.1 x) hEq
      have hinner : ∀ δ : ℝ, ⟪gRot δ, e⟫_ℝ = L * Real.sin δ := fun δ ↦ by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hge,
          real_inner_self_eq_norm_sq, he_norm]; ring
      have hsin := mul_left_cancel₀ hL.ne'
        (by simpa [hinner] using congrArg (fun v ↦ ⟪v, e⟫_ℝ) hgrad_eq)
      exact Subtype.ext <| Real.injOn_sin
        ⟨by linarith [δ₁.2.1], by linarith [δ₁.2.2]⟩
        ⟨by linarith [δ₂.2.1], by linarith [δ₂.2.2]⟩ hsin
    calc Cardinal.continuum
        = Cardinal.mk (Set.Icc (-δ') δ') := (Cardinal.mk_Icc_real (by linarith)).symm
      _ ≤ Cardinal.mk (quadPairs x₁Star x₂Star σ₁ σ₂ L x) := Cardinal.mk_le_of_injective hΦ_inj
  · have hn1 : n = 1 := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    subst hn1
    let u : EuclideanSpace ℝ (Fin 1) := unitDir x₁Star x
    let w : EuclideanSpace ℝ (Fin 1) := -unitDir x₂Star x
    have hu_norm : ‖u‖ = 1 := norm_unitDir' hx1
    have hw_norm : ‖w‖ = 1 := by rw [norm_neg]; exact norm_unitDir' hx2
    have huw_one : ⟪u, w⟫_ℝ = 1 := by
      have hsq : ⟪u, w⟫_ℝ ^ 2 = 1 := by
        have h1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = 1 → (z 0) ^ 2 = 1 := fun z hz ↦ by
          have := EuclideanSpace.norm_sq_eq z
          rw [hz, Fin.sum_univ_one] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
        have huw : ⟪u, w⟫_ℝ = u 0 * w 0 := by simp [PiLp.inner_apply, mul_comm]
        rw [huw]; nlinarith [h1 u hu_norm, h1 w hw_norm]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact h1
      · exfalso
        have hcos : Real.cos (psiAngle x₁Star x₂Star x) = Real.cos Real.pi := by
          rw [psiAngle_eq_angle_unitDir_neg hne hx1 hx2, cos_angle, hu_norm, hw_norm,
            mul_one, div_one, hm1, Real.cos_pi]
        have hpi := Real.injOn_cos (psiAngle_mem_Icc hne hx1 hx2) ⟨Real.pi_pos.le, le_rfl⟩ hcos
        linarith [(phiTilde_mem_Icc hσ₁ hL hx_cb1).2, (phiTilde_mem_Icc hσ₂ hL hx_cb2).2]
    have hu_eq_w : u = w := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sub_sq_real, hu_norm, hw_norm, huw_one]; ring
    set l₀ : ℝ := max (σ₁ * ‖x - x₁Star‖) (σ₂ * ‖x - x₂Star‖)
    have hl₀_pos : 0 < l₀ := lt_of_lt_of_le (mul_pos hσ₁ hd1) (le_max_left _ _)
    have hl₀_lt : l₀ < L := max_lt ((lt_div_iff₀' hσ₁).mp hx_b1) ((lt_div_iff₀' hσ₂).mp hx_b2)
    let Φ : Set.Icc l₀ L → quadPairs x₁Star x₂Star σ₁ σ₂ L x := fun ⟨l, hl_lo, hl_hi⟩ ↦
      ⟨(isoQuad x₁Star (l / ‖x - x₁Star‖), isoQuad x₂Star (l / ‖x - x₂Star‖)), by
        have hg₁ : gradient (isoQuad x₁Star (l / ‖x - x₁Star‖)) x = l • u := by
          rw [gradient_isoQuad, div_eq_mul_inv, mul_smul]; rfl
        have hg₂ : gradient (isoQuad x₂Star (l / ‖x - x₂Star‖)) x = -(l • u) := by
          rw [gradient_isoQuad, div_eq_mul_inv, mul_smul,
            show ‖x - x₂Star‖⁻¹ • (x - x₂Star) = -w by simp [w, unitDir_def], ← hu_eq_w, smul_neg]
        refine ⟨⟨_, (le_div_iff₀ hd1).mpr ((le_max_left _ _).trans hl_lo),
            isoQuad_mem_quadClass x₁Star _⟩,
          ⟨_, (le_div_iff₀ hd2).mpr ((le_max_right _ _).trans hl_lo),
            isoQuad_mem_quadClass x₂Star _⟩,
          by rw [hg₁, hg₂, neg_neg], by rw [hg₁, hg₂, norm_neg], ?_⟩
        rw [hg₁, norm_smul, Real.norm_of_nonneg (hl₀_pos.le.trans hl_lo), hu_norm, mul_one]
        exact hl_hi⟩
    have hΦ_inj : Function.Injective Φ := fun ⟨l₁, h1_lo, _⟩ ⟨l₂, h2_lo, _⟩ hEq ↦ by
      have hnorm : ∀ l : ℝ, 0 < l → ‖gradient (isoQuad x₁Star (l / ‖x - x₁Star‖)) x‖ = l :=
        fun l hl ↦ by rw [gradient_isoQuad, norm_smul,
          Real.norm_of_nonneg (div_nonneg hl.le hd1.le), div_mul_cancel₀ _ hd1.ne']
      have hgrad := congrArg (fun p : quadPairs x₁Star x₂Star σ₁ σ₂ L x ↦ ‖gradient p.1.1 x‖) hEq
      exact Subtype.ext <| by
        simpa [Φ, hnorm l₁ (hl₀_pos.trans_le h1_lo), hnorm l₂ (hl₀_pos.trans_le h2_lo)] using hgrad
    calc Cardinal.continuum
        = Cardinal.mk (Set.Icc l₀ L) := (Cardinal.mk_Icc_real hl₀_lt).symm
      _ ≤ Cardinal.mk (quadPairs x₁Star x₂Star σ₁ σ₂ L x) := Cardinal.mk_le_of_injective hΦ_inj

/-- On $\mathcal{A}_1$, the general fiber $\mathcal{F}_{\mathcal{S}}(x)$ has cardinality
$\mathfrak{c}$. -/
theorem card_funcPairs_eq_continuum_of_mem {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ strictAngleSet x₁Star x₂Star σ₁ σ₂ L ∩
      (ball x₁Star (L / σ₁) ∩ ball x₂Star (L / σ₂))) :
    Cardinal.mk (funcPairs x₁Star x₂Star σ₁ σ₂ L x) = Cardinal.continuum := by
  have : NeZero n := ⟨by intro hn0; subst hn0; exact hne (Subsingleton.elim _ _)⟩
  exact le_antisymm (card_funcPairs_le_continuum x₁Star x₂Star σ₁ σ₂ L x)
    (card_quadPairs_eq_continuum_of_mem hne hσ₁ hσ₂ hL hx ▸
      Cardinal.mk_le_mk_of_subset (quadPairs_subset_funcPairs hσ₁.le hσ₂.le x))

/-- Measure zero of $\{x \in \mathrm{dom}(\varphi) : \varphi(x) = 0\}$ for general $x_1^* \neq
x_2^*$ (by affine-isometry transport of Lemma A.1). -/
theorem volume_varphiGap_zero_eq_zero {n : ℕ} [NeZero n]
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    volume {x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L |
      varphiGap x₁Star x₂Star σ₁ σ₂ L x = 0} = 0 := by
  obtain ⟨hr, U, b, hU1, hU2⟩ := exists_affine_isometry_to_canonical hne
  generalize hr_def : ‖x₂Star - x₁Star‖ / 2 = r at hr hU1 hU2
  let S_can : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L |
      varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L y = 0}
  have hS_can_zero : volume S_can = 0 := by
    dsimp only [S_can]; rw [← algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL]
    exact volume_algBoundarySet_eq_zero hr hσ₁ hσ₂ hL
  let invT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ U.symm (x + (-b))
  have hS_eq : {x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L |
      varphiGap x₁Star x₂Star σ₁ σ₂ L x = 0} = invT ⁻¹' S_can := by
    ext x
    have hx_eq : U (invT x) + b = x := by simp [invT]
    have hsub : ∀ p, x - (U p + b) = U (invT x - p) := fun p ↦ by
      calc x - (U p + b) = (U (invT x) + b) - (U p + b) := by rw [hx_eq]
        _ = U (invT x - p) := by rw [add_sub_add_right_eq_sub, ← map_sub]
    have hsub1 : x - x₁Star = U (invT x - canonicalX1 r) := hU1 ▸ hsub (canonicalX1 r)
    have hsub2 : x - x₂Star = U (invT x - canonicalX2 r) := hU2 ▸ hsub (canonicalX2 r)
    have h12 : x₂Star - x₁Star = U (canonicalX2 r - canonicalX1 r) := by
      rw [← hU1, ← hU2, add_sub_add_right_eq_sub, ← map_sub]
    have hne1 : x ≠ x₁Star ↔ invT x ≠ canonicalX1 r := by
      rw [ne_eq, ne_eq, ← sub_eq_zero, hsub1, map_eq_zero_iff U U.injective, sub_eq_zero]
    have hne2 : x ≠ x₂Star ↔ invT x ≠ canonicalX2 r := by
      rw [ne_eq, ne_eq, ← sub_eq_zero, hsub2, map_eq_zero_iff U U.injective, sub_eq_zero]
    have hlie : ∀ u v, angle (U u) (U v) = angle u v := U.toLinearIsometry.angle_map
    simp only [S_can, mem_preimage, Set.mem_ofPred_eq, mem_validDomain_iff, mem_closedBall,
      dist_eq_norm, varphiGap_def, phiTilde_def, psiAngle_def, alphaAngle_def,
      hsub1, hsub2, h12, U.norm_map, hlie, hne1, hne2]
  have hmp : MeasurePreserving invT volume volume :=
    U.symm.measurePreserving.comp (measurePreserving_add_right volume (-b))
  rw [hS_eq, hmp.measure_preimage (NullMeasurableSet.of_null hS_can_zero), hS_can_zero]

/-- Quadratic-fiber strengthening of Theorem 7.1 (`thm: correspondance`): for almost every
$x \in \mathcal{M}$, $|\mathcal{F}_{\mathcal{Q}}(x)| = \mathfrak{c}$. -/
theorem card_quadPairs_eq_continuum_ae {n : ℕ} [NeZero n]
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    ∀ᵐ x ∂(volume.restrict (solutionRegion x₁Star x₂Star σ₁ σ₂ L)),
      Cardinal.mk (quadPairs x₁Star x₂Star σ₁ σ₂ L x) = Cardinal.continuum := by
  let A₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    strictAngleSet x₁Star x₂Star σ₁ σ₂ L ∩ (ball x₁Star (L / σ₁) ∩ ball x₂Star (L / σ₂))
  let A₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L | varphiGap x₁Star x₂Star σ₁ σ₂ L x = 0} ∪
      (sphere x₁Star (L / σ₁) ∪ sphere x₂Star (L / σ₂))
  have hM_sub : solutionRegion x₁Star x₂Star σ₁ σ₂ L ⊆ A₁ ∪ A₂ := by
    intro x hx
    have hout := solutionRegion_subset_outerApprox hne hσ₁ hσ₂ hL hx
    rcases mem_validDomain_iff.mp hout.1 with ⟨⟨hb1, hb2⟩, -, -⟩
    rw [mem_closedBall, dist_eq_norm] at hb1 hb2
    rcases eq_or_lt_of_le (show 0 ≤ varphiGap x₁Star x₂Star σ₁ σ₂ L x by
      rw [varphiGap_def]; linarith [hout.2]) with h0 | hpos
    · exact Or.inr (Or.inl ⟨hout.1, h0.symm⟩)
    · rcases eq_or_lt_of_le hb1 with h1eq | h1lt
      · exact Or.inr (Or.inr (Or.inl (by simpa [mem_sphere, dist_eq_norm] using h1eq)))
      · rcases eq_or_lt_of_le hb2 with h2eq | h2lt
        · exact Or.inr (Or.inr (Or.inr (by simpa [mem_sphere, dist_eq_norm] using h2eq)))
        · exact Or.inl ⟨⟨hout.1, by rw [varphiGap_def] at hpos; linarith⟩,
            by simpa [mem_ball, dist_eq_norm] using h1lt,
            by simpa [mem_ball, dist_eq_norm] using h2lt⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (ball x₁Star (L / σ₁) ∩ ball x₂Star (L / σ₂)) \ {x₁Star, x₂Star}
  have hU_open : IsOpen U :=
    (isOpen_ball.inter isOpen_ball).sdiff (isClosed_singleton.union isClosed_singleton)
  have hU_sub : U ⊆ validDomain x₁Star x₂Star σ₁ σ₂ L := fun x ⟨⟨h1, h2⟩, hne12⟩ ↦
    mem_validDomain_iff.mpr ⟨⟨ball_subset_closedBall h1, ball_subset_closedBall h2⟩,
      fun h ↦ hne12 (Or.inl h), fun h ↦ hne12 (Or.inr h)⟩
  have hA₁_open : IsOpen A₁ := by
    have hA₁_eq : A₁ = U ∩ (varphiGap x₁Star x₂Star σ₁ σ₂ L) ⁻¹' Set.Ioi 0 := by
      ext x
      simp only [A₁, U, mem_inter_iff, mem_strictAngleSet_iff, mem_validDomain_iff, Set.mem_sdiff,
        mem_insert_iff, mem_singleton_iff, not_or, mem_preimage, mem_Ioi, varphiGap_def, sub_pos]
      exact ⟨fun ⟨⟨⟨_, hx1, hx2⟩, hlt⟩, hb1, hb2⟩ ↦ ⟨⟨⟨hb1, hb2⟩, hx1, hx2⟩, hlt⟩,
        fun ⟨⟨⟨hb1, hb2⟩, hx1, hx2⟩, hlt⟩ ↦
          ⟨⟨⟨⟨ball_subset_closedBall hb1, ball_subset_closedBall hb2⟩, hx1, hx2⟩, hlt⟩, hb1, hb2⟩⟩
    rw [hA₁_eq, isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxpos⟩
    have hcont := ((continuousOn_varphiGap hne σ₁ σ₂ L).mono hU_sub).continuousAt
      (hU_open.mem_nhds hxU)
    exact Filter.inter_mem (hU_open.mem_nhds hxU)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hxpos))
  have hA₂_zero : volume A₂ = 0 :=
    measure_union_null (volume_varphiGap_zero_eq_zero hne hσ₁ hσ₂ hL)
      (measure_union_null (Measure.addHaar_sphere_of_ne_zero volume x₁Star (div_pos hL hσ₁).ne')
        (Measure.addHaar_sphere_of_ne_zero volume x₂Star (div_pos hL hσ₂).ne'))
  refine ae_restrict_of_ae_restrict_of_subset hM_sub ?_
  rw [ae_restrict_union_iff]
  exact ⟨ae_restrict_of_forall_mem hA₁_open.measurableSet fun _ hx ↦
      card_quadPairs_eq_continuum_of_mem hne hσ₁ hσ₂ hL hx,
    by rw [Measure.restrict_eq_zero.mpr hA₂_zero]; simp⟩

/-- Theorem 7.1 (`thm: correspondance`): for almost every $x \in \mathcal{M}$,
$|\mathcal{F}_{\mathcal{S}}(x)| = \mathfrak{c}$. -/
theorem card_funcPairs_eq_continuum_ae {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    ∀ᵐ x ∂(volume.restrict (solutionRegion x₁Star x₂Star σ₁ σ₂ L)),
      Cardinal.mk (funcPairs x₁Star x₂Star σ₁ σ₂ L x) = Cardinal.continuum := by
  have : NeZero n := ⟨by intro hn0; subst hn0; exact hne (Subsingleton.elim _ _)⟩
  exact (card_quadPairs_eq_continuum_ae hne hσ₁ hσ₂ hL).mono fun x hx ↦
    le_antisymm (card_funcPairs_le_continuum x₁Star x₂Star σ₁ σ₂ L x)
      (hx ▸ Cardinal.mk_le_mk_of_subset (quadPairs_subset_funcPairs hσ₁.le hσ₂.le x))

end CorrespondenceTheorem

section ErrataDim1StrictInclusion

/-- Counterexample witness for eq. (37) (`eqn: L increase`) in dimension $n = 1$: with
$x_1^* = (-1)$ and $x_2^* = (1)$ in $\mathbb{R}^1$ and $\sigma_1 = \sigma_2 = 1$, the lower bound
$\|x_2^* - x_1^*\| (1/\sigma_1 + 1/\sigma_2)^{-1} = 1 \le 3 < 4$ holds, yet
$\mathcal{M}(x_1^*, x_2^*, 1, 1, 3) = \mathcal{M}(x_1^*, x_2^*, 1, 1, 4)$ (both equal the open
interval $(-1, 1)$), so strict containment $\subset$ fails when $n = 1$. -/
theorem erratum_sec71_strict_inclusion_dim1_counterexample :
    let x₁Star := canonicalX1 (n := 1) 1
    let x₂Star := canonicalX2 (n := 1) 1
    ‖x₂Star - x₁Star‖ * (1 / (1 : ℝ) + 1 / (1 : ℝ))⁻¹ ≤ 3 ∧ (3 : ℝ) < 4 ∧
      solutionRegion x₁Star x₂Star 1 1 3 = solutionRegion x₁Star x₂Star 1 1 4 ∧
      ¬ (solutionRegion x₁Star x₂Star 1 1 3 ⊂ solutionRegion x₁Star x₂Star 1 1 4) := by
  intro x₁Star x₂Star
  have hdist : ‖x₂Star - x₁Star‖ = 2 * 1 :=
    norm_canonicalX2_sub_canonicalX1 (n := 1) (by norm_num : (0 : ℝ) < 1)
  have h1 : ‖x₂Star - x₁Star‖ * (1 / (1 : ℝ) + 1 / (1 : ℝ))⁻¹ ≤ 3 := by
    rw [hdist]; norm_num
  have heq : solutionRegion x₁Star x₂Star 1 1 3 = solutionRegion x₁Star x₂Star 1 1 4 := by
    apply Subset.antisymm (solutionRegion_mono_L (by norm_num))
    intro x hx4
    have hx_not_ext : x ∉ exteriorLineSet x₁Star x₂Star := by
      have hne12 : x₁Star ≠ x₂Star :=
        canonicalX1_ne_canonicalX2 (n := 1) (r := 1) (by norm_num)
      have hU := iUnion_solutionRegion_eq_compl_exteriorLineSet hne12
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      have hxU : x ∈ ⋃ (L : ℝ) (_ : 0 < L), solutionRegion x₁Star x₂Star 1 1 L :=
        Set.mem_iUnion₂.mpr ⟨4, by norm_num, hx4⟩
      rw [hU] at hxU
      exact hxU
    have hx0_bounds : -1 < x 0 ∧ x 0 < 1 := by
      let k : ℝ := (x 0 + 1) / 2
      have hk_eq : x - x₁Star = k • (x₂Star - x₁Star) := by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [x₁Star, x₂Star, k]
        ring
      have hk_in : k ∈ Set.Ioo (0 : ℝ) 1 := by
        by_contra hk_out
        exact hx_not_ext ⟨k, hk_out, hk_eq⟩
      rcases hk_in with ⟨hk0, hk1⟩
      dsimp only [k] at hk0 hk1
      exact ⟨by linarith, by linarith⟩
    have hd1 : ‖x - x₁Star‖ = x 0 + 1 := by
      have hsq := norm_sub_canonicalX1_sq (n := 1) 1 x
      have ht : tailVec x = 0 := by ext i; simp [Subsingleton.elim i 0]
      rw [ht, norm_zero] at hsq
      have hnn : 0 ≤ x 0 + 1 := by linarith [hx0_bounds.1]
      nlinarith [norm_nonneg (x - x₁Star)]
    have hd2 : ‖x - x₂Star‖ = 1 - x 0 := by
      have hsq := norm_sub_canonicalX2_sq (n := 1) 1 x
      have ht : tailVec x = 0 := by ext i; simp [Subsingleton.elim i 0]
      rw [ht, norm_zero] at hsq
      have hnn : 0 ≤ 1 - x 0 := by linarith [hx0_bounds.2]
      nlinarith [norm_nonneg (x - x₂Star)]
    have hd1_pos : 0 < ‖x - x₁Star‖ := by linarith [hx0_bounds.1]
    have hd2_pos : 0 < ‖x - x₂Star‖ := by linarith [hx0_bounds.2]
    let s₁ : ℝ := 2 / ‖x - x₁Star‖
    let s₂ : ℝ := 2 / ‖x - x₂Star‖
    have hs₁ : 1 ≤ s₁ := by rw [le_div_iff₀ hd1_pos]; linarith [hx0_bounds.2]
    have hs₂ : 1 ≤ s₂ := by rw [le_div_iff₀ hd2_pos]; linarith [hx0_bounds.1]
    have hg1 : gradient (isoQuad x₁Star s₁) x = (2 : ℝ) • unitVecE1 1 := by
      rw [gradient_isoQuad]
      ext i; rw [Subsingleton.elim i 0]
      have hne1 : x 0 + 1 ≠ 0 := by linarith [hx0_bounds.1]
      simp [x₁Star, s₁, hd1, div_mul_cancel₀ 2 hne1]
    have hg2 : gradient (isoQuad x₂Star s₂) x = -((2 : ℝ) • unitVecE1 1) := by
      rw [gradient_isoQuad]
      ext i; rw [Subsingleton.elim i 0]
      have hne2 : 1 - x 0 ≠ 0 := by linarith [hx0_bounds.2]
      simp only [x₂Star, s₂, hd2, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
        smul_eq_mul, canonicalX2_apply, unitVecE1_apply, ↓reduceIte, mul_one]
      field_simp [hne2]
      ring
    refine ⟨isoQuad x₁Star s₁, isoQuad_mem_strongConvexClass x₁Star (by linarith) |>
        strongConvexClass_mono hs₁,
      isoQuad x₂Star s₂, isoQuad_mem_strongConvexClass x₂Star (by linarith) |>
        strongConvexClass_mono hs₂,
      by rw [hg1, hg2, neg_neg], by rw [hg1, hg2, norm_neg], ?_⟩
    rw [hg1, norm_smul, norm_unitVecE1]
    norm_num
  exact ⟨h1, by norm_num, heq, by rw [heq]; exact ssubset_irrefl _⟩

end ErrataDim1StrictInclusion

end Papers.arxiv_2305_13134
