module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Viet Hung, Mai The Duy, and
   Vu Thi Hong Thanh, "The R-IFSs and their attractors", arXiv:2305.03426 (2023-05-05),
   https://arxiv.org/abs/2305.03426v1. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_03426.CantorTarget

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Euclidean.Circle

/-!
# Proposition 1: Counterexamples for Non-Injective Contractions and Sharp Injective Repair

Formalization of the second half of Proposition 1 from Nguyen Viet Hung, Mai The Duy, and
Vu Thi Hong Thanh, *The R-IFSs and their attractors* (`arXiv:2305.03426`, 2023-05-05), together
with explicit counterexamples for non-injective Banach contractions and the sharp repaired
statement for injective contraction IFSs.

## Main declarations

- **Counterexamples to step `(1)` and the non-injective non-IFS claim**:
  `Papers.arxiv_2305_03426.radialFoldContraction`,
  `Papers.arxiv_2305_03426.isBanachContractionWith_radialFoldContraction`,
  `Papers.arxiv_2305_03426.radialFoldContraction_image_sphere`,
  `Papers.arxiv_2305_03426.not_frontier_image_subset_image_frontier_radialFoldContraction`,
  `Papers.arxiv_2305_03426.cantorTargetContractionIFS`,
  `Papers.arxiv_2305_03426.isContractionIFS_cantorTargetContractionIFS`,
  `Papers.arxiv_2305_03426.isHutchinsonAttractor_cantorTargetContractionIFS`,
  `Papers.arxiv_2305_03426.isInvariantSet_cantorTargetContractionIFS`,
  `Papers.arxiv_2305_03426.exists_contractionIFS_isInvariantSet_cantorTarget`.
- **Sharp repaired Proposition 1 for injective contraction IFSs**:
  `Papers.arxiv_2305_03426.cantorTarget_not_isInvariantSet_of_injective`,
  `Papers.arxiv_2305_03426.exists_rifs_minimalInvariantSet_not_injective_ifs_invariant`,
  `Papers.arxiv_2305_03426.exists_injective_isContractionIFS_e2`.

## Source correspondence

- Proposition 1 (`The_RIFS_paper.tex`, lines 276–293):
  `Papers.arxiv_2305_03426.exists_contractionIFS_isInvariantSet_cantorTarget`,
  `Papers.arxiv_2305_03426.cantorTarget_not_isInvariantSet_of_injective`,
  `Papers.arxiv_2305_03426.exists_rifs_minimalInvariantSet_not_injective_ifs_invariant`, and
  `Papers.arxiv_2305_03426.exists_injective_isContractionIFS_e2`.

## Formalization Notes

In `The_RIFS_paper.tex` (`arXiv:2305.03426v1`, lines 277–293), the proof of Proposition 1
claims at step `(1)` (line 288) that $\partial(f_i(D_{x_0})) \subseteq f_i(\partial D_{x_0})$
for any Banach contraction $f_i$ on $\mathbb{R}^2$, and concludes that the Cantor target $C$ is
not an invariant set of any finite IFS of Banach contractions. For general (non-injective)
Banach contractions, step `(1)` fails (`radialFoldContraction`) and $C$ is in fact the
Hutchinson attractor and invariant set of an explicit finite IFS of Banach contractions
(`cantorTargetContractionIFS`). Adding injectivity of the contractions (as for contracting
similarities) restores the non-IFS conclusion (`cantorTarget_not_isInvariantSet_of_injective`).
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2305_03426

open Filter Set Topology
open scoped NNReal Topology

section NonInjectiveCounterexamples

/-- Counterexample map $h(z) = \frac{1}{4}\max(0, 1 - \|z\|^2)\, e_0$ on $\mathbb{R}^2$: a Banach
contraction of ratio $1/2$ mapping the unit circle $S(0, 1)$ to $\{0\}$ while mapping the
closed unit disk onto $[0, 1/4] \times \{0\}$, refuting the boundary-inclusion claim
$\partial(f_i(D_{x_0})) \subseteq f_i(\partial D_{x_0})$ for non-injective contractions. -/
noncomputable def radialFoldContraction (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ((1 / 4 : ℝ) * max 0 (1 - ‖z‖ ^ 2)) • EuclideanSpace.single 0 1

/-- Definitional equality for `Papers.arxiv_2305_03426.radialFoldContraction`. -/
lemma radialFoldContraction_def (z : EuclideanSpace ℝ (Fin 2)) :
    radialFoldContraction z =
      ((1 / 4 : ℝ) * max 0 (1 - ‖z‖ ^ 2)) • EuclideanSpace.single 0 1 :=
  rfl

private lemma abs_max_zero_one_sub_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |max 0 (1 - a ^ 2) - max 0 (1 - b ^ 2)| ≤ 2 * |a - b| := by
  by_cases ha1 : a ≤ 1 <;> by_cases hb1 : b ≤ 1
  · have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 - b ^ 2 := by nlinarith
    rw [max_eq_right h1, max_eq_right h2,
      show 1 - a ^ 2 - (1 - b ^ 2) = (b + a) * (b - a) by ring, abs_mul,
      abs_of_nonneg (by linarith), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h2 : 1 - b ^ 2 ≤ 0 := by nlinarith
    rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1]
    have hle : 1 - a ^ 2 ≤ b ^ 2 - a ^ 2 := by nlinarith
    have hba : 0 ≤ b - a := by linarith
    have habs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg hba]
    rw [habs]
    nlinarith
  · have h1 : 1 - a ^ 2 ≤ 0 := by nlinarith
    have h2 : 0 ≤ 1 - b ^ 2 := by nlinarith
    rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
    have hle : 1 - b ^ 2 ≤ a ^ 2 - b ^ 2 := by nlinarith
    have hab : 0 ≤ a - b := by linarith
    rw [abs_of_nonneg hab]
    nlinarith
  · have h1 : 1 - a ^ 2 ≤ 0 := by nlinarith
    have h2 : 1 - b ^ 2 ≤ 0 := by nlinarith
    rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
    positivity

/-- `Papers.arxiv_2305_03426.radialFoldContraction` is a Banach contraction on $\mathbb{R}^2$
with contraction ratio $1/2$. -/
theorem isBanachContractionWith_radialFoldContraction :
    IsBanachContractionWith (1 / 2) radialFoldContraction := by
  refine isBanachContractionWith_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [radialFoldContraction_def, radialFoldContraction_def, dist_eq_norm, ← sub_smul, norm_smul,
    PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc (1 / 4 : ℝ) * |max 0 (1 - ‖x‖ ^ 2) - max 0 (1 - ‖y‖ ^ 2)|
      ≤ (1 / 4 : ℝ) * (2 * |‖x‖ - ‖y‖|) :=
        mul_le_mul_of_nonneg_left
          (abs_max_zero_one_sub_sq_le (norm_nonneg x) (norm_nonneg y)) (by norm_num)
    _ = (1 / 2 : ℝ) * |‖x‖ - ‖y‖| := by ring
    _ ≤ (1 / 2 : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)

/-- `Papers.arxiv_2305_03426.radialFoldContraction` collapses the unit sphere $S(0, 1)$ to the
singleton $\{0\}$. -/
theorem radialFoldContraction_image_sphere :
    radialFoldContraction '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = {0} := by
  ext y; simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp [radialFoldContraction_def, hz]
  · rintro rfl
    exact ⟨EuclideanSpace.single 0 1, by simp, by simp [radialFoldContraction_def]⟩

/-- Counterexample to step `(1)` (`The_RIFS_paper.tex`, line 288): the topological frontier of
`radialFoldContraction '' Metric.closedBall 0 1` is not contained in
`radialFoldContraction '' frontier (Metric.closedBall 0 1)`. -/
theorem not_frontier_image_subset_image_frontier_radialFoldContraction :
    ¬ frontier (radialFoldContraction '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
        radialFoldContraction '' frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hsub
  have hfront_ball :
      frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
  let p : EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • EuclideanSpace.single 0 1
  have hp_mem : p ∈ radialFoldContraction '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [radialFoldContraction_def, p]⟩
  have hp_front :
      p ∈ frontier (radialFoldContraction ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_eq_closure_inter_closure, mem_inter_iff]
    refine ⟨subset_closure hp_mem, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    let q : EuclideanSpace ℝ (Fin 2) := p + (ε / 2) • EuclideanSpace.single 1 1
    refine ⟨q, ?_, ?_⟩
    · rintro ⟨z, _, hzq⟩
      have h1 : q 1 = 0 := by
        rw [← hzq]; simp [radialFoldContraction_def]
      simp [q, p] at h1
      linarith
    · rw [dist_eq_norm]
      have hsub_eq : p - q = (-(ε / 2)) • EuclideanSpace.single 1 1 := by
        dsimp only [q]
        rw [neg_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hsub_eq, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_neg (by linarith), norm_one, mul_one]
      linarith
  have hp_in_zero : p ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← radialFoldContraction_image_sphere, ← hfront_ball]
    exact hsub hp_front
  rw [mem_singleton_iff] at hp_in_zero
  have h0 : p 0 = 0 := congrFun (congrArg WithLp.ofLp hp_in_zero) 0
  simp [p] at h0

/-- Angular fold map covering the unit circle in $\mathbb{R}^2$ using $100$ overlapping Lipschitz
sectors. -/
noncomputable def angularFold (k : Fin 100) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let θ : ℝ := 2 * Real.pi * (k.1 : ℝ) / 100 + (1 / 10 : ℝ) * (z 0 / max ‖z‖ (1 / 2))
  (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2))

private lemma norm_angularFold (k : Fin 100) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖angularFold k z‖ = 1 := by
  have hmem := (TauCeti.circleSphereHomeomorph
    ((2 * Real.pi * (k.1 : ℝ) / 100 + (1 / 10 : ℝ) * (z 0 / max ‖z‖ (1 / 2)) : ℝ) :
      AddCircle (2 * Real.pi))).2
  simpa only [angularFold, Metric.mem_sphere, dist_zero_right] using hmem

private lemma dist_coord_div_max_le (x y : EuclideanSpace ℝ (Fin 2)) :
    |x 0 / max ‖x‖ (1 / 2) - y 0 / max ‖y‖ (1 / 2)| ≤ 4 * dist x y := by
  let dx : ℝ := max ‖x‖ (1 / 2)
  let dy : ℝ := max ‖y‖ (1 / 2)
  have hdx : (1 / 2 : ℝ) ≤ dx := le_max_right _ _
  have hdy : (1 / 2 : ℝ) ≤ dy := le_max_right _ _
  have hdx_pos : 0 < dx := by linarith
  have hdy_pos : 0 < dy := by linarith
  have hx0 : |x 0| ≤ dx :=
    (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans (le_max_left _ _)
  have hcoord : |x 0 - y 0| ≤ dist x y := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0
  have hmax : |dy - dx| ≤ dist x y := by
    rw [abs_sub_comm]
    have h1 : dx - dy ≤ |‖x‖ - ‖y‖| := by
      dsimp only [dx, dy]
      rcases le_total ‖x‖ (1 / 2) with hx | hx <;> rcases le_total ‖y‖ (1 / 2) with hy | hy
      · rw [max_eq_right hx, max_eq_right hy, sub_self]; exact abs_nonneg _
      · rw [max_eq_right hx, max_eq_left hy]
        have := neg_abs_le (‖x‖ - ‖y‖); linarith
      · rw [max_eq_left hx, max_eq_right hy]
        exact (sub_le_sub_left hy ‖x‖).trans (le_abs_self _)
      · rw [max_eq_left hx, max_eq_left hy]; exact le_abs_self _
    have h2 : dy - dx ≤ |‖x‖ - ‖y‖| := by
      rw [abs_sub_comm]
      dsimp only [dx, dy]
      rcases le_total ‖y‖ (1 / 2) with hy | hy <;> rcases le_total ‖x‖ (1 / 2) with hx | hx
      · rw [max_eq_right hy, max_eq_right hx, sub_self]; exact abs_nonneg _
      · rw [max_eq_right hy, max_eq_left hx]
        have := neg_abs_le (‖y‖ - ‖x‖); linarith
      · rw [max_eq_left hy, max_eq_right hx]
        exact (sub_le_sub_left hx ‖y‖).trans (le_abs_self _)
      · rw [max_eq_left hy, max_eq_left hx]; exact le_abs_self _
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (abs_norm_sub_norm_le x y)
  have heq : x 0 / dx - y 0 / dy = (x 0 - y 0) / dy + (x 0 / dx) * ((dy - dx) / dy) := by
    field_simp [hdx_pos.ne', hdy_pos.ne']; ring
  rw [heq]
  have hx0_div : |x 0 / dx| ≤ 1 := by
    rw [abs_div, abs_of_pos hdx_pos]
    exact (div_le_one hdx_pos).mpr hx0
  calc |(x 0 - y 0) / dy + (x 0 / dx) * ((dy - dx) / dy)|
      ≤ |(x 0 - y 0) / dy| + |(x 0 / dx) * ((dy - dx) / dy)| := abs_add_le _ _
    _ = |x 0 - y 0| / dy + |x 0 / dx| * (|dy - dx| / dy) := by
        rw [abs_div, abs_of_pos hdy_pos, abs_mul, abs_div (dy - dx) dy, abs_of_pos hdy_pos]
    _ ≤ dist x y / (1 / 2) + 1 * (dist x y / (1 / 2)) := by
        gcongr
    _ = 4 * dist x y := by ring

private lemma dist_circleSphereHomeomorph_le (θx θy : ℝ) :
    dist (TauCeti.circleSphereHomeomorph (θx : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2))
      (TauCeti.circleSphereHomeomorph (θy : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)) ≤ |θx - θy| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    TauCeti.circleSphereHomeomorph_coe, TauCeti.circleSphereHomeomorph_coe]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hid :
      (Real.cos θx - Real.cos θy) ^ 2 + (Real.sin θx - Real.sin θy) ^ 2 =
        (2 * Real.sin ((θx - θy) / 2)) ^ 2 := by
    have hcos_sq : Real.cos θx ^ 2 + Real.sin θx ^ 2 = 1 := Real.cos_sq_add_sin_sq θx
    have hcos_sq' : Real.cos θy ^ 2 + Real.sin θy ^ 2 = 1 := Real.cos_sq_add_sin_sq θy
    have hsub : Real.cos (θx - θy) = Real.cos θx * Real.cos θy + Real.sin θx * Real.sin θy :=
      Real.cos_sub θx θy
    have hhalf : Real.cos (θx - θy) = 1 - 2 * Real.sin ((θx - θy) / 2) ^ 2 := by
      have h1 := Real.cos_two_mul ((θx - θy) / 2)
      have h2 := Real.cos_sq_add_sin_sq ((θx - θy) / 2)
      rw [show 2 * ((θx - θy) / 2) = θx - θy by ring] at h1
      linarith
    linarith [show (Real.cos θx - Real.cos θy) ^ 2 + (Real.sin θx - Real.sin θy) ^ 2 =
      (Real.cos θx ^ 2 + Real.sin θx ^ 2) + (Real.cos θy ^ 2 + Real.sin θy ^ 2) -
        2 * (Real.cos θx * Real.cos θy + Real.sin θx * Real.sin θy) by ring]
  rw [hid, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |Real.sin ((θx - θy) / 2)|
      ≤ 2 * |(θx - θy) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |θx - θy| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma dist_angularFold_le (k : Fin 100) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (angularFold k x) (angularFold k y) ≤ (2 / 5 : ℝ) * dist x y := by
  let θx : ℝ := 2 * Real.pi * (k.1 : ℝ) / 100 + (1 / 10 : ℝ) * (x 0 / max ‖x‖ (1 / 2))
  let θy : ℝ := 2 * Real.pi * (k.1 : ℝ) / 100 + (1 / 10 : ℝ) * (y 0 / max ‖y‖ (1 / 2))
  have hθ : |θx - θy| ≤ (2 / 5 : ℝ) * dist x y := by
    dsimp only [θx, θy]
    rw [show 2 * Real.pi * (k.1 : ℝ) / 100 + (1 / 10 : ℝ) * (x 0 / max ‖x‖ (1 / 2)) -
        (2 * Real.pi * (k.1 : ℝ) / 100 + (1 / 10 : ℝ) * (y 0 / max ‖y‖ (1 / 2))) =
      (1 / 10 : ℝ) * (x 0 / max ‖x‖ (1 / 2) - y 0 / max ‖y‖ (1 / 2)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    calc (1 / 10 : ℝ) * |x 0 / max ‖x‖ (1 / 2) - y 0 / max ‖y‖ (1 / 2)|
        ≤ (1 / 10 : ℝ) * (4 * dist x y) :=
          mul_le_mul_of_nonneg_left (dist_coord_div_max_le x y) (by norm_num)
      _ = (2 / 5 : ℝ) * dist x y := by ring
  exact (dist_circleSphereHomeomorph_le θx θy).trans hθ

/-- Piecewise-affine radial contraction profile mapping `[0, 1]` into `[c, c + 1/9]` while
preserving the middle-third Cantor set `cantorSet`. -/
noncomputable def cantorRadialProfile (c : ℝ) (t : ℝ) : ℝ :=
  c + (1 / 9 : ℝ) * max 0 (3 * min (max t 0) 1 - 2)

private lemma cantorRadialProfile_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ cantorRadialProfile c t := by
  dsimp only [cantorRadialProfile]; positivity

private lemma cantorRadialProfile_le_one {c : ℝ} (hc : c ≤ 8 / 9) (t : ℝ) :
    cantorRadialProfile c t ≤ 1 := by
  have hclamp0 : 0 ≤ min (max t 0) 1 := le_min (le_max_right t 0) zero_le_one
  have hclamp1 : min (max t 0) 1 ≤ 1 := min_le_right _ _
  have hmax : max 0 (3 * min (max t 0) 1 - 2) ≤ 1 := max_le zero_le_one (by linarith)
  dsimp only [cantorRadialProfile]; linarith

private lemma cantorRadialProfile_lipschitz (c a b : ℝ) :
    |cantorRadialProfile c a - cantorRadialProfile c b| ≤ (1 / 3 : ℝ) * |a - b| := by
  have hclamp_lip : |min (max a 0) 1 - min (max b 0) 1| ≤ |a - b| := by
    have h1 : |max a 0 - max b 0| ≤ |a - b| := by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · simp only [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp only [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
        rw [abs_of_nonneg (by linarith)]; linarith
      · simp [max_eq_left ha, max_eq_left hb]
    rcases le_total (max a 0) 1 with ha | ha <;> rcases le_total (max b 0) 1 with hb | hb
    · simpa [min_eq_left ha, min_eq_left hb] using h1
    · simp only [min_eq_left ha, min_eq_right hb]
      have hle : |1 - max a 0| ≤ |max b 0 - max a 0| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      rw [abs_sub_comm]; exact hle.trans (by rwa [abs_sub_comm])
    · simp only [min_eq_right ha, min_eq_left hb]
      have hle : |1 - max b 0| ≤ |max a 0 - max b 0| := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      exact hle.trans h1
    · simp [min_eq_right ha, min_eq_right hb]
  dsimp only [cantorRadialProfile]
  set ua := min (max a 0) 1
  set ub := min (max b 0) 1
  have hmax2 : |max 0 (3 * ua - 2) - max 0 (3 * ub - 2)| ≤ 3 * |ua - ub| := by
    rcases le_total (3 * ua - 2) 0 with ha | ha <;> rcases le_total (3 * ub - 2) 0 with hb | hb
    · simp [max_eq_left ha, max_eq_left hb]
    · simp only [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      rw [abs_of_nonpos (by linarith)]; linarith
    · simp only [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_right ha, max_eq_right hb, show 3 * ua - 2 - (3 * ub - 2) = 3 * (ua - ub) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [show c + (1 / 9 : ℝ) * max 0 (3 * ua - 2) - (c + (1 / 9 : ℝ) * max 0 (3 * ub - 2)) =
    (1 / 9 : ℝ) * (max 0 (3 * ua - 2) - max 0 (3 * ub - 2)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)]
  calc (1 / 9 : ℝ) * |max 0 (3 * ua - 2) - max 0 (3 * ub - 2)|
      ≤ (1 / 9 : ℝ) * (3 * |ua - ub|) :=
        mul_le_mul_of_nonneg_left hmax2 (by norm_num)
    _ = (1 / 3 : ℝ) * |ua - ub| := by ring
    _ ≤ (1 / 3 : ℝ) * |a - b| :=
        mul_le_mul_of_nonneg_left hclamp_lip (by norm_num)

/-- An explicit $300$-branch contraction IFS on $\mathbb{R}^2$ whose unique Hutchinson attractor
and invariant set is the Cantor target `Papers.arxiv_2305_03426.cantorTarget`. -/
noncomputable def cantorTargetContractionIFS (p : Fin 3 × Fin 100)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if p.1 = 0 then (1 / 3 : ℝ) • z
  else if p.1 = 1 then cantorRadialProfile (2 / 3) ‖z‖ • angularFold p.2 z
  else cantorRadialProfile (8 / 9) ‖z‖ • angularFold p.2 z

private lemma isBanachContractionWith_radialProfileFold {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 8 / 9)
    (k : Fin 100) :
    IsBanachContractionWith (11 / 15)
      (fun z ↦ cantorRadialProfile c ‖z‖ • angularFold k z) := by
  refine isBanachContractionWith_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : cantorRadialProfile c ‖x‖ • angularFold k x -
      cantorRadialProfile c ‖y‖ • angularFold k y =
      (cantorRadialProfile c ‖x‖ - cantorRadialProfile c ‖y‖) • angularFold k x +
        cantorRadialProfile c ‖y‖ • (angularFold k x - angularFold k y) := by
    rw [sub_smul, smul_sub]; abel
  rw [hsplit]
  calc ‖(cantorRadialProfile c ‖x‖ - cantorRadialProfile c ‖y‖) • angularFold k x +
          cantorRadialProfile c ‖y‖ • (angularFold k x - angularFold k y)‖
      ≤ ‖(cantorRadialProfile c ‖x‖ - cantorRadialProfile c ‖y‖) • angularFold k x‖ +
          ‖cantorRadialProfile c ‖y‖ • (angularFold k x - angularFold k y)‖ :=
        norm_add_le _ _
    _ = |cantorRadialProfile c ‖x‖ - cantorRadialProfile c ‖y‖| * ‖angularFold k x‖ +
          |cantorRadialProfile c ‖y‖| * dist (angularFold k x) (angularFold k y) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, dist_eq_norm]
    _ ≤ (1 / 3 : ℝ) * |‖x‖ - ‖y‖| * 1 + 1 * ((2 / 5 : ℝ) * dist x y) := by
        rw [norm_angularFold, abs_of_nonneg (cantorRadialProfile_nonneg hc0 ‖y‖)]
        gcongr
        · exact cantorRadialProfile_lipschitz c ‖x‖ ‖y‖
        · exact cantorRadialProfile_le_one hc1 ‖y‖
        · exact dist_angularFold_le k x y
    _ ≤ (1 / 3 : ℝ) * dist x y + (2 / 5 : ℝ) * dist x y := by
        rw [mul_one, one_mul]; gcongr; exact abs_norm_sub_norm_le x y
    _ = (11 / 15 : ℝ) * dist x y := by ring

/-- Every branch of `Papers.arxiv_2305_03426.cantorTargetContractionIFS` is a Banach contraction
on $\mathbb{R}^2$, so the system forms a contraction IFS. -/
theorem isContractionIFS_cantorTargetContractionIFS :
    IsContractionIFS cantorTargetContractionIFS := by
  refine isContractionIFS_iff.mpr ⟨inferInstance, inferInstance, fun ⟨m, k⟩ ↦ ?_⟩
  by_cases hm0 : m = 0
  · refine ⟨1 / 3, isBanachContractionWith_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
    simp only [cantorTargetContractionIFS, hm0, ↓reduceIte, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), le_rfl]
  · by_cases hm1 : m = 1
    · have hfn : cantorTargetContractionIFS (m, k) =
          fun z ↦ cantorRadialProfile (2 / 3) ‖z‖ • angularFold k z := by
        funext z; simp [cantorTargetContractionIFS, hm1]
      rw [hfn]
      exact (isBanachContractionWith_radialProfileFold
        (by norm_num) (by norm_num) k).isBanachContraction
    · have hfn : cantorTargetContractionIFS (m, k) =
          fun z ↦ cantorRadialProfile (8 / 9) ‖z‖ • angularFold k z := by
        funext z; simp [cantorTargetContractionIFS, hm0, hm1]
      rw [hfn]
      exact (isBanachContractionWith_radialProfileFold
        (by norm_num) (by norm_num) k).isBanachContraction

private lemma cantorRadialProfile_two_thirds_mem {t : ℝ} (ht : t ∈ cantorSet) :
    cantorRadialProfile (2 / 3) t ∈ cantorSet := by
  have ht01 := cantorSet_subset_unitInterval ht
  have hclamp : min (max t 0) 1 = t :=
    (min_eq_left (max_le ht01.2 zero_le_one)).trans (max_eq_left ht01.1)
  have hsplit : t ∈ (· / 3) '' cantorSet ∪ (fun x ↦ (2 + x) / 3) '' cantorSet := by
    rwa [← cantorSet_eq_union_halves]
  dsimp only [cantorRadialProfile]; rw [hclamp]
  rcases hsplit with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · have hs1 := (cantorSet_subset_unitInterval hs).2
    rw [max_eq_left (by linarith), mul_zero, add_zero]
    simpa only [zero_div, zero_add] using cantorSet_div_three_add_two_thirds_mem zero_mem_cantorSet
  · have hs0 := (cantorSet_subset_unitInterval hs).1
    rw [max_eq_right (by linarith),
      show 2 / 3 + (1 / 9 : ℝ) * (3 * ((2 + s) / 3) - 2) = (s / 3) / 3 + 2 / 3 by ring]
    exact cantorSet_div_three_add_two_thirds_mem (cantorSet_div_three_mem hs)

private lemma cantorRadialProfile_eight_ninths_mem {t : ℝ} (ht : t ∈ cantorSet) :
    cantorRadialProfile (8 / 9) t ∈ cantorSet := by
  have ht01 := cantorSet_subset_unitInterval ht
  have hclamp : min (max t 0) 1 = t :=
    (min_eq_left (max_le ht01.2 zero_le_one)).trans (max_eq_left ht01.1)
  have hsplit : t ∈ (· / 3) '' cantorSet ∪ (fun x ↦ (2 + x) / 3) '' cantorSet := by
    rwa [← cantorSet_eq_union_halves]
  dsimp only [cantorRadialProfile]; rw [hclamp]
  rcases hsplit with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · have hs1 := (cantorSet_subset_unitInterval hs).2
    rw [max_eq_left (by linarith), mul_zero, add_zero,
      show (8 / 9 : ℝ) = (0 / 3 + 2 / 3) / 3 + 2 / 3 by norm_num]
    exact cantorSet_div_three_add_two_thirds_mem
      (cantorSet_div_three_add_two_thirds_mem zero_mem_cantorSet)
  · have hs0 := (cantorSet_subset_unitInterval hs).1
    rw [max_eq_right (by linarith),
      show 8 / 9 + (1 / 9 : ℝ) * (3 * ((2 + s) / 3) - 2) = (s / 3 + 2 / 3) / 3 + 2 / 3 by ring]
    exact cantorSet_div_three_add_two_thirds_mem (cantorSet_div_three_add_two_thirds_mem hs)

private lemma sphere_one_subset_iUnion_angularFold {r : ℝ} (hr : 1 / 2 ≤ r) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      ⋃ k : Fin 100, angularFold k '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
  intro w hw
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨tw, htw⟩ := TauCeti.circleSphereHomeomorph.surjective ⟨w, hw⟩
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective tw
  let q : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - (q : ℝ) * (2 * Real.pi)
  have hθ₀_nonneg : 0 ≤ θ₀ := by
    have hfl := Int.floor_le (θ / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right hfl Real.two_pi_pos.le
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul
    dsimp only [θ₀]; linarith
  have hθ₀_lt : θ₀ < 2 * Real.pi := by
    have hfl := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right hfl Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul
    dsimp only [θ₀]; linarith
  let kNat : ℕ := min 99 ⌊θ₀ / (2 * Real.pi / 100)⌋₊
  let k : Fin 100 := ⟨kNat, Nat.lt_succ_of_le (Nat.min_le_left 99 _)⟩
  let δ : ℝ := θ₀ - 2 * Real.pi * (k.1 : ℝ) / 100
  have hδ_bounds : 0 ≤ δ ∧ δ ≤ 1 / 10 := by
    have hstep_pos : 0 < 2 * Real.pi / 100 := div_pos Real.two_pi_pos (by norm_num)
    have hstep_le : 2 * Real.pi / 100 ≤ 1 / 10 := by linarith [Real.pi_le_four]
    rcases le_or_gt 99 ⌊θ₀ / (2 * Real.pi / 100)⌋₊ with hge | hlt
    · have hk99 : k.1 = 99 := Nat.min_eq_left hge
      have hfl : (99 : ℝ) ≤ θ₀ / (2 * Real.pi / 100) := by
        exact_mod_cast (Nat.le_floor_iff (div_nonneg hθ₀_nonneg hstep_pos.le)).mp hge
      have hmul := mul_le_mul_of_nonneg_right hfl hstep_pos.le
      rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul
      dsimp only [δ]; rw [hk99]
      refine ⟨by push_cast; linarith, by push_cast; linarith⟩
    · have hk_eq : k.1 = ⌊θ₀ / (2 * Real.pi / 100)⌋₊ := Nat.min_eq_right hlt.le
      have hfl_lo := Nat.floor_le (div_nonneg hθ₀_nonneg hstep_pos.le)
      have hfl_hi := Nat.lt_floor_add_one (θ₀ / (2 * Real.pi / 100))
      have hmul_lo := mul_le_mul_of_nonneg_right hfl_lo hstep_pos.le
      have hmul_hi := mul_lt_mul_of_pos_right hfl_hi hstep_pos
      rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul_lo hmul_hi
      dsimp only [δ]; rw [hk_eq]
      refine ⟨by linarith, by linarith⟩
  let u : ℝ := 10 * δ
  have hu_bounds : -1 ≤ u ∧ u ≤ 1 := ⟨by dsimp only [u]; linarith [hδ_bounds.1],
    by dsimp only [u]; linarith [hδ_bounds.2]⟩
  let z : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![r * u, r * Real.sqrt (1 - u ^ 2)]
  have hz_norm : ‖z‖ = r := by
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu_bounds.1, hu_bounds.2]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      mul_pow, Real.sq_sqrt h1u, ← mul_add, add_sub_cancel, mul_one, Real.sqrt_sq hrpos.le]
  have hz_sph : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_sphere, dist_zero_right]; exact hz_norm
  have hθ_eq :
      2 * Real.pi * (k.1 : ℝ) / 100 + (1 / 10 : ℝ) * (z 0 / max ‖z‖ (1 / 2)) = θ₀ := by
    rw [hz_norm, max_eq_left hr]
    simp only [z, Matrix.cons_val_zero, mul_div_cancel_left₀ u hrpos.ne']
    dsimp only [u, δ]; ring
  have hcoe_eq :
      (θ₀ : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨-q, ?_⟩
    dsimp only
    rw [zsmul_eq_mul, Int.cast_neg]
    dsimp only [θ₀]; ring
  refine mem_iUnion.mpr ⟨k, z, hz_sph, ?_⟩
  dsimp only [angularFold]
  rw [hθ_eq, hcoe_eq]
  exact congrArg Subtype.val htw

/-- The Cantor target `Papers.arxiv_2305_03426.cantorTarget` is the unique Hutchinson attractor
of the finite contraction IFS `Papers.arxiv_2305_03426.cantorTargetContractionIFS` on
$\mathbb{R}^2$. -/
theorem isHutchinsonAttractor_cantorTargetContractionIFS :
    IsHutchinsonAttractor cantorTargetContractionIFS cantorTarget := by
  have hinv : Dynamics.setHutchinsonOp cantorTargetContractionIFS cantorTarget = cantorTarget := by
    refine Subset.antisymm ?_ ?_
    · refine Dynamics.setHutchinsonOp_subset_of_mapsTo fun ⟨m, k⟩ z hz ↦ ?_
      rw [mem_cantorTarget_iff] at hz ⊢
      by_cases hm0 : m = 0
      · simp only [cantorTargetContractionIFS, hm0, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        simpa only [div_eq_inv_mul, mul_one] using cantorSet_div_three_mem hz
      · by_cases hm1 : m = 1
        · simp only [cantorTargetContractionIFS, hm1, one_ne_zero, ↓reduceIte, norm_smul,
            Real.norm_eq_abs,
            abs_of_nonneg (cantorRadialProfile_nonneg (c := 2 / 3) (by norm_num) ‖z‖),
            norm_angularFold, mul_one]
          exact cantorRadialProfile_two_thirds_mem hz
        · simp only [cantorTargetContractionIFS, hm0, hm1, ↓reduceIte, norm_smul,
            Real.norm_eq_abs,
            abs_of_nonneg (cantorRadialProfile_nonneg (c := 8 / 9) (by norm_num) ‖z‖),
            norm_angularFold, mul_one]
          exact cantorRadialProfile_eight_ninths_mem hz
    · intro w hw
      have hs_mem : ‖w‖ ∈ cantorSet := hw
      have hsplit : ‖w‖ ∈ (· / 3) '' cantorSet ∪ (fun x ↦ (2 + x) / 3) '' cantorSet := by
        rwa [← cantorSet_eq_union_halves]
      rcases hsplit with ⟨r, hr, hwr⟩ | ⟨r, hr, hwr⟩
      · refine Dynamics.image_subset_setHutchinsonOp cantorTargetContractionIFS cantorTarget (0, 0)
          ⟨(3 : ℝ) • w, ?_, ?_⟩
        · rw [mem_cantorTarget_iff, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), ← hwr]
          simpa [div_eq_inv_mul] using hr
        · simp [cantorTargetContractionIFS]
      · have hs_pos : 0 < ‖w‖ := by
          have hr0 := (cantorSet_subset_unitInterval hr).1
          linarith
        have hw1 : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
        have hr_split : r ∈ (· / 3) '' cantorSet ∪ (fun x ↦ (2 + x) / 3) '' cantorSet := by
          rwa [← cantorSet_eq_union_halves]
        rcases hr_split with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
        · let t : ℝ := (2 + r') / 3
          have hr'_nonneg := (cantorSet_subset_unitInterval hr').1
          have ht_mem : t ∈ cantorSet := by
            rw [cantorSet_eq_union_halves]; exact Or.inr ⟨r', hr', rfl⟩
          have ht_ge : 1 / 2 ≤ t := by dsimp only [t]; linarith
          obtain ⟨k, z, hz_sph, hzk⟩ :=
            mem_iUnion.mp (sphere_one_subset_iUnion_angularFold ht_ge hw1)
          rw [Metric.mem_sphere, dist_zero_right] at hz_sph
          refine Dynamics.image_subset_setHutchinsonOp cantorTargetContractionIFS cantorTarget
            (1, k) ⟨z, by rw [mem_cantorTarget_iff, hz_sph]; exact ht_mem, ?_⟩
          have hprof : cantorRadialProfile (2 / 3) ‖z‖ = ‖w‖ := by
            rw [hz_sph]
            have ht01 := cantorSet_subset_unitInterval ht_mem
            have hclamp : min (max t 0) 1 = t :=
              (min_eq_left (max_le ht01.2 zero_le_one)).trans (max_eq_left ht01.1)
            dsimp only [cantorRadialProfile]
            rw [hclamp, max_eq_right (by dsimp only [t]; linarith)]
            dsimp only [t] at *
            linarith
          simp only [cantorTargetContractionIFS, one_ne_zero, ↓reduceIte, hprof, hzk, smul_smul,
            mul_inv_cancel₀ hs_pos.ne', one_smul]
        · let t : ℝ := (2 + r') / 3
          have hr'_nonneg := (cantorSet_subset_unitInterval hr').1
          have ht_mem : t ∈ cantorSet := by
            rw [cantorSet_eq_union_halves]; exact Or.inr ⟨r', hr', rfl⟩
          have ht_ge : 1 / 2 ≤ t := by dsimp only [t]; linarith
          obtain ⟨k, z, hz_sph, hzk⟩ :=
            mem_iUnion.mp (sphere_one_subset_iUnion_angularFold ht_ge hw1)
          rw [Metric.mem_sphere, dist_zero_right] at hz_sph
          refine Dynamics.image_subset_setHutchinsonOp cantorTargetContractionIFS cantorTarget
            (2, k) ⟨z, by rw [mem_cantorTarget_iff, hz_sph]; exact ht_mem, ?_⟩
          have hprof : cantorRadialProfile (8 / 9) ‖z‖ = ‖w‖ := by
            rw [hz_sph]
            have ht01 := cantorSet_subset_unitInterval ht_mem
            have hclamp : min (max t 0) 1 = t :=
              (min_eq_left (max_le ht01.2 zero_le_one)).trans (max_eq_left ht01.1)
            dsimp only [cantorRadialProfile]
            rw [hclamp, max_eq_right (by dsimp only [t]; linarith)]
            dsimp only [t] at *
            linarith
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp only [cantorTargetContractionIFS, h20, h21, ↓reduceIte, hprof, hzk, smul_smul,
            mul_inv_cancel₀ hs_pos.ne', one_smul]
  exact isHutchinsonAttractor_of_isInvariantSet_of_isBounded
    isContractionIFS_cantorTargetContractionIFS
    ⟨⟨0, zero_mem_cantorTarget⟩, isCompact_cantorTarget.isClosed, hinv⟩
    isCompact_cantorTarget.isBounded

/-- The Cantor target `Papers.arxiv_2305_03426.cantorTarget` is an invariant set of the finite
contraction IFS `Papers.arxiv_2305_03426.cantorTargetContractionIFS` on $\mathbb{R}^2$. -/
theorem isInvariantSet_cantorTargetContractionIFS :
    IsInvariantSet cantorTargetContractionIFS cantorTarget :=
  isInvariantSet_of_isHutchinsonAttractor isContractionIFS_cantorTargetContractionIFS
    isHutchinsonAttractor_cantorTargetContractionIFS

/-- Explicit refutation of the claim (`The_RIFS_paper.tex`, lines 276, 285–292) that the Cantor
target is not an invariant set of any finite IFS of Banach contractions on $\mathbb{R}^2$. -/
theorem exists_contractionIFS_isInvariantSet_cantorTarget :
    ∃ (ι : Type) (h : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsContractionIFS h ∧ IsHutchinsonAttractor h cantorTarget ∧
        IsInvariantSet h cantorTarget :=
  ⟨Fin 3 × Fin 100, cantorTargetContractionIFS,
    isContractionIFS_cantorTargetContractionIFS,
    isHutchinsonAttractor_cantorTargetContractionIFS,
    isInvariantSet_cantorTargetContractionIFS⟩

end NonInjectiveCounterexamples

section SharpInjectiveProposition1

private lemma stereographic_unitCircle_injective {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw₂ : w₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hne₁ : w₁ 0 ≠ 1) (hne₂ : w₂ 0 ≠ 1)
    (hster : w₁ 1 / (1 - w₁ 0) = w₂ 1 / (1 - w₂ 0)) : w₁ = w₂ := by
  have hnorm₁ : w₁ 0 ^ 2 + w₁ 1 ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hw₁
    have := Real.sq_sqrt (by positivity : 0 ≤ ‖w₁ 0‖ ^ 2 + ‖w₁ 1‖ ^ 2)
    rw [hw₁, one_pow] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this.symm
  have hnorm₂ : w₂ 0 ^ 2 + w₂ 1 ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hw₂
    have := Real.sq_sqrt (by positivity : 0 ≤ ‖w₂ 0‖ ^ 2 + ‖w₂ 1‖ ^ 2)
    rw [hw₂, one_pow] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this.symm
  let t : ℝ := w₁ 1 / (1 - w₁ 0)
  have hd₁ : 1 - w₁ 0 ≠ 0 := sub_ne_zero.mpr hne₁.symm
  have hd₂ : 1 - w₂ 0 ≠ 0 := sub_ne_zero.mpr hne₂.symm
  have hy₁ : w₁ 1 = t * (1 - w₁ 0) := (div_eq_iff hd₁).mp rfl
  have hy₂ : w₂ 1 = t * (1 - w₂ 0) := (div_eq_iff hd₂).mp hster.symm
  have hquad₁ : (1 - w₁ 0) * ((1 + w₁ 0) - t ^ 2 * (1 - w₁ 0)) = 0 := by
    calc (1 - w₁ 0) * ((1 + w₁ 0) - t ^ 2 * (1 - w₁ 0))
        = 1 - (w₁ 0 ^ 2 + (t * (1 - w₁ 0)) ^ 2) := by ring
      _ = 1 - (w₁ 0 ^ 2 + w₁ 1 ^ 2) := by rw [← hy₁]
      _ = 0 := by linarith
  have hquad₂ : (1 - w₂ 0) * ((1 + w₂ 0) - t ^ 2 * (1 - w₂ 0)) = 0 := by
    calc (1 - w₂ 0) * ((1 + w₂ 0) - t ^ 2 * (1 - w₂ 0))
        = 1 - (w₂ 0 ^ 2 + (t * (1 - w₂ 0)) ^ 2) := by ring
      _ = 1 - (w₂ 0 ^ 2 + w₂ 1 ^ 2) := by rw [← hy₂]
      _ = 0 := by linarith
  have hx₁ : (1 + t ^ 2) * w₁ 0 = t ^ 2 - 1 := by
    have h0 := (mul_eq_zero.mp hquad₁).resolve_left hd₁; linarith
  have hx₂ : (1 + t ^ 2) * w₂ 0 = t ^ 2 - 1 := by
    have h0 := (mul_eq_zero.mp hquad₂).resolve_left hd₂; linarith
  have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hx_eq : w₁ 0 = w₂ 0 := mul_left_cancel₀ hpos (hx₁.trans hx₂.symm)
  have hy_eq : w₁ 1 = w₂ 1 := by rw [hy₁, hy₂, hx_eq]
  ext i; fin_cases i <;> assumption

private lemma sphere_surjective_of_continuous_injective_mapsTo {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hcont : Continuous h)
    (hinj : Function.Injective h)
    (hmaps : MapsTo h (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) s)) :
    0 < s ∧ h '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) s := by
  have hspos : 0 < s := by
    rcases hs.eq_or_lt with rfl | hpos
    · have hp1 : r • EuclideanSpace.single 0 1 ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
          PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
      have hp2 : (-r) • EuclideanSpace.single 0 1 ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos hr, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
      have hh1 := hmaps hp1
      have hh2 := hmaps hp2
      rw [Metric.mem_sphere, dist_zero_right, norm_eq_zero] at hh1 hh2
      have heq := hinj (hh1.trans hh2.symm)
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one] at h0
      linarith
    · exact hpos
  refine ⟨hspos, Subset.antisymm hmaps.image_subset ?_⟩
  by_contra hnot_sub
  obtain ⟨p, hp_sph, hp_not_img⟩ := not_subset.mp hnot_sub
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hp1 : s⁻¹ • p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hp_sph ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le), hp_sph,
      inv_mul_cancel₀ hspos.ne']
  obtain ⟨tp, htp⟩ := TauCeti.circleSphereHomeomorph.surjective ⟨s⁻¹ • p, hp1⟩
  obtain ⟨θp, rfl⟩ := QuotientAddGroup.mk_surjective tp
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ s⁻¹ • planarRot (-θp) (h z)
  have hg_cont : Continuous g :=
    (continuous_const (y := s⁻¹)).smul ((isometry_planarRot (-θp)).continuous.comp hcont)
  have hg_inj : Function.Injective g :=
    (smul_right_injective _ (inv_ne_zero hspos.ne')).comp
      ((isometry_planarRot (-θp)).injective.comp hinj)
  have hg_sph : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
      g z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ (g z) 0 ≠ 1 := by
    intro z hz
    have hhz := hmaps hz
    rw [Metric.mem_sphere, dist_zero_right] at hhz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [g]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le), norm_planarRot, hhz,
        inv_mul_cancel₀ hspos.ne']
    · intro hg0
      have hgnorm : (g z) 0 ^ 2 + (g z) 1 ^ 2 = 1 := by
        have h1 : ‖g z‖ = 1 := by
          dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le),
            norm_planarRot, hhz, inv_mul_cancel₀ hspos.ne']
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h1
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ ‖(g z) 0‖ ^ 2 + ‖(g z) 1‖ ^ 2)
        rw [h1, one_pow] at hsq
        simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
      have hg1 : (g z) 1 = 0 := by nlinarith
      have hgz_eq : g z = (TauCeti.circleSphereHomeomorph (0 : AddCircle (2 * Real.pi)) :
          EuclideanSpace ℝ (Fin 2)) := by
        ext i; rw [← AddCircle.coe_zero, TauCeti.circleSphereHomeomorph_coe]
        fin_cases i <;> simp [hg0, hg1]
      have hrot_p :
          planarRot (-θp) p =
            s • (TauCeti.circleSphereHomeomorph (0 : AddCircle (2 * Real.pi)) :
              EuclideanSpace ℝ (Fin 2)) := by
        have hp_eq : p = s • (TauCeti.circleSphereHomeomorph (θp : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2)) := by
          have h1 := congrArg Subtype.val htp
          rw [h1, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
        have hlin : IsLinearMap ℝ (planarRot (-θp)) :=
          ⟨fun x y ↦ by
            apply e2EquivComplex.injective; simp only [map_add, e2EquivComplex_planarRot, mul_add],
          fun c x ↦ by
            apply e2EquivComplex.injective
            simp only [map_smul, e2EquivComplex_planarRot, Complex.real_smul]; ring⟩
        rw [hp_eq, hlin.map_smul]
        congr 1
        ext i
        rw [← AddCircle.coe_zero, TauCeti.circleSphereHomeomorph_coe,
          TauCeti.circleSphereHomeomorph_coe]
        fin_cases i
        · rw [Fin.zero_eta, planarRot_apply_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.cos_neg, Real.sin_neg, Real.cos_zero]
          have := Real.cos_sq_add_sin_sq θp; linarith
        · rw [Fin.mk_one, planarRot_apply_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.cos_neg, Real.sin_neg, Real.sin_zero]
          ring
      have h_eq_p : h z = p := by
        apply (isometry_planarRot (-θp)).injective
        apply smul_right_injective _ (inv_ne_zero hspos.ne')
        change g z = s⁻¹ • planarRot (-θp) p
        rw [hgz_eq, hrot_p, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
      exact hp_not_img ⟨z, hz, h_eq_p⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ r • (TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) :
      EuclideanSpace ℝ (Fin 2))
  have hγ_cont : Continuous γ := by
    dsimp only [γ]; fun_prop
  have hγ_sph : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := fun t ↦ by
    have h1 := (TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi))).2
    rw [Metric.mem_sphere, dist_zero_right] at h1 ⊢
    dsimp only [γ]; rw [norm_smul, Real.norm_of_nonneg hr.le, h1, mul_one]
  have hγ_per : ∀ t : ℝ, γ (t + 2 * Real.pi) = γ t := fun t ↦ by
    dsimp only [γ]
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let φ : ℝ → ℝ := fun t ↦ (g (γ t)) 1 / (1 - (g (γ t)) 0)
  have hφ_cont : Continuous φ := by
    refine Continuous.div ?_ (continuous_const.sub ?_) fun t ↦
      sub_ne_zero.mpr (hg_sph (γ t) (hγ_sph t)).2.symm
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp (hg_cont.comp hγ_cont)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (hg_cont.comp hγ_cont)
  have hφ_per : ∀ t : ℝ, φ (t + 2 * Real.pi) = φ t := fun t ↦ by
    dsimp only [φ]; rw [hγ_per]
  have hφ_inj_Ico : InjOn φ (Ico 0 (2 * Real.pi)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := hg_sph (γ t₁) (hγ_sph t₁)
    have h2 := hg_sph (γ t₂) (hγ_sph t₂)
    have hg_eq : g (γ t₁) = g (γ t₂) :=
      stereographic_unitCircle_injective h1.1 h2.1 h1.2 h2.2 heq
    have hγ_eq : γ t₁ = γ t₂ := hg_inj hg_eq
    have hsph_eq :
        (TauCeti.circleSphereHomeomorph (t₁ : AddCircle (2 * Real.pi)) :
          EuclideanSpace ℝ (Fin 2)) =
        (TauCeti.circleSphereHomeomorph (t₂ : AddCircle (2 * Real.pi)) :
          EuclideanSpace ℝ (Fin 2)) :=
      smul_right_injective _ hr.ne' hγ_eq
    have hcoe_eq : (t₁ : AddCircle (2 * Real.pi)) = (t₂ : AddCircle (2 * Real.pi)) :=
      TauCeti.circleSphereHomeomorph.injective (Subtype.ext hsph_eq)
    rw [← zero_add (2 * Real.pi)] at ht₁ ht₂
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ht₁ ht₂).mp hcoe_eq
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Real.two_pi_pos.le) hφ_cont.continuousOn
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr Real.two_pi_pos.le) hφ_cont.continuousOn
  have hreduce : ∀ t₀ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), φ t = φ t₀ := fun t₀ ht₀ ↦ by
    rcases lt_or_eq_of_le ht₀.2 with hlt | rfl
    · exact ⟨t₀, ⟨ht₀.1, hlt⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, by simpa only [zero_add] using (hφ_per 0).symm⟩
  obtain ⟨a, ha_ico, ha_eq⟩ := hreduce a₀ ha₀_mem
  obtain ⟨b, hb_ico, hb_eq⟩ := hreduce b₀ hb₀_mem
  have hmin_all : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), φ a ≤ φ t := fun t ht ↦
    ha_eq ▸ ha₀_min ht
  have hmax_all : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), φ t ≤ φ b := fun t ht ↦
    hb_eq ▸ hb₀_max ht
  have hpi_pos := Real.pi_pos
  have hab_ne : a ≠ b := by
    intro h_eq
    have hpi_mem : Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hpi_pos.le, by linarith⟩
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
    have h0_eq_pi : φ 0 = φ Real.pi :=
      le_antisymm ((hmax_all 0 h0_mem).trans (h_eq ▸ hmin_all Real.pi hpi_mem))
        ((hmax_all Real.pi hpi_mem).trans (h_eq ▸ hmin_all 0 h0_mem))
    have h0_ico : (0 : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos⟩
    have hpi_ico : Real.pi ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨hpi_pos.le, by linarith⟩
    exact Real.pi_ne_zero (hφ_inj_Ico h0_ico hpi_ico h0_eq_pi).symm
  have hmid_val : ∀ u v : ℝ, u ≤ v → (φ u = φ a ∧ φ v = φ b) ∨ (φ u = φ b ∧ φ v = φ a) →
      ∃ t ∈ Ioo u v, φ t = (φ a + φ b) / 2 := by
    intro u v huv huv_ends
    have hlt_ab : φ a < φ b := lt_of_le_of_ne
      (hmin_all b ⟨hb_ico.1, hb_ico.2.le⟩) (fun h ↦ hab_ne (hφ_inj_Ico ha_ico hb_ico h))
    rcases huv_ends with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hmem : (φ a + φ b) / 2 ∈ Icc (φ u) (φ v) := ⟨by linarith, by linarith⟩
      obtain ⟨t, ht_icc, hφt⟩ := intermediate_value_Icc huv hφ_cont.continuousOn hmem
      refine ⟨t, ⟨lt_of_le_of_ne ht_icc.1 ?_, lt_of_le_of_ne ht_icc.2 ?_⟩, hφt⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    · have hmem : (φ a + φ b) / 2 ∈ Icc (φ v) (φ u) := ⟨by linarith, by linarith⟩
      obtain ⟨t, ht_icc, hφt⟩ := intermediate_value_Icc' huv hφ_cont.continuousOn hmem
      refine ⟨t, ⟨lt_of_le_of_ne ht_icc.1 ?_, lt_of_le_of_ne ht_icc.2 ?_⟩, hφt⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · obtain ⟨t₁, ht₁, hφt₁⟩ := hmid_val a b hab.le (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨t₂, ht₂, hφt₂⟩ :=
      hmid_val b (a + 2 * Real.pi) (by linarith [hb_ico.2, ha_ico.1]) (Or.inr ⟨rfl, hφ_per a⟩)
    have hdiff_pos : 0 < t₂ - t₁ := by linarith [ht₁.2, ht₂.1]
    have hdiff_lt : t₂ - t₁ < 2 * Real.pi := by linarith [ht₁.1, ht₂.2]
    have ht₁_ico : t₁ ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [ha_ico.1, ht₁.1], by linarith [ht₁.2, hb_ico.2]⟩
    rcases lt_or_ge t₂ (2 * Real.pi) with hlt | hge
    · have ht₂_ico : t₂ ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hb_ico.1, ht₂.1], hlt⟩
      have heq_t := hφ_inj_Ico ht₁_ico ht₂_ico (hφt₁.trans hφt₂.symm)
      linarith
    · have ht₂_sub : t₂ - 2 * Real.pi ∈ Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith, by linarith [ht₂.2, ha_ico.2]⟩
      have heq_t := hφ_inj_Ico ht₁_ico ht₂_sub
        (by rw [← sub_add_cancel t₂ (2 * Real.pi), hφ_per] at hφt₂; exact hφt₁.trans hφt₂.symm)
      linarith
  · obtain ⟨t₁, ht₁, hφt₁⟩ := hmid_val b a hba.le (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨t₂, ht₂, hφt₂⟩ :=
      hmid_val a (b + 2 * Real.pi) (by linarith [ha_ico.2, hb_ico.1]) (Or.inl ⟨rfl, hφ_per b⟩)
    have hdiff_pos : 0 < t₂ - t₁ := by linarith [ht₁.2, ht₂.1]
    have hdiff_lt : t₂ - t₁ < 2 * Real.pi := by linarith [ht₁.1, ht₂.2]
    have ht₁_ico : t₁ ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [hb_ico.1, ht₁.1], by linarith [ht₁.2, ha_ico.2]⟩
    rcases lt_or_ge t₂ (2 * Real.pi) with hlt | hge
    · have ht₂_ico : t₂ ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ha_ico.1, ht₂.1], hlt⟩
      have heq_t := hφ_inj_Ico ht₁_ico ht₂_ico (hφt₁.trans hφt₂.symm)
      linarith
    · have ht₂_sub : t₂ - 2 * Real.pi ∈ Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith, by linarith [ht₂.2, hb_ico.2]⟩
      have heq_t := hφ_inj_Ico ht₁_ico ht₂_sub
        (by rw [← sub_add_cancel t₂ (2 * Real.pi), hφ_per] at hφt₂; exact hφt₁.trans hφt₂.symm)
      linarith

private lemma isConnected_sphere_e2 {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [isConnected_singleton]
  · have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let φ : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ r • (TauCeti.circleSphereHomeomorph t : EuclideanSpace ℝ (Fin 2))
    have hφ_cont : Continuous φ := by
      dsimp only [φ]; fun_prop
    have himg : φ '' univ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
      ext w; simp only [mem_image, mem_univ, true_and, Metric.mem_sphere, dist_zero_right]
      constructor
      · rintro ⟨t, rfl⟩
        have h1 := (TauCeti.circleSphereHomeomorph t).2
        rw [Metric.mem_sphere, dist_zero_right] at h1
        dsimp only [φ]; rw [norm_smul, Real.norm_of_nonneg hrpos.le, h1, mul_one]
      · intro hw
        have hw1 : r⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le), hw, inv_mul_cancel₀ hrpos.ne']
        obtain ⟨t, ht⟩ := TauCeti.circleSphereHomeomorph.surjective ⟨r⁻¹ • w, hw1⟩
        refine ⟨t, ?_⟩
        have h1 := congrArg Subtype.val ht
        dsimp only [φ]; rw [h1, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
    rw [← himg]
    exact isConnected_univ.image φ hφ_cont.continuousOn

private lemma cantorSet_subsingleton_of_isPreconnected {S : Set ℝ} (hS : S ⊆ cantorSet)
    (hconn : IsPreconnected S) : S.Subsingleton := by
  intro x hx y hy
  have h1 : (⟨x, hS hx⟩ : cantorSet) = ⟨y, hS hy⟩ := by
    apply cantorSetHomeomorphNatToBool.injective
    ext n
    let eval : cantorSet → Bool := fun c ↦ cantorSetHomeomorphNatToBool c n
    have heval_cont : Continuous eval :=
      (continuous_apply n).comp cantorSetHomeomorphNatToBool.continuous
    let T : Set cantorSet := Subtype.val ⁻¹' S
    have hT_conn : IsPreconnected T :=
      IsInducing.subtypeVal.isPreconnected_image.mp
        (by simpa [T, Subtype.image_preimage_coe, inter_eq_right.mpr hS] using hconn)
    have himg_sub : (eval '' T).Subsingleton :=
      (hT_conn.image eval heval_cont.continuousOn).subsingleton
    exact himg_sub ⟨⟨x, hS hx⟩, hx, rfl⟩ ⟨⟨y, hS hy⟩, hy, rfl⟩
  exact congrArg Subtype.val h1

private lemma diam_sphere_e2_le {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) ≤ 2 * r := by
  refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy ↦ ?_
  rw [Metric.mem_sphere, dist_zero_right] at hx hy
  calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
    _ = 2 * r := by rw [dist_zero_right, dist_zero_left, hx, hy]; ring

private lemma diam_sphere_e2_eq {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) = 2 * r := by
  refine le_antisymm (diam_sphere_e2_le hr) ?_
  have hp1 : r • EuclideanSpace.single 0 1 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr,
      PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
  have hp2 : (-r) • EuclideanSpace.single 0 1 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hr, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
  have hsub :
      r • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
        (-r) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      (2 * r) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    rw [← sub_smul]; congr 1; ring
  calc 2 * r = dist (r • EuclideanSpace.single 0 1) ((-r) • EuclideanSpace.single 0 1) := by
        rw [dist_eq_norm, hsub, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
          abs_of_nonneg (by linarith)]
    _ ≤ Metric.diam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_sphere hp1 hp2

/-- **Sharp repaired Proposition 1 (`The_RIFS_paper.tex`, lines 277–293)**: the Cantor target
`Papers.arxiv_2305_03426.cantorTarget` is not an invariant set of any finite IFS of
*injective* Banach contractions on $\mathbb{R}^2$. -/
theorem cantorTarget_not_isInvariantSet_of_injective {ι : Type*}
    {h : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hh : IsContractionIFS h) (hinj : ∀ i : ι, Function.Injective (h i)) :
    ¬ IsInvariantSet h cantorTarget := by
  intro hinv
  obtain ⟨α, hα⟩ := exists_uniform_isBanachContractionWith_of_isContractionIFS hh
  obtain ⟨i₀⟩ := hh.nonempty
  have hα_nonneg : 0 ≤ α := (hα i₀).nonneg
  have hα_lt_one : α < 1 := (hα i₀).lt_one
  have hrad_const : ∀ (i : ι) {r : ℝ} (hr : r ∈ cantorSet),
      ∃ s ∈ cantorSet, MapsTo (h i) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) s) := by
    intro i r hr
    have hsph_conn := isConnected_sphere_e2 (cantorSet_subset_unitInterval hr).1
    have hnorm_conn :
        IsConnected ((fun z ↦ ‖h i z‖) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) :=
      hsph_conn.image (fun z ↦ ‖h i z‖) (continuous_norm.comp (hα i).continuous).continuousOn
    have hnorm_sub :
        ((fun z ↦ ‖h i z‖) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) ⊆ cantorSet := by
      rintro _ ⟨z, hz, rfl⟩
      have hhz : h i z ∈ cantorTarget := by
        rw [← hinv.setHutchinsonOp_eq]
        exact Dynamics.image_subset_setHutchinsonOp h cantorTarget i
          (mem_image_of_mem (h i) (sphere_subset_cantorTarget hr hz))
      exact hhz
    have hsubsing := cantorSet_subsingleton_of_isPreconnected hnorm_sub hnorm_conn.isPreconnected
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩⟩ := hnorm_conn.nonempty
    refine ⟨‖h i z₀‖, hnorm_sub ⟨z₀, hz₀, rfl⟩, fun z hz ↦ ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact hsubsing ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩
  have h3 : ∀ m : ℕ, (1 / 3 : ℝ) ^ m ∈ cantorSet := fun m ↦ by
    induction m with
    | zero => simpa only [pow_zero] using one_mem_cantorSet
    | succ m ih =>
      rw [pow_succ, ← div_eq_mul_one_div]
      exact cantorSet_div_three_mem ih
  have hzero_eq : ∀ i : ι, h i 0 = 0 := by
    intro i
    obtain ⟨s, hs, hmaps⟩ := hrad_const i zero_mem_cantorSet
    have h0_mem : ‖h i 0‖ = s := by
      have hpt := hmaps (by rw [Metric.mem_sphere, dist_self])
      rwa [Metric.mem_sphere, dist_zero_right] at hpt
    suffices hs0 : s = 0 by rw [hs0] at h0_mem; exact norm_eq_zero.mp h0_mem
    by_contra hs_ne
    have hs_pos : 0 < s := lt_of_le_of_ne (cantorSet_subset_unitInterval hs).1 (Ne.symm hs_ne)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hs_pos (by linarith : 0 < α + 1))
      (by norm_num : (1 / 3 : ℝ) < 1)
    obtain ⟨sm, _, hsm_maps⟩ := hrad_const i (h3 m)
    let em : EuclideanSpace ℝ (Fin 2) := ((1 / 3 : ℝ) ^ m) • EuclideanSpace.single 0 1
    have hem_sph : em ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 3 : ℝ) ^ m) := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [em]
      rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity),
        norm_one, mul_one]
    have hsm_eq : ‖h i em‖ = sm := by
      have hpt := hsm_maps hem_sph
      rwa [Metric.mem_sphere, dist_zero_right] at hpt
    have hdist_le : dist (h i em) (h i 0) ≤ α * (1 / 3 : ℝ) ^ m := by
      calc dist (h i em) (h i 0) ≤ α * dist em 0 := (hα i).dist_le em 0
        _ = α * (1 / 3 : ℝ) ^ m := by
            rw [dist_zero_right]; dsimp only [em]
            rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity),
              norm_one, mul_one]
    have hsm_ge : s - α * (1 / 3 : ℝ) ^ m ≤ sm := by
      have htri : ‖h i 0‖ ≤ ‖h i em‖ + dist (h i em) (h i 0) := by
        rw [dist_eq_norm, norm_sub_rev]; exact norm_le_norm_add_norm_sub' _ _
      linarith
    have hα_mul_lt : α * (1 / 3 : ℝ) ^ m < s := by
      have h1 := (lt_div_iff₀ (by linarith : 0 < α + 1)).mp hm
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 3) m]
    have hsm_pos : 0 < sm := by linarith
    have hsurj := (sphere_surjective_of_continuous_injective_mapsTo
      (pow_pos (by norm_num) m) hsm_pos.le (hα i).continuous (hinj i) hsm_maps).2
    have hdiam_le : Metric.diam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) sm) ≤
        α * Metric.diam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 3 : ℝ) ^ m)) := by
      rw [← hsurj]
      exact (hα i).lipschitzWith.diam_image_le _ Metric.isBounded_sphere
    rw [diam_sphere_e2_eq hsm_pos.le] at hdiam_le
    have hdiam_rm := diam_sphere_e2_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) m)
    have hmul_le :
        α * Metric.diam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 3 : ℝ) ^ m)) ≤
          α * (2 * (1 / 3 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hdiam_rm hα_nonneg
    have h2sm : sm ≤ α * (1 / 3 : ℝ) ^ m := by linarith
    have h2α_lt : 2 * (α * (1 / 3 : ℝ) ^ m) < s := by
      have h1 := (lt_div_iff₀ (by linarith : 0 < α + 1)).mp hm
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 3) m]
    linarith
  have he0_mem : EuclideanSpace.single 0 (1 : ℝ) ∈ cantorTarget := by
    rw [mem_cantorTarget_iff, PiLp.norm_single, Real.norm_eq_abs, abs_one]
    exact one_mem_cantorSet
  rw [← hinv.setHutchinsonOp_eq, Dynamics.mem_setHutchinsonOp_iff] at he0_mem
  obtain ⟨i, z₀, hz₀_mem, hiz₀⟩ := he0_mem
  let r₀ : ℝ := ‖z₀‖
  have hr₀_mem : r₀ ∈ cantorSet := hz₀_mem
  have hr₀_pos : 0 < r₀ := by
    rcases (cantorSet_subset_unitInterval hr₀_mem).1.eq_or_lt with h0 | hpos
    · have hz0_eq : z₀ = 0 := norm_eq_zero.mp h0.symm
      rw [hz0_eq, hzero_eq i] at hiz₀
      have h1 := congrFun (congrArg WithLp.ofLp hiz₀) 0
      simp at h1
    · exact hpos
  obtain ⟨s₀, _, hs₀_maps⟩ := hrad_const i hr₀_mem
  have hs₀_eq : s₀ = 1 := by
    have hpt := hs₀_maps (by rw [Metric.mem_sphere, dist_zero_right])
    rw [Metric.mem_sphere, dist_zero_right, hiz₀, PiLp.norm_single, Real.norm_eq_abs,
      abs_one] at hpt
    exact hpt.symm
  rw [hs₀_eq] at hs₀_maps
  have hsurj := (sphere_surjective_of_continuous_injective_mapsTo
    hr₀_pos zero_le_one (hα i).continuous (hinj i) hs₀_maps).2
  have hdiam_le : Metric.diam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
      α * Metric.diam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₀) := by
    rw [← hsurj]
    exact (hα i).lipschitzWith.diam_image_le _ Metric.isBounded_sphere
  rw [diam_sphere_e2_eq zero_le_one] at hdiam_le
  have hdiam_r₀ := diam_sphere_e2_le hr₀_pos.le
  have hr₀_le_one : r₀ ≤ 1 := (cantorSet_subset_unitInterval hr₀_mem).2
  nlinarith [mul_le_mul_of_nonneg_left hdiam_r₀ hα_nonneg]

/-- Existence witness for the sharp repaired Proposition 1: there exists an R-IFS on $\mathbb{R}^2$
whose minimal invariant set is not an invariant set of any finite IFS of injective Banach
contractions. -/
theorem exists_rifs_minimalInvariantSet_not_injective_ifs_invariant :
    ∃ (ιR ιF : Type) (R : ιR → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : ιF → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsRIFS R f ∧
        ∀ {ι : Type*} {h : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
          IsContractionIFS h → (∀ i : ι, Function.Injective (h i)) →
            ¬ IsInvariantSet h (minimalInvariantSet R f) := by
  refine ⟨Fin 1, Fin 2, cantorTargetR (Real.sqrt 2), cantorTargetF,
    isRIFS_cantorTarget (Real.sqrt 2), fun hh hinj ↦ ?_⟩
  rw [minimalInvariantSet_cantorTarget_eq irrational_sqrt_two]
  exact cantorTarget_not_isInvariantSet_of_injective hh hinj

/-- Non-vacuity witness for
`Papers.arxiv_2305_03426.cantorTarget_not_isInvariantSet_of_injective`:
`Papers.arxiv_2305_03426.sierpinskiIFS` is a finite contraction IFS on $\mathbb{R}^2$ whose
branches are all injective. -/
theorem exists_injective_isContractionIFS_e2 :
    ∃ (ι : Type) (h : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsContractionIFS h ∧ (∀ i : ι, Function.Injective (h i)) ∧
        ¬ IsInvariantSet h cantorTarget := by
  have hinj : ∀ k : Fin 3, Function.Injective (sierpinskiIFS k) := by
    intro k x y hxy
    rw [sierpinskiIFS_apply] at hxy
    have hrot_inj : Function.Injective ((sierpinskiR 0)^[k.1]) :=
      (isometry_planarRot _).injective.iterate k.1
    have hf_inj : Function.Injective (sierpinskiF 0) := by
      intro a b hab
      apply e2EquivComplex.injective
      have h1 : e2EquivComplex a / 2 + 1 = e2EquivComplex b / 2 + 1 :=
        e2EquivComplex.symm.injective hab
      have h2 : e2EquivComplex a / 2 = e2EquivComplex b / 2 := add_right_cancel h1
      exact (div_left_inj₀ (by norm_num : (2 : ℂ) ≠ 0)).mp h2
    exact hf_inj (hrot_inj hxy)
  exact ⟨Fin 3, sierpinskiIFS, isContractionIFS_sierpinskiIFS, hinj,
    cantorTarget_not_isInvariantSet_of_injective isContractionIFS_sierpinskiIFS hinj⟩

end SharpInjectiveProposition1

end Papers.arxiv_2305_03426
