module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, Boyan Zlatanov, "On the UC
   and UC* properties and the existence of best proximity points in metric spaces",
   arXiv:2303.05850 (v2), https://arxiv.org/abs/2303.05850. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05850.ConvexityCharacterization
public import Papers.arxiv_2303_05850.Defs
public import Papers.arxiv_2303_05850.ProximityTheorems

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Unconditional Non-Vacuity Witnesses for Best Proximity and Convexity Theorems

This module provides unconditional, non-degenerate joint-hypothesis witness theorems on the real
Banach space $\mathbb{R}$ for the headline proximity and convexity theorems in
`Papers/arxiv_2303_05850/`, verified under standard Lean axioms.

## Main declarations

- `nonvacuity_cyclicContraction_and_suzuki`: witnesses $A = [-1, 0]$ and $B = [1, 2]$ in
  $\mathbb{R}$ with $\mathrm{dist}(A, B) = 1$, mutual $UC$ and $BUC$ properties, and a cyclic
  contraction (hence Suzuki cyclic contraction) $T$ with constant $1/2$.
- `nonvacuity_coupledCyclicContraction`: witnesses $A = [-1, 0]$ and $B = [1, 2]$ in $\mathbb{R}$
  with $\mathrm{dist}(A, B) = 1$, mutual $UC^*$, $RUC^*$, and $BUC$ properties, and a coupled
  cyclic contraction pair $(F, G)$ with constants $\alpha = \beta = 1/4$.
- `nonvacuity_isUCED_proposition18`: witnesses `IsUCED ℝ`, $A = [-1, 0]$, $B = [1, 2]$,
  $\mathrm{dist}(A, B) = 1$, and `HasUC A B` via Proposition 18.
- `nonvacuity_closedBall_uc_and_dir`: witnesses $B = \{w \in \mathbb{R} : \|w\| \ge 2\}$ and
  $p = 2 \in B$ attaining $\mathrm{dist}(B, \overline{B}_1(0)) = 1$, together with
  `HasUC (closedBall (0 : ℝ) 1) B` and `IsUniformlyConvexInDirection ℝ (‖p‖⁻¹ • p)`.
-/

public section

namespace Papers.arxiv_2303_05850

open Metric Set

section Helpers

private lemma setDist_Icc_neg_one_zero_one_two :
    setDist (Icc (-1 : ℝ) 0) (Icc (1 : ℝ) 2) = 1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm ?_ ?_
  · exact (setDist_le_dist h0 h1).trans_eq (by rw [Real.dist_eq]; norm_num)
  · rw [le_setDist_iff ⟨0, h0⟩ ⟨1, h1⟩]
    intro a ha b hb
    rw [mem_Icc] at ha hb
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith

private lemma isCyclicContraction_Icc_witness :
    let A : Set ℝ := Icc (-1 : ℝ) 0
    let B : Set ℝ := Icc (1 : ℝ) 2
    let T : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 - x / 2 else -(x - 1) / 2
    IsCyclicContraction A B (1 / 2) T := by
  intro A B T
  refine ⟨⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, by norm_num, by norm_num, fun x hx y hy ↦ ?_⟩
  · rw [mem_Icc] at hx ⊢
    dsimp only [T]
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hx.2).elim]
    constructor <;> linarith
  · rw [mem_Icc] at hy ⊢
    dsimp only [T]
    rw [ite_eq_right_iff.mpr fun hle ↦ by linarith]
    constructor <;> linarith
  · rw [mem_Icc] at hx hy
    dsimp only [T]
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hx.2).elim,
      ite_eq_right_iff.mpr fun hle ↦ by linarith,
      setDist_Icc_neg_one_zero_one_two, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith

private lemma isCoupledCyclicContraction_Icc_witness :
    let A : Set ℝ := Icc (-1 : ℝ) 0
    let B : Set ℝ := Icc (1 : ℝ) 2
    let F : ℝ × ℝ → ℝ := fun p ↦ 1 - (p.1 + p.2) / 4
    let G : ℝ × ℝ → ℝ := fun p ↦ -((p.1 - 1) + (p.2 - 1)) / 4
    IsCoupledCyclicContraction A B (1 / 4) (1 / 4) F G := by
  intro A B F G
  refine ⟨⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩, by norm_num, by norm_num, by norm_num,
    fun x hx y hy u hu v hv ↦ ?_⟩
  · rcases hp with ⟨hp1, hp2⟩
    rw [mem_Icc] at hp1 hp2 ⊢
    dsimp only [F]
    constructor <;> linarith
  · rcases hq with ⟨hq1, hq2⟩
    rw [mem_Icc] at hq1 hq2 ⊢
    dsimp only [G]
    constructor <;> linarith
  · rw [mem_Icc] at hx hy hu hv
    rw [setDist_Icc_neg_one_zero_one_two]
    dsimp only [F, G]
    simp only [Real.dist_eq]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private lemma setDist_two_le_closedBall_zero_one :
    setDist {w : ℝ | 2 ≤ ‖w‖} (closedBall (0 : ℝ) 1) = 1 := by
  have hB : {w : ℝ | 2 ≤ ‖w‖}.Nonempty := ⟨2, by change 2 ≤ ‖(2 : ℝ)‖; norm_num⟩
  refine le_antisymm ?_ ?_
  · have h2 : (2 : ℝ) ∈ {w : ℝ | 2 ≤ ‖w‖} := by change 2 ≤ ‖(2 : ℝ)‖; norm_num
    have h1 : (1 : ℝ) ∈ closedBall (0 : ℝ) 1 := by rw [mem_closedBall_zero_iff]; norm_num
    exact (setDist_le_dist h2 h1).trans_eq (by rw [Real.dist_eq]; norm_num)
  · rw [le_setDist_iff hB (nonempty_closedBall.mpr zero_le_one)]
    intro w hw a ha
    change 2 ≤ ‖w‖ at hw
    rw [mem_closedBall_zero_iff] at ha
    rw [dist_eq_norm]
    have htri : ‖w‖ ≤ ‖w - a‖ + ‖a‖ := by simpa using norm_add_le (w - a) a
    linarith

end Helpers

section Witnesses

/-- Unconditional non-degenerate witness on $\mathbb{R}$ for the cyclic and Suzuki cyclic
contraction best proximity point theorems (`existsUnique_bestProximityPt_of_hasBUC_suzuki`,
`existsUnique_bestProximityPt_of_hasUC_suzuki`,
`existsUnique_bestProximityPt_of_hasBUC_contraction`, and
`existsUnique_bestProximityPt_of_uniformConvexSpace`), using $A = [-1, 0]$ and $B = [1, 2]$
with $\mathrm{dist}(A, B) = 1$. -/
theorem nonvacuity_cyclicContraction_and_suzuki :
    let A : Set ℝ := Icc (-1 : ℝ) 0
    let B : Set ℝ := Icc (1 : ℝ) 2
    let T : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 - x / 2 else -(x - 1) / 2
    A.Nonempty ∧ B.Nonempty ∧ IsClosed A ∧ IsClosed B ∧ Convex ℝ A ∧ Convex ℝ B ∧
      setDist A B = 1 ∧ HasUC A B ∧ HasUC B A ∧ HasBUC A B ∧ HasBUC B A ∧
      IsCyclicContraction A B (1 / 2) T ∧ IsSuzukiCyclicContraction A B (1 / 2) T := by
  intro A B T
  have hA : A.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hB : B.Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  have hconvA : Convex ℝ A := convex_Icc (-1 : ℝ) 0
  have hconvB : Convex ℝ B := convex_Icc (1 : ℝ) 2
  have hUC_AB : HasUC A B := hasUC_of_uniformConvexSpace hA hB hconvA
  have hUC_BA : HasUC B A := hasUC_of_uniformConvexSpace hB hA hconvB
  have hcontr : IsCyclicContraction A B (1 / 2) T := isCyclicContraction_Icc_witness
  exact ⟨hA, hB, isClosed_Icc, isClosed_Icc, hconvA, hconvB, setDist_Icc_neg_one_zero_one_two,
    hUC_AB, hUC_BA, hUC_AB.hasBUC, hUC_BA.hasBUC, hcontr, hcontr.isSuzukiCyclicContraction⟩

/-- Unconditional non-degenerate witness on $\mathbb{R}$ for the coupled best proximity point
theorems (`exists_coupledBestProximityPt_of_hasBUC`, `exists_coupledBestProximityPt_of_hasUCStar`,
and `isBounded_coupled_iterate_of_contraction`), as well as restricted property $UC^*$
(Definition 19a / Theorem 30, `HasRUCStar`, `HasBUC.hasRUCStar`) in `arXiv:2303.05850v2`, using
$A = [-1, 0]$ and $B = [1, 2]$ with $\mathrm{dist}(A, B) = 1$ and contraction constants
$\alpha = \beta = 1/4$. -/
theorem nonvacuity_coupledCyclicContraction :
    let A : Set ℝ := Icc (-1 : ℝ) 0
    let B : Set ℝ := Icc (1 : ℝ) 2
    let F : ℝ × ℝ → ℝ := fun p ↦ 1 - (p.1 + p.2) / 4
    let G : ℝ × ℝ → ℝ := fun p ↦ -((p.1 - 1) + (p.2 - 1)) / 4
    A.Nonempty ∧ B.Nonempty ∧ IsClosed A ∧ IsClosed B ∧ setDist A B = 1 ∧
      HasUCStar A B ∧ HasUCStar B A ∧ HasRUCStar A B ∧ HasRUCStar B A ∧
      HasBUC A B ∧ HasBUC B A ∧ IsCoupledCyclicContraction A B (1 / 4) (1 / 4) F G := by
  intro A B F G
  have hA : A.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hB : B.Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  have hUC_AB : HasUC A B := hasUC_of_uniformConvexSpace hA hB (convex_Icc (-1 : ℝ) 0)
  have hUC_BA : HasUC B A := hasUC_of_uniformConvexSpace hB hA (convex_Icc (1 : ℝ) 2)
  exact ⟨hA, hB, isClosed_Icc, isClosed_Icc, setDist_Icc_neg_one_zero_one_two,
    hUC_AB.hasUCStar, hUC_BA.hasUCStar,
    hUC_AB.hasUCStar.hasRUCStar, hUC_BA.hasUCStar.hasRUCStar,
    hUC_AB.hasBUC, hUC_BA.hasBUC, isCoupledCyclicContraction_Icc_witness⟩

/-- Unconditional non-degenerate witness on $\mathbb{R}$ for Proposition 18
(`hasUC_of_isUCED_of_isCompact_closure`), using `IsUCED ℝ`, $A = [-1, 0]$, and $B = [1, 2]$
with $\mathrm{dist}(A, B) = 1$. -/
theorem nonvacuity_isUCED_proposition18 :
    let A : Set ℝ := Icc (-1 : ℝ) 0
    let B : Set ℝ := Icc (1 : ℝ) 2
    IsUCED ℝ ∧ A.Nonempty ∧ B.Nonempty ∧ Convex ℝ A ∧ IsCompact (closure A) ∧
      setDist A B = 1 ∧ HasUC A B := by
  intro A B
  have hUCED : IsUCED ℝ := UniformConvexSpace.isUCED
  have hA : A.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hB : B.Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  have hconv : Convex ℝ A := convex_Icc (-1 : ℝ) 0
  have hcomp : IsCompact (closure A) := (isClosed_Icc : IsClosed A).closure_eq ▸ isCompact_Icc
  exact ⟨hUCED, hA, hB, hconv, hcomp, setDist_Icc_neg_one_zero_one_two,
    hasUC_of_isUCED_of_isCompact_closure hUCED hA hB hconv hcomp⟩

/-- Unconditional non-degenerate witness on $\mathbb{R}$ for the closed unit ball $UC$ and
directional convexity results (`uniformConvexSpace_of_hasUC_closedBall`,
`tendsto_norm_sub_zero_of_hasUC_closedBall_dir`, and
`exists_midpoint_lt_of_hasUC_closedBall_dir`), together with
`IsUniformlyConvexInDirection ℝ (‖p‖⁻¹ • p)`, using $B = \{w \in \mathbb{R} : \|w\| \ge 2\}$ and
$p = 2$. -/
theorem nonvacuity_closedBall_uc_and_dir :
    let B : Set ℝ := {w : ℝ | 2 ≤ ‖w‖}
    let p : ℝ := 2
    B ⊆ (closedBall (0 : ℝ) 1)ᶜ ∧ 1 ≤ setDist B (closedBall (0 : ℝ) 1) ∧
      HasUC (closedBall (0 : ℝ) 1) B ∧ p ∈ B ∧
      infDist p (closedBall (0 : ℝ) 1) = setDist B (closedBall (0 : ℝ) 1) ∧
      IsUniformlyConvexInDirection ℝ (‖p‖⁻¹ • p) := by
  intro B p
  have hB : B.Nonempty := ⟨2, by change 2 ≤ ‖(2 : ℝ)‖; norm_num⟩
  have hBall : (closedBall (0 : ℝ) 1).Nonempty := nonempty_closedBall.mpr zero_le_one
  have hd : setDist B (closedBall (0 : ℝ) 1) = 1 := setDist_two_le_closedBall_zero_one
  have hinf : infDist p (closedBall (0 : ℝ) 1) = 1 := by
    refine le_antisymm ?_ ?_
    · have h1 : (1 : ℝ) ∈ closedBall (0 : ℝ) 1 := by rw [mem_closedBall_zero_iff]; norm_num
      exact (infDist_le_dist_of_mem h1).trans_eq (by rw [Real.dist_eq]; norm_num)
    · rw [le_infDist hBall]
      intro a ha
      rw [mem_closedBall_zero_iff] at ha
      rw [dist_eq_norm]
      have htri : ‖p‖ ≤ ‖p - a‖ + ‖a‖ := by simpa using norm_add_le (p - a) a
      have hp_norm : ‖p‖ = 2 := by simp [p]
      linarith
  refine ⟨fun w hw hmem ↦ ?_, hd.ge,
    hasUC_of_uniformConvexSpace hBall hB (convex_closedBall (0 : ℝ) 1),
    by change 2 ≤ ‖(2 : ℝ)‖; norm_num, hinf.trans hd.symm,
    UniformConvexSpace.isUCED (‖p‖⁻¹ • p) (by norm_num [p])⟩
  rw [mem_closedBall_zero_iff] at hmem
  change 2 ≤ ‖w‖ at hw
  linarith

end Witnesses

end Papers.arxiv_2303_05850
