module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, Maria Eduarda Pinheiro,
   Martin Schmidt, "Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for
   Semi-Supervised Support Vector Machines", arXiv:2303.12532, https://arxiv.org/abs/2303.12532.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12532.ImprovedReClustering
public import Papers.arxiv_2303_12532.WarmStart

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SVM Warm-Start Upper Bound and Non-Degenerate Two-Dimensional Witnesses

Completes the formalization of Burgard, Pinheiro, and Schmidt (`arXiv:2303.12532`) by providing:

1. **SVM feasible point & upper bound for `(P3)` (`numerical-results.tex:171-205`)**:
   `svmInducedZ`, `svmInducedEta`, and `svm_solution_feasible_cs3vm` showing that any soft-margin
   SVM primal-feasible point `(ω, b, ξ)` induces a feasible point and upper bound for `(P3)`.
2. **Non-degenerate 2D joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**: explicit
   instantiations with `w* = !₂[1, 0] ≠ 0`, `b* = -1 ≠ 0`, `C₁ = 1`, `C₂ = 1`, `τ = 1`, two
   labeled points, and two non-collinear unlabeled points verifying that the hypotheses of
   Lemma 1, Theorem 2, Proposition 1, `RCMTrace` (with a cluster cut and split), Theorems 3–4,
   `IRCMTrace`, Theorems 5–7, Lemma 2, repaired `(P6)`, and `WIRCMTrace` (with a side-fixing step)
   are jointly inhabited.

## Main declarations

- `Papers.arxiv_2303_12532.svmInducedZ`, `Papers.arxiv_2303_12532.svmInducedEta`,
  `Papers.arxiv_2303_12532.svm_solution_feasible_cs3vm`.
- `Papers.arxiv_2303_12532.witness2D_cs3vm_and_rcm_nonvacuous`,
  `Papers.arxiv_2303_12532.witness2D_ircm_nonvacuous`,
  `Papers.arxiv_2303_12532.witness2D_wircm_nonvacuous`.

## Source correspondence

- `numerical-results.tex:171-205`: `svmInducedZ`, `svmInducedEta`, `svm_solution_feasible_cs3vm`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2303_12532

section SVMWarmStartRemark

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unlabeled binary assignment `z_i` induced by an SVM hyperplane `(w, b)` as in Section 6.3
(`numerical-results.tex:175-189`): `1` for strictly positive score, `0` for strictly negative
score, and on the boundary `svmScore = 0` set to `1` when the number of strictly positive points
is at most `τ`, else `0`. -/
noncomputable def svmInducedZ [Fintype ιU] (xU : ιU → H) (τ : ℕ) (w : H) (b : ℝ) (i : ιU) : ℝ :=
  @ite ℝ (0 < Optimization.svmScore w b (xU i)) (Classical.propDecidable _) 1
    (@ite ℝ (Optimization.svmScore w b (xU i) < 0) (Classical.propDecidable _) 0
      (@ite ℝ ((@Finset.filter ιU (fun j ↦ 0 < Optimization.svmScore w b (xU j))
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤ τ)
        (Classical.propDecidable _) 1 0))

lemma svmInducedZ_def [Fintype ιU] (xU : ιU → H) (τ : ℕ) (w : H) (b : ℝ) (i : ιU) :
    svmInducedZ xU τ w b i =
      @ite ℝ (0 < Optimization.svmScore w b (xU i)) (Classical.propDecidable _) 1
        (@ite ℝ (Optimization.svmScore w b (xU i) < 0) (Classical.propDecidable _) 0
          (@ite ℝ ((@Finset.filter ιU (fun j ↦ 0 < Optimization.svmScore w b (xU j))
              (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤ τ)
            (Classical.propDecidable _) 1 0)) := by
  unfold svmInducedZ; rfl

lemma svmInducedZ_isBinaryVec [Fintype ιU] (xU : ιU → H) (τ : ℕ) (w : H) (b : ℝ) :
    Optimization.IsBinaryVec (svmInducedZ xU τ w b) := fun i ↦ by
  rw [svmInducedZ_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl;
    exact Or.inr rfl; exact Or.inl rfl]

/-- Cardinality slack pair `(η₁, η₂)` induced by a binary vector `z : ιU → ℝ` and target `τ`. -/
noncomputable def svmInducedEta [Fintype ιU] (τ : ℕ) (z : ιU → ℝ) : ℝ × ℝ :=
  (max 0 ((τ : ℝ) - ∑ i : ιU, z i), max 0 (∑ i : ιU, z i - (τ : ℝ)))

lemma svmInducedEta_def [Fintype ιU] (τ : ℕ) (z : ιU → ℝ) :
    svmInducedEta τ z = (max 0 ((τ : ℝ) - ∑ i : ιU, z i), max 0 (∑ i : ιU, z i - (τ : ℝ))) := by
  unfold svmInducedEta; rfl

/-- **Section 6.3 Remark (`numerical-results.tex:171-205`)**: any SVM primal-feasible point
`(w, b, ξ)` induces a feasible point `(w, b, ξ, svmInducedEta τ z, z)` of `(P3)` for every big-$M$
satisfying `|svmScore w b (xU i)| ≤ M`, and its objective value upper-bounds `(P3)` at `M`. -/
theorem svm_solution_feasible_cs3vm [Fintype ιL] [Fintype ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {C₁ C₂ : ℝ} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ}
    (hsvm : Optimization.IsSVMPrimalFeasible xL yL w b ξ)
    (hM : ∀ i : ιU, |Optimization.svmScore w b (xU i)| ≤ M) :
    let z := svmInducedZ xU τ w b
    let η := svmInducedEta τ z
    IsCS3VMFeasible xL yL xU τ M w b ξ η z ∧
    (∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M w' b' ξ' η' z' →
      cs3vmObj C₁ C₂ w' ξ' η' ≤ cs3vmObj C₁ C₂ w ξ η) := by
  intro z η
  have hfeas : IsCS3VMFeasible xL yL xU τ M w b ξ η z := by
    rw [isCS3VMFeasible_iff]
    refine ⟨hsvm, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, svmInducedZ_isBinaryVec xU τ w b⟩
    · have hbi := abs_le.mp (hM i)
      have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM i)
      dsimp only [z]; rw [svmInducedZ_def]
      split_ifs with hp hn _
      · linarith
      · linarith
      · have h0 : Optimization.svmScore w b (xU i) = 0 := by linarith
        rw [h0]; linarith
      · have h0 : Optimization.svmScore w b (xU i) = 0 := by linarith
        rw [h0]; linarith
    · have hbi := abs_le.mp (hM i)
      have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM i)
      dsimp only [z]; rw [svmInducedZ_def]
      split_ifs with hp hn _
      · linarith
      · linarith
      · have h0 : Optimization.svmScore w b (xU i) = 0 := by linarith
        rw [h0]; linarith
      · have h0 : Optimization.svmScore w b (xU i) = 0 := by linarith
        rw [h0]; linarith
    · dsimp only [η]; rw [svmInducedEta_def]
      exact ⟨by linarith [le_max_right (0 : ℝ) ((τ : ℝ) - ∑ i : ιU, z i)],
        by linarith [le_max_right (0 : ℝ) (∑ i : ιU, z i - (τ : ℝ))]⟩
    · dsimp only [η]; rw [svmInducedEta_def]
      exact ⟨le_max_left _ _, le_max_left _ _⟩
  exact ⟨hfeas, fun w' b' ξ' η' z' hopt ↦ (isCS3VMOptimal_iff.mp hopt).2 w b ξ η z hfeas⟩

end SVMWarmStartRemark

section NonDegenerateWitnesses

private abbrev H2 := EuclideanSpace ℝ (Fin 2)

private lemma inner_H2 (u v : H2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_H2 (u : H2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_H2 u u]; ring

private noncomputable def w2xL : Fin 2 → H2 := ![!₂[2, 0], !₂[0, 0]]
private def w2yL : Fin 2 → ℝ := ![1, -1]
private noncomputable def w2xU : Fin 2 → H2 := ![!₂[3, 1], !₂[-1, 1]]
private noncomputable def w2wStar : H2 := !₂[1, 0]
private def w2bStar : ℝ := -1
private def w2zStar : Fin 2 → ℝ := ![1, 0]

private lemma w2_primal_lb {w : H2} {b : ℝ} {ξ : Fin 2 → ℝ}
    (h : Optimization.IsSVMPrimalFeasible w2xL w2yL w b ξ) :
    1 / 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 + 1 * ∑ i : Fin 2, ξ i := by
  have h0 := (h 0).2; have h1 := (h 1).2
  have h0_nn := (h 0).1; have h1_nn := (h 1).1
  simp only [w2xL, w2yL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Optimization.svmScore_apply, inner_H2] at h0 h1
  rw [norm_sq_H2, Fin.sum_univ_two]
  by_cases hs : 1 ≤ ξ 0 + ξ 1
  · nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · nlinarith [sq_nonneg (w 0 - (1 - (ξ 0 + ξ 1) / 2)), sq_nonneg (w 1), lt_of_not_ge hs]

private lemma w2_dataMaxNorm_ge_three : 3 ≤ dataMaxNorm w2xL w2xU := by
  have hle := norm_right_le_dataMaxNorm w2xL w2xU (0 : Fin 2)
  have hsq : ‖w2xU 0‖ ^ 2 = 10 := by
    rw [norm_sq_H2]; simp [w2xU]; norm_num
  nlinarith [norm_nonneg (w2xU 0)]

private lemma w2_bigMBound_half_ge_two : 2 ≤ bigMBound w2xL w2xU (1 / 2) := by
  rw [bigMBound_def]
  have hsq : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [hsq]
  linarith [w2_dataMaxNorm_ge_three]

private lemma w2_validBigM_ge_two : 2 ≤ validBigM w2xL w2yL w2xU 1 1 1 := by
  have hneg : negLabelCount w2yL = 1 := by
    rw [negLabelCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ w2yL i = -1) = {1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> simp [w2yL]; norm_num
    rw [hfilt, Finset.card_singleton]
  have hle : (1 / 2 : ℝ) ≤ 2 * 1 * (negLabelCount w2yL : ℝ) +
      1 * ((Fintype.card (Fin 2) : ℝ) - (1 : ℕ)) := by
    rw [hneg]; norm_num
  exact w2_bigMBound_half_ge_two.trans
    (by rw [validBigM_def, ← bigMBound_def]; exact bigMBound_mono w2xL w2xU hle)

private lemma w2_wStar_primal :
    Optimization.IsSVMPrimalFeasible w2xL w2yL w2wStar w2bStar (0 : Fin 2 → ℝ) := fun i ↦ by
  fin_cases i <;> simp [w2xL, w2yL, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]
  norm_num

private lemma w2_cs3vmOptimal {M : ℝ} (hM : 2 ≤ M) :
    IsCS3VMOptimal w2xL w2yL w2xU 1 1 1 M w2wStar w2bStar 0 (0, 0) w2zStar := by
  rw [isCS3VMOptimal_iff]
  refine ⟨isCS3VMFeasible_iff.mpr ⟨w2_wStar_primal, fun j ↦ ?_, fun j ↦ ?_, ?_,
    ⟨le_rfl, le_rfl⟩, fun j ↦ by fin_cases j <;> [exact Or.inr rfl; exact Or.inl rfl]⟩, ?_⟩
  · fin_cases j <;> simp [w2xU, w2wStar, w2bStar, w2zStar, Optimization.svmScore_apply, inner_H2]
    linarith
  · fin_cases j <;> simp [w2xU, w2wStar, w2bStar, w2zStar, Optimization.svmScore_apply, inner_H2]
    linarith
  · simp [w2zStar, Fin.sum_univ_two]
  · intro w b ξ η z hf
    rw [isCS3VMFeasible_iff] at hf
    have hobjStar : cs3vmObj 1 1 w2wStar (0 : Fin 2 → ℝ) (0, 0) = 1 / 2 := by
      rw [cs3vmObj_apply, norm_sq_H2]; simp [w2wStar]
    rw [hobjStar, cs3vmObj_apply]
    linarith [w2_primal_lb hf.1, add_nonneg hf.2.2.2.2.1.1 hf.2.2.2.2.1.2]

private lemma w2_P0_part :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 2))
      ({Finset.univ} : Finset (Finset (Fin 2))) id :=
  ⟨by simp, by simp⟩

private lemma w2_P1_part :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 2))
      ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) id := by
  refine ⟨by ext i; fin_cases i <;> simp, ?_⟩
  intro s hs t ht hne
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

private lemma w2_centroid_univ :
    (Finset.univ : Finset (Fin 2)).centroid ℝ w2xU = !₂[1, 1] := by
  have hv := (Finset.univ : Finset (Fin 2)).centroid_vsub_eq_smul_sum_vsub (p := w2xU) ℝ
    Finset.univ_nonempty (0 : H2)
  simp only [vsub_eq_sub, sub_zero, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two] at hv
  rw [hv]
  ext k; fin_cases k <;> simp [w2xU] <;> norm_num

private lemma w2_cut_univ :
    HyperplaneCutsCluster w2xU w2wStar w2bStar (Finset.univ : Finset (Fin 2)) := by
  rw [hyperplaneCutsCluster_iff]
  refine ⟨⟨0, Finset.mem_univ _, ?_⟩, ⟨1, Finset.mem_univ _, ?_⟩⟩
  · simp [w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]
  · simp [w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]

private lemma w2_split_P0 :
    splitCutClusters w2xU w2wStar w2bStar ({Finset.univ} : Finset (Finset (Fin 2))) =
      {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} := by
  have hpos : posClusterHalf w2xU w2wStar w2bStar Finset.univ = {0} := by
    ext i; fin_cases i <;> simp [w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]
  have hneg : negClusterHalf w2xU w2wStar w2bStar Finset.univ = {1} := by
    ext i; fin_cases i <;> simp [w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]
  ext t
  rw [mem_splitCutClusters_iff]
  simp only [Finset.mem_singleton, exists_eq_left, mem_splitSingleCluster_iff, w2_cut_univ,
    true_and, not_true_eq_false, false_and, or_false, hpos, hneg, Finset.mem_insert]

private lemma w2_clustered_P0_optimal {M : ℝ} (hM : 0 ≤ M) :
    IsClusteredCS3VMOptimal w2xL w2yL ({Finset.univ} : Finset (Finset (Fin 2)))
      (fun s ↦ s.centroid ℝ w2xU) (fun s ↦ (s.card : ℝ)) 1 1 1 M
      w2wStar w2bStar 0 (0, 1) (fun _ ↦ 1) := by
  rw [isClusteredCS3VMOptimal_iff]
  refine ⟨isClusteredCS3VMFeasible_iff.mpr ⟨w2_wStar_primal, ?_, ?_, ?_, ⟨le_rfl, zero_le_one⟩,
    fun _ _ ↦ Or.inr rfl⟩, ?_⟩
  · intro s hs; rw [Finset.mem_singleton.mp hs, w2_centroid_univ]
    simp [w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]; linarith
  · intro s hs; rw [Finset.mem_singleton.mp hs, w2_centroid_univ]
    simp [w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]
  · simp; norm_num
  · intro w b ξ η z hf
    rw [isClusteredCS3VMFeasible_iff] at hf
    have hobjStar : cs3vmObj 1 1 w2wStar (0 : Fin 2 → ℝ) (0, 1) = 3 / 2 := by
      rw [cs3vmObj_apply, norm_sq_H2]; simp [w2wStar]; norm_num
    have heta : 1 ≤ η.1 + η.2 := by
      have hcard := hf.2.2.2.1
      simp only [Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
        Nat.cast_one] at hcard
      rcases hf.2.2.2.2.2 Finset.univ (Finset.mem_singleton_self _) with hz | hz <;>
        rw [hz] at hcard <;> linarith [hf.2.2.2.2.1.1, hf.2.2.2.2.1.2]
    rw [hobjStar, cs3vmObj_apply]
    linarith [w2_primal_lb hf.1]

private lemma w2_clustered_P1_optimal {M : ℝ} (hM : 2 ≤ M) :
    IsClusteredCS3VMOptimal w2xL w2yL
      ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2)))
      (fun s ↦ s.centroid ℝ w2xU) (fun s ↦ (s.card : ℝ)) 1 1 1 M
      w2wStar w2bStar 0 (0, 0) (fun s ↦ if s = {0} then 1 else 0) := by
  have hne01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [isClusteredCS3VMOptimal_iff]
  refine ⟨isClusteredCS3VMFeasible_iff.mpr ⟨w2_wStar_primal, ?_, ?_, ?_, ⟨le_rfl, le_rfl⟩,
    fun s _ ↦ by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]⟩, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · rw [Finset.centroid_singleton]
      simp [w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]; linarith
    · rw [Finset.mem_singleton.mp hs', Finset.centroid_singleton]
      simp [hne01.symm, w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · rw [Finset.centroid_singleton]
      simp [w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]
    · rw [Finset.mem_singleton.mp hs', Finset.centroid_singleton]
      simp [hne01.symm, w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]; linarith
  · rw [Finset.sum_pair hne01]; simp [hne01.symm]
  · intro w b ξ η z hf
    rw [isClusteredCS3VMFeasible_iff] at hf
    have hobjStar : cs3vmObj 1 1 w2wStar (0 : Fin 2 → ℝ) (0, 0) = 1 / 2 := by
      rw [cs3vmObj_apply, norm_sq_H2]; simp [w2wStar]
    rw [hobjStar, cs3vmObj_apply]
    linarith [w2_primal_lb hf.1, add_nonneg hf.2.2.2.2.1.1 hf.2.2.2.2.1.2]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for Lemma 1, Theorem 2, Proposition 1,
`RCMTrace` (with a genuine cluster cut and split at `t = 0`), Theorem 3, Theorem 4, and Theorem 5,
with non-zero normal `w* = !₂[1, 0] ≠ 0`, `b* = -1 ≠ 0`, and `M = validBigM`. -/
theorem witness2D_cs3vm_and_rcm_nonvacuous :
    let xL : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[0, 0]]
    let yL : Fin 2 → ℝ := ![1, -1]
    let xU : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[3, 1], !₂[-1, 1]]
    let wStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let bStar : ℝ := -1
    let zStar : Fin 2 → ℝ := ![1, 0]
    let M := validBigM xL yL xU 1 1 1
    wStar ≠ 0 ∧ bStar ≠ 0 ∧
    IsCS3VMOptimal xL yL xU 1 1 1 M wStar bStar 0 (0, 0) zStar ∧
    (∃ tr : RCMTrace xL yL xU 1 1 1 (fun _ ↦ M) 1,
      (∀ s ∈ tr.P 1, ¬ HyperplaneCutsCluster xU (tr.w 1) (tr.b 1) s) ∧
      (tr.P 0).card = 1 ∧ (tr.P 1).card = 2) := by
  intro xL yL xU wStar bStar zStar M
  have hM2 : 2 ≤ M := w2_validBigM_ge_two
  have hM0 : 0 ≤ M := by linarith
  have hw_ne : w2wStar ≠ 0 := fun h ↦ by
    have := congrArg (fun v : H2 ↦ v 0) h; simp [w2wStar] at this
  let Pseq : ℕ → Finset (Finset (Fin 2)) :=
    fun t ↦ if t = 0 then {Finset.univ} else {{0}, {1}}
  let tr : RCMTrace w2xL w2yL w2xU 1 1 1 (fun _ ↦ M) 1 :=
    { P := Pseq
      w := fun _ ↦ w2wStar
      b := fun _ ↦ w2bStar
      ξ := fun _ ↦ 0
      η := fun t ↦ if t = 0 then (0, 1) else (0, 0)
      z := fun t ↦ if t = 0 then (fun _ ↦ 1) else (fun s ↦ if s = {0} then 1 else 0)
      part := fun t _ ↦ by dsimp [Pseq]; split_ifs; exacts [w2_P0_part, w2_P1_part]
      nonempty_clusters := fun t _ s hs ↦ by
        dsimp [Pseq] at hs; split_ifs at hs
        · rw [Finset.mem_singleton.mp hs]; exact Finset.univ_nonempty
        · rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact Finset.singleton_nonempty 0
          · rw [Finset.mem_singleton.mp hs']; exact Finset.singleton_nonempty 1
      optimal := fun t _ ↦ by
        dsimp [Pseq]; split_ifs
        · exact w2_clustered_P0_optimal hM0
        · exact w2_clustered_P1_optimal hM2
      cut_step := fun t ht ↦ by
        have ht0 : t = 0 := by omega
        subst ht0; exact ⟨Finset.univ, by simp [Pseq], w2_cut_univ⟩
      next_partition := fun t ht ↦ by
        have ht0 : t = 0 := by omega
        subst ht0; simpa [Pseq] using w2_split_P0.symm }
  refine ⟨hw_ne, by norm_num [bStar], w2_cs3vmOptimal hM2, ⟨tr, ?_, by simp [tr, Pseq], ?_⟩⟩
  · intro s hs
    simp only [tr, Pseq, one_ne_zero, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> exact not_hyperplaneCutsCluster_singleton _ _ _ _
  · simp only [tr, Pseq, one_ne_zero, ↓reduceIte]
    exact Finset.card_pair (by decide)

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `IRCMTrace` (`T = 1` with a genuine
cluster cut/split), Theorem 6 (`theorem6_ircm_finite_termination`), and Theorem 7
(`theorem7_of_ircmTrace`). -/
theorem witness2D_ircm_nonvacuous :
    let xU : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[3, 1], !₂[-1, 1]]
    ∃ tr : IRCMTrace xU 1,
      tr.J 1 = ∅ ∧ (∀ s ∈ tr.P 1, ¬ HyperplaneCutsCluster xU (tr.w 1) (tr.b 1) s) ∧
      (tr.P 0).card = 1 ∧ (tr.P 1).card = 2 := by
  intro xU
  let Pseq : ℕ → Finset (Finset (Fin 2)) :=
    fun t ↦ if t = 0 then {Finset.univ} else {{0}, {1}}
  have hPne : ∀ t, (Pseq t).Nonempty := fun t ↦ by
    dsimp [Pseq]; split_ifs
    · exact Finset.singleton_nonempty _
    · exact Finset.insert_nonempty _ _
  let tr : IRCMTrace w2xU 1 :=
    { kPlus := 2
      deltaTilde := 1 / 4
      deltaTilde_pos := by norm_num
      deltaTilde_lt_one := by norm_num
      P := Pseq
      w := fun _ ↦ w2wStar
      b := fun _ ↦ w2bStar
      G := fun _ ↦ ∅
      added := fun _ ↦ ∅
      reactivatedDist := fun _ ↦ ∅
      J := fun _ ↦ ∅
      deltaHat := fun _ ↦ 1 / 2
      delta := fun t ↦ finsetQuantile (Pseq t) (hPne t)
        (fun s ↦ |Optimization.svmScore w2wStar w2bStar (s.centroid ℝ w2xU)|) (1 / 2)
      part := fun t _ ↦ by dsimp [Pseq]; split_ifs; exacts [w2_P0_part, w2_P1_part]
      nonempty_clusters := fun t _ s hs ↦ by
        dsimp [Pseq] at hs; split_ifs at hs
        · rw [Finset.mem_singleton.mp hs]; exact Finset.univ_nonempty
        · rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact Finset.singleton_nonempty 0
          · rw [Finset.mem_singleton.mp hs']; exact Finset.singleton_nonempty 1
      card_init := by simp [Pseq]
      next_partition := fun t ht ↦ by
        have ht0 : t = 0 := by omega
        subst ht0; simpa [Pseq] using w2_split_P0.symm
      G_zero := rfl
      added_subset := fun _ _ _ hs ↦ False.elim (Finset.notMem_empty _ hs)
      added_eq_empty_of_le := fun _ _ _ ↦ rfl
      J_zero := rfl
      J_succ := fun _ _ ↦ by simp
      reactivatedDist_eq := fun _ _ ↦ by simp
      G_succ := fun _ _ ↦ by simp
      deltaHat_zero_pos := by norm_num
      deltaHat_zero_lt_one := by norm_num
      deltaHat_succ := fun _ _ ↦ by simp
      delta_eq := fun _ _ _ ↦ rfl
      continue_step := fun t ht ↦ by
        have ht0 : t = 0 := by omega
        subst ht0; exact Or.inr ⟨Finset.univ, by simp [Pseq], w2_cut_univ⟩ }
  refine ⟨tr, rfl, ?_, by simp [tr, Pseq], ?_⟩
  · intro s hs
    simp only [tr, Pseq, one_ne_zero, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> exact not_hyperplaneCutsCluster_singleton _ _ _ _
  · simp only [tr, Pseq, one_ne_zero, ↓reduceIte]
    exact Finset.card_pair (by decide)

private lemma w2_p5_infeasible_le_half {M : ℝ} :
    ¬ ∃ w b ξ η z, IsP5Feasible w2xL w2yL w2xU ∅ ∅ (1 : Fin 2) 1 M w b ξ η z ∧
      cs3vmObj 1 1 w ξ η ≤ 1 / 2 := by
  rintro ⟨w, b, ξ, η, z, hf, hle⟩
  rw [isP5Feasible_iff] at hf
  have h0 := (hf.1 0).2; have h1 := (hf.1 1).2
  have h0_nn := (hf.1 0).1; have h1_nn := (hf.1 1).1
  have hs := hf.2.2.1.1
  have heta := add_nonneg (isSideFixedCore_iff.mp hf.2.2.2).2.2.2.1.1
    (isSideFixedCore_iff.mp hf.2.2.2).2.2.2.1.2
  simp only [w2xL, w2yL, w2xU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Optimization.svmScore_apply, inner_H2] at h0 h1 hs
  rw [cs3vmObj_apply, norm_sq_H2, Fin.sum_univ_two] at hle
  by_cases hsum : 2 / 3 ≤ ξ 0 + ξ 1
  · nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · have hlt : ξ 0 + ξ 1 < 2 / 3 := lt_of_not_ge hsum
    have hw0 : 2 / 3 < w 0 := by linarith
    have hw1 : 1 < w 1 := by linarith
    nlinarith [sq_nonneg (w 0 - 2 / 3), sq_nonneg (w 1 - 1)]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for Lemma 2,
repaired `(P6)` (`theorem_p6_repaired_equivalence`), and a non-trivial `T = 1` `WIRCMTrace`
(`wircm_invariant_and_optimality`) that executes an actual negative-side variable fixing step
`S_n 1 = {1}`. -/
theorem witness2D_wircm_nonvacuous :
    let xL : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[0, 0]]
    let yL : Fin 2 → ℝ := ![1, -1]
    let xU : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[3, 1], !₂[-1, 1]]
    let wStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let bStar : ℝ := -1
    let zStar : Fin 2 → ℝ := ![1, 0]
    ∃ tr : WIRCMTrace xL yL xU 1 1 1 2 1,
      tr.S_p 1 = ∅ ∧ tr.S_n 1 = {1} ∧
      IsCS3VMOptimal xL yL xU 1 1 1
        (bigMBound xL xU (cs3vmObj 1 1 (tr.w 0) (tr.ξ 0) (tr.η 0)))
        wStar bStar 0 (0, 0) zStar := by
  intro xL yL xU wStar bStar zStar
  have hobjStar : cs3vmObj 1 1 w2wStar (0 : Fin 2 → ℝ) (0, 0) = 1 / 2 := by
    rw [cs3vmObj_apply, norm_sq_H2]; simp [w2wStar]
  have hM2 : 2 ≤ bigMBound w2xL w2xU (cs3vmObj 1 1 w2wStar (0 : Fin 2 → ℝ) (0, 0)) := by
    rw [hobjStar]; exact w2_bigMBound_half_ge_two
  have hopt := w2_cs3vmOptimal hM2
  let tr : WIRCMTrace w2xL w2yL w2xU 1 1 1 2 1 :=
    { w := fun _ ↦ w2wStar
      b := fun _ ↦ w2bStar
      ξ := fun _ ↦ 0
      η := fun _ ↦ (0, 0)
      z := fun _ ↦ w2zStar
      S_p := fun _ ↦ ∅
      S_n := fun t ↦ if t = 0 then ∅ else {1}
      s := fun _ ↦ 1
      init_feasible := (isCS3VMOptimal_iff.mp hopt).1
      init_Sp := rfl
      init_Sn := rfl
      s_fresh := fun t ht ↦ by
        have ht0 : t = 0 := by omega
        subst ht0; simp
      step := fun t ht ↦ by
        have ht0 : t = 0 := by omega
        subst ht0
        rw [wircmStep_def]
        have hsc : Optimization.svmScore w2wStar w2bStar (w2xU 1) < 0 := by
          simp [w2xU, w2wStar, w2bStar, Optimization.svmScore_apply, inner_H2]
        simp only [↓reduceIte, Finset.card_empty, add_zero, Nat.zero_le, hsc, hobjStar]
        exact Or.inr (Or.inl ⟨w2_p5_infeasible_le_half, by simp⟩) }
  exact ⟨tr, rfl, by simp [tr], hopt⟩

end NonDegenerateWitnesses

end Papers.arxiv_2303_12532
