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

public import PaperLib.Statistics.Clustering.KMeans
public import Papers.arxiv_2303_12532.Formulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Re-Clustering Method (RCM) for Solving `CS³VM`

Formalizes Section 3 (`clustering-unlabeled-points.tex`) of Burgard, Pinheiro, and Schmidt,
*Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for Semi-Supervised
Support Vector Machines* (`arXiv:2303.12532`):

1. **MSSC objective & centroid norm bound**: minimum sum-of-squares clustering loss `msscLoss`
   built on `ProbabilityTheory.partitionWCSS`, and the centroid norm bound
   `‖s.centroid ℝ xU‖ ≤ dataMaxNorm xL xU` (`norm_centroid_le_dataMaxNorm`).
2. **Clustered MIQP `(P4)`**: feasibility `IsClusteredCS3VMFeasible` and
   optimality `IsClusteredCS3VMOptimal`, plus Proposition 1 (`\label{lemma3}`,
   `proposition1_valid_bigM_clustered`) establishing validity of `validBigM` for `(P4)` whenever
   every cluster is nonempty (`e_j ≥ 1`).
3. **Algorithm 1 (`RCM`)**: hyperplane cluster cutting
   `HyperplaneCutsCluster`, same-side characterization `ClusterOnSameSide`, cut-cluster splitting
   `splitCutClusters`, transition relation `RCMStep` / `RCMTrace`, Theorem 3 (`\label{finite}`,
   `theorem3_rcm_finite_termination`: termination in at most `m - k¹` split iterations), and
   Theorem 4 (`\label{theoupper}`, `theorem4_rcm_feasible_upper_bound`: feasibility and upper
   bound for `(P3)` with `M = 2√(2f̄) max_i ‖x^i‖ + 1`).

## Main declarations

- `Papers.arxiv_2303_12532.msscLoss`,
  `Papers.arxiv_2303_12532.norm_centroid_le_dataMaxNorm`,
  `Papers.arxiv_2303_12532.IsClusteredCS3VMFeasible`,
  `Papers.arxiv_2303_12532.IsClusteredCS3VMOptimal`,
  `Papers.arxiv_2303_12532.proposition1_valid_bigM_clustered`.
- `Papers.arxiv_2303_12532.HyperplaneCutsCluster`,
  `Papers.arxiv_2303_12532.ClusterOnSameSide`,
  `Papers.arxiv_2303_12532.splitCutClusters`,
  `Papers.arxiv_2303_12532.RCMTrace`,
  `Papers.arxiv_2303_12532.theorem3_rcm_finite_termination`,
  `Papers.arxiv_2303_12532.theorem4_rcm_feasible_upper_bound`,
  `Papers.arxiv_2303_12532.theorem4_of_rcmTrace`.

## Source correspondence

- `clustering-unlabeled-points.tex:16-28`: `msscLoss`, `msscLoss_centroid_le`.
- `clustering-unlabeled-points.tex:36-59` (`equation3`): `IsClusteredCS3VMFeasible`,
  `IsClusteredCS3VMOptimal`.
- `clustering-unlabeled-points.tex:62-78`: `norm_centroid_le_dataMaxNorm`,
  `proposition1_valid_bigM_clustered`.
- `clustering-unlabeled-points.tex:94-125`: `HyperplaneCutsCluster`,
  `splitCutClusters`, `RCMTrace`.
- `clustering-unlabeled-points.tex:140-156`:
  `theorem3_rcm_finite_termination`.
- `clustering-unlabeled-points.tex:163-241`:
  `theorem4_rcm_feasible_upper_bound`, `theorem4_of_rcmTrace`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2303_12532

section MSSCCentroids

variable {ιL ιU α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Minimum sum-of-squares clustering (MSSC) loss
$\ell(X_u, c) = \sum_{j} \sum_{x^i \in \mathcal{C}_j} \|x^i - c^j\|^2$,
defined directly via `ProbabilityTheory.partitionWCSS`. -/
noncomputable def msscLoss (C : Finset α) (K : α → Finset ιU) (xU : ιU → H) (c : α → H) : ℝ :=
  ProbabilityTheory.partitionWCSS C K xU c

omit [InnerProductSpace ℝ H] in
lemma msscLoss_def (C : Finset α) (K : α → Finset ιU) (xU : ιU → H) (c : α → H) :
    msscLoss C K xU c = ProbabilityTheory.partitionWCSS C K xU c := by
  unfold msscLoss; rfl

/-- Cluster centroids minimize the MSSC loss among all representative tuples. -/
theorem msscLoss_centroid_le (C : Finset α) (K : α → Finset ιU) (xU : ιU → H) (c : α → H) :
    msscLoss C K xU (fun j ↦ (K j).centroid ℝ xU) ≤ msscLoss C K xU c := by
  rw [msscLoss_def, msscLoss_def]
  exact ProbabilityTheory.partitionWCSS_centroid_le C K xU c

/-- Every nonempty cluster centroid satisfies `‖c^j‖ ≤ max_{i ∈ [1, N]} ‖x^i‖`. -/
theorem norm_centroid_le_dataMaxNorm [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) {s : Finset ιU} (hs : s.Nonempty) :
    ‖s.centroid ℝ xU‖ ≤ dataMaxNorm xL xU := by
  have hvsub := s.centroid_vsub_eq_smul_sum_vsub (p := xU) ℝ hs (0 : H)
  simp only [vsub_eq_sub, sub_zero] at hvsub
  rw [hvsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s.card))]
  have hsum : ‖∑ i ∈ s, xU i‖ ≤ (s.card : ℝ) * dataMaxNorm xL xU := by
    calc ‖∑ i ∈ s, xU i‖
        ≤ ∑ i ∈ s, ‖xU i‖ := norm_sum_le s xU
      _ ≤ ∑ _i ∈ s, dataMaxNorm xL xU :=
          Finset.sum_le_sum fun i _ ↦ norm_right_le_dataMaxNorm xL xU i
      _ = (s.card : ℝ) * dataMaxNorm xL xU := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  calc (s.card : ℝ)⁻¹ * ‖∑ i ∈ s, xU i‖
      ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) * dataMaxNorm xL xU) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = dataMaxNorm xL xU := by rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end MSSCCentroids

section ClusteredMIQP

variable {ιL ιU α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Feasibility predicate for the clustered `CS³VM` problem `(P4)` with
cluster index set `C`, representatives `c : α → H`, and cluster weights `e : α → ℝ`. -/
def IsClusteredCS3VMFeasible (xL : ιL → H) (yL : ιL → ℝ) (C : Finset α)
    (c : α → H) (e : α → ℝ) (τ : ℕ) (M : ℝ)
    (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : α → ℝ) : Prop :=
  Optimization.IsSVMPrimalFeasible xL yL w b ξ ∧
  (∀ j ∈ C, Optimization.svmScore w b (c j) ≤ z j * M) ∧
  (∀ j ∈ C, -(1 - z j) * M ≤ Optimization.svmScore w b (c j)) ∧
  ((τ : ℝ) - η.1 ≤ ∑ j ∈ C, e j * z j ∧ ∑ j ∈ C, e j * z j ≤ (τ : ℝ) + η.2) ∧
  (0 ≤ η.1 ∧ 0 ≤ η.2) ∧
  (∀ j ∈ C, Optimization.IsBinary (z j))

lemma isClusteredCS3VMFeasible_def (xL : ιL → H) (yL : ιL → ℝ) (C : Finset α)
    (c : α → H) (e : α → ℝ) (τ : ℕ) (M : ℝ)
    (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : α → ℝ) :
    IsClusteredCS3VMFeasible xL yL C c e τ M w b ξ η z =
      (Optimization.IsSVMPrimalFeasible xL yL w b ξ ∧
      (∀ j ∈ C, Optimization.svmScore w b (c j) ≤ z j * M) ∧
      (∀ j ∈ C, -(1 - z j) * M ≤ Optimization.svmScore w b (c j)) ∧
      ((τ : ℝ) - η.1 ≤ ∑ j ∈ C, e j * z j ∧ ∑ j ∈ C, e j * z j ≤ (τ : ℝ) + η.2) ∧
      (0 ≤ η.1 ∧ 0 ≤ η.2) ∧
      (∀ j ∈ C, Optimization.IsBinary (z j))) := by
  unfold IsClusteredCS3VMFeasible; rfl

@[simp, grind =]
lemma isClusteredCS3VMFeasible_iff {xL : ιL → H} {yL : ιL → ℝ} {C : Finset α}
    {c : α → H} {e : α → ℝ} {τ : ℕ} {M : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : α → ℝ} :
    IsClusteredCS3VMFeasible xL yL C c e τ M w b ξ η z ↔
      Optimization.IsSVMPrimalFeasible xL yL w b ξ ∧
      (∀ j ∈ C, Optimization.svmScore w b (c j) ≤ z j * M) ∧
      (∀ j ∈ C, -(1 - z j) * M ≤ Optimization.svmScore w b (c j)) ∧
      ((τ : ℝ) - η.1 ≤ ∑ j ∈ C, e j * z j ∧ ∑ j ∈ C, e j * z j ≤ (τ : ℝ) + η.2) ∧
      (0 ≤ η.1 ∧ 0 ≤ η.2) ∧
      (∀ j ∈ C, Optimization.IsBinary (z j)) := by
  rw [isClusteredCS3VMFeasible_def]

/-- Global optimality predicate for the clustered `CS³VM` problem `(P4)`. -/
def IsClusteredCS3VMOptimal [Fintype ιL] (xL : ιL → H) (yL : ιL → ℝ) (C : Finset α)
    (c : α → H) (e : α → ℝ) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ)
    (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : α → ℝ) : Prop :=
  IsClusteredCS3VMFeasible xL yL C c e τ M w b ξ η z ∧
  ∀ w' b' ξ' η' z', IsClusteredCS3VMFeasible xL yL C c e τ M w' b' ξ' η' z' →
    cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η'

lemma isClusteredCS3VMOptimal_def [Fintype ιL] (xL : ιL → H) (yL : ιL → ℝ) (C : Finset α)
    (c : α → H) (e : α → ℝ) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ)
    (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : α → ℝ) :
    IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M w b ξ η z =
      (IsClusteredCS3VMFeasible xL yL C c e τ M w b ξ η z ∧
      ∀ w' b' ξ' η' z', IsClusteredCS3VMFeasible xL yL C c e τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η') := by
  unfold IsClusteredCS3VMOptimal; rfl

@[simp, grind =]
lemma isClusteredCS3VMOptimal_iff [Fintype ιL] {xL : ιL → H} {yL : ιL → ℝ} {C : Finset α}
    {c : α → H} {e : α → ℝ} {C₁ C₂ : ℝ} {τ : ℕ} {M : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : α → ℝ} :
    IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M w b ξ η z ↔
      IsClusteredCS3VMFeasible xL yL C c e τ M w b ξ η z ∧
      ∀ w' b' ξ' η' z', IsClusteredCS3VMFeasible xL yL C c e τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η' := by
  rw [isClusteredCS3VMOptimal_def]

lemma IsClusteredCS3VMFeasible.z_eq_one_of_score_pos {xL : ιL → H} {yL : ιL → ℝ} {C : Finset α}
    {c : α → H} {e : α → ℝ} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ}
    {z : α → ℝ} (h : IsClusteredCS3VMFeasible xL yL C c e τ M w b ξ η z)
    {j : α} (hj : j ∈ C) (hs : 0 < Optimization.svmScore w b (c j)) : z j = 1 := by
  rw [isClusteredCS3VMFeasible_iff] at h
  rcases h.2.2.2.2.2 j hj with hz | hz
  · have hup := h.2.1 j hj
    rw [hz, zero_mul] at hup
    linarith
  · exact hz

lemma IsClusteredCS3VMFeasible.z_eq_zero_of_score_neg {xL : ιL → H} {yL : ιL → ℝ} {C : Finset α}
    {c : α → H} {e : α → ℝ} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ}
    {z : α → ℝ} (h : IsClusteredCS3VMFeasible xL yL C c e τ M w b ξ η z)
    {j : α} (hj : j ∈ C) (hs : Optimization.svmScore w b (c j) < 0) : z j = 0 := by
  rw [isClusteredCS3VMFeasible_iff] at h
  rcases h.2.2.2.2.2 j hj with hz | hz
  · exact hz
  · have hlo := h.2.2.1 j hj
    rw [hz] at hlo
    linarith

lemma IsClusteredCS3VMFeasible.mono_bigM {xL : ιL → H} {yL : ιL → ℝ} {C : Finset α}
    {c : α → H} {e : α → ℝ} {τ : ℕ} {M M' : ℝ} (hMM' : M ≤ M')
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : α → ℝ}
    (h : IsClusteredCS3VMFeasible xL yL C c e τ M w b ξ η z) :
    IsClusteredCS3VMFeasible xL yL C c e τ M' w b ξ η z := by
  rw [isClusteredCS3VMFeasible_iff] at h ⊢
  refine ⟨h.1, fun j hj ↦ ?_, fun j hj ↦ ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · refine (h.2.1 j hj).trans ?_
    rcases h.2.2.2.2.2 j hj with hz | hz <;> rw [hz] <;> [simp; simpa]
  · refine le_trans ?_ (h.2.2.1 j hj)
    rcases h.2.2.2.2.2 j hj with hz | hz <;> rw [hz] <;> [simpa using neg_le_neg hMM'; simp]

private lemma clustered_bias_le_of_optimal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C : Finset α} {c : α → H} {e : α → ℝ}
    (hc : ∀ j ∈ C, ‖c j‖ ≤ dataMaxNorm xL xU)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : α → ℝ}
    (hopt : IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M w b ξ η z) :
    b ≤ ‖w‖ * dataMaxNorm xL xU + 1 := by
  classical
  rw [isClusteredCS3VMOptimal_iff] at hopt
  by_contra hgt
  have hb_gt : ‖w‖ * dataMaxNorm xL xU + 1 < b := lt_of_not_ge hgt
  let b' : ℝ := ‖w‖ * dataMaxNorm xL xU + 1
  have hscore_lb : ∀ (x : H), ‖x‖ ≤ dataMaxNorm xL xU →
      1 ≤ Optimization.svmScore w b' x := fun x hx ↦ by
    rw [Optimization.svmScore_apply]
    have hcs : -(‖w‖ * ‖x‖) ≤ ⟪w, x⟫_ℝ := by
      have h1 := real_inner_le_norm (-w) x
      rw [inner_neg_left, norm_neg] at h1
      linarith
    have hmul : ‖w‖ * ‖x‖ ≤ ‖w‖ * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg w)
    dsimp only [b']
    linarith
  have hscore_gt : ∀ j ∈ C, 1 < Optimization.svmScore w b (c j) := fun j hj ↦ by
    have h1 := hscore_lb (c j) (hc j hj)
    rw [Optimization.svmScore_apply] at h1 ⊢
    linarith
  have hz1 : ∀ j ∈ C, z j = 1 := fun j hj ↦
    hopt.1.z_eq_one_of_score_pos hj ((zero_lt_one).trans (hscore_gt j hj))
  let ξ' : ιL → ℝ := fun i ↦ if yL i = 1 then ξ i else 1 + Optimization.svmScore w b' (xL i)
  have hfeas₁ := hopt.1
  rw [isClusteredCS3VMFeasible_iff] at hfeas₁
  have hξ'_feas : Optimization.IsSVMPrimalFeasible xL yL w b' ξ' := by
    intro i
    have h1 := hscore_lb (xL i) (norm_left_le_dataMaxNorm xL xU i)
    rcases hy i with hyi | hyi
    · simp only [ξ', hyi, ↓reduceIte]
      exact ⟨(hfeas₁.1 i).1, by linarith [(hfeas₁.1 i).1]⟩
    · have hne : yL i ≠ 1 := by rw [hyi]; norm_num
      simp only [ξ', hne, ↓reduceIte]
      exact ⟨by linarith, by rw [hyi]; linarith⟩
  have hfeas' : IsClusteredCS3VMFeasible xL yL C c e τ M w b' ξ' η z := by
    rw [isClusteredCS3VMFeasible_iff]
    refine ⟨hξ'_feas, fun j hj ↦ ?_, fun j hj ↦ ?_, hfeas₁.2.2.2.1, hfeas₁.2.2.2.2.1,
      hfeas₁.2.2.2.2.2⟩
    · have hup := hfeas₁.2.1 j hj
      rw [Optimization.svmScore_apply] at hup ⊢
      linarith
    · rw [hz1 j hj, sub_self, neg_zero, zero_mul]
      exact zero_le_one.trans (hscore_lb (c j) (hc j hj))
  have hobj_lt : cs3vmObj C₁ C₂ w ξ' η < cs3vmObj C₁ C₂ w ξ η := by
    rw [cs3vmObj_apply, cs3vmObj_apply]
    have hle : ∀ i : ιL, ξ' i ≤ ξ i := fun i ↦ by
      rcases hy i with hyi | hyi
      · simp [ξ', hyi]
      · have hne : yL i ≠ 1 := by rw [hyi]; norm_num
        simp only [ξ', hne, ↓reduceIte]
        have hi := (hfeas₁.1 i).2
        rw [hyi, neg_one_mul, Optimization.svmScore_apply] at hi
        rw [Optimization.svmScore_apply]
        linarith
    obtain ⟨i₀, hi₀⟩ := hneg
    have hlt_i₀ : ξ' i₀ < ξ i₀ := by
      have hne : yL i₀ ≠ 1 := by rw [hi₀]; norm_num
      simp only [ξ', hne, ↓reduceIte]
      have hi := (hfeas₁.1 i₀).2
      rw [hi₀, neg_one_mul, Optimization.svmScore_apply] at hi
      rw [Optimization.svmScore_apply]
      linarith
    have hsum_lt : ∑ i : ιL, ξ' i < ∑ i : ιL, ξ i :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    nlinarith
  have hopt_le := hopt.2 w b' ξ' η z hfeas'
  linarith

private lemma clustered_neg_bias_le_of_optimal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C : Finset α} {c : α → H} {e : α → ℝ}
    (hc : ∀ j ∈ C, ‖c j‖ ≤ dataMaxNorm xL xU)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1)
    {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : α → ℝ}
    (hopt : IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M w b ξ η z) :
    -b ≤ ‖w‖ * dataMaxNorm xL xU + 1 := by
  classical
  rw [isClusteredCS3VMOptimal_iff] at hopt
  by_contra hgt
  have hnb_gt : ‖w‖ * dataMaxNorm xL xU + 1 < -b := lt_of_not_ge hgt
  let b' : ℝ := -(‖w‖ * dataMaxNorm xL xU + 1)
  have hb_lt : b < b' := by dsimp [b']; linarith
  have hscore_ub : ∀ (x : H), ‖x‖ ≤ dataMaxNorm xL xU →
      Optimization.svmScore w b' x ≤ -1 := fun x hx ↦ by
    rw [Optimization.svmScore_apply]
    have hcs : ⟪w, x⟫_ℝ ≤ ‖w‖ * ‖x‖ := real_inner_le_norm w x
    have hmul : ‖w‖ * ‖x‖ ≤ ‖w‖ * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg w)
    dsimp only [b']
    linarith
  have hscore_lt : ∀ j ∈ C, Optimization.svmScore w b (c j) < -1 := fun j hj ↦ by
    have h1 := hscore_ub (c j) (hc j hj)
    rw [Optimization.svmScore_apply] at h1 ⊢
    linarith
  have hz0 : ∀ j ∈ C, z j = 0 := fun j hj ↦
    hopt.1.z_eq_zero_of_score_neg hj ((hscore_lt j hj).trans (by norm_num))
  let ξ' : ιL → ℝ := fun i ↦ if yL i = -1 then ξ i else 1 - Optimization.svmScore w b' (xL i)
  have hfeas₁ := hopt.1
  rw [isClusteredCS3VMFeasible_iff] at hfeas₁
  have hξ'_feas : Optimization.IsSVMPrimalFeasible xL yL w b' ξ' := by
    intro i
    have h1 := hscore_ub (xL i) (norm_left_le_dataMaxNorm xL xU i)
    rcases hy i with hyi | hyi
    · have hne : yL i ≠ -1 := by rw [hyi]; norm_num
      simp only [ξ', hne, ↓reduceIte]
      exact ⟨by linarith, by rw [hyi]; linarith⟩
    · simp only [ξ', hyi, ↓reduceIte]
      exact ⟨(hfeas₁.1 i).1, by linarith [(hfeas₁.1 i).1]⟩
  have hfeas' : IsClusteredCS3VMFeasible xL yL C c e τ M w b' ξ' η z := by
    rw [isClusteredCS3VMFeasible_iff]
    refine ⟨hξ'_feas, fun j hj ↦ ?_, fun j hj ↦ ?_, hfeas₁.2.2.2.1, hfeas₁.2.2.2.2.1,
      hfeas₁.2.2.2.2.2⟩
    · rw [hz0 j hj, zero_mul]
      exact (hscore_ub (c j) (hc j hj)).trans (by norm_num)
    · have hlo := hfeas₁.2.2.1 j hj
      rw [Optimization.svmScore_apply] at hlo ⊢
      linarith
  have hobj_lt : cs3vmObj C₁ C₂ w ξ' η < cs3vmObj C₁ C₂ w ξ η := by
    rw [cs3vmObj_apply, cs3vmObj_apply]
    have hle : ∀ i : ιL, ξ' i ≤ ξ i := fun i ↦ by
      rcases hy i with hyi | hyi
      · have hne : yL i ≠ -1 := by rw [hyi]; norm_num
        simp only [ξ', hne, ↓reduceIte]
        have hi := (hfeas₁.1 i).2
        rw [hyi, one_mul, Optimization.svmScore_apply] at hi
        rw [Optimization.svmScore_apply]
        linarith
      · simp [ξ', hyi]
    obtain ⟨i₀, hi₀⟩ := hpos
    have hlt_i₀ : ξ' i₀ < ξ i₀ := by
      have hne : yL i₀ ≠ -1 := by rw [hi₀]; norm_num
      simp only [ξ', hne, ↓reduceIte]
      have hi := (hfeas₁.1 i₀).2
      rw [hi₀, one_mul, Optimization.svmScore_apply] at hi
      rw [Optimization.svmScore_apply]
      linarith
    have hsum_lt : ∑ i : ιL, ξ' i < ∑ i : ιL, ξ i :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    nlinarith
  have hopt_le := hopt.2 w b' ξ' η z hfeas'
  linarith

/-- Bias bound for any optimal solution of `(P4)` when all cluster representatives have norm at
most `dataMaxNorm xL xU`. -/
lemma abs_bias_le_of_clustered_optimal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C : Finset α} {c : α → H} {e : α → ℝ}
    (hc : ∀ j ∈ C, ‖c j‖ ≤ dataMaxNorm xL xU)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hy : ∀ i, yL i = 1 ∨ yL i = -1)
    (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : α → ℝ}
    (hopt : IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M w b ξ η z) :
    |b| ≤ ‖w‖ * dataMaxNorm xL xU + 1 :=
  abs_le.mpr ⟨neg_le.mp (clustered_neg_bias_le_of_optimal (xU := xU) hc hC₁ hy hpos hopt),
    clustered_bias_le_of_optimal (xU := xU) hc hC₁ hy hneg hopt⟩

/-- Lemma 1 analogue for `(P4)`: given a `(P4)`-feasible point of value at most `f`, any optimal
solution of `(P4)` satisfies `‖w‖ ≤ √(2 f)`, `|b| ≤ ‖w‖ * dataMaxNorm + 1`, and the `(P4)`
big-$M$ inequalities for `bigMBound xL xU f`. -/
lemma bound_optimal_clustered_cs3vm [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C : Finset α} {c : α → H} {e : α → ℝ}
    (hc : ∀ j ∈ C, ‖c j‖ ≤ dataMaxNorm xL xU)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {M f : ℝ}
    (hfeas_f : ∃ w₀ b₀ ξ₀ η₀ z₀,
      IsClusteredCS3VMFeasible xL yL C c e τ M w₀ b₀ ξ₀ η₀ z₀ ∧ cs3vmObj C₁ C₂ w₀ ξ₀ η₀ ≤ f)
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : α → ℝ}
    (hopt : IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M w b ξ η z) :
    ‖w‖ ≤ Real.sqrt (2 * f) ∧
    |b| ≤ ‖w‖ * dataMaxNorm xL xU + 1 ∧
    (∀ j ∈ C,
      Optimization.svmScore w b (c j) ≤ z j * bigMBound xL xU f ∧
      -(1 - z j) * bigMBound xL xU f ≤ Optimization.svmScore w b (c j)) := by
  obtain ⟨w₀, b₀, ξ₀, η₀, z₀, hfeas₀, hf₀⟩ := hfeas_f
  have hopt' := hopt
  rw [isClusteredCS3VMOptimal_iff] at hopt'
  have hfeas₁ := hopt'.1
  rw [isClusteredCS3VMFeasible_iff] at hfeas₁
  have hopt_le_f : cs3vmObj C₁ C₂ w ξ η ≤ f :=
    (hopt'.2 w₀ b₀ ξ₀ η₀ z₀ hfeas₀).trans hf₀
  have hw : ‖w‖ ≤ Real.sqrt (2 * f) :=
    norm_le_sqrt_of_cs3vmObj_le hC₁.le hC₂.le (fun i ↦ (hfeas₁.1 i).1)
      hfeas₁.2.2.2.2.1 hopt_le_f
  have hb := abs_bias_le_of_clustered_optimal (xU := xU) hc hC₁ hy hpos hneg hopt
  refine ⟨hw, hb, fun j hj ↦ ?_⟩
  have hscore_abs : |Optimization.svmScore w b (c j)| ≤ bigMBound xL xU f := by
    rw [Optimization.svmScore_apply, bigMBound_def]
    have hcs : |⟪w, c j⟫_ℝ| ≤ ‖w‖ * ‖c j‖ := abs_real_inner_le_norm w (c j)
    have hcj : ‖w‖ * ‖c j‖ ≤ ‖w‖ * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_left (hc j hj) (norm_nonneg w)
    have hmul : ‖w‖ * dataMaxNorm xL xU ≤ Real.sqrt (2 * f) * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_right hw (dataMaxNorm_nonneg xL xU)
    have htri := abs_add_le ⟪w, c j⟫_ℝ b
    linarith
  have hbounds := abs_le.mp hscore_abs
  rcases hfeas₁.2.2.2.2.2 j hj with hz | hz
  · have hup := hfeas₁.2.1 j hj
    rw [hz] at hup ⊢
    exact ⟨hup.trans (by ring_nf; rfl), by linarith [hbounds.1]⟩
  · have hlo := hfeas₁.2.2.1 j hj
    rw [hz] at hlo ⊢
    exact ⟨by linarith [hbounds.2], by linarith⟩

/-- Canonical `(0, 1, ξ⁰, (0, m - τ), 1)` point is feasible for `(P4)` on any cluster partition
of `Finset.univ` with objective `2 C₁ n̄ + C₂ (m - τ)`. -/
lemma canonical_point_feasible_clustered [Fintype ιL] [Fintype ιU] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} (hy : ∀ i, yL i = 1 ∨ yL i = -1)
    {C : Finset α} {K : α → Finset ιU}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ C K)
    (c : α → H) {τ : ℕ} (hτ : τ ≤ Fintype.card ιU) {M : ℝ} (hM : 1 ≤ M) (C₁ C₂ : ℝ) :
    IsClusteredCS3VMFeasible xL yL C c (fun j ↦ ((K j).card : ℝ)) τ M (0 : H) 1
      (fun i ↦ @canonicalFeasibleSlack ιL (Classical.decEq ℝ) yL i)
      (0, (Fintype.card ιU : ℝ) - (τ : ℝ)) (fun _ ↦ 1) ∧
    cs3vmObj C₁ C₂ (0 : H) (fun i ↦ @canonicalFeasibleSlack ιL (Classical.decEq ℝ) yL i)
      (0, (Fintype.card ιU : ℝ) - (τ : ℝ)) =
      2 * C₁ * (negLabelCount yL : ℝ) + C₂ * ((Fintype.card ιU : ℝ) - (τ : ℝ)) := by
  classical
  let ξ₀ : ιL → ℝ := fun i ↦ @canonicalFeasibleSlack ιL (Classical.decEq ℝ) yL i
  let η₀ : ℝ × ℝ := (0, (Fintype.card ιU : ℝ) - (τ : ℝ))
  let z₀ : α → ℝ := fun _ ↦ 1
  have hτ_le : (τ : ℝ) ≤ (Fintype.card ιU : ℝ) := Nat.cast_le.mpr hτ
  have hcard_sum : ∑ j ∈ C, ((K j).card : ℝ) = (Fintype.card ιU : ℝ) := by
    have hnat : ∑ j ∈ C, (K j).card = Fintype.card ιU := by
      simpa [Finset.card_univ] using hpart.card_sum
    exact_mod_cast hnat
  have hfeas : IsClusteredCS3VMFeasible xL yL C c (fun j ↦ ((K j).card : ℝ)) τ M
      (0 : H) 1 ξ₀ η₀ z₀ := by
    rw [isClusteredCS3VMFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j _ ↦ ?_, fun j _ ↦ ?_, ?_, ⟨le_rfl, sub_nonneg.mpr hτ_le⟩,
      fun _ _ ↦ Or.inr rfl⟩
    · rcases hy i with hyi | hyi
      · have hne : yL i ≠ -1 := by rw [hyi]; norm_num
        simp only [ξ₀, canonicalFeasibleSlack_def, hne, ↓reduceIte, Optimization.svmScore_zero]
        rw [hyi]; norm_num
      · simp only [ξ₀, canonicalFeasibleSlack_def, hyi, ↓reduceIte, Optimization.svmScore_zero]
        norm_num
    · simp only [z₀, Optimization.svmScore_zero, one_mul]; exact hM
    · simp only [z₀, Optimization.svmScore_zero, sub_self, neg_zero, zero_mul]; exact zero_le_one
    · simp only [z₀, η₀, mul_one, hcard_sum, sub_zero]
      exact ⟨hτ_le, by linarith⟩
  have hsum : ∑ i : ιL, ξ₀ i = 2 * (negLabelCount yL : ℝ) := by
    have hsplit : ∀ i : ιL, ξ₀ i = if yL i = -1 then (2 : ℝ) else 0 := fun i ↦ by
      simp [ξ₀, canonicalFeasibleSlack_def]
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    rw [negLabelCount_def]
    ring
  refine ⟨hfeas, ?_⟩
  change cs3vmObj C₁ C₂ (0 : H) ξ₀ η₀ = _
  rw [cs3vmObj_apply, hsum]
  simp only [η₀]
  have hnz : ‖(0 : H)‖ = 0 := norm_zero
  rw [hnz]
  ring

/-- **Proposition 1**: If every cluster in a cluster partition of the unlabeled
data is nonempty (`e_j ≥ 1` for all `j ∈ C`), then `validBigM` is a valid big-$M$ for
Problem `(P4)` with centroids `c j = (K j).centroid ℝ xU` and weights `e j = (K j).card`. -/
theorem proposition1_valid_bigM_clustered [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {C : Finset α} {K : α → Finset ιU}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ C K)
    (hne : ∀ j ∈ C, (K j).Nonempty) {τ : ℕ} (hτ : τ ≤ Fintype.card ιU) :
    let c : α → H := fun j ↦ (K j).centroid ℝ xU
    let e : α → ℝ := fun j ↦ ((K j).card : ℝ)
    let M₀ := validBigM xL yL xU C₁ C₂ τ
    (∀ j ∈ C, 1 ≤ e j ∧ ‖c j‖ ≤ dataMaxNorm xL xU) ∧
    (∃ w₀ b₀ ξ₀ η₀ z₀, IsClusteredCS3VMFeasible xL yL C c e τ M₀ w₀ b₀ ξ₀ η₀ z₀) ∧
    (∀ {M' : ℝ}, M₀ ≤ M' →
      ∀ {w b ξ η z}, IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M' w b ξ η z →
        IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M₀ w b ξ η z) ∧
    (∀ {w b ξ η z}, IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M₀ w b ξ η z →
      ∀ {M' : ℝ}, M₀ ≤ M' →
        ∀ {w' b' ξ' η' z'}, IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M' w' b' ξ' η' z' →
          cs3vmObj C₁ C₂ w ξ η = cs3vmObj C₁ C₂ w' ξ' η') := by
  intro c e M₀
  have hce : ∀ j ∈ C, 1 ≤ e j ∧ ‖c j‖ ≤ dataMaxNorm xL xU := fun j hj ↦
    ⟨Nat.one_le_cast.mpr (hne j hj).card_pos,
      norm_centroid_le_dataMaxNorm xL xU (hne j hj)⟩
  have hM₀_ge1 : 1 ≤ M₀ := one_le_validBigM xL yL xU C₁ C₂ τ
  obtain ⟨hcanon, hcanon_obj⟩ :=
    canonical_point_feasible_clustered hy hpart c hτ hM₀_ge1 C₁ C₂
  have hpart2 : ∀ {M' : ℝ}, M₀ ≤ M' →
      ∀ {w b ξ η z}, IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M' w b ξ η z →
        IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M₀ w b ξ η z := by
    intro M' hMM' w b ξ η z hopt'
    obtain ⟨hcanon', hcanon'_obj⟩ :=
      canonical_point_feasible_clustered hy hpart c hτ (hM₀_ge1.trans hMM') C₁ C₂
    have hlem := bound_optimal_clustered_cs3vm (xU := xU) (fun j hj ↦ (hce j hj).2)
      hC₁ hC₂ hy hpos hneg ⟨(0 : H), 1, _, _, _, hcanon', le_of_eq hcanon'_obj⟩ hopt'
    rw [isClusteredCS3VMOptimal_iff] at hopt' ⊢
    have hfeas₁ := hopt'.1
    rw [isClusteredCS3VMFeasible_iff] at hfeas₁
    have hfeas₀ : IsClusteredCS3VMFeasible xL yL C c e τ M₀ w b ξ η z := by
      have hM₀_eq : M₀ = bigMBound xL xU
          (2 * C₁ * (negLabelCount yL : ℝ) + C₂ * ((Fintype.card ιU : ℝ) - (τ : ℝ))) := by
        dsimp [M₀]
        rw [validBigM_def, bigMBound_def]
      rw [isClusteredCS3VMFeasible_iff]
      refine ⟨hfeas₁.1, fun j hj ↦ ?_, fun j hj ↦ ?_, hfeas₁.2.2.2.1, hfeas₁.2.2.2.2.1,
        hfeas₁.2.2.2.2.2⟩
      · rw [hM₀_eq]; exact (hlem.2.2 j hj).1
      · rw [hM₀_eq]; exact (hlem.2.2 j hj).2
    exact ⟨hfeas₀, fun w₁ b₁ ξ₁ η₁ z₁ h₁ ↦ hopt'.2 w₁ b₁ ξ₁ η₁ z₁ (h₁.mono_bigM hMM')⟩
  refine ⟨hce, ⟨(0 : H), 1, _, _, _, hcanon⟩, hpart2,
    fun {w b ξ η z} hopt₀ {M'} hMM' {w' b' ξ' η' z'} hopt' ↦ ?_⟩
  have hopt'₀ : IsClusteredCS3VMOptimal xL yL C c e C₁ C₂ τ M₀ w' b' ξ' η' z' :=
    hpart2 hMM' hopt'
  rw [isClusteredCS3VMOptimal_iff] at hopt₀ hopt'
  exact le_antisymm (hopt₀.2 w' b' ξ' η' z' hopt'₀.1)
    (hopt'.2 w b ξ η z (hopt₀.1.mono_bigM hMM'))

end ClusteredMIQP

section RCMAlgorithm

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Predicate asserting that hyperplane `(w, b)` strictly separates points inside cluster `s`:
there exist points of `s` with both `⟪w, x^i⟫ + b > 0` and `⟪w, x^i⟫ + b < 0`. -/
def HyperplaneCutsCluster (xU : ιU → H) (w : H) (b : ℝ) (s : Finset ιU) : Prop :=
  (∃ i ∈ s, 0 < Optimization.svmScore w b (xU i)) ∧
  (∃ i ∈ s, Optimization.svmScore w b (xU i) < 0)

lemma hyperplaneCutsCluster_def (xU : ιU → H) (w : H) (b : ℝ) (s : Finset ιU) :
    HyperplaneCutsCluster xU w b s =
      ((∃ i ∈ s, 0 < Optimization.svmScore w b (xU i)) ∧
      (∃ i ∈ s, Optimization.svmScore w b (xU i) < 0)) := by
  unfold HyperplaneCutsCluster; rfl

@[simp, grind =]
lemma hyperplaneCutsCluster_iff {xU : ιU → H} {w : H} {b : ℝ} {s : Finset ιU} :
    HyperplaneCutsCluster xU w b s ↔
      (∃ i ∈ s, 0 < Optimization.svmScore w b (xU i)) ∧
      (∃ i ∈ s, Optimization.svmScore w b (xU i) < 0) := by
  rw [hyperplaneCutsCluster_def]

/-- Predicate asserting that all points in cluster `s` lie on the same side of `(w, b)`:
either all satisfy `0 ≤ ⟪w, x^i⟫ + b` or all satisfy `⟪w, x^i⟫ + b ≤ 0`. -/
def ClusterOnSameSide (xU : ιU → H) (w : H) (b : ℝ) (s : Finset ιU) : Prop :=
  (∀ i ∈ s, 0 ≤ Optimization.svmScore w b (xU i)) ∨
  (∀ i ∈ s, Optimization.svmScore w b (xU i) ≤ 0)

lemma clusterOnSameSide_def (xU : ιU → H) (w : H) (b : ℝ) (s : Finset ιU) :
    ClusterOnSameSide xU w b s =
      ((∀ i ∈ s, 0 ≤ Optimization.svmScore w b (xU i)) ∨
      (∀ i ∈ s, Optimization.svmScore w b (xU i) ≤ 0)) := by
  unfold ClusterOnSameSide; rfl

@[simp, grind =]
lemma clusterOnSameSide_iff {xU : ιU → H} {w : H} {b : ℝ} {s : Finset ιU} :
    ClusterOnSameSide xU w b s ↔
      (∀ i ∈ s, 0 ≤ Optimization.svmScore w b (xU i)) ∨
      (∀ i ∈ s, Optimization.svmScore w b (xU i) ≤ 0) := by
  rw [clusterOnSameSide_def]

/-- Exact dichotomy: a hyperplane does not cut cluster `s` iff all points of `s` lie on the same
side of the hyperplane. -/
theorem not_hyperplaneCutsCluster_iff (xU : ιU → H) (w : H) (b : ℝ) (s : Finset ιU) :
    ¬ HyperplaneCutsCluster xU w b s ↔ ClusterOnSameSide xU w b s := by
  rw [hyperplaneCutsCluster_iff, clusterOnSameSide_iff]
  constructor
  · intro h
    by_cases hpos : ∀ i ∈ s, 0 ≤ Optimization.svmScore w b (xU i)
    · exact Or.inl hpos
    · push Not at hpos
      obtain ⟨i, his, hlt⟩ := hpos
      refine Or.inr fun j hj ↦ ?_
      by_contra hgt
      push Not at hgt
      exact h ⟨⟨j, hj, hgt⟩, ⟨i, his, hlt⟩⟩
  · rintro (hpos | hneg) ⟨⟨i, his, hi⟩, ⟨j, hj, hj_neg⟩⟩
    · linarith [hpos j hj]
    · linarith [hneg i his]

/-- A singleton cluster is never cut by any hyperplane. -/
lemma not_hyperplaneCutsCluster_singleton (xU : ιU → H) (w : H) (b : ℝ) (i : ιU) :
    ¬ HyperplaneCutsCluster xU w b ({i} : Finset ιU) := by
  rw [not_hyperplaneCutsCluster_iff, clusterOnSameSide_iff]
  rcases le_total 0 (Optimization.svmScore w b (xU i)) with h | h
  · exact Or.inl fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact h
  · exact Or.inr fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact h

/-- The nonnegative half of cluster `s` with respect to hyperplane `(w, b)`. -/
noncomputable def posClusterHalf (xU : ιU → H) (w : H) (b : ℝ) (s : Finset ιU) : Finset ιU := by
  classical exact s.filter fun i ↦ 0 ≤ Optimization.svmScore w b (xU i)

/-- The strictly negative half of cluster `s` with respect to hyperplane `(w, b)`. -/
noncomputable def negClusterHalf (xU : ιU → H) (w : H) (b : ℝ) (s : Finset ιU) : Finset ιU := by
  classical exact s.filter fun i ↦ Optimization.svmScore w b (xU i) < 0

@[simp]
lemma mem_posClusterHalf {xU : ιU → H} {w : H} {b : ℝ} {s : Finset ιU} {i : ιU} :
    i ∈ posClusterHalf xU w b s ↔ i ∈ s ∧ 0 ≤ Optimization.svmScore w b (xU i) := by
  unfold posClusterHalf
  exact Finset.mem_filter

@[simp]
lemma mem_negClusterHalf {xU : ιU → H} {w : H} {b : ℝ} {s : Finset ιU} {i : ιU} :
    i ∈ negClusterHalf xU w b s ↔ i ∈ s ∧ Optimization.svmScore w b (xU i) < 0 := by
  unfold negClusterHalf
  exact Finset.mem_filter

/-- Splitting a single cluster `s` if `(w, b)` cuts `s` into its nonnegative half and strictly
negative half; otherwise keeping `{s}` unchanged. -/
noncomputable def splitSingleCluster [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    (s : Finset ιU) : Finset (Finset ιU) := by
  classical
  exact if HyperplaneCutsCluster xU w b s then
    {posClusterHalf xU w b s, negClusterHalf xU w b s}
  else {s}

/-- Splitting all cut clusters in a cluster family `P : Finset (Finset ιU)`. -/
noncomputable def splitCutClusters [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    (P : Finset (Finset ιU)) : Finset (Finset ιU) := by
  classical
  exact P.biUnion (splitSingleCluster xU w b)

/-- Membership characterization for `splitCutClusters`. -/
@[simp, grind =]
lemma mem_splitCutClusters_iff [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    {P : Finset (Finset ιU)} {t : Finset ιU} :
    t ∈ splitCutClusters xU w b P ↔ ∃ s ∈ P, t ∈ splitSingleCluster xU w b s := by
  unfold splitCutClusters
  exact Finset.mem_biUnion

lemma mem_splitSingleCluster_iff [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    {s t : Finset ιU} :
    t ∈ splitSingleCluster xU w b s ↔
      (HyperplaneCutsCluster xU w b s ∧
        (t = posClusterHalf xU w b s ∨ t = negClusterHalf xU w b s)) ∨
      (¬ HyperplaneCutsCluster xU w b s ∧ t = s) := by
  unfold splitSingleCluster
  split_ifs with hcut
  · simp only [Finset.mem_insert, Finset.mem_singleton, hcut, true_and, not_true_eq_false,
      false_and, or_false]
  · simp only [Finset.mem_singleton, hcut, false_and, not_false_eq_true, true_and, false_or]

lemma splitSingleCluster_nonempty [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    {s t : Finset ιU} (hs : s.Nonempty) (ht : t ∈ splitSingleCluster xU w b s) : t.Nonempty := by
  rw [mem_splitSingleCluster_iff] at ht
  rcases ht with ⟨hcut, rfl | rfl⟩ | ⟨_, rfl⟩
  · obtain ⟨i, his, hi⟩ := hcut.1
    exact ⟨i, mem_posClusterHalf.mpr ⟨his, hi.le⟩⟩
  · obtain ⟨i, his, hi⟩ := hcut.2
    exact ⟨i, mem_negClusterHalf.mpr ⟨his, hi⟩⟩
  · exact hs

lemma splitSingleCluster_subset [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    {s t : Finset ιU} (ht : t ∈ splitSingleCluster xU w b s) : t ⊆ s := by
  rw [mem_splitSingleCluster_iff] at ht
  rcases ht with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
  · intro i hi; exact (mem_posClusterHalf.mp hi).1
  · intro i hi; exact (mem_negClusterHalf.mp hi).1
  · exact Finset.Subset.rfl

lemma splitSingleCluster_biUnion [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    (s : Finset ιU) : (splitSingleCluster xU w b s).biUnion id = s := by
  classical
  ext i
  simp only [Finset.mem_biUnion, id_eq, mem_splitSingleCluster_iff]
  by_cases hcut : HyperplaneCutsCluster xU w b s
  · constructor
    · rintro ⟨t, ⟨_, rfl | rfl⟩ | ⟨hnc, _⟩, hit⟩
      · exact (mem_posClusterHalf.mp hit).1
      · exact (mem_negClusterHalf.mp hit).1
      · exact absurd hcut hnc
    · intro his
      rcases le_or_gt 0 (Optimization.svmScore w b (xU i)) with h | h
      · exact ⟨_, Or.inl ⟨hcut, Or.inl rfl⟩, mem_posClusterHalf.mpr ⟨his, h⟩⟩
      · exact ⟨_, Or.inl ⟨hcut, Or.inr rfl⟩, mem_negClusterHalf.mpr ⟨his, h⟩⟩
  · constructor
    · rintro ⟨t, ⟨hc, _⟩ | ⟨_, rfl⟩, hit⟩
      · exact absurd hc hcut
      · exact hit
    · intro his
      exact ⟨s, Or.inr ⟨hcut, rfl⟩, his⟩

lemma splitSingleCluster_pairwiseDisjoint [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    (s : Finset ιU) :
    ((splitSingleCluster xU w b s : Finset (Finset ιU)) : Set (Finset ιU)).PairwiseDisjoint
      id := by
  classical
  intro t₁ ht₁ t₂ ht₂ hne
  rw [Finset.mem_coe, mem_splitSingleCluster_iff] at ht₁ ht₂
  rcases ht₁ with ⟨hcut₁, rfl | rfl⟩ | ⟨hnc₁, rfl⟩ <;>
      rcases ht₂ with ⟨hcut₂, rfl | rfl⟩ | ⟨hnc₂, rfl⟩
  · exact absurd rfl hne
  · rw [Function.onFun_apply, id_eq, Finset.disjoint_left]
    intro i h1 h2
    linarith [(mem_posClusterHalf.mp h1).2, (mem_negClusterHalf.mp h2).2]
  · exact absurd hcut₁ hnc₂
  · rw [Function.onFun_apply, id_eq, Finset.disjoint_left]
    intro i h1 h2
    linarith [(mem_negClusterHalf.mp h1).2, (mem_posClusterHalf.mp h2).2]
  · exact absurd rfl hne
  · exact absurd hcut₁ hnc₂
  · exact absurd hcut₂ hnc₁
  · exact absurd hcut₂ hnc₁
  · exact absurd rfl hne

lemma splitSingleCluster_not_cut [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    {s t : Finset ιU} (ht : t ∈ splitSingleCluster xU w b s) :
    ¬ HyperplaneCutsCluster xU w b t := by
  rw [mem_splitSingleCluster_iff] at ht
  rcases ht with ⟨_, rfl | rfl⟩ | ⟨hnc, rfl⟩
  · rw [not_hyperplaneCutsCluster_iff, clusterOnSameSide_iff]
    exact Or.inl fun i hi ↦ (mem_posClusterHalf.mp hi).2
  · rw [not_hyperplaneCutsCluster_iff, clusterOnSameSide_iff]
    exact Or.inr fun i hi ↦ (mem_negClusterHalf.mp hi).2.le
  · exact hnc

lemma card_splitSingleCluster_eq_two [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    {s : Finset ιU} (hcut : HyperplaneCutsCluster xU w b s) :
    (splitSingleCluster xU w b s).card = 2 := by
  classical
  unfold splitSingleCluster
  split_ifs
  rw [Finset.card_pair]
  intro heq
  obtain ⟨i, his, hi⟩ := hcut.2
  have him : i ∈ negClusterHalf xU w b s := mem_negClusterHalf.mpr ⟨his, hi⟩
  rw [← heq, mem_posClusterHalf] at him
  linarith [him.2]

lemma card_splitSingleCluster_eq_one [DecidableEq ιU] (xU : ιU → H) (w : H) (b : ℝ)
    {s : Finset ιU} (hnot : ¬ HyperplaneCutsCluster xU w b s) :
    (splitSingleCluster xU w b s).card = 1 := by
  classical
  unfold splitSingleCluster
  split_ifs
  exact Finset.card_singleton s

/-- `splitCutClusters` preserves `IsClusterPartition` and nonemptiness of every cluster, and
eliminates all cuts by `(w, b)`. -/
theorem splitCutClusters_isClusterPartition [Fintype ιU] [DecidableEq ιU]
    (xU : ιU → H) (w : H) (b : ℝ) {P : Finset (Finset ιU)}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P id)
    (hne : ∀ s ∈ P, s.Nonempty) :
    ProbabilityTheory.IsClusterPartition Finset.univ (splitCutClusters xU w b P) id ∧
    (∀ t ∈ splitCutClusters xU w b P, t.Nonempty) ∧
    (∀ t ∈ splitCutClusters xU w b P, ¬ HyperplaneCutsCluster xU w b t) := by
  classical
  have hmem : ∀ t, t ∈ splitCutClusters xU w b P ↔
      ∃ s ∈ P, t ∈ splitSingleCluster xU w b s := by
    intro t; unfold splitCutClusters; exact Finset.mem_biUnion
  have hbi : (splitCutClusters xU w b P).biUnion id = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, id_eq, hmem, Finset.mem_univ, iff_true]
    obtain ⟨s, hsP, his⟩ := hpart.exists_mem_of_mem (Finset.mem_univ i)
    rw [id_eq] at his
    have hsi : i ∈ (splitSingleCluster xU w b s).biUnion id := by
      rw [splitSingleCluster_biUnion]; exact his
    obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.mp hsi
    exact ⟨t, ⟨s, hsP, ht⟩, hit⟩
  have hdisj :
      ((splitCutClusters xU w b P : Finset (Finset ιU)) : Set (Finset ιU)).PairwiseDisjoint id := by
    intro t₁ ht₁ t₂ ht₂ hne_t
    rw [Finset.mem_coe, hmem] at ht₁ ht₂
    obtain ⟨s₁, hs₁, hts₁⟩ := ht₁
    obtain ⟨s₂, hs₂, hts₂⟩ := ht₂
    by_cases hs_eq : s₁ = s₂
    · subst hs_eq
      exact splitSingleCluster_pairwiseDisjoint xU w b s₁ hts₁ hts₂ hne_t
    · have hds := hpart.disjoint hs₁ hs₂ hs_eq
      simp only [id_eq] at hds
      rw [Function.onFun_apply, id_eq]
      exact hds.mono (splitSingleCluster_subset xU w b hts₁)
        (splitSingleCluster_subset xU w b hts₂)
  refine ⟨⟨hbi, hdisj⟩, ?_, ?_⟩
  · intro t ht
    rw [hmem] at ht
    obtain ⟨s, hsP, hts⟩ := ht
    exact splitSingleCluster_nonempty xU w b (hne s hsP) hts
  · intro t ht
    rw [hmem] at ht
    obtain ⟨s, _, hts⟩ := ht
    exact splitSingleCluster_not_cut xU w b hts

/-- Whenever some cluster in `P` is cut by `(w, b)`, `splitCutClusters` strictly increases the
number of clusters by at least `1`. -/
theorem card_lt_card_splitCutClusters [Fintype ιU] [DecidableEq ιU]
    (xU : ιU → H) (w : H) (b : ℝ) {P : Finset (Finset ιU)}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P id)
    (hne : ∀ s ∈ P, s.Nonempty)
    (hcut : ∃ s ∈ P, HyperplaneCutsCluster xU w b s) :
    P.card + 1 ≤ (splitCutClusters xU w b P).card := by
  classical
  have hdisj_pieces : (P : Set (Finset ιU)).PairwiseDisjoint (splitSingleCluster xU w b) := by
    intro s₁ hs₁ s₂ hs₂ hne_s
    rw [Function.onFun_apply, Finset.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨i, hi⟩ := splitSingleCluster_nonempty xU w b (hne s₁ hs₁) ht₁
    have hsub1 := splitSingleCluster_subset xU w b ht₁ hi
    have hsub2 := splitSingleCluster_subset xU w b ht₂ hi
    have hds := hpart.disjoint hs₁ hs₂ hne_s
    simp only [id_eq] at hds
    exact Finset.disjoint_left.mp hds hsub1 hsub2
  have hcard : (splitCutClusters xU w b P).card =
      ∑ s ∈ P, (splitSingleCluster xU w b s).card := by
    unfold splitCutClusters
    exact Finset.card_biUnion hdisj_pieces
  obtain ⟨s₀, hs₀, hcut₀⟩ := hcut
  have hge1 : ∀ s ∈ P, 1 ≤ (splitSingleCluster xU w b s).card := fun s _ ↦ by
    by_cases hc : HyperplaneCutsCluster xU w b s
    · rw [card_splitSingleCluster_eq_two xU w b hc]; decide
    · rw [card_splitSingleCluster_eq_one xU w b hc]
  have hcard₀ : (splitSingleCluster xU w b s₀).card = 2 :=
    card_splitSingleCluster_eq_two xU w b hcut₀
  have hsum_split : ∑ s ∈ P, (splitSingleCluster xU w b s).card =
      (splitSingleCluster xU w b s₀).card +
        ∑ s ∈ P.erase s₀, (splitSingleCluster xU w b s).card :=
    (Finset.add_sum_erase P (fun s ↦ (splitSingleCluster xU w b s).card) hs₀).symm
  have hrest : (P.erase s₀).card ≤ ∑ s ∈ P.erase s₀, (splitSingleCluster xU w b s).card := by
    calc (P.erase s₀).card = ∑ _s ∈ P.erase s₀, 1 := by simp
      _ ≤ ∑ s ∈ P.erase s₀, (splitSingleCluster xU w b s).card :=
          Finset.sum_le_sum fun s hs ↦ hge1 s (Finset.mem_of_mem_erase hs)
  have herase_card : (P.erase s₀).card + 1 = P.card := Finset.card_erase_add_one hs₀
  omega

/-- Any partition of `Finset.univ : Finset ιU` into nonempty clusters has at most `|ιU|`
clusters. -/
lemma card_partition_le [Fintype ιU] [DecidableEq ιU] {P : Finset (Finset ιU)}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P id)
    (hne : ∀ s ∈ P, s.Nonempty) :
    P.card ≤ Fintype.card ιU := by
  have hsum : ∑ s ∈ P, s.card = Fintype.card ιU := by
    simpa [Finset.card_univ] using hpart.card_sum
  calc P.card = ∑ _s ∈ P, 1 := by simp
    _ ≤ ∑ s ∈ P, s.card := Finset.sum_le_sum fun s hs ↦ (hne s hs).card_pos
    _ = Fintype.card ιU := hsum

/-- A finite `T`-step trace of Algorithm 1 (RCM) starting from an initial cluster partition `P 0`
and maintaining `(P t, w t, b t, ξ t, η t, z t)` solving `(P4)` at each step, splitting cut
clusters whenever a cluster is cut. -/
structure RCMTrace [Fintype ιL] [Fintype ιU] [DecidableEq ιU]
    (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (C₁ C₂ : ℝ) (τ : ℕ) (M : ℕ → ℝ) (T : ℕ) where
  /-- Sequence of unlabeled cluster partitions `P t`. -/
  P : ℕ → Finset (Finset ιU)
  /-- Sequence of hyperplane normal vectors `w t`. -/
  w : ℕ → H
  /-- Sequence of hyperplane bias scalars `b t`. -/
  b : ℕ → ℝ
  /-- Sequence of labeled margin slack vectors `ξ t`. -/
  ξ : ℕ → (ιL → ℝ)
  /-- Sequence of cardinality slack pairs `η t`. -/
  η : ℕ → ℝ × ℝ
  /-- Sequence of cluster binary assignments `z t`. -/
  z : ℕ → (Finset ιU → ℝ)
  part : ∀ t ≤ T, ProbabilityTheory.IsClusterPartition Finset.univ (P t) id
  nonempty_clusters : ∀ t ≤ T, ∀ s ∈ P t, s.Nonempty
  optimal : ∀ t ≤ T, IsClusteredCS3VMOptimal xL yL (P t)
    (fun s ↦ s.centroid ℝ xU) (fun s ↦ (s.card : ℝ)) C₁ C₂ τ (M t)
    (w t) (b t) (ξ t) (η t) (z t)
  cut_step : ∀ t < T, ∃ s ∈ P t, HyperplaneCutsCluster xU (w t) (b t) s
  next_partition : ∀ t < T, P (t + 1) = splitCutClusters xU (w t) (b t) (P t)

/-- **Theorem 3**: If every initial cluster has size `e_j ≥ 1`, then Algorithm 1
terminates after at most `m - k¹` split iterations (every non-terminating `RCMTrace` length `T`
satisfies `T ≤ m - k¹`). -/
theorem theorem3_rcm_finite_termination [Fintype ιL] [Fintype ιU] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} {τ : ℕ} {M : ℕ → ℝ} {T : ℕ}
    (tr : RCMTrace xL yL xU C₁ C₂ τ M T) :
    T ≤ Fintype.card ιU - (tr.P 0).card := by
  have hmono : ∀ t ≤ T, (tr.P 0).card + t ≤ (tr.P t).card := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < T := ht
      have hsplit := tr.next_partition t ht_lt
      have hlt := card_lt_card_splitCutClusters xU (tr.w t) (tr.b t)
        (tr.part t ht_lt.le) (tr.nonempty_clusters t ht_lt.le) (tr.cut_step t ht_lt)
      rw [← hsplit] at hlt
      have ih' := ih ht_lt.le
      omega
  have hT := hmono T le_rfl
  have hle := card_partition_le (tr.part T le_rfl) (tr.nonempty_clusters T le_rfl)
  omega

/-- Pointwise cluster assignment for an element `i : ιU` under a cluster partition `P`. -/
noncomputable def clusterOf [Fintype ιU] [DecidableEq ιU] (P : Finset (Finset ιU))
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P id) (i : ιU) : Finset ιU :=
  Classical.choose (hpart.exists_mem_of_mem (Finset.mem_univ i))

lemma clusterOf_mem [Fintype ιU] [DecidableEq ιU] {P : Finset (Finset ιU)}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P id) (i : ιU) :
    clusterOf P hpart i ∈ P ∧ i ∈ clusterOf P hpart i :=
  Classical.choose_spec (hpart.exists_mem_of_mem (Finset.mem_univ i))

lemma clusterOf_eq_iff [Fintype ιU] [DecidableEq ιU] {P : Finset (Finset ιU)}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P id)
    {i : ιU} {s : Finset ιU} (hs : s ∈ P) :
    clusterOf P hpart i = s ↔ i ∈ s := by
  obtain ⟨hcP, hci⟩ := clusterOf_mem hpart i
  constructor
  · intro heq; rwa [← heq]
  · intro his
    by_contra hne
    have hds := hpart.disjoint hcP hs hne
    rw [id_eq, Finset.disjoint_left] at hds
    exact hds hci his

/-- The SVM score at the centroid of a nonempty cluster `s` equals the average of the SVM scores
over `s`. -/
lemma svmScore_centroid {xU : ιU → H} {s : Finset ιU} (hs : s.Nonempty) (w : H) (b : ℝ) :
    Optimization.svmScore w b (s.centroid ℝ xU) =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, Optimization.svmScore w b (xU i) := by
  have hvsub := s.centroid_vsub_eq_smul_sum_vsub (p := xU) ℝ hs (0 : H)
  simp only [vsub_eq_sub, sub_zero] at hvsub
  rw [Optimization.svmScore_apply, hvsub, inner_smul_right, inner_sum]
  simp only [Optimization.svmScore_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  field_simp [hcard]

/-- If `(w, b)` does not cut nonempty cluster `s` and `0 ≤ svmScore w b (s.centroid ℝ xU)`, then
every point in `s` has nonnegative SVM score. -/
lemma score_nonneg_of_uncut_of_score_centroid_nonneg {xU : ιU → H} {s : Finset ιU}
    (hs : s.Nonempty) (w : H) (b : ℝ) (hnocut : ¬ HyperplaneCutsCluster xU w b s)
    (hcent : 0 ≤ Optimization.svmScore w b (s.centroid ℝ xU)) :
    ∀ i ∈ s, 0 ≤ Optimization.svmScore w b (xU i) := by
  rw [not_hyperplaneCutsCluster_iff, clusterOnSameSide_iff] at hnocut
  rcases hnocut with hpos | hneg
  · exact hpos
  · intro i his
    by_contra hlt
    push Not at hlt
    have hneg_sum_pos : 0 < ∑ j ∈ s, (-Optimization.svmScore w b (xU j)) :=
      Finset.sum_pos' (fun j hj ↦ neg_nonneg.mpr (hneg j hj)) ⟨i, his, neg_pos.mpr hlt⟩
    have hsum_lt : ∑ j ∈ s, Optimization.svmScore w b (xU j) < 0 := by
      rw [Finset.sum_neg_distrib] at hneg_sum_pos
      linarith
    have hcard_pos : (0 : ℝ) < (s.card : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr hs.card_pos)
    have hcent_neg : Optimization.svmScore w b (s.centroid ℝ xU) < 0 := by
      rw [svmScore_centroid hs]
      exact mul_neg_of_pos_of_neg hcard_pos hsum_lt
    linarith

/-- If `(w, b)` does not cut nonempty cluster `s` and `svmScore w b (s.centroid ℝ xU) ≤ 0`, then
every point in `s` has nonpositive SVM score. -/
lemma score_nonpos_of_uncut_of_score_centroid_nonpos {xU : ιU → H} {s : Finset ιU}
    (hs : s.Nonempty) (w : H) (b : ℝ) (hnocut : ¬ HyperplaneCutsCluster xU w b s)
    (hcent : Optimization.svmScore w b (s.centroid ℝ xU) ≤ 0) :
    ∀ i ∈ s, Optimization.svmScore w b (xU i) ≤ 0 := by
  rw [not_hyperplaneCutsCluster_iff, clusterOnSameSide_iff] at hnocut
  rcases hnocut with hpos | hneg
  · intro i his
    by_contra hlt
    push Not at hlt
    have hsum_pos : 0 < ∑ j ∈ s, Optimization.svmScore w b (xU j) :=
      Finset.sum_pos' (fun j hj ↦ hpos j hj) ⟨i, his, hlt⟩
    have hcard_pos : (0 : ℝ) < (s.card : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr hs.card_pos)
    have hcent_pos : 0 < Optimization.svmScore w b (s.centroid ℝ xU) := by
      rw [svmScore_centroid hs]
      exact mul_pos hcard_pos hsum_pos
    linarith
  · exact hneg

/-- For a nonempty uncut cluster `s`, `|svmScore w b (s.centroid ℝ xU)|` equals the average of
`|svmScore w b (xU i)|` over `s`, so some point in `s` lies at distance at most
`|svmScore w b (s.centroid ℝ xU)|` from the hyperplane. -/
lemma exists_abs_svmScore_le_centroid_of_uncut {xU : ιU → H} {s : Finset ιU}
    (hs : s.Nonempty) (w : H) (b : ℝ) (hnocut : ¬ HyperplaneCutsCluster xU w b s) :
    ∃ i ∈ s, |Optimization.svmScore w b (xU i)| ≤
      |Optimization.svmScore w b (s.centroid ℝ xU)| := by
  have habs : |Optimization.svmScore w b (s.centroid ℝ xU)| =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, |Optimization.svmScore w b (xU i)| := by
    rw [svmScore_centroid hs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    congr 1
    rw [not_hyperplaneCutsCluster_iff, clusterOnSameSide_iff] at hnocut
    rcases hnocut with hpos | hneg
    · have hsum_nn : 0 ≤ ∑ i ∈ s, Optimization.svmScore w b (xU i) :=
        Finset.sum_nonneg fun i hi ↦ hpos i hi
      rw [abs_of_nonneg hsum_nn]
      refine Finset.sum_congr rfl fun i hi ↦ (abs_of_nonneg (hpos i hi)).symm
    · have hsum_np : ∑ i ∈ s, Optimization.svmScore w b (xU i) ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ hneg i hi
      rw [abs_of_nonpos hsum_np, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ (abs_of_nonpos (hneg i hi)).symm
  by_contra hlt
  push Not at hlt
  have hsum_gt : ∑ _i ∈ s, |Optimization.svmScore w b (s.centroid ℝ xU)| <
      ∑ i ∈ s, |Optimization.svmScore w b (xU i)| :=
    Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ hlt i hi
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_gt
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hmul : (s.card : ℝ) * |Optimization.svmScore w b (s.centroid ℝ xU)| <
      (s.card : ℝ) * |Optimization.svmScore w b (s.centroid ℝ xU)| := by
    calc (s.card : ℝ) * |Optimization.svmScore w b (s.centroid ℝ xU)|
        < ∑ i ∈ s, |Optimization.svmScore w b (xU i)| := hsum_gt
      _ = (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, |Optimization.svmScore w b (xU i)|) := by
          field_simp [hcard_pos.ne']
      _ = (s.card : ℝ) * |Optimization.svmScore w b (s.centroid ℝ xU)| := by
          rw [← habs]
  linarith

/-- **Theorem 4**: At a terminating state of Algorithm 1 (a nonempty cluster
partition `P` where `(w, b, ξ, η, z)` solves `(P4)` and `(w, b)` cuts no cluster in `P`), defining
`z̃_i := z_j` for `i ∈ C_j` produces a feasible point of Problem `(P3)` for
`M = 2 √(2 f̄) max_{i ∈ [1, N]} ‖x^i‖ + 1`, and consequently `f̄` is an upper bound on the optimal
objective value of Problem `(P3)` (both at `M` and, whenever `τ ≤ m`, at every `M' ≥ validBigM`).
-/
theorem theorem4_rcm_feasible_upper_bound [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {P : Finset (Finset ιU)}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ P id)
    (hne : ∀ s ∈ P, s.Nonempty) {M_P4 : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : Finset ιU → ℝ}
    (hopt : IsClusteredCS3VMOptimal xL yL P (fun s ↦ s.centroid ℝ xU) (fun s ↦ (s.card : ℝ))
      C₁ C₂ τ M_P4 w b ξ η z)
    (hnocut : ∀ s ∈ P, ¬ HyperplaneCutsCluster xU w b s) :
    let fBar := cs3vmObj C₁ C₂ w ξ η
    let M := bigMBound xL xU fBar
    let zTilde : ιU → ℝ := fun i ↦ z (clusterOf P hpart i)
    IsCS3VMFeasible xL yL xU τ M w b ξ η zTilde ∧
    (∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M w' b' ξ' η' z' →
      cs3vmObj C₁ C₂ w' ξ' η' ≤ fBar) ∧
    (τ ≤ Fintype.card ιU → ∀ {M' : ℝ}, validBigM xL yL xU C₁ C₂ τ ≤ M' →
      ∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M' w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w' ξ' η' ≤ fBar) := by
  intro fBar M zTilde
  have hc_norm : ∀ s ∈ P, ‖s.centroid ℝ xU‖ ≤ dataMaxNorm xL xU := fun s hs ↦
    norm_centroid_le_dataMaxNorm xL xU (hne s hs)
  have hopt' := hopt
  rw [isClusteredCS3VMOptimal_iff] at hopt'
  have hfeas := hopt'.1
  rw [isClusteredCS3VMFeasible_iff] at hfeas
  have hw : ‖w‖ ≤ Real.sqrt (2 * fBar) :=
    norm_le_sqrt_of_cs3vmObj_le hC₁.le hC₂.le (fun i ↦ (hfeas.1 i).1) hfeas.2.2.2.2.1 le_rfl
  have hb : |b| ≤ ‖w‖ * dataMaxNorm xL xU + 1 :=
    abs_bias_le_of_clustered_optimal (xU := xU) hc_norm hC₁ hy hpos hneg hopt
  have hscore_abs : ∀ i : ιU, |Optimization.svmScore w b (xU i)| ≤ M := fun i ↦ by
    rw [Optimization.svmScore_apply]
    change _ ≤ bigMBound xL xU fBar
    rw [bigMBound_def]
    have hcs : |⟪w, xU i⟫_ℝ| ≤ ‖w‖ * ‖xU i‖ := abs_real_inner_le_norm w (xU i)
    have hxi : ‖w‖ * ‖xU i‖ ≤ ‖w‖ * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_left (norm_right_le_dataMaxNorm xL xU i) (norm_nonneg w)
    have hmul : ‖w‖ * dataMaxNorm xL xU ≤ Real.sqrt (2 * fBar) * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_right hw (dataMaxNorm_nonneg xL xU)
    have htri := abs_add_le ⟪w, xU i⟫_ℝ b
    linarith
  have hsum_z : ∑ i : ιU, zTilde i = ∑ s ∈ P, (s.card : ℝ) * z s := by
    calc ∑ i : ιU, zTilde i
        = ∑ i ∈ (Finset.univ : Finset ιU), zTilde i := rfl
      _ = ∑ s ∈ P, ∑ i ∈ id s, zTilde i := hpart.sum_biUnion zTilde
      _ = ∑ s ∈ P, (s.card : ℝ) * z s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [id_eq]
          have hconst : ∀ i ∈ s, zTilde i = z s := fun i hi ↦ by
            simp only [zTilde]
            rw [(clusterOf_eq_iff hpart hs).mpr hi]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfeas_p3 : IsCS3VMFeasible xL yL xU τ M w b ξ η zTilde := by
    rw [isCS3VMFeasible_iff]
    refine ⟨hfeas.1, fun i ↦ ?_, fun i ↦ ?_, ?_, hfeas.2.2.2.2.1, fun i ↦ ?_⟩
    · have hs_mem := clusterOf_mem hpart i
      have hs_bin := hfeas.2.2.2.2.2 (clusterOf P hpart i) hs_mem.1
      have hsc := (abs_le.mp (hscore_abs i)).2
      rcases hs_bin with hz | hz
      · have hcent_le : Optimization.svmScore w b ((clusterOf P hpart i).centroid ℝ xU) ≤ 0 := by
          have hup := hfeas.2.1 _ hs_mem.1
          rwa [hz, zero_mul] at hup
        have hnp := score_nonpos_of_uncut_of_score_centroid_nonpos
          (hne _ hs_mem.1) w b (hnocut _ hs_mem.1) hcent_le i hs_mem.2
        simp only [zTilde, hz, zero_mul]
        exact hnp
      · simp only [zTilde, hz, one_mul]
        exact hsc
    · have hs_mem := clusterOf_mem hpart i
      have hs_bin := hfeas.2.2.2.2.2 (clusterOf P hpart i) hs_mem.1
      have hsc := (abs_le.mp (hscore_abs i)).1
      rcases hs_bin with hz | hz
      · simp only [zTilde, hz]
        linarith
      · have hcent_ge : 0 ≤ Optimization.svmScore w b ((clusterOf P hpart i).centroid ℝ xU) := by
          have hlo := hfeas.2.2.1 _ hs_mem.1
          rw [hz] at hlo
          linarith
        have hnn := score_nonneg_of_uncut_of_score_centroid_nonneg
          (hne _ hs_mem.1) w b (hnocut _ hs_mem.1) hcent_ge i hs_mem.2
        simp only [zTilde, hz]
        linarith
    · rw [hsum_z]
      exact hfeas.2.2.2.1
    · exact hfeas.2.2.2.2.2 _ (clusterOf_mem hpart i).1
  refine ⟨hfeas_p3, fun w' b' ξ' η' z' hopt_p3 ↦ ?_, fun hτ {M'} hMM' w' b' ξ' η' z' hopt' ↦ ?_⟩
  · rw [isCS3VMOptimal_iff] at hopt_p3
    exact hopt_p3.2 w b ξ η zTilde hfeas_p3
  · by_cases hle : M ≤ M'
    · rw [isCS3VMOptimal_iff] at hopt'
      exact hopt'.2 w b ξ η zTilde (hfeas_p3.mono_bigM hle)
    · have hlt : M' < M := lt_of_not_ge hle
      have hlt_valid : validBigM xL yL xU C₁ C₂ τ < M := lt_of_le_of_lt hMM' hlt
      have hf_lt : 2 * C₁ * (negLabelCount yL : ℝ) +
          C₂ * ((Fintype.card ιU : ℝ) - (τ : ℝ)) < fBar := by
        by_contra hle_canon
        push Not at hle_canon
        have hm_le : M ≤ validBigM xL yL xU C₁ C₂ τ := by
          rw [validBigM_def, ← bigMBound_def]
          exact bigMBound_mono xL xU hle_canon
        linarith
      have hM'_ge1 : 1 ≤ M' := (one_le_validBigM xL yL xU C₁ C₂ τ).trans hMM'
      obtain ⟨hcanon_feas, hcanon_obj⟩ :=
        canonical_point_feasible_cs3vm (xL := xL) (xU := xU) hy hτ hM'_ge1 C₁ C₂
      rw [isCS3VMOptimal_iff] at hopt'
      exact (hopt'.2 _ _ _ _ _ hcanon_feas).trans (by linarith)

/-- Corollary connecting `RCMTrace` at a terminating step `T` (where no cluster in `tr.P T` is
cut by `(tr.w T, tr.b T)`) directly to Theorem 4. -/
theorem theorem4_of_rcmTrace [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {Mseq : ℕ → ℝ} {T : ℕ} (tr : RCMTrace xL yL xU C₁ C₂ τ Mseq T)
    (hnocut : ∀ s ∈ tr.P T, ¬ HyperplaneCutsCluster xU (tr.w T) (tr.b T) s) :
    let fBar := cs3vmObj C₁ C₂ (tr.w T) (tr.ξ T) (tr.η T)
    let M := bigMBound xL xU fBar
    let zTilde : ιU → ℝ := fun i ↦ tr.z T (clusterOf (tr.P T) (tr.part T le_rfl) i)
    IsCS3VMFeasible xL yL xU τ M (tr.w T) (tr.b T) (tr.ξ T) (tr.η T) zTilde ∧
    (∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M w' b' ξ' η' z' →
      cs3vmObj C₁ C₂ w' ξ' η' ≤ fBar) ∧
    (τ ≤ Fintype.card ιU → ∀ {M' : ℝ}, validBigM xL yL xU C₁ C₂ τ ≤ M' →
      ∀ w' b' ξ' η' z', IsCS3VMOptimal xL yL xU C₁ C₂ τ M' w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w' ξ' η' ≤ fBar) :=
  theorem4_rcm_feasible_upper_bound hC₁ hC₂ hy hpos hneg
    (tr.part T le_rfl) (tr.nonempty_clusters T le_rfl) (tr.optimal T le_rfl) hnocut

end RCMAlgorithm

end Papers.arxiv_2303_12532
