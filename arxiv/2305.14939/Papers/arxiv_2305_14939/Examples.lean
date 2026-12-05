module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianzhou Luo, Dingchuan Yang, Ke Wei,
   "Improved Complexity Analysis of the Sinkhorn and Greenkhorn Algorithms for Optimal
   Transport", arXiv:2305.14939, https://arxiv.org/abs/2305.14939. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14939.Defs
public import Papers.arxiv_2305_14939.KantorovichAndPinsker
public import Papers.arxiv_2305_14939.RoundingAndCostBounds
public import Papers.arxiv_2305_14939.DualTransformsAndEquicontinuity
public import Papers.arxiv_2305_14939.SinkhornComplexity
public import Papers.arxiv_2305_14939.GreenkhornComplexity
public import Papers.arxiv_2305_14939.SinkhornZeroMarginals
public import Papers.arxiv_2305_14939.GreenkhornZeroMarginals

/-!
# Concrete Witnesses, Tightness Examples, and Errata Counterexamples

This module provides concrete finite-dimensional optimal transport instances verifying the joint
non-vacuity of the main Sinkhorn and Greenkhorn complexity theorems, the sharpness of the discrete
equicontinuity oscillation bound (Remark 2.7), and concrete `2 × 2` counterexamples for each
mathematical slip documented in `README.md#formalization-notes`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_14939.sinkhorn_main_hypotheses_jointly_inhabited`,
  `Papers.arxiv_2305_14939.greenkhorn_main_hypotheses_jointly_inhabited`: non-degenerate `2 × 2`
  optimal transport instances satisfying every hypothesis of `sinkhorn_iteration_bound`,
  `sinkhorn_eps_complexity`, `greenkhorn_iteration_bound`, and `greenkhorn_eps_complexity`
  simultaneously.
* `Papers.arxiv_2305_14939.cTransform_oscillation_tight_witness`: concrete `2 × 2` witness
  demonstrating equality in the discrete equicontinuity oscillation bound (Remark 2.7).
* `Papers.arxiv_2305_14939.roundColScale_lit_counterexample`,
  `Papers.arxiv_2305_14939.sinkhorn_zero_cost_strict_lt_counterexample`,
  `Papers.arxiv_2305_14939.sinkhorn_ceil_gap_witness`,
  `Papers.arxiv_2305_14939.greenkhorn_positive_exp_counterexample`,
  `Papers.arxiv_2305_14939.greenkhorn_zero_cost_strict_lt_counterexample`: concrete `2 × 2`
  counterexamples documenting the four errata in `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

private lemma isPosProbVec_fin2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hsum : x + y = 1) :
    IsPosProbVec (![x, y] : Fin 2 → ℝ) := by
  rw [isPosProbVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hx
    · exact hy
  · simp [Fin.sum_univ_two, hsum]

private lemma linftyNormMat_fin2_eq {C : Matrix (Fin 2) (Fin 2) ℝ} {M : ℝ}
    (hub : ∀ i j, |C i j| ≤ M) (hlb : ∃ i j, |C i j| = M) :
    linftyNormMat C = M := by
  apply le_antisymm
  · rw [linftyNormMat_def, Finset.sup'_le_iff]
    intro p _
    exact hub p.1 p.2
  · obtain ⟨i, j, hij⟩ := hlb
    exact hij ▸ abs_le_linftyNormMat C i j

/-- Concrete non-degenerate `2 × 2` optimal transport instance demonstrating that all hypotheses
of `sinkhorn_iteration_bound` and `sinkhorn_eps_complexity` are jointly satisfiable. -/
theorem sinkhorn_main_hypotheses_jointly_inhabited :
    let a : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else 2
    let ε : ℝ := 1 / 2
    let γ : ℝ := ε / (4 * Real.log 2)
    let δ : ℝ := ε / (8 * linftyNormMat C)
    let u₀ : Fin 2 → ℝ := ![1, 1]
    let v₀ : Fin 2 → ℝ := ![1, 1]
    IsPosProbVec a ∧
      IsPosProbVec b ∧
      (∀ i j, 0 ≤ C i j) ∧
      0 < linftyNormMat C ∧
      (∃ Pstar, IsKantorovichOptimal C a b Pstar) ∧
      2 ≤ Fintype.card (Fin 2) ∧
      0 < ε ∧
      0 < γ ∧
      0 < δ ∧
      γ = ε / (4 * Real.log (Fintype.card (Fin 2))) ∧
      δ = ε / (8 * linftyNormMat C) ∧
      (∀ i, 0 < u₀ i) ∧
      (∀ j, 0 < v₀ j) := by
  intro a b C ε γ δ u₀ v₀
  have ha : IsPosProbVec a := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hb : IsPosProbVec b := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hC : ∀ i j, 0 ≤ C i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hCpos : 0 < linftyNormMat C := by
    have h2 : (2 : ℝ) ≤ linftyNormMat C := by
      simpa [C] using abs_le_linftyNormMat C 1 0
    linarith
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨ha, hb, hC, hCpos, exists_kantorovichOptimal ha.isProbVec hb.isProbVec C,
    by decide, hε, hγ, hδ, ?_, rfl, ?_, ?_⟩
  · dsimp [γ]
    norm_num
  · intro i
    fin_cases i <;> simp [u₀]
  · intro j
    fin_cases j <;> simp [v₀]

/-- Concrete non-degenerate `2 × 2` optimal transport instance demonstrating that all hypotheses
of `greenkhorn_iteration_bound` and `greenkhorn_eps_complexity` are jointly satisfiable. -/
theorem greenkhorn_main_hypotheses_jointly_inhabited :
    let a : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else 2
    let ε : ℝ := 1 / 2
    let γ : ℝ := ε / (6 * Real.log 2)
    let δ : ℝ := min 1 (ε / (8 * linftyNormMat C))
    IsPosProbVec a ∧
      IsPosProbVec b ∧
      (∀ i j, 0 ≤ C i j) ∧
      0 < linftyNormMat C ∧
      (∃ Pstar, IsKantorovichOptimal C a b Pstar) ∧
      2 ≤ (2 : ℕ) ∧
      0 < ε ∧
      0 < γ ∧
      0 < δ ∧
      γ = ε / (6 * Real.log 2) ∧
      δ = min 1 (ε / (8 * linftyNormMat C)) := by
  intro a b C ε γ δ
  have ha : IsPosProbVec a := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hb : IsPosProbVec b := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hC : ∀ i j, 0 ≤ C i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hCpos : 0 < linftyNormMat C := by
    have h2 : (2 : ℝ) ≤ linftyNormMat C := by
      simpa [C] using abs_le_linftyNormMat C 1 0
    linarith
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min zero_lt_one (div_pos hε (by positivity))
  exact ⟨ha, hb, hC, hCpos, exists_kantorovichOptimal ha.isProbVec hb.isProbVec C,
    le_rfl, hε, hγ, hδ, rfl, rfl⟩

/-- Concrete `2 × 2` tightness witness for the discrete equicontinuity oscillation bound
(Remark 2.7): with `f = ![0, 0]`, `b = ![1/2, 1/2]`, `γ = 1`, and `C` having column `0` identically
`1` and column `1` identically `0`, the `(C, γ)`-transform achieves oscillation equal to
`‖C‖_∞ = 1`. -/
theorem cTransform_oscillation_tight_witness :
    let f : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let γ : ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun _ j : Fin 2 ↦ if j = 0 then 1 else 0
    IsPosProbVec b ∧
      (∀ i j, 0 ≤ C i j) ∧
      cTransform C b γ f 0 - γ * Real.log (b 0) =
        (cTransform C b γ f 1 - γ * Real.log (b 1)) + 1 ∧
      linftyNormMat C = 1 := by
  intro f b γ C
  have hb : IsPosProbVec b := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hC : ∀ i j, 0 ≤ C i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hf_eq : f = fun _ : Fin 2 ↦ (0 : ℝ) := by
    ext i
    fin_cases i <;> rfl
  have htight :=
    cTransform_oscillation_tight C b (γ := γ) (by dsimp [γ]; norm_num) (M := 1) (j := 0) (j' := 1)
      (fun i ↦ by fin_cases i <;> simp [C]) (fun i ↦ by fin_cases i <;> simp [C])
  rw [← hf_eq] at htight
  refine ⟨hb, hC, htight, ?_⟩
  refine linftyNormMat_fin2_eq (fun i j ↦ ?_) ⟨0, 0, by simp [C]⟩
  fin_cases i <;> fin_cases j <;> simp [C]

/-- Concrete `2 × 2` witness for Erratum 1 (`Algorithm 2`): Algorithm 2 prints the
column-scaling condition as `(P^T 1)_j > b_j` instead of `(P'^T 1)_j > b_j` (where `P'` is the
row-scaled matrix from Step 1, as in Appendix A). For `P = !![2, 2; 0, 0]` and `a = b = ![1, 1]`,
`(P^T 1)_0 = 2 > 1 = b_0` holds whereas `(P'^T 1)_0 = 1/2 ≤ 1 = b_0`, and `roundMatrix P a b`
is a valid transport plan with `roundColScale P' b 0 = 1`. -/
theorem roundColScale_lit_counterexample :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![1, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ : Fin 2 ↦ if i = 0 then 2 else 0
    colSums P 0 > b 0 ∧
      colSums (roundStepOne P a) 0 = 1 / 2 ∧
      roundColScale (roundStepOne P a) b 0 = 1 ∧
      IsTransportPlan a b (roundMatrix P a b) := by
  intro a b P
  have hcolP : colSums P 0 = 2 := by
    simp [colSums_apply, P]
  have hrowP0 : rowSums P 0 = 4 := by
    simp [rowSums_apply, P]
    norm_num
  have hrowP1 : rowSums P 1 = 0 := by
    simp [rowSums_apply, P]
  have hcolP' : colSums (roundStepOne P a) 0 = 1 / 2 := by
    simp only [colSums_apply, Fin.sum_univ_two, roundStepOne_apply, roundRowScale_def,
      hrowP0, hrowP1]
    simp only [a, P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hscale0 : roundColScale (roundStepOne P a) b 0 = 1 := by
    rw [roundColScale_def, hcolP']
    simp [b]
    norm_num
  have hplan := roundMatrix_isTransportPlan
    (a := a) (b := b) (P := P)
    (fun i ↦ by fin_cases i <;> simp [a])
    (fun j ↦ by fin_cases j <;> simp [b])
    (by simp [Fin.sum_univ_two, a, b])
    (fun i j ↦ by fin_cases i <;> simp [P])
  refine ⟨?_, hcolP', hscale0, hplan⟩
  rw [hcolP]
  simp [b]

/-- Concrete `2 × 2` zero-cost counterexample to the strict `< ⌈4 ‖C‖_∞ / (γ δ)⌉ + 2` iteration
bound in Theorem 2.12 (`\label{Sink_theorem}`, Erratum 2a): with `C = 0`, `a = b = ![1/2, 1/2]`,
`γ = 1`, `δ = 1/4`, `u₀ = ![1, 1]`, and `v₀ = ![1, 3]`, we have `⌈4 ‖C‖_∞ / (γ δ)⌉ + 2 = 2`,
while the `ℓ₁` marginal errors at `k = 0` and `k = 1` are `14 > δ` and `1/2 > δ` respectively,
and `0 ≤ δ` is first attained at `k = 2`. -/
theorem sinkhorn_zero_cost_strict_lt_counterexample :
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 0
    let γ : ℝ := 1
    let δ : ℝ := 1 / 4
    let u₀ : Fin 2 → ℝ := ![1, 1]
    let v₀ : Fin 2 → ℝ := ![1, 3]
    IsPosProbVec a ∧
      IsPosProbVec b ∧
      (∀ i j, 0 ≤ C i j) ∧
      0 < γ ∧
      0 < δ ∧
      (∀ i, 0 < u₀ i) ∧
      (∀ j, 0 < v₀ j) ∧
      Nat.ceil (4 * linftyNormMat C / (γ * δ)) + 2 = 2 ∧
      marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ 0) a b = 14 ∧
      marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ 1) a b = 1 / 2 ∧
      (∀ k < 2, ¬(marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b ≤ δ)) ∧
      marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ 2) a b = 0 ∧
      marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ 2) a b ≤ δ := by
  intro a b C γ δ u₀ v₀
  have ha : IsPosProbVec a := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hb : IsPosProbVec b := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hC : ∀ i j, 0 ≤ C i j := fun _ _ ↦ le_rfl
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  have hδ : 0 < δ := by dsimp [δ]; norm_num
  have hu₀ : ∀ i, 0 < u₀ i := fun i ↦ by fin_cases i <;> simp [u₀]
  have hv₀ : ∀ j, 0 < v₀ j := fun j ↦ by fin_cases j <;> simp [v₀]
  have hCnorm : linftyNormMat C = 0 :=
    linftyNormMat_fin2_eq (fun _ _ ↦ by simp [C]) ⟨0, 0, by simp [C]⟩
  have hceil : Nat.ceil (4 * linftyNormMat C / (γ * δ)) + 2 = 2 := by
    rw [hCnorm]
    simp
  let K := gibbsKernel C γ
  have hK : ∀ i j : Fin 2, K i j = 1 := fun i j ↦ by simp [K, C, γ]
  have huv0 : sinkhornUV K a b u₀ v₀ 0 = (u₀, v₀) := sinkhornUV_zero K a b u₀ v₀
  have huv1 : sinkhornUV K a b u₀ v₀ 1 = (![1 / 8, 1 / 8], ![1, 3]) := by
    rw [sinkhornUV_succ_even K a b u₀ v₀ Even.zero, huv0]
    ext i
    · fin_cases i <;>
        simp [Matrix.sinkhornUpdate_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hK, a, v₀] <;>
        norm_num
    · fin_cases i <;> simp [v₀]
  have hodd1 : ¬Even (1 : ℕ) := by decide
  have huv2 : sinkhornUV K a b u₀ v₀ 2 = (![1 / 8, 1 / 8], ![2, 2]) := by
    rw [sinkhornUV_succ_odd K a b u₀ v₀ hodd1, huv1]
    ext j
    · fin_cases j <;> simp
    · fin_cases j <;>
        simp [Matrix.sinkhornUpdate_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hK, b] <;>
        norm_num
  have herr0 : marginalError (sinkhornPlanAt K a b u₀ v₀ 0) a b = 14 := by
    rw [marginalError_def, l1NormVec_def, l1NormVec_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rowSums_apply, colSums_apply, sinkhornPlanAt_apply, Fin.sum_univ_two, huv0, hK]
    simp only [a, b, u₀, v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have herr1 : marginalError (sinkhornPlanAt K a b u₀ v₀ 1) a b = 1 / 2 := by
    rw [marginalError_def, l1NormVec_def, l1NormVec_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rowSums_apply, colSums_apply, sinkhornPlanAt_apply, Fin.sum_univ_two, huv1, hK]
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have herr2 : marginalError (sinkhornPlanAt K a b u₀ v₀ 2) a b = 0 := by
    rw [marginalError_def, l1NormVec_def, l1NormVec_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rowSums_apply, colSums_apply, sinkhornPlanAt_apply, Fin.sum_univ_two, huv2, hK]
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hlt2 : ∀ k < 2, ¬(marginalError (sinkhornPlanAt K a b u₀ v₀ k) a b ≤ δ) := by
    intro k hk
    interval_cases k
    · dsimp [δ]
      linarith [herr0]
    · dsimp [δ]
      linarith [herr1]
  have hle2 : marginalError (sinkhornPlanAt K a b u₀ v₀ 2) a b ≤ δ := by
    dsimp [δ]
    linarith [herr2]
  exact ⟨ha, hb, hC, hγ, hδ, hu₀, hv₀, hceil, herr0, herr1, hlt2, herr2, hle2⟩

/-- Concrete witness for Erratum 2b (proof of Theorem 2.12): the inequality
`2 + 2 ⌈2 x⌉ ≤ ⌈4 x⌉ + 2` used in the paper's proof fails at `x = 11 / 40` (realized by
`‖C‖_∞ = 11 / 40`, `γ = 1`, `δ = 1`), where `2 + 2 ⌈2 x⌉ = 4` while `⌈4 x⌉ + 2 = 4`, and at
`x = 11 / 20`, where `2 + 2 ⌈2 x⌉ = 6 > 5 = ⌈4 x⌉ + 2`. -/
theorem sinkhorn_ceil_gap_witness :
    let x : ℝ := 11 / 20
    2 + 2 * Nat.ceil (2 * x) = 6 ∧
      Nat.ceil (4 * x) + 2 = 5 ∧
      Nat.ceil (4 * x) + 2 < 2 + 2 * Nat.ceil (2 * x) := by
  intro x
  have h1 : Nat.ceil (2 * x) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    dsimp [x]
    constructor <;> norm_num
  have h2 : Nat.ceil (4 * x) = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    dsimp [x]
    constructor <;> norm_num
  omega

/-- Concrete `2 × 2` witness for Erratum 3 (`Lemma 3.1`): Lemma 3.1 states
`K = exp(+C / γ)` instead of `K = exp(-C / γ)`. For `a = b = ![1/2, 1/2]`, `γ = 1`, and
`C = !![0, 10; 10, 0]`, the positive-exponent matrix `K_+ = exp(+C / γ)` yields
`diag(a) K_+ diag(b)` with row sums `(1 + exp 10) / 4 > 250`, whereas the true Gibbs kernel
`gibbsKernel C γ` has entries `1` and `exp(-10) < 1`. -/
theorem greenkhorn_positive_exp_counterexample :
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let γ : ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 10
    let K_pos : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ Real.exp (C i j / γ)
    250 < rowSums (diagScalingMat K_pos a b) 0 ∧
      gibbsKernel C γ 0 1 < 1 := by
  intro a b γ C K_pos
  have hexp10 : (1024 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h10]
    calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  have hrow : rowSums (diagScalingMat K_pos a b) 0 = (1 + Real.exp 10) / 4 := by
    simp only [rowSums_apply, Fin.sum_univ_two, diagScalingMat_apply, K_pos, C, γ, a, b,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hgibbs : gibbsKernel C γ 0 1 < 1 := by
    simp only [gibbsKernel_apply, C, γ, Matrix.of_apply]
    norm_num
  refine ⟨?_, hgibbs⟩
  rw [hrow]
  linarith

/-- Concrete `2 × 2` zero-cost counterexample to the strict `<` bound in Theorem 3.8
(`\label{G_iternumber}`, Erratum 4): when `C = 0`, the bound
`2 ⌈56 n ‖C‖_∞ / (γ δ)⌉ + 2 ⌈4 n ‖C‖_∞ / γ⌉` evaluates to `0`, so no natural number `k`
satisfies `k < 0`, while `k = 0` already attains `marginalError = 0 ≤ δ`. -/
theorem greenkhorn_zero_cost_strict_lt_counterexample :
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 0
    let γ : ℝ := 1
    let δ : ℝ := 1 / 4
    let iterBound :=
      2 * Nat.ceil (56 * (2 : ℝ) * linftyNormMat C / (γ * δ)) +
        2 * Nat.ceil (4 * (2 : ℝ) * linftyNormMat C / γ)
    IsPosProbVec a ∧
      IsPosProbVec b ∧
      (∀ i j, 0 ≤ C i j) ∧
      0 < γ ∧
      0 < δ ∧
      iterBound = 0 ∧
      ¬(∃ k < iterBound, marginalError (greenkhornPlanAt (gibbsKernel C γ) a b k) a b ≤ δ) ∧
      marginalError (greenkhornPlanAt (gibbsKernel C γ) a b 0) a b = 0 := by
  intro a b C γ δ iterBound
  have ha : IsPosProbVec a := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hb : IsPosProbVec b := isPosProbVec_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hC : ∀ i j, 0 ≤ C i j := fun _ _ ↦ le_rfl
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  have hδ : 0 < δ := by dsimp [δ]; norm_num
  have hCnorm : linftyNormMat C = 0 :=
    linftyNormMat_fin2_eq (fun _ _ ↦ by simp [C]) ⟨0, 0, by simp [C]⟩
  have hbound : iterBound = 0 := by
    dsimp [iterBound]
    rw [hCnorm]
    simp
  have herr0 : marginalError (greenkhornPlanAt (gibbsKernel C γ) a b 0) a b = 0 := by
    rw [marginalError_def, l1NormVec_def, l1NormVec_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rowSums_apply, colSums_apply, greenkhornPlanAt_apply, Fin.sum_univ_two,
      greenkhornUV_zero, gibbsKernel_apply]
    simp only [a, b, C, γ, Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨ha, hb, hC, hγ, hδ, hbound, ?_, herr0⟩
  intro ⟨k, hk, _⟩
  omega

end Papers.arxiv_2305_14939
