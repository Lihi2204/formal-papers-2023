/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Deepak Gouda, Hassan Naveed, Salil Kamath, "Parameter-free version of Adaptive Gradient Methods
for Strongly-Convex Functions", arXiv:2306.06613 (v1), https://arxiv.org/abs/2306.06613. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_06613.MatrixBounds

/-!
# SC-AdaGrad Expert Regret Analysis

Formalizes Section 5.3 (Lemmas 4 and 5) of Gouda, Naveed, and Kamath (`arXiv:2306.06613v1`) in
`namespace Papers.«arxiv-2306.06613»`, proving the one-step preconditioned projection inequality,
the data-dependent and uniform SC-AdaGrad expert surrogate regret bounds, and a grid-faithful
counterexample to the unscaled strong-convexity step:

1. **One-step preconditioned projection bound (Lemma 4)**:
   `Papers.«arxiv-2306.06613».expert_prelim_step` and
   `Papers.«arxiv-2306.06613».expert_prelim_rollout`.
2. **SC-AdaGrad expert regret bound (Lemma 5)**:
   `Papers.«arxiv-2306.06613».expert_regret_bound`, the coordinatewise logarithmic gradient bound
   `Papers.«arxiv-2306.06613».sum_log_roundSurrogateGrad_le`, and the grid-independent bound
   `Papers.«arxiv-2306.06613».expert_regret_uniform_bound`.
3. **Counterexample to the omitted `1 / 2` strong-convexity factor**:
   `Papers.«arxiv-2306.06613».not_expert_regret_step_without_half`.

## Source correspondence

- `expert_regret.tex` (Lemma 4): `Papers.«arxiv-2306.06613».expert_prelim_step`,
  `Papers.«arxiv-2306.06613».expert_prelim_rollout`.
- `expert_regret.tex` (Lemma 5): `Papers.«arxiv-2306.06613».expert_regret_bound`,
  `Papers.«arxiv-2306.06613».sum_log_roundSurrogateGrad_le`,
  `Papers.«arxiv-2306.06613».expert_regret_uniform_bound`,
  `Papers.«arxiv-2306.06613».not_expert_regret_step_without_half`.
-/

public section

namespace Papers.arxiv_2306_06613

open Filter Matrix PaperLib Set
open scoped InnerProductSpace MatrixOrder Topology

/-! ### Lemma 4: One-step preconditioned projection inequality -/

section Lemma4

/-- **Lemma 4 (One-step weighted projection inequality)**: for a nonempty closed convex set `C`,
`δ > 0`, `α > 0`, nonnegative diagonal accumulator `vNext`, `xPrev : EuclideanSpace ℝ (Fin d)`,
`xStar ∈ C`, and gradient `gVec`, setting `A = expertMatrix δ vNext` and
`xNext = weightedProj C A (xPrev - α • A⁻¹ gVec)` gives
`⟪xPrev - xStar, gVec⟫_ℝ ≤ (‖xPrev - xStar‖_A^2 - ‖xNext - xStar‖_A^2) / (2 * α) +
  (α / 2) * ⟪gVec, A⁻¹ gVec⟫_ℝ`. -/
theorem expert_prelim_step {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) {vNext : Fin d → ℝ} (hv : ∀ j, 0 ≤ vNext j)
    (xPrev : EuclideanSpace ℝ (Fin d)) {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ C)
    (gVec : EuclideanSpace ℝ (Fin d)) :
    let A := expertMatrix δ vNext
    let xNext := Optimization.weightedProj C A (xPrev - α • (A⁻¹).toEuclideanLin gVec)
    ⟪xPrev - xStar, gVec⟫_ℝ ≤
      (Optimization.weightedNormSq A (xPrev - xStar) -
          Optimization.weightedNormSq A (xNext - xStar)) / (2 * α) +
        (α / 2) * ⟪gVec, (A⁻¹).toEuclideanLin gVec⟫_ℝ := by
  intro A xNext
  have hA : A.PosDef := posDef_expertMatrix hδ hv
  exact Optimization.weightedProj_preconditioned_grad_step_ineq
    hC_ne hC_closed hC_conv hA hα hxStar gVec

/-- Rollout specialization of Lemma 4 along `metaExpertRollout`. -/
theorem expert_prelim_rollout {d N : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (G : ℝ) {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ C) :
    let st := metaExpertRollout C G δ α η π₀ g
    let A := expertMatrix δ ((st (t + 1)).expertV e)
    let gVec := roundSurrogateGrad C G δ α η π₀ g t e
    ⟪(st t).expertX e - xStar, gVec⟫_ℝ ≤
      (Optimization.weightedNormSq A ((st t).expertX e - xStar) -
          Optimization.weightedNormSq A ((st (t + 1)).expertX e - xStar)) / (2 * α) +
        (α / 2) * ⟪gVec, (A⁻¹).toEuclideanLin gVec⟫_ℝ := by
  intro st A gVec
  have hxNext :
      (st (t + 1)).expertX e =
        Optimization.weightedProj C A ((st t).expertX e - α • (A⁻¹).toEuclideanLin gVec) :=
    metaExpertRollout_succ_expertX C G δ α η π₀ g t e
  rw [hxNext]
  exact expert_prelim_step ⟨0, h0⟩ hC_closed hC_conv hδ hα
    (metaExpertRollout_expertV_nonneg C G δ α η π₀ g (t + 1) e) ((st t).expertX e) hxStar gVec

end Lemma4

/-! ### Lemma 5: SC-AdaGrad expert regret bound -/

section Lemma5

private theorem weightedNormSq_diagonal_const {d : ℕ} (μ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Optimization.weightedNormSq (Matrix.diagonal fun _ : Fin d ↦ μ) y = μ * ‖y‖ ^ 2 := by
  rw [Optimization.weightedNormSq_diagonal, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private theorem weightedNormSq_sub_sub_le {d : ℕ} {B₁ B₂ B₃ : Matrix (Fin d) (Fin d) ℝ}
    (hle : B₁ - B₂ - B₃ ≤ 0) (y : EuclideanSpace ℝ (Fin d)) :
    Optimization.weightedNormSq B₁ y - Optimization.weightedNormSq B₂ y -
      Optimization.weightedNormSq B₃ y ≤ 0 := by
  have h := Optimization.weightedNormSq_le_of_le hle y
  rw [Optimization.weightedNormSq_sub_matrix, Optimization.weightedNormSq_sub_matrix,
    Optimization.weightedNormSq_zero_matrix] at h
  exact h

private theorem weightedNormSq_sub_le_mul_norm_sq {d : ℕ} {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ}
    {δ : ℝ} (hle : B₁ - B₂ ≤ δ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (y : EuclideanSpace ℝ (Fin d)) :
    Optimization.weightedNormSq B₁ y - Optimization.weightedNormSq B₂ y ≤ δ * ‖y‖ ^ 2 := by
  have h := Optimization.weightedNormSq_le_of_le hle y
  rw [Optimization.weightedNormSq_sub_matrix, Optimization.weightedNormSq_smul_matrix,
    Optimization.weightedNormSq_one] at h
  exact h

private theorem sum_range_succ_telescope_le {W P Nxt : ℕ → ℝ} (K : ℕ)
    (hstep : ∀ m < K, W (m + 1) - Nxt m - P (m + 1) ≤ 0) :
    ∑ t ∈ Finset.range (K + 1), (W t - P t - Nxt t) ≤ W 0 - P 0 - Nxt K := by
  induction K with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm_le : ∑ t ∈ Finset.range (m + 1), (W t - P t - Nxt t) ≤ W 0 - P 0 - Nxt m :=
      ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    have hsm := hstep m (Nat.lt_succ_self m)
    linarith

/-- **Lemma 5 (Data-dependent SC-AdaGrad expert regret bound)**: for `1 ≤ T`, `0 < G`, `0 < D`,
`0 < δ`, `49 / 50 ≤ α`, convex closed `C` with `0 ∈ C` and diameter bound `D`, along
`metaExpertRollout` with dyadic grid `η e = expertEta G D e` and prior weights
`π₀ e = priorWeight (numExpertsGap T) e`, every expert `e` and comparator `xStar ∈ C` satisfy
`∑ t < T, (s_t^{η_e}(x_t^{η_e}) - s_t^{η_e}(xStar)) ≤
  (D ^ 2 * d * δ) / (2 * α) + (α / 2) * ∑ j, Real.log (((∑ t < T, ∇s_{t,j}^2) + δ) / δ)`. -/
theorem expert_regret_bound {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {G D δ α : ℝ} (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hα : 49 / 50 ≤ α)
    (hC_diam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T)
    (hg_bdd : ∀ t < T,
      ‖g t (metaAction (fun i : Fin (numExpertsGap T + 1) ↦ expertEta G D i)
        (metaExpertRollout C G δ α (fun i ↦ expertEta G D i)
          (fun i ↦ priorWeight (numExpertsGap T) i.1) g t))‖ ≤ G)
    (e : Fin (numExpertsGap T + 1)) {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ C) :
    let k := numExpertsGap T
    let η : Fin (k + 1) → ℝ := fun i ↦ expertEta G D i
    let π₀ : Fin (k + 1) → ℝ := fun i ↦ priorWeight k i.1
    let st := metaExpertRollout C G δ α η π₀ g
    ∑ t ∈ Finset.range T,
        (roundSurrogateLoss C G δ α η π₀ g t e -
          surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) ≤
      (D ^ 2 * (d : ℝ) * δ) / (2 * α) +
        (α / 2) *
          ∑ j : Fin d,
            Real.log
              (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ) := by
  intro k η π₀ st
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα
  have h2α_pos : 0 < 2 * α := by positivity
  have hη_pos : ∀ i, 0 < η i := fun i ↦ expertEta_pos hG hD i
  have hπ₀_pos : ∀ i, 0 < π₀ i := fun i ↦ priorWeight_pos k i.1
  have hmem : ∀ t,
      (∀ i, (st t).expertX i ∈ C) ∧
        (∀ i, 0 < (st t).metaWeight i) ∧
        metaAction η (st t) ∈ C :=
    fun t ↦ metaExpertRollout_mem h0 hC_closed hC_conv G hδ α hη_pos hπ₀_pos g t
  let μ : ℝ := 2 * (η e) ^ 2 * G ^ 2
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun _ : Fin d ↦ μ
  let A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ expertMatrix δ ((st (t + 1)).expertV e)
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (st t).expertX e - xStar
  let gSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ roundSurrogateGrad C G δ α η π₀ g t e
  have hstep_ineq : ∀ t < T,
      roundSurrogateLoss C G δ α η π₀ g t e -
          surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar ≤
        (Optimization.weightedNormSq (A t) (y t) -
            α * Optimization.weightedNormSq M (y t) -
            Optimization.weightedNormSq (A t) (y (t + 1))) / (2 * α) +
          (α / 2) * ⟪gSeq t, ((A t)⁻¹).toEuclideanLin (gSeq t)⟫_ℝ := by
    intro t _
    have htaylor := surrogateLoss_taylor_eq (η e) G (metaAction η (st t))
      (g t (metaAction η (st t))) xStar ((st t).expertX e)
    have hgrad_eq :
        surrogateGrad (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
          ((st t).expertX e) = gSeq t :=
      (roundSurrogateGrad_def C G δ α η π₀ g t e).symm
    have hloss_eq :
        surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
          ((st t).expertX e) = roundSurrogateLoss C G δ α η π₀ g t e :=
      (roundSurrogateLoss_def C G δ α η π₀ g t e).symm
    rw [hloss_eq, hgrad_eq] at htaylor
    have hneg_diff : xStar - (st t).expertX e = -y t := by
      dsimp only [y]
      abel
    have hquad_eq :
        (2 * (η e) ^ 2 * G ^ 2) / 2 * ‖xStar - (st t).expertX e‖ ^ 2 =
          (α * Optimization.weightedNormSq M (y t)) / (2 * α) := by
      rw [hneg_diff, norm_neg, weightedNormSq_diagonal_const μ (y t)]
      dsimp only [μ]
      field_simp [hα_pos.ne']
    have hsc_step :
        roundSurrogateLoss C G δ α η π₀ g t e -
            surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar =
          ⟪y t, gSeq t⟫_ℝ - (α * Optimization.weightedNormSq M (y t)) / (2 * α) := by
      rw [htaylor, hquad_eq, hneg_diff, inner_neg_right, real_inner_comm (gSeq t) (y t)]
      ring
    have hproj := expert_prelim_rollout h0 hC_closed hC_conv G hδ hα_pos η π₀ g t e hxStar
    change ⟪y t, gSeq t⟫_ℝ ≤
      (Optimization.weightedNormSq (A t) (y t) -
          Optimization.weightedNormSq (A t) (y (t + 1))) / (2 * α) +
        (α / 2) * ⟪gSeq t, ((A t)⁻¹).toEuclideanLin (gSeq t)⟫_ℝ at hproj
    have hdiv_sub :
        (Optimization.weightedNormSq (A t) (y t) -
            Optimization.weightedNormSq (A t) (y (t + 1))) / (2 * α) -
          (α * Optimization.weightedNormSq M (y t)) / (2 * α) =
        (Optimization.weightedNormSq (A t) (y t) -
            α * Optimization.weightedNormSq M (y t) -
            Optimization.weightedNormSq (A t) (y (t + 1))) / (2 * α) := by
      ring
    linarith
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, T = K + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  have hsum_split :
      ∑ t ∈ Finset.range (K + 1),
          (roundSurrogateLoss C G δ α η π₀ g t e -
            surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) ≤
        (∑ t ∈ Finset.range (K + 1),
            (Optimization.weightedNormSq (A t) (y t) -
              α * Optimization.weightedNormSq M (y t) -
              Optimization.weightedNormSq (A t) (y (t + 1)))) / (2 * α) +
          (α / 2) * ∑ t ∈ Finset.range (K + 1),
            ⟪gSeq t, ((A t)⁻¹).toEuclideanLin (gSeq t)⟫_ℝ := by
    have hsum1 :
        ∑ t ∈ Finset.range (K + 1),
            (roundSurrogateLoss C G δ α η π₀ g t e -
              surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) ≤
          ∑ t ∈ Finset.range (K + 1),
            ((Optimization.weightedNormSq (A t) (y t) -
                α * Optimization.weightedNormSq M (y t) -
                Optimization.weightedNormSq (A t) (y (t + 1))) / (2 * α) +
              (α / 2) * ⟪gSeq t, ((A t)⁻¹).toEuclideanLin (gSeq t)⟫_ℝ) :=
      Finset.sum_le_sum fun t ht ↦ hstep_ineq t (Finset.mem_range.mp ht)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum1
    exact hsum1
  have htel :
      ∑ t ∈ Finset.range (K + 1),
          (Optimization.weightedNormSq (A t) (y t) -
            α * Optimization.weightedNormSq M (y t) -
            Optimization.weightedNormSq (A t) (y (t + 1))) ≤
        Optimization.weightedNormSq (A 0) (y 0) - α * Optimization.weightedNormSq M (y 0) := by
    have hinc : ∀ m < K,
        Optimization.weightedNormSq (A (m + 1)) (y (m + 1)) -
          Optimization.weightedNormSq (A m) (y (m + 1)) -
          α * Optimization.weightedNormSq M (y (m + 1)) ≤ 0 := by
      intro m hm
      have hm1_lt : m + 1 < K + 1 := Nat.succ_lt_succ hm
      have hdiam := hC_diam ((st (m + 1)).expertX e) ((hmem (m + 1)).1 e)
        (metaAction η (st (m + 1))) (hmem (m + 1)).2.2
      have hmat := rollout_expertMatrix_increment_le C hG hD hα π₀ g (m + 1) e hdiam
        (hg_bdd (m + 1) hm1_lt)
      have hwn := weightedNormSq_sub_sub_le hmat (y (m + 1))
      rw [Optimization.weightedNormSq_smul_matrix] at hwn
      exact hwn
    have hsum_le := sum_range_succ_telescope_le
      (W := fun t ↦ Optimization.weightedNormSq (A t) (y t))
      (P := fun t ↦ α * Optimization.weightedNormSq M (y t))
      (Nxt := fun t ↦ Optimization.weightedNormSq (A t) (y (t + 1)))
      K hinc
    have hAK_pos : (A K).PosDef :=
      posDef_expertMatrix hδ (metaExpertRollout_expertV_nonneg C G δ α η π₀ g (K + 1) e)
    have hNxtK : 0 ≤ Optimization.weightedNormSq (A K) (y (K + 1)) :=
      Optimization.weightedNormSq_nonneg hAK_pos.posSemidef (y (K + 1))
    linarith
  have hinit :
      Optimization.weightedNormSq (A 0) (y 0) - α * Optimization.weightedNormSq M (y 0) ≤
        D ^ 2 * (d : ℝ) * δ := by
    have hdiam0 := hC_diam ((st 0).expertX e) ((hmem 0).1 e)
      (metaAction η (st 0)) (hmem 0).2.2
    have hmat0 := rollout_expertMatrix_initial_le C hG hD hα π₀ g e hdiam0
      (hg_bdd 0 (Nat.zero_lt_succ K))
    have hwn0 := weightedNormSq_sub_le_mul_norm_sq hmat0 (y 0)
    rw [Optimization.weightedNormSq_smul_matrix] at hwn0
    have hy0_norm : ‖y 0‖ ≤ D := by
      dsimp only [y]
      exact hC_diam ((st 0).expertX e) ((hmem 0).1 e) xStar hxStar
    have hy0_sq : ‖y 0‖ ^ 2 ≤ D ^ 2 := by
      gcongr
    have hdim_bound : δ * ‖y 0‖ ^ 2 ≤ D ^ 2 * (d : ℝ) * δ := by
      cases d with
      | zero =>
        have hy0_zero : y 0 = 0 := Subsingleton.elim _ _
        simp [hy0_zero]
      | succ m =>
        have hd_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos m
        have h1 : δ * ‖y 0‖ ^ 2 ≤ δ * D ^ 2 :=
          mul_le_mul_of_nonneg_left hy0_sq hδ.le
        have h2 : δ * D ^ 2 = (D ^ 2 * δ) * 1 := by ring
        have h3 : (D ^ 2 * δ) * 1 ≤ (D ^ 2 * δ) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hd_ge (by positivity)
        have h4 : (D ^ 2 * δ) * ((m + 1 : ℕ) : ℝ) = D ^ 2 * ((m + 1 : ℕ) : ℝ) * δ := by ring
        linarith
    exact hwn0.trans hdim_bound
  have hfirst_div :
      (∑ t ∈ Finset.range (K + 1),
          (Optimization.weightedNormSq (A t) (y t) -
            α * Optimization.weightedNormSq M (y t) -
            Optimization.weightedNormSq (A t) (y (t + 1)))) / (2 * α) ≤
        (D ^ 2 * (d : ℝ) * δ) / (2 * α) :=
    div_le_div_of_nonneg_right (htel.trans hinit) h2α_pos.le
  have htrace :
      (α / 2) * ∑ t ∈ Finset.range (K + 1),
          ⟪gSeq t, ((A t)⁻¹).toEuclideanLin (gSeq t)⟫_ℝ ≤
        (α / 2) *
          ∑ j : Fin d,
            Real.log
              (((∑ t ∈ Finset.range (K + 1), gSeq t j ^ 2) + δ) / δ) :=
    mul_le_mul_of_nonneg_left (scadagrad_rollout_bound C G hδ α η π₀ g (K + 1) e) (by positivity)
  linarith

/-- **Coordinatewise logarithmic gradient-sum bound**: bounding each coordinate's cumulative
squared surrogate gradient `∑ t < T, ∇s_{t,j}^2` by `T * (49 / (625 * D ^ 2))` yields the
grid-independent `O(d log T)` upper bound used in `expert_regret_uniform_bound`. -/
theorem sum_log_roundSurrogateGrad_le {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {G D δ α : ℝ} (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hC_diam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_bdd : ∀ t < T,
      ‖g t (metaAction (fun i : Fin (numExpertsGap T + 1) ↦ expertEta G D i)
        (metaExpertRollout C G δ α (fun i ↦ expertEta G D i)
          (fun i ↦ priorWeight (numExpertsGap T) i.1) g t))‖ ≤ G)
    (e : Fin (numExpertsGap T + 1)) :
    let k := numExpertsGap T
    let η : Fin (k + 1) → ℝ := fun i ↦ expertEta G D i
    let π₀ : Fin (k + 1) → ℝ := fun i ↦ priorWeight k i.1
    ∑ j : Fin d,
        Real.log
          (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ) ≤
      (d : ℝ) * Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) := by
  intro k η π₀
  let st := metaExpertRollout C G δ α η π₀ g
  have hη_pos : ∀ i, 0 < η i := fun i ↦ expertEta_pos hG hD i
  have hπ₀_pos : ∀ i, 0 < π₀ i := fun i ↦ priorWeight_pos k i.1
  have hmem : ∀ t,
      (∀ i, (st t).expertX i ∈ C) ∧
        (∀ i, 0 < (st t).metaWeight i) ∧
        metaAction η (st t) ∈ C :=
    fun t ↦ metaExpertRollout_mem h0 hC_closed hC_conv G hδ α hη_pos hπ₀_pos g t
  have hcoord : ∀ j : Fin d,
      Real.log
          (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ) ≤
        Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) := by
    intro j
    have hterm_sq : ∀ t ∈ Finset.range T,
        roundSurrogateGrad C G δ α η π₀ g t e j ^ 2 ≤ 49 / (625 * D ^ 2) := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hdiam := hC_diam ((st t).expertX e) ((hmem t).1 e)
        (metaAction η (st t)) (hmem t).2.2
      have hsq := sq_apply_surrogateGrad_le (hη_pos e).le hG.le
        (expertEta_mul_le_one_fifth hG hD e) (hg_bdd t ht_lt) hdiam j
      have hη_top : η e ≤ 1 / (5 * G * D) := expertEta_le_top hG hD e
      have hηG_le : η e * G ≤ 1 / (5 * D) := by
        calc
          η e * G ≤ (1 / (5 * G * D)) * G := mul_le_mul_of_nonneg_right hη_top hG.le
          _ = 1 / (5 * D) := by field_simp [hG.ne', hD.ne']
      have hηG_sq : (η e) ^ 2 * G ^ 2 ≤ (1 / (5 * D)) ^ 2 := by
        have hnn : 0 ≤ η e * G := mul_nonneg (hη_pos e).le hG.le
        have hpow : (η e * G) ^ 2 ≤ (1 / (5 * D)) ^ 2 := by
          gcongr
        linarith
      have hmul49 : (49 / 25 : ℝ) * ((η e) ^ 2 * G ^ 2) ≤ (49 / 25 : ℝ) * (1 / (5 * D)) ^ 2 :=
        mul_le_mul_of_nonneg_left hηG_sq (by norm_num)
      have hconst : (49 / 25 : ℝ) * (1 / (5 * D)) ^ 2 = 49 / (625 * D ^ 2) := by ring
      rw [roundSurrogateGrad_def]
      linarith
    have hsum_sq :
        ∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2 ≤
          (T : ℝ) * (49 / (625 * D ^ 2)) := by
      have hle := Finset.sum_le_sum hterm_sq
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have harg_pos :
        0 < ((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ := by
      have hnn : 0 ≤ ∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2 :=
        Finset.sum_nonneg fun t _ ↦ sq_nonneg _
      positivity
    exact Real.log_le_log harg_pos (div_le_div_of_nonneg_right (by linarith) hδ.le)
  calc
    ∑ j : Fin d,
        Real.log
          (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ)
        ≤ ∑ _j : Fin d, Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) :=
      Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (d : ℝ) * Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- **Grid-independent logarithmic expert regret bound**: replacing each coordinate's cumulative
squared surrogate gradient `∑ t < T, ∇s_{t,j}^2` by `T * (49 / (625 * D ^ 2))` yields an
`O(d log T)` expert regret bound independent of the grid index `e`. -/
theorem expert_regret_uniform_bound {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {G D δ α : ℝ} (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hα : 49 / 50 ≤ α)
    (hC_diam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T)
    (hg_bdd : ∀ t < T,
      ‖g t (metaAction (fun i : Fin (numExpertsGap T + 1) ↦ expertEta G D i)
        (metaExpertRollout C G δ α (fun i ↦ expertEta G D i)
          (fun i ↦ priorWeight (numExpertsGap T) i.1) g t))‖ ≤ G)
    (e : Fin (numExpertsGap T + 1)) {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ C) :
    let k := numExpertsGap T
    let η : Fin (k + 1) → ℝ := fun i ↦ expertEta G D i
    let π₀ : Fin (k + 1) → ℝ := fun i ↦ priorWeight k i.1
    let st := metaExpertRollout C G δ α η π₀ g
    ∑ t ∈ Finset.range T,
        (roundSurrogateLoss C G δ α η π₀ g t e -
          surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) ≤
      (D ^ 2 * (d : ℝ) * δ) / (2 * α) +
        (α / 2) * (d : ℝ) * Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) := by
  intro k η π₀ st
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα
  have hbase := expert_regret_bound h0 hC_closed hC_conv hG hD hδ hα hC_diam g hT hg_bdd e hxStar
  have hlog_le := sum_log_roundSurrogateGrad_le h0 hC_closed hC_conv hG hD hδ hC_diam g hg_bdd e
  have hmul :
      (α / 2) *
          ∑ j : Fin d,
            Real.log
              (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ) ≤
        (α / 2) * (d : ℝ) * Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) := by
    have hm := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ α / 2)
    linarith
  linarith

/-- **Counterexample to the omitted `1 / 2` factor in Lemma 5's strong-convexity step**:
on `EuclideanSpace ℝ (Fin 1)` with grid-faithful parameters `G = 1`, `D = 1`,
`η = expertEta G D 0 = 1 / 5`, `μ = 2 * η ^ 2 * G ^ 2 = 2 / 25`, `x_t = 0`, `g_t = 0`,
`x_e = (1 / 2)`, and `xStar = 0`, we have `‖g_t‖ ≤ G`, `‖x_e - x_t‖ ≤ D`, and
`s_t^η(x_e) - s_t^η(xStar) = 1 / 100`, whereas
`⟪∇ s_t^η(x_e), x_e - xStar⟫ - ‖x_e - xStar‖_{diag(μ)}^2 = 1 / 50 - 1 / 50 = 0 < 1 / 100`
(while with the repaired `1 / 2` factor, `1 / 50 - (1 / 2) * (1 / 50) = 1 / 100 ≥ 1 / 100`). -/
theorem not_expert_regret_step_without_half :
    let G : ℝ := 1
    let D : ℝ := 1
    let η : ℝ := expertEta G D 0
    let μ : ℝ := 2 * η ^ 2 * G ^ 2
    let xMeta : EuclideanSpace ℝ (Fin 1) := 0
    let gt : EuclideanSpace ℝ (Fin 1) := 0
    let xExp : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    ‖gt‖ ≤ G ∧ ‖xExp - xMeta‖ ≤ D ∧
      ¬ (surrogateLoss η G xMeta gt xExp - surrogateLoss η G xMeta gt xStar ≤
          ⟪surrogateGrad η G xMeta gt xExp, xExp - xStar⟫_ℝ -
            Optimization.weightedNormSq (Matrix.diagonal fun _ : Fin 1 ↦ μ) (xExp - xStar)) := by
  let G : ℝ := 1
  let D : ℝ := 1
  let η : ℝ := expertEta G D 0
  let μ : ℝ := 2 * η ^ 2 * G ^ 2
  let xMeta : EuclideanSpace ℝ (Fin 1) := 0
  let gt : EuclideanSpace ℝ (Fin 1) := 0
  let xExp : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  have hη : η = 1 / 5 := by
    simp [η, expertEta_def, G, D]
  have hμ : μ = 2 / 25 := by
    dsimp only [μ, G]
    rw [hη]
    norm_num
  have hg : ‖gt‖ ≤ G := by
    simp [gt, G]
  have hx : ‖xExp - xMeta‖ ≤ D := by
    simp [xExp, xMeta, D]
    norm_num
  refine ⟨hg, hx, fun hle ↦ ?_⟩
  have hs1 : surrogateLoss η G xMeta gt xExp = 1 / 100 := by
    simp [surrogateLoss_def, xMeta, gt, xExp, hη, G]
    norm_num
  have hs2 : surrogateLoss η G xMeta gt xStar = 0 := by
    simp [xMeta, gt, xStar]
  have hinner : ⟪surrogateGrad η G xMeta gt xExp, xExp - xStar⟫_ℝ = 1 / 50 := by
    simp [surrogateGrad_def, xMeta, gt, xExp, xStar, hη, G, real_inner_smul_left]
    norm_num
  have hwn :
      Optimization.weightedNormSq (Matrix.diagonal fun _ : Fin 1 ↦ μ) (xExp - xStar) = 1 / 50 := by
    rw [weightedNormSq_diagonal_const]
    simp [xExp, xStar, hμ]
    norm_num
  rw [hs1, hs2, hinner, hwn] at hle
  norm_num at hle

end Lemma5

end Papers.arxiv_2306_06613
