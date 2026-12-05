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

public import Papers.arxiv_2306_06613.Setup

/-!
# Meta-Algorithm Potential Monotonicity and Meta Regret Bound

Formalizes Section 5.2 (Lemma 3) and Appendix A of Gouda, Naveed, and Kamath
(`arXiv:2306.06613v1`) in `namespace Papers.«arxiv-2306.06613»`:

1. **Meta-algorithm potential function**: `Papers.«arxiv-2306.06613».metaPotential` and its
   definitional unfolding `metaPotential_def`.
2. **Initial potential value**: `metaPotential_zero_eq_one_third` (`Φ(0) = 1 / 3`) together with
   the counterexample `not_metaPotential_zero_eq_one` refuting the literal claim `Φ(0) = 1` in
   Appendix A.
3. **Potential monotonicity and meta-regret bound**: `metaPotential_succ_le` (`Φ(t + 1) ≤ Φ(t)`)
   and `meta_regret_bound` (Lemma 3).

## Source correspondence

- `main.tex` (Section 5.2, Lemma 3 & Appendix A): `Papers.«arxiv-2306.06613».metaPotential`,
  `metaPotential_def`, `metaPotential_zero_eq_one_third`, `not_metaPotential_zero_eq_one`,
  `metaPotential_succ_le`, `meta_regret_bound`.
-/

public section

namespace Papers.arxiv_2306_06613

open Filter Matrix PaperLib Set
open scoped InnerProductSpace MatrixOrder Topology

/-! ### Lemma 3 & Appendix A: Potential monotonicity and meta-regret bound -/

section Lemma3

/-- Potential function `Φ(t) = ∑ e, π_1^e * exp(-∑ s < t, s_s^{η_e}(x_s^{η_e}))`. -/
noncomputable def metaPotential {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∑ e : Fin N, unnormMetaWeight C G δ α η π₀ g t e

/-- Definitional unfolding of `metaPotential`. -/
theorem metaPotential_def {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    metaPotential C G δ α η π₀ g t =
      ∑ e : Fin N, unnormMetaWeight C G δ α η π₀ g t e := by
  rfl

/-- At `t = 0`, `metaPotential` with `priorWeight k` equals `1 / 3` (and in particular `≤ 1`). -/
theorem metaPotential_zero_eq_one_third {d k : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin (k + 1) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    metaPotential C G δ α η (fun e : Fin (k + 1) ↦ priorWeight k e.1) g 0 = 1 / 3 := by
  rw [metaPotential_def]
  simp_rw [unnormMetaWeight_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ priorWeight k i)]
  exact sum_priorWeight_eq_one_third k

/-- **Counterexample to `Φ(0) = 1` in Appendix A**: for `k = 0` (`T = 1`),
`Φ(0) = ∑ i ∈ Finset.range 1, priorWeight 0 i = 1 / 3 ≠ 1`. -/
theorem not_metaPotential_zero_eq_one :
    ¬ (∑ i ∈ Finset.range 1, priorWeight 0 i = 1) := by
  rw [sum_priorWeight_eq_one_third 0]
  norm_num

/-- One-step monotonicity `Φ(t + 1) ≤ Φ(t)` of the meta-algorithm potential function. -/
theorem metaPotential_succ_le {d N : ℕ} [NeZero N] (C : Set (EuclideanSpace ℝ (Fin d)))
    {G D δ α : ℝ} (hD : 0 ≤ D)
    {η : Fin N → ℝ} (hη_nn : ∀ e, 0 ≤ η e) (hη_grid : ∀ e, η e * G * D ≤ 1 / 2)
    {π₀ : Fin N → ℝ} (hπ₀ : ∀ e, 0 < π₀ e)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hx_diam : ∀ e,
      ‖metaAction η (metaExpertRollout C G δ α η π₀ g t) -
        (metaExpertRollout C G δ α η π₀ g t).expertX e‖ ≤ D)
    (hg_bdd :
      ‖g t (metaAction η (metaExpertRollout C G δ α η π₀ g t))‖ ≤ G) :
    metaPotential C G δ α η π₀ g (t + 1) ≤ metaPotential C G δ α η π₀ g t := by
  let st := metaExpertRollout C G δ α η π₀ g t
  let xMeta := metaAction η st
  let gt := g t xMeta
  have hpoint : ∀ e : Fin N,
      Real.exp (-roundSurrogateLoss C G δ α η π₀ g t e) - 1 ≤
        η e * ⟪xMeta - st.expertX e, gt⟫_ℝ := by
    intro e
    let z : ℝ := η e * ⟪xMeta - st.expertX e, gt⟫_ℝ
    have hcs : |⟪xMeta - st.expertX e, gt⟫_ℝ| ≤ ‖xMeta - st.expertX e‖ * ‖gt‖ :=
      abs_real_inner_le_norm _ _
    have habs_z : |z| ≤ 1 / 2 := by
      dsimp only [z]
      rw [abs_mul, abs_of_nonneg (hη_nn e)]
      calc
        η e * |⟪xMeta - st.expertX e, gt⟫_ℝ|
            ≤ η e * (‖xMeta - st.expertX e‖ * ‖gt‖) :=
          mul_le_mul_of_nonneg_left hcs (hη_nn e)
        _ ≤ η e * (D * G) := by
          refine mul_le_mul_of_nonneg_left ?_ (hη_nn e)
          exact mul_le_mul (hx_diam e) hg_bdd (norm_nonneg _) hD
        _ = η e * G * D := by ring
        _ ≤ 1 / 2 := hη_grid e
    have hz_ge : -1 / 2 ≤ z := by linarith [(abs_le.mp habs_z).1]
    have hz_sq : z ^ 2 ≤ (η e) ^ 2 * G ^ 2 * ‖xMeta - st.expertX e‖ ^ 2 := by
      have hinner_sq : ⟪xMeta - st.expertX e, gt⟫_ℝ ^ 2 ≤ ‖xMeta - st.expertX e‖ ^ 2 * G ^ 2 := by
        rw [← sq_abs]
        have hmul_nonneg : 0 ≤ ‖xMeta - st.expertX e‖ * ‖gt‖ := by positivity
        have h1 : |⟪xMeta - st.expertX e, gt⟫_ℝ| ^ 2 ≤ (‖xMeta - st.expertX e‖ * ‖gt‖) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg ⟪xMeta - st.expertX e, gt⟫_ℝ]) hcs
        have h2 : (‖xMeta - st.expertX e‖ * ‖gt‖) ^ 2 ≤ (‖xMeta - st.expertX e‖ * G) ^ 2 := by
          gcongr
        have h3 : (‖xMeta - st.expertX e‖ * G) ^ 2 = ‖xMeta - st.expertX e‖ ^ 2 * G ^ 2 := by ring
        linarith
      dsimp only [z]
      have hη2 : 0 ≤ (η e) ^ 2 := sq_nonneg _
      calc
        (η e * ⟪xMeta - st.expertX e, gt⟫_ℝ) ^ 2
            = (η e) ^ 2 * ⟪xMeta - st.expertX e, gt⟫_ℝ ^ 2 := by ring
        _ ≤ (η e) ^ 2 * (‖xMeta - st.expertX e‖ ^ 2 * G ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_sq hη2
        _ = (η e) ^ 2 * G ^ 2 * ‖xMeta - st.expertX e‖ ^ 2 := by ring
    have hexp_arg : -roundSurrogateLoss C G δ α η π₀ g t e ≤ z - z ^ 2 := by
      rw [roundSurrogateLoss_def]
      dsimp only [st, xMeta, gt]
      rw [surrogateLoss_def]
      dsimp only [z]
      linarith
    have hexp := (Real.exp_le_exp.mpr hexp_arg).trans (Optimization.exp_sub_sq_le_one_add hz_ge)
    linarith
  have hterm : ∀ e : Fin N,
      unnormMetaWeight C G δ α η π₀ g (t + 1) e - unnormMetaWeight C G δ α η π₀ g t e ≤
        (unnormMetaWeight C G δ α η π₀ g t e * η e) * ⟪xMeta - st.expertX e, gt⟫_ℝ := by
    intro e
    have hnn := (unnormMetaWeight_pos C G δ α η hπ₀ g t e).le
    rw [unnormMetaWeight_succ]
    have hfactor :
        unnormMetaWeight C G δ α η π₀ g t e *
            Real.exp (-roundSurrogateLoss C G δ α η π₀ g t e) -
          unnormMetaWeight C G δ α η π₀ g t e =
        unnormMetaWeight C G δ α η π₀ g t e *
          (Real.exp (-roundSurrogateLoss C G δ α η π₀ g t e) - 1) := by
      ring
    rw [hfactor]
    have hmul := mul_le_mul_of_nonneg_left (hpoint e) hnn
    linarith
  have hsum :
      metaPotential C G δ α η π₀ g (t + 1) - metaPotential C G δ α η π₀ g t ≤
        ∑ e : Fin N,
          (unnormMetaWeight C G δ α η π₀ g t e * η e) * ⟪xMeta - st.expertX e, gt⟫_ℝ := by
    rw [metaPotential_def, metaPotential_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun e _ ↦ hterm e
  have hvanish :
      ∑ e : Fin N,
          (unnormMetaWeight C G δ α η π₀ g t e * η e) * ⟪xMeta - st.expertX e, gt⟫_ℝ = 0 := by
    have hvec :
        ∑ e : Fin N,
            (unnormMetaWeight C G δ α η π₀ g t e * η e) * ⟪xMeta - st.expertX e, gt⟫_ℝ =
          ⟪(∑ e : Fin N, unnormMetaWeight C G δ α η π₀ g t e * η e) • xMeta -
            ∑ e : Fin N, (unnormMetaWeight C G δ α η π₀ g t e * η e) • st.expertX e, gt⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, sum_inner]
      simp_rw [real_inner_smul_left, inner_sub_left, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hvec]
    have hx_eq :
        (∑ e : Fin N, unnormMetaWeight C G δ α η π₀ g t e * η e) • xMeta -
          ∑ e : Fin N, (unnormMetaWeight C G δ α η π₀ g t e * η e) • st.expertX e = 0 := by
      dsimp only [xMeta, st]
      rw [metaAction_rollout_eq_unnorm C G δ α η hπ₀ g t]
      by_cases hsum_zero : (∑ e : Fin N, unnormMetaWeight C G δ α η π₀ g t e * η e) = 0
      · have hzero_each : ∀ e ∈ (Finset.univ : Finset (Fin N)),
            unnormMetaWeight C G δ α η π₀ g t e * η e = 0 := by
          rw [← Finset.sum_eq_zero_iff_of_nonneg]
          · exact hsum_zero
          · intro e _
            exact mul_nonneg (unnormMetaWeight_pos C G δ α η hπ₀ g t e).le (hη_nn e)
        rw [hsum_zero, zero_smul, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun e he ↦ by rw [hzero_each e he, zero_smul]
      · rw [smul_smul, mul_inv_cancel₀ hsum_zero, one_smul, sub_self]
    rw [hx_eq, inner_zero_left]
  linarith

/-- **Lemma 3 (Meta Regret Bound)**: for `1 ≤ T`, `0 < G`, `0 < D`, `0 < δ`, along
`metaExpertRollout` with dyadic grid `η e = expertEta G D e` and prior weights
`π₀ e = priorWeight (numExpertsGap T) e`, every expert `e` satisfies
`∑ t < T, (s_t^{η_e}(x_t) - s_t^{η_e}(x_t^{η_e})) ≤
  2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3))`. -/
theorem meta_regret_bound {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    {G D : ℝ} (hG : 0 < G) (hD : 0 < D) (δ α : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T)
    (hx_diam : ∀ t < T, ∀ e : Fin (numExpertsGap T + 1),
      ‖metaAction (fun i : Fin (numExpertsGap T + 1) ↦ expertEta G D i)
          (metaExpertRollout C G δ α (fun i ↦ expertEta G D i)
            (fun i ↦ priorWeight (numExpertsGap T) i.1) g t) -
        (metaExpertRollout C G δ α (fun i ↦ expertEta G D i)
          (fun i ↦ priorWeight (numExpertsGap T) i.1) g t).expertX e‖ ≤ D)
    (hg_bdd : ∀ t < T,
      ‖g t (metaAction (fun i : Fin (numExpertsGap T + 1) ↦ expertEta G D i)
        (metaExpertRollout C G δ α (fun i ↦ expertEta G D i)
          (fun i ↦ priorWeight (numExpertsGap T) i.1) g t))‖ ≤ G)
    (e : Fin (numExpertsGap T + 1)) :
    let k := numExpertsGap T
    let η : Fin (k + 1) → ℝ := fun i ↦ expertEta G D i
    let π₀ : Fin (k + 1) → ℝ := fun i ↦ priorWeight k i.1
    let st := metaExpertRollout C G δ α η π₀ g
    ∑ t ∈ Finset.range T,
        (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
            (metaAction η (st t)) -
          roundSurrogateLoss C G δ α η π₀ g t e) ≤
      2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) := by
  intro k η π₀ st
  have hη_pos : ∀ i, 0 < η i := fun i ↦ expertEta_pos hG hD i
  have hη_grid : ∀ i, η i * G * D ≤ 1 / 2 := fun i ↦
    (expertEta_mul_le_one_fifth hG hD i).trans (by norm_num)
  have hπ₀_pos : ∀ i, 0 < π₀ i := fun i ↦ priorWeight_pos k i.1
  have hpot_le : ∀ t ≤ T, metaPotential C G δ α η π₀ g t ≤ 1 / 3 := by
    intro t ht
    induction t with
    | zero =>
      exact le_of_eq (metaPotential_zero_eq_one_third C G δ α η g)
    | succ m ih =>
      have hm_lt : m < T := Nat.lt_of_succ_le ht
      have hstep := metaPotential_succ_le C hD.le (fun i ↦ (hη_pos i).le) hη_grid
        hπ₀_pos g m (hx_diam m hm_lt) (hg_bdd m hm_lt)
      exact hstep.trans (ih hm_lt.le)
  have hterm_le_pot :
      unnormMetaWeight C G δ α η π₀ g T e ≤ metaPotential C G δ α η π₀ g T := by
    rw [metaPotential_def]
    exact Finset.single_le_sum (fun i _ ↦ (unnormMetaWeight_pos C G δ α η hπ₀_pos g T i).le)
      (Finset.mem_univ e)
  have hterm_le_one : unnormMetaWeight C G δ α η π₀ g T e ≤ 1 :=
    hterm_le_pot.trans ((hpot_le T le_rfl).trans (by norm_num))
  have hlog_nonpos : Real.log (unnormMetaWeight C G δ α η π₀ g T e) ≤ 0 :=
    Real.log_nonpos (unnormMetaWeight_pos C G δ α η hπ₀_pos g T e).le hterm_le_one
  have hlog_eq :
      Real.log (unnormMetaWeight C G δ α η π₀ g T e) =
        -Real.log (1 / π₀ e) -
          ∑ t ∈ Finset.range T, roundSurrogateLoss C G δ α η π₀ g t e := by
    rw [unnormMetaWeight_def,
      Real.log_mul (hπ₀_pos e).ne' (Real.exp_pos _).ne', Real.log_exp,
      one_div, Real.log_inv]
    ring
  have hneg_sum_le :
      -∑ t ∈ Finset.range T, roundSurrogateLoss C G δ α η π₀ g t e ≤ Real.log (1 / π₀ e) := by
    linarith
  have hself_zero :
      ∑ t ∈ Finset.range T,
          (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
              (metaAction η (st t)) -
            roundSurrogateLoss C G δ α η π₀ g t e) =
        -∑ t ∈ Finset.range T, roundSurrogateLoss C G δ α η π₀ g t e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [surrogateLoss_self, zero_sub]
  rw [hself_zero]
  exact hneg_sum_le.trans (log_inv_priorWeight_le hT (Nat.lt_succ_iff.mp e.2))

end Lemma3

end Papers.arxiv_2306_06613
