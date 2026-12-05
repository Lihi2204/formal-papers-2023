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

/-!
# One-Step Improvement and Equicontinuous Dual Gap for Sinkhorn

This module formalizes the Sinkhorn total-mass invariant, the one-step dual objective improvement
for `k ≥ 2` (Lemma 2.4), the first-order concavity inequality for
`entropicDualObj`, and the equicontinuous dual suboptimality gap bound (Lemma 2.10), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_14939.sinkhornPlanAt_total_sum_eq_one`: unit total mass for `k ≥ 1`.
* `Papers.arxiv_2305_14939.sinkhorn_dual_one_step_improve`: one-step dual improvement
  (Lemma 2.4).
* `Papers.arxiv_2305_14939.entropicDualObj_sub_le_linear`: first-order concavity inequality.
* `Papers.arxiv_2305_14939.sinkhorn_dual_gap_le`: dual suboptimality gap bound
  `h(f^*, g^*) - h(f_k, g_k) ≤ ‖C‖_∞ (‖a - P_k 1‖₁ + ‖b - P_kᵀ 1‖₁)` for `k ≥ 2`
  (Lemma 2.10).

## Source correspondence

* Section 2 and Appendix A: all results.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section OneStepAndDualGap

variable {ι κ : Type*}

private theorem sinkhornPlanAt_eq_exp_dual [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {γ : ℝ} (hγ : 0 < γ) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    (k : ℕ) (i : ι) (j : κ) :
    sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k i j =
      Real.exp (((sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).1 i +
        (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).2 j - C i j) / γ) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  obtain ⟨hu, hv⟩ := sinkhornUV_pos (gibbsKernel_pos C γ) ha hb hu₀ hv₀ k
  simp only [sinkhornPlanAt_apply, gibbsKernel_apply, sinkhornDualAt_fst, sinkhornDualAt_snd]
  have hexp : (γ * Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).1 i) +
      γ * Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).2 j) - C i j) / γ =
      Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).1 i) + (-C i j / γ) +
        Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).2 j) := by field_simp; ring
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (hu i), Real.exp_log (hv j)]

private theorem sinkhornPlanAt_rowSums_of_odd [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk : ¬Even k) (i : ι) :
    rowSums (sinkhornPlanAt K a b u₀ v₀ k) i = a i := by
  cases k with
  | zero => simp at hk
  | succ m =>
    have hm : Even m := by simpa [Nat.even_add_one] using hk
    have hv := (sinkhornUV_pos hK ha hb hu₀ hv₀ m).2
    have hKv : Matrix.mulVec K (sinkhornUV K a b u₀ v₀ m).2 i ≠ 0 := by
      rw [Matrix.mulVec_apply_eq_sum]
      exact (Finset.sum_pos (fun j _ ↦ mul_pos (hK i j) (hv j)) Finset.univ_nonempty).ne'
    simp only [rowSums_apply, sinkhornPlanAt_apply, sinkhornUV_succ_even _ _ _ _ _ hm]
    exact Matrix.sum_sinkhornUpdate_mul_mul K a _ hKv

private theorem sinkhornPlanAt_colSums_of_even [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : Even k) (j : κ) :
    colSums (sinkhornPlanAt K a b u₀ v₀ k) j = b j := by
  have ⟨m, hm_eq⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  subst hm_eq
  have hm : ¬Even m := by simpa [Nat.even_add_one] using hk
  have hu := (sinkhornUV_pos hK ha hb hu₀ hv₀ m).1
  have hKt : ∀ j' i', 0 < K.transpose j' i' := fun j' i' ↦ by simpa using hK i' j'
  have hKtu : Matrix.mulVec K.transpose (sinkhornUV K a b u₀ v₀ m).1 j ≠ 0 := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact (Finset.sum_pos (fun i _ ↦ mul_pos (hKt j i) (hu i)) Finset.univ_nonempty).ne'
  simp only [colSums_apply, sinkhornPlanAt_apply, sinkhornUV_succ_odd _ _ _ _ _ hm]
  have hcomm : (∑ i, (sinkhornUV K a b u₀ v₀ m).1 i * K i j *
      K.transpose.sinkhornUpdate b (sinkhornUV K a b u₀ v₀ m).1 j) =
      ∑ i, K.transpose.sinkhornUpdate b (sinkhornUV K a b u₀ v₀ m).1 j *
        K.transpose j i * (sinkhornUV K a b u₀ v₀ m).1 i :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.transpose_apply]; ring
  rw [hcomm]
  exact Matrix.sum_sinkhornUpdate_mul_mul K.transpose b _ hKtu

/-- Total mass identity `∑_{i,j} P_k(i,j) = 1` for Sinkhorn iterates `k ≥ 1`. -/
theorem sinkhornPlanAt_total_sum_eq_one [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk1 : 1 ≤ k) :
    ∑ i, ∑ j, sinkhornPlanAt K a b u₀ v₀ k i j = 1 := by
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  simp only [sinkhornPlanAt_apply]
  by_cases hk : Even k
  · rw [Finset.sum_comm]
    have hk2 : 2 ≤ k := by rcases hk with ⟨r, rfl⟩; omega
    calc ∑ j, ∑ i, (sinkhornUV K a b u₀ v₀ k).1 i * K i j * (sinkhornUV K a b u₀ v₀ k).2 j
        = ∑ j, b j := Finset.sum_congr rfl fun j _ ↦ by
          have hc := sinkhornPlanAt_colSums_of_even hK ha_pos hb_pos hu₀ hv₀ hk2 hk j
          simpa only [colSums_apply, sinkhornPlanAt_apply] using hc
      _ = 1 := hb_sum
  · calc ∑ i, ∑ j, (sinkhornUV K a b u₀ v₀ k).1 i * K i j * (sinkhornUV K a b u₀ v₀ k).2 j
        = ∑ i, a i := Finset.sum_congr rfl fun i _ ↦ by
          have hr := sinkhornPlanAt_rowSums_of_odd hK ha_pos hb_pos hu₀ hv₀ hk i
          simpa only [rowSums_apply, sinkhornPlanAt_apply] using hr
      _ = 1 := ha_sum

private theorem klDivVec_prob_eq_sum_mul_log [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) :
    klDivVec p q = ∑ i, p i * Real.log (p i / q i) := by
  obtain ⟨_, hp_sum⟩ := (isProbVec_iff p).1 hp
  obtain ⟨_, hq_sum⟩ := (isProbVec_iff q).1 hq
  rw [klDivVec_def]
  have hsum : ∑ i, (q i - p i) = 0 := by rw [Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self]
  calc ∑ i, scalarKL (p i) (q i)
      = ∑ i, ((q i - p i) + p i * Real.log (p i / q i)) :=
        Finset.sum_congr rfl fun i _ ↦ scalarKL_def _ _
    _ = ∑ i, (q i - p i) + ∑ i, p i * Real.log (p i / q i) := Finset.sum_add_distrib
    _ = ∑ i, p i * Real.log (p i / q i) := by rw [hsum, zero_add]

private theorem sinkhorn_marginalError_even [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : Even k) :
    marginalError (sinkhornPlanAt K a b u₀ v₀ k) a b =
      l1NormVec (fun i ↦ a i - rowSums (sinkhornPlanAt K a b u₀ v₀ k) i) := by
  rw [marginalError_def]
  have hcol : l1NormVec (fun j ↦ colSums (sinkhornPlanAt K a b u₀ v₀ k) j - b j) = 0 := by
    rw [l1NormVec_def]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [sinkhornPlanAt_colSums_of_even hK ha hb hu₀ hv₀ hk2 hk j, sub_self, abs_zero]
  have hrow : l1NormVec (fun i ↦ rowSums (sinkhornPlanAt K a b u₀ v₀ k) i - a i) =
      l1NormVec (fun i ↦ a i - rowSums (sinkhornPlanAt K a b u₀ v₀ k) i) := by
    rw [l1NormVec_def, l1NormVec_def]
    exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
  rw [hcol, add_zero, hrow]

private theorem sinkhorn_marginalError_odd [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk : ¬Even k) :
    marginalError (sinkhornPlanAt K a b u₀ v₀ k) a b =
      l1NormVec (fun j ↦ b j - colSums (sinkhornPlanAt K a b u₀ v₀ k) j) := by
  rw [marginalError_def]
  have hrow : l1NormVec (fun i ↦ rowSums (sinkhornPlanAt K a b u₀ v₀ k) i - a i) = 0 := by
    rw [l1NormVec_def]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [sinkhornPlanAt_rowSums_of_odd hK ha hb hu₀ hv₀ hk i, sub_self, abs_zero]
  have hcol : l1NormVec (fun j ↦ colSums (sinkhornPlanAt K a b u₀ v₀ k) j - b j) =
      l1NormVec (fun j ↦ b j - colSums (sinkhornPlanAt K a b u₀ v₀ k) j) := by
    rw [l1NormVec_def, l1NormVec_def]
    exact Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
  rw [hrow, zero_add, hcol]

/-- One-step dual improvement of the Sinkhorn algorithm (Lemma 2.4): for `k ≥ 2`,
`h(f_{k+1}, g_{k+1}) - h(f_k, g_k) ≥ (γ / 2) * (‖P_k 1 - a‖₁ + ‖P_kᵀ 1 - b‖₁)^2`. -/
theorem sinkhorn_dual_one_step_improve [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {γ : ℝ} (hγ : 0 < γ) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk2 : 2 ≤ k) :
    entropicDualObj C a b γ
        (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ (k + 1)).1
        (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ (k + 1)).2 -
      entropicDualObj C a b γ
        (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).1
        (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).2 ≥
      (γ / 2) * marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b ^ 2 := by
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  have hk1 : 1 ≤ k := le_trans (by decide) hk2
  let K := gibbsKernel C γ
  have hK : ∀ i j, 0 < K i j := gibbsKernel_pos C γ
  let Pk := sinkhornPlanAt K a b u₀ v₀ k
  have hsum_k : ∀ m, 1 ≤ m →
      ∑ i, ∑ j, Real.exp (((sinkhornDualAt K a b u₀ v₀ γ m).1 i +
        (sinkhornDualAt K a b u₀ v₀ γ m).2 j - C i j) / γ) = 1 := by
    intro m hm1
    have h1 : ∀ i j, Real.exp (((sinkhornDualAt K a b u₀ v₀ γ m).1 i +
        (sinkhornDualAt K a b u₀ v₀ γ m).2 j - C i j) / γ) = sinkhornPlanAt K a b u₀ v₀ m i j :=
      fun i j ↦ (sinkhornPlanAt_eq_exp_dual C ha_pos hb_pos hγ hu₀ hv₀ m i j).symm
    simp_rw [h1]
    exact sinkhornPlanAt_total_sum_eq_one hK ha hb hu₀ hv₀ hm1
  obtain ⟨hu_k, hv_k⟩ := sinkhornUV_pos hK ha_pos hb_pos hu₀ hv₀ k
  by_cases hk : Even k
  · have hrow_pos : ∀ i, 0 < rowSums Pk i := fun i ↦ by
      simp only [Pk, rowSums_apply, sinkhornPlanAt_apply]
      exact Finset.sum_pos
        (fun j _ ↦ mul_pos (mul_pos (hu_k i) (hK i j)) (hv_k j)) Finset.univ_nonempty
    have hrow_prob : IsProbVec (rowSums Pk) := (isProbVec_iff _).2 ⟨fun i ↦ (hrow_pos i).le, by
      have ht := sinkhornPlanAt_total_sum_eq_one hK ha hb hu₀ hv₀ hk1
      simpa [Pk, rowSums_apply, sinkhornPlanAt_apply] using ht⟩
    have hdiff_obj :
        entropicDualObj C a b γ
            (sinkhornDualAt K a b u₀ v₀ γ (k + 1)).1
            (sinkhornDualAt K a b u₀ v₀ γ (k + 1)).2 -
          entropicDualObj C a b γ
            (sinkhornDualAt K a b u₀ v₀ γ k).1
            (sinkhornDualAt K a b u₀ v₀ γ k).2 =
          γ * klDivVec a (rowSums Pk) := by
      rw [entropicDualObj_def, entropicDualObj_def, hsum_k (k + 1) (by omega), hsum_k k hk1]
      have hg_eq : (sinkhornDualAt K a b u₀ v₀ γ (k + 1)).2 =
          (sinkhornDualAt K a b u₀ v₀ γ k).2 := by
        ext j; simp [sinkhornDualAt_snd, sinkhornUV_succ_even _ _ _ _ _ hk]
      rw [hg_eq, klDivVec_prob_eq_sum_mul_log ha.isProbVec hrow_prob, Finset.mul_sum]
      have hlin : (∑ i, (sinkhornDualAt K a b u₀ v₀ γ (k + 1)).1 i * a i) +
            (∑ j, (sinkhornDualAt K a b u₀ v₀ γ k).2 j * b j) - γ * 1 -
          ((∑ i, (sinkhornDualAt K a b u₀ v₀ γ k).1 i * a i) +
            (∑ j, (sinkhornDualAt K a b u₀ v₀ γ k).2 j * b j) - γ * 1) =
          ∑ i, ((sinkhornDualAt K a b u₀ v₀ γ (k + 1)).1 i -
            (sinkhornDualAt K a b u₀ v₀ γ k).1 i) * a i := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hlin]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sinkhornDualAt_fst, sinkhornUV_succ_even _ _ _ _ _ hk,
        Matrix.sinkhornUpdate_apply, Matrix.mulVec, dotProduct]
      have hKv : 0 < ∑ j, K i j * (sinkhornUV K a b u₀ v₀ k).2 j :=
        Finset.sum_pos (fun j _ ↦ mul_pos (hK i j) (hv_k j)) Finset.univ_nonempty
      have hrow_eq : rowSums Pk i =
          (sinkhornUV K a b u₀ v₀ k).1 i * ∑ j, K i j * (sinkhornUV K a b u₀ v₀ k).2 j := by
        simp only [Pk, rowSums_apply, sinkhornPlanAt_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrow_eq, Real.log_div (ha_pos i).ne' hKv.ne',
        Real.log_div (ha_pos i).ne' (mul_pos (hu_k i) hKv).ne',
        Real.log_mul (hu_k i).ne' hKv.ne']
      ring
    have hpinsker := two_mul_klDivVec_ge_sq_l1NormVec ha.isProbVec hrow_prob
      (fun i hi ↦ absurd hi (hrow_pos i).ne')
    rw [ge_iff_le, hdiff_obj, sinkhorn_marginalError_even hK ha_pos hb_pos hu₀ hv₀ hk2 hk]
    nlinarith [hpinsker]
  · have hcol_pos : ∀ j, 0 < colSums Pk j := fun j ↦ by
      simp only [Pk, colSums_apply, sinkhornPlanAt_apply]
      exact Finset.sum_pos
        (fun i _ ↦ mul_pos (mul_pos (hu_k i) (hK i j)) (hv_k j)) Finset.univ_nonempty
    have hcol_prob : IsProbVec (colSums Pk) := (isProbVec_iff _).2 ⟨fun j ↦ (hcol_pos j).le, by
      have htot := sinkhornPlanAt_total_sum_eq_one hK ha hb hu₀ hv₀ hk1
      simp only [sinkhornPlanAt_apply] at htot
      rw [Finset.sum_comm] at htot
      simpa [Pk, colSums_apply, sinkhornPlanAt_apply] using htot⟩
    have hdiff_obj :
        entropicDualObj C a b γ
            (sinkhornDualAt K a b u₀ v₀ γ (k + 1)).1
            (sinkhornDualAt K a b u₀ v₀ γ (k + 1)).2 -
          entropicDualObj C a b γ
            (sinkhornDualAt K a b u₀ v₀ γ k).1
            (sinkhornDualAt K a b u₀ v₀ γ k).2 =
          γ * klDivVec b (colSums Pk) := by
      rw [entropicDualObj_def, entropicDualObj_def, hsum_k (k + 1) (by omega), hsum_k k hk1]
      have hf_eq : (sinkhornDualAt K a b u₀ v₀ γ (k + 1)).1 =
          (sinkhornDualAt K a b u₀ v₀ γ k).1 := by
        ext i; simp [sinkhornDualAt_fst, sinkhornUV_succ_odd _ _ _ _ _ hk]
      rw [hf_eq, klDivVec_prob_eq_sum_mul_log hb.isProbVec hcol_prob, Finset.mul_sum]
      have hlin : (∑ i, (sinkhornDualAt K a b u₀ v₀ γ k).1 i * a i) +
            (∑ j, (sinkhornDualAt K a b u₀ v₀ γ (k + 1)).2 j * b j) - γ * 1 -
          ((∑ i, (sinkhornDualAt K a b u₀ v₀ γ k).1 i * a i) +
            (∑ j, (sinkhornDualAt K a b u₀ v₀ γ k).2 j * b j) - γ * 1) =
          ∑ j, ((sinkhornDualAt K a b u₀ v₀ γ (k + 1)).2 j -
            (sinkhornDualAt K a b u₀ v₀ γ k).2 j) * b j := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hlin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sinkhornDualAt_snd, sinkhornUV_succ_odd _ _ _ _ _ hk,
        Matrix.sinkhornUpdate_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      have hKtu : 0 < ∑ i, K i j * (sinkhornUV K a b u₀ v₀ k).1 i :=
        Finset.sum_pos (fun i _ ↦ mul_pos (hK i j) (hu_k i)) Finset.univ_nonempty
      have hcol_eq : colSums Pk j =
          (sinkhornUV K a b u₀ v₀ k).2 j * ∑ i, K i j * (sinkhornUV K a b u₀ v₀ k).1 i := by
        simp only [Pk, colSums_apply, sinkhornPlanAt_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcol_eq, Real.log_div (hb_pos j).ne' hKtu.ne',
        Real.log_div (hb_pos j).ne' (mul_pos (hv_k j) hKtu).ne',
        Real.log_mul (hv_k j).ne' hKtu.ne']
      ring
    have hpinsker := two_mul_klDivVec_ge_sq_l1NormVec hb.isProbVec hcol_prob
      (fun j hj ↦ absurd hj (hcol_pos j).ne')
    rw [ge_iff_le, hdiff_obj, sinkhorn_marginalError_odd hK ha_pos hb_pos hu₀ hv₀ hk]
    nlinarith [hpinsker]

/-- First-order concavity upper bound for `entropicDualObj C a b γ`:
`h(f*, g*) - h(f, g) ≤ ⟨f* - f, a - P 1⟩ + ⟨g* - g, b - Pᵀ 1⟩` for
`P_{ij} = exp((f_i + g_j - C_{ij}) / γ)`. -/
theorem entropicDualObj_sub_le_linear [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (fstar f : ι → ℝ) (gstar g : κ → ℝ) :
    entropicDualObj C a b γ fstar gstar - entropicDualObj C a b γ f g ≤
      (∑ i, (fstar i - f i) *
        (a i - rowSums (Matrix.of fun i' j' ↦ Real.exp ((f i' + g j' - C i' j') / γ)) i)) +
      (∑ j, (gstar j - g j) *
        (b j - colSums (Matrix.of fun i' j' ↦ Real.exp ((f i' + g j' - C i' j') / γ)) j)) := by
  let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ Real.exp ((f i + g j - C i j) / γ)
  change entropicDualObj C a b γ fstar gstar - entropicDualObj C a b γ f g ≤
    (∑ i, (fstar i - f i) * (a i - rowSums P i)) +
      (∑ j, (gstar j - g j) * (b j - colSums P j))
  rw [entropicDualObj_def, entropicDualObj_def]
  have hP_row : ∑ i, (fstar i - f i) * rowSums P i = ∑ i, ∑ j, P i j * (fstar i - f i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [rowSums_apply, mul_comm, Finset.sum_mul]
  have hP_col : ∑ j, (gstar j - g j) * colSums P j = ∑ i, ∑ j, P i j * (gstar j - g j) := by
    have h1 : ∑ j, (gstar j - g j) * colSums P j = ∑ j, ∑ i, P i j * (gstar j - g j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [colSums_apply, mul_comm, Finset.sum_mul]
    rw [h1, Finset.sum_comm]
  have hexp_le : ∑ i, ∑ j, P i j * ((fstar i - f i) + (gstar j - g j)) ≤
      γ * ∑ i, ∑ j, Real.exp ((fstar i + gstar j - C i j) / γ) - γ * ∑ i, ∑ j, P i j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let x : ℝ := ((fstar i - f i) + (gstar j - g j)) / γ
    have h1 : Real.exp ((fstar i + gstar j - C i j) / γ) = P i j * Real.exp x := by
      simp only [P, Matrix.of_apply, ← Real.exp_add]; congr 1; dsimp [x]; ring
    have h2 : P i j * ((fstar i - f i) + (gstar j - g j)) = γ * P i j * x := by
      have hγ0 : γ ≠ 0 := hγ.ne'; dsimp [x]; field_simp
    have h3 : γ * (P i j * Real.exp x) - γ * P i j = (γ * P i j) * (Real.exp x - 1) := by ring
    rw [h1, h2, h3]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x])
      (mul_nonneg hγ.le (Real.exp_pos ((f i + g j - C i j) / γ)).le)
  have hlin1 : (∑ i, fstar i * a i) - (∑ i, f i * a i) =
      (∑ i, (fstar i - f i) * (a i - rowSums P i)) + ∑ i, (fstar i - f i) * rowSums P i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin2 : (∑ j, gstar j * b j) - (∑ j, g j * b j) =
      (∑ j, (gstar j - g j) * (b j - colSums P j)) + ∑ j, (gstar j - g j) * colSums P j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hP_tot : (∑ i, (fstar i - f i) * rowSums P i) + (∑ j, (gstar j - g j) * colSums P j) =
      ∑ i, ∑ j, P i j * ((fstar i - f i) + (gstar j - g j)) := by
    rw [hP_row, hP_col, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hP_sum : γ * ∑ i, ∑ j, Real.exp ((f i + g j - C i j) / γ) = γ * ∑ i, ∑ j, P i j := rfl
  dsimp only [P] at hlin1 hlin2 hP_tot hexp_le hP_sum ⊢
  linarith [hlin1, hlin2, hP_tot, hexp_le, hP_sum]

private theorem sum_mul_le_half_osc_mul_l1NormVec [Fintype ι] [Nonempty ι]
    (w d : ι → ℝ) (hd : ∑ i, d i = 0) :
    ∑ i, w i * d i ≤ ((vecMax w - vecMin w) / 2) * l1NormVec d := by
  let c : ℝ := (vecMax w + vecMin w) / 2
  have hshift : ∑ i, w i * d i = ∑ i, (w i - c) * d i := by
    have hc : ∑ i, c * d i = 0 := by rw [← Finset.mul_sum, hd, mul_zero]
    have hsub : ∑ i, (w i - c) * d i = (∑ i, w i * d i) - ∑ i, c * d i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hshift, l1NormVec_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw_abs : |w i - c| ≤ (vecMax w - vecMin w) / 2 := by
    rw [abs_le]; dsimp [c]; constructor <;> linarith [le_vecMax w i, vecMin_le w i]
  calc (w i - c) * d i ≤ |(w i - c) * d i| := le_abs_self _
    _ = |w i - c| * |d i| := abs_mul _ _
    _ ≤ ((vecMax w - vecMin w) / 2) * |d i| :=
        mul_le_mul_of_nonneg_right hw_abs (abs_nonneg _)

private theorem osc_sub_le_add_osc [Fintype ι] [Nonempty ι] (u v : ι → ℝ) :
    vecMax (fun i ↦ u i - v i) - vecMin (fun i ↦ u i - v i) ≤
      (vecMax u - vecMin u) + (vecMax v - vecMin v) := by
  have hmax := (vecMax_le_iff).2 fun i ↦ sub_le_sub (le_vecMax u i) (vecMin_le v i)
  have hmin := (le_vecMin_iff).2 fun i ↦ sub_le_sub (vecMin_le u i) (le_vecMax v i)
  linarith

/-- Dual suboptimality gap bound for the Sinkhorn algorithm (Lemma 2.10): for `k ≥ 2`,
`h(f^*, g^*) - h(f_k, g_k) ≤ ‖C‖_∞ * (‖a - P_k 1‖₁ + ‖b - P_kᵀ 1‖₁)`. -/
theorem sinkhorn_dual_gap_le [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {γ : ℝ} (hγ : 0 < γ) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {fstar : ι → ℝ} {gstar : κ → ℝ}
    (hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar)
    {k : ℕ} (hk2 : 2 ≤ k) :
    entropicDualObj C a b γ fstar gstar -
        entropicDualObj C a b γ
          (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).1
          (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).2 ≤
      linftyNormMat C * marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b := by
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  have hk1 : 1 ≤ k := le_trans (by decide) hk2
  let K := gibbsKernel C γ
  have hK : ∀ i j, 0 < K i j := gibbsKernel_pos C γ
  let Pk := sinkhornPlanAt K a b u₀ v₀ k
  have hPk_eq : Pk = Matrix.of fun i j ↦
      Real.exp (((sinkhornDualAt K a b u₀ v₀ γ k).1 i +
        (sinkhornDualAt K a b u₀ v₀ γ k).2 j - C i j) / γ) := by
    ext i j; exact sinkhornPlanAt_eq_exp_dual C ha_pos hb_pos hγ hu₀ hv₀ k i j
  have hgap_lin := entropicDualObj_sub_le_linear C a b hγ fstar
    (sinkhornDualAt K a b u₀ v₀ γ k).1 gstar (sinkhornDualAt K a b u₀ v₀ γ k).2
  rw [← hPk_eq] at hgap_lin
  obtain ⟨hosc_f_opt, hosc_g_opt⟩ := optimal_dual_oscillation_le hC ha_pos hb_pos hγ hopt
  obtain ⟨hosc_f_k, hosc_g_k⟩ := sinkhorn_dual_oscillation_le hC ha_pos hb_pos hγ hu₀ hv₀ hk2
  by_cases hk : Even k
  · have hcol := sinkhornPlanAt_colSums_of_even hK ha_pos hb_pos hu₀ hv₀ hk2 hk
    have hsum_d : ∑ i, (a i - rowSums Pk i) = 0 := by
      rw [Finset.sum_sub_distrib, ha_sum]
      have htot : ∑ i, rowSums Pk i = 1 := by
        have ht := sinkhornPlanAt_total_sum_eq_one hK ha hb hu₀ hv₀ hk1
        simpa [Pk, rowSums_apply, sinkhornPlanAt_apply] using ht
      linarith
    have hcol_term :
        ∑ j, (gstar j - (sinkhornDualAt K a b u₀ v₀ γ k).2 j) * (b j - colSums Pk j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hcol j, sub_self, mul_zero]
    let w : ι → ℝ := fun i ↦ (fstar i - γ * Real.log (a i)) -
      ((sinkhornDualAt K a b u₀ v₀ γ k).1 i - γ * Real.log (a i))
    have hw_osc : vecMax w - vecMin w ≤ 2 * linftyNormMat C := by
      have h1 := osc_sub_le_add_osc (fun i ↦ fstar i - γ * Real.log (a i))
        (fun i ↦ (sinkhornDualAt K a b u₀ v₀ γ k).1 i - γ * Real.log (a i))
      linarith
    have hlin_bound :
        ∑ i, (fstar i - (sinkhornDualAt K a b u₀ v₀ γ k).1 i) * (a i - rowSums Pk i) ≤
          linftyNormMat C * l1NormVec (fun i ↦ a i - rowSums Pk i) := by
      have hsum_w : ∑ i, (fstar i - (sinkhornDualAt K a b u₀ v₀ γ k).1 i) * (a i - rowSums Pk i) =
          ∑ i, w i * (a i - rowSums Pk i) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; ring
      rw [hsum_w]
      exact (sum_mul_le_half_osc_mul_l1NormVec w _ hsum_d).trans
        (mul_le_mul_of_nonneg_right (by linarith) (l1NormVec_nonneg _))
    have herr := sinkhorn_marginalError_even hK ha_pos hb_pos hu₀ hv₀ hk2 hk
    change entropicDualObj C a b γ fstar gstar -
        entropicDualObj C a b γ (sinkhornDualAt K a b u₀ v₀ γ k).1
          (sinkhornDualAt K a b u₀ v₀ γ k).2 ≤
      linftyNormMat C * marginalError (sinkhornPlanAt K a b u₀ v₀ k) a b
    rw [herr]
    linarith [hgap_lin, hcol_term, hlin_bound]
  · have hrow := sinkhornPlanAt_rowSums_of_odd hK ha_pos hb_pos hu₀ hv₀ hk
    have hsum_d : ∑ j, (b j - colSums Pk j) = 0 := by
      rw [Finset.sum_sub_distrib, hb_sum]
      have htot := sinkhornPlanAt_total_sum_eq_one hK ha hb hu₀ hv₀ hk1
      simp only [sinkhornPlanAt_apply] at htot
      rw [Finset.sum_comm] at htot
      have htot' : ∑ j, colSums Pk j = 1 := by
        simpa [Pk, colSums_apply, sinkhornPlanAt_apply] using htot
      linarith
    have hrow_term :
        ∑ i, (fstar i - (sinkhornDualAt K a b u₀ v₀ γ k).1 i) * (a i - rowSums Pk i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hrow i, sub_self, mul_zero]
    let w : κ → ℝ := fun j ↦ (gstar j - γ * Real.log (b j)) -
      ((sinkhornDualAt K a b u₀ v₀ γ k).2 j - γ * Real.log (b j))
    have hw_osc : vecMax w - vecMin w ≤ 2 * linftyNormMat C := by
      have h1 := osc_sub_le_add_osc (fun j ↦ gstar j - γ * Real.log (b j))
        (fun j ↦ (sinkhornDualAt K a b u₀ v₀ γ k).2 j - γ * Real.log (b j))
      linarith
    have hlin_bound :
        ∑ j, (gstar j - (sinkhornDualAt K a b u₀ v₀ γ k).2 j) * (b j - colSums Pk j) ≤
          linftyNormMat C * l1NormVec (fun j ↦ b j - colSums Pk j) := by
      have hsum_w : ∑ j, (gstar j - (sinkhornDualAt K a b u₀ v₀ γ k).2 j) * (b j - colSums Pk j) =
          ∑ j, w j * (b j - colSums Pk j) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
      rw [hsum_w]
      exact (sum_mul_le_half_osc_mul_l1NormVec w _ hsum_d).trans
        (mul_le_mul_of_nonneg_right (by linarith) (l1NormVec_nonneg _))
    have herr := sinkhorn_marginalError_odd hK ha_pos hb_pos hu₀ hv₀ hk
    change entropicDualObj C a b γ fstar gstar -
        entropicDualObj C a b γ (sinkhornDualAt K a b u₀ v₀ γ k).1
          (sinkhornDualAt K a b u₀ v₀ γ k).2 ≤
      linftyNormMat C * marginalError (sinkhornPlanAt K a b u₀ v₀ k) a b
    rw [herr]
    linarith [hgap_lin, hrow_term, hlin_bound]

end OneStepAndDualGap


end Papers.arxiv_2305_14939
