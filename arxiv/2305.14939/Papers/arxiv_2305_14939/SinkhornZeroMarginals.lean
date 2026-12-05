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
public import Papers.arxiv_2305_14939.SinkhornComplexity

/-!
# Zero-Marginal Support Reduction for the Sinkhorn Algorithm

This module formalizes Remark 2.13 (`\label{remarkSink}`, `\eqref{entroKantilde}`): when the
probability marginals `a` and `b` contain zero entries, after two Sinkhorn updates the scaling
vectors `(u_k, v_k)` vanish identically off the positive supports `supp(a) = {i // 0 < a i}` and
`supp(b) = {j // 0 < b j}`, remain strictly positive on `supp(a)` and `supp(b)`, coincide on
`supp(a) × supp(b)` with the Sinkhorn iterates of the reduced positive-marginal subproblem, and
yield the `O(‖C̃‖_∞^2 n^2 log n / ε^2)` `ε`-accuracy complexity after rounding.

## Main declarations

* `Papers.arxiv_2305_14939.sinkhorn_zero_marginal_reduction`: support invariance and iterate
  equivalence between full Sinkhorn iterates (`k ≥ 2`) and reduced positive-marginal Sinkhorn
  iterates (`\eqref{entroKantilde}`).
* `Papers.arxiv_2305_14939.sinkhorn_zero_marginal_kantorovich_iff`,
  `Papers.arxiv_2305_14939.roundMatrix_zero_support_eq`: preservation of Kantorovich optimality
  and `roundMatrix` transport plans under zero-marginal support restriction.
* `Papers.arxiv_2305_14939.sinkhorn_zero_marginal_complexity`: end-to-end `ε`-accuracy
  complexity of Sinkhorn when `a` and `b` may have zero entries (Remark 2.13).

## Source correspondence

* Section 2, Remark 2.13 (`\label{remarkSink}`, `\eqref{entroKantilde}`): all results in this
  module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section ZeroMarginalSupport

variable {ι κ : Type*}

theorem subtype_pos_sum_eq_one_sk [Fintype ι] {a : ι → ℝ} (ha : IsProbVec a) :
    ∑ i : {i : ι // 0 < a i}, a i.1 = 1 := by
  classical
  obtain ⟨ha_nonneg, ha_sum⟩ := (isProbVec_iff a).1 ha
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i : ι ↦ 0 < a i) a
  have hz : ∑ i : {i : ι // ¬0 < a i}, a i.1 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (not_lt.mp i.2) (ha_nonneg i.1)
  linarith

private theorem sum_mul_eq_subtype_pos [Fintype ι] {a u f : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i = 0 → u i = 0) :
    ∑ i, f i * u i = ∑ i : {i : ι // 0 < a i}, f i.1 * u i.1 := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i : ι ↦ 0 < a i) (fun i ↦ f i * u i)
  have hz : ∑ i : {i : ι // ¬0 < a i}, f i.1 * u i.1 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp [hu i.1 (le_antisymm (not_lt.mp i.2) (ha i.1))]
  linarith

private theorem sum_eq_subtype_pos_of_zero [Fintype ι] {a f : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, a i = 0 → f i = 0) :
    ∑ i, f i = ∑ i : {i : ι // 0 < a i}, f i.1 := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i : ι ↦ 0 < a i) f
  have hz : ∑ i : {i : ι // ¬0 < a i}, f i.1 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hf i.1 (le_antisymm (not_lt.mp i.2) (ha i.1))
  linarith

private theorem sinkhornUV_support_invariant [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : IsProbVec a) {b : κ → ℝ} (hb : IsProbVec b)
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {u₀ : ι → ℝ} (_hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk2 : 2 ≤ k) :
    (∀ i, a i = 0 → (sinkhornUV K a b u₀ v₀ k).1 i = 0) ∧
    (∀ i, 0 < a i → 0 < (sinkhornUV K a b u₀ v₀ k).1 i) ∧
    (∀ j, b j = 0 → (sinkhornUV K a b u₀ v₀ k).2 j = 0) ∧
    (∀ j, 0 < b j → 0 < (sinkhornUV K a b u₀ v₀ k).2 j) := by
  classical
  let ιPos := {i : ι // 0 < a i}; let κPos := {j : κ // 0 < b j}
  obtain ⟨ha_nonneg, _⟩ := (isProbVec_iff a).1 ha; obtain ⟨hb_nonneg, _⟩ := (isProbVec_iff b).1 hb
  have hne_ιPos : Nonempty ιPos :=
    ((isPosProbVec_iff (fun i : ιPos ↦ a i.1)).2
      ⟨fun i ↦ i.2, subtype_pos_sum_eq_one_sk ha⟩).nonempty
  have hne_κPos : Nonempty κPos :=
    ((isPosProbVec_iff (fun j : κPos ↦ b j.1)).2
      ⟨fun j ↦ j.2, subtype_pos_sum_eq_one_sk hb⟩).nonempty
  have : Nonempty κ := ⟨hne_κPos.some.1⟩
  have hu₁ : ∀ i, (a i = 0 → (sinkhornUV K a b u₀ v₀ 1).1 i = 0) ∧
      (0 < a i → 0 < (sinkhornUV K a b u₀ v₀ 1).1 i) := fun i ↦ by
    simp only [sinkhornUV_succ_even _ _ _ _ _ Even.zero, sinkhornUV_zero,
      Matrix.sinkhornUpdate_apply, Matrix.mulVec, dotProduct]
    exact ⟨fun hai ↦ by simp [hai], fun hai ↦ div_pos hai
      (Finset.sum_pos (fun j _ ↦ mul_pos (hK i j) (hv₀ j)) Finset.univ_nonempty)⟩
  have ⟨m, hm_eq⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel hk2).symm⟩
  subst hm_eq
  induction m with
  | zero =>
    have hodd1 : ¬Even (1 : ℕ) := by decide
    refine ⟨fun i hai ↦ ?_, fun i hai ↦ ?_, fun j hbj ↦ ?_, fun j hbj ↦ ?_⟩
    · rw [sinkhornUV_succ_odd _ _ _ _ _ hodd1]; exact (hu₁ i).1 hai
    · rw [sinkhornUV_succ_odd _ _ _ _ _ hodd1]; exact (hu₁ i).2 hai
    · simp [sinkhornUV_succ_odd _ _ _ _ _ hodd1, Matrix.sinkhornUpdate_apply, hbj]
    · simp only [sinkhornUV_succ_odd _ _ _ _ _ hodd1, Matrix.sinkhornUpdate_apply,
        Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      refine div_pos hbj ?_; obtain ⟨i₀⟩ := hne_ιPos
      refine lt_of_lt_of_le (mul_pos (hK i₀.1 j) ((hu₁ i₀.1).2 i₀.2))
        (Finset.single_le_sum (f := fun i ↦ K i j * (sinkhornUV K a b u₀ v₀ 1).1 i)
          (fun i _ ↦ ?_) (Finset.mem_univ i₀.1))
      rcases eq_or_lt_of_le (ha_nonneg i) with hai0 | haipos
      · simp [(hu₁ i).1 hai0.symm]
      · exact mul_nonneg (hK i j).le ((hu₁ i).2 haipos).le
  | succ d ih =>
    obtain ⟨hu0, hupos, hv0, hvpos⟩ := ih (by omega)
    have heq : d + 1 + 2 = (d + 2) + 1 := by omega
    rw [heq]
    have hpar : Even (d + 2) ↔ Even d := by simp [Nat.even_add_one]
    by_cases hd : Even d
    · have hd2 : Even (d + 2) := hpar.mpr hd
      refine ⟨fun i hai ↦ ?_, fun i hai ↦ ?_, fun j hbj ↦ ?_, fun j hbj ↦ ?_⟩
      · simp [sinkhornUV_succ_even _ _ _ _ _ hd2, Matrix.sinkhornUpdate_apply, hai]
      · simp only [sinkhornUV_succ_even _ _ _ _ _ hd2, Matrix.sinkhornUpdate_apply,
          Matrix.mulVec, dotProduct]
        refine div_pos hai ?_; obtain ⟨j₀⟩ := hne_κPos
        refine lt_of_lt_of_le (mul_pos (hK i j₀.1) (hvpos j₀.1 j₀.2))
          (Finset.single_le_sum (f := fun j ↦ K i j * (sinkhornUV K a b u₀ v₀ (d + 2)).2 j)
            (fun j _ ↦ ?_) (Finset.mem_univ j₀.1))
        rcases eq_or_lt_of_le (hb_nonneg j) with hbj0 | hbjpos
        · simp [hv0 j hbj0.symm]
        · exact mul_nonneg (hK i j).le (hvpos j hbjpos).le
      · rw [sinkhornUV_succ_even _ _ _ _ _ hd2]; exact hv0 j hbj
      · rw [sinkhornUV_succ_even _ _ _ _ _ hd2]; exact hvpos j hbj
    · have hd2 : ¬Even (d + 2) := fun h ↦ hd (hpar.mp h)
      refine ⟨fun i hai ↦ ?_, fun i hai ↦ ?_, fun j hbj ↦ ?_, fun j hbj ↦ ?_⟩
      · rw [sinkhornUV_succ_odd _ _ _ _ _ hd2]; exact hu0 i hai
      · rw [sinkhornUV_succ_odd _ _ _ _ _ hd2]; exact hupos i hai
      · simp [sinkhornUV_succ_odd _ _ _ _ _ hd2, Matrix.sinkhornUpdate_apply, hbj]
      · simp only [sinkhornUV_succ_odd _ _ _ _ _ hd2, Matrix.sinkhornUpdate_apply,
          Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        refine div_pos hbj ?_; obtain ⟨i₀⟩ := hne_ιPos
        refine lt_of_lt_of_le (mul_pos (hK i₀.1 j) (hupos i₀.1 i₀.2))
          (Finset.single_le_sum (f := fun i ↦ K i j * (sinkhornUV K a b u₀ v₀ (d + 2)).1 i)
            (fun i _ ↦ ?_) (Finset.mem_univ i₀.1))
        rcases eq_or_lt_of_le (ha_nonneg i) with hai0 | haipos
        · simp [hu0 i hai0.symm]
        · exact mul_nonneg (hK i j).le (hupos i haipos).le

/-- Zero-marginal support reduction for the Sinkhorn algorithm (Remark 2.13,
`\eqref{entroKantilde}`): for `k ≥ 2`, `(u_k)_i = 0` when `a_i = 0`, `(v_k)_j = 0` when
`b_j = 0`, and on `{i // 0 < a i} × {j // 0 < b j}` the iterates `(u_{m+2}, v_{m+2})` coincide
with the Sinkhorn iterates started from `(u_2, v_2)` restricted to the positive supports. -/
theorem sinkhorn_zero_marginal_reduction [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : IsProbVec a) {b : κ → ℝ} (hb : IsProbVec b)
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j) :
    IsPosProbVec (fun i : {i : ι // 0 < a i} ↦ a i.1) ∧
      IsPosProbVec (fun j : {j : κ // 0 < b j} ↦ b j.1) ∧
      (∀ i : {i : ι // 0 < a i}, 0 < (sinkhornUV K a b u₀ v₀ 2).1 i.1) ∧
      (∀ j : {j : κ // 0 < b j}, 0 < (sinkhornUV K a b u₀ v₀ 2).2 j.1) ∧
      (∀ k ≥ 2,
        (∀ i, a i = 0 → (sinkhornUV K a b u₀ v₀ k).1 i = 0) ∧
        (∀ j, b j = 0 → (sinkhornUV K a b u₀ v₀ k).2 j = 0) ∧
        (∀ i j, a i = 0 ∨ b j = 0 → sinkhornPlanAt K a b u₀ v₀ k i j = 0)) ∧
      (∀ m : ℕ,
        (∀ i : {i : ι // 0 < a i},
          (sinkhornUV K a b u₀ v₀ (m + 2)).1 i.1 =
            (sinkhornUV (Matrix.of fun i' : {i // 0 < a i} ↦ fun j' : {j // 0 < b j} ↦ K i'.1 j'.1)
              (fun i' : {i // 0 < a i} ↦ a i'.1) (fun j' : {j // 0 < b j} ↦ b j'.1)
              (fun i' : {i // 0 < a i} ↦ (sinkhornUV K a b u₀ v₀ 2).1 i'.1)
              (fun j' : {j // 0 < b j} ↦ (sinkhornUV K a b u₀ v₀ 2).2 j'.1) m).1 i) ∧
        (∀ j : {j : κ // 0 < b j},
          (sinkhornUV K a b u₀ v₀ (m + 2)).2 j.1 =
            (sinkhornUV (Matrix.of fun i' : {i // 0 < a i} ↦ fun j' : {j // 0 < b j} ↦ K i'.1 j'.1)
              (fun i' : {i // 0 < a i} ↦ a i'.1) (fun j' : {j // 0 < b j} ↦ b j'.1)
              (fun i' : {i // 0 < a i} ↦ (sinkhornUV K a b u₀ v₀ 2).1 i'.1)
              (fun j' : {j // 0 < b j} ↦ (sinkhornUV K a b u₀ v₀ 2).2 j'.1) m).2 j) ∧
        marginalError (sinkhornPlanAt K a b u₀ v₀ (m + 2)) a b =
          marginalError
            (sinkhornPlanAt
              (Matrix.of fun i' : {i // 0 < a i} ↦ fun j' : {j // 0 < b j} ↦ K i'.1 j'.1)
              (fun i' : {i // 0 < a i} ↦ a i'.1) (fun j' : {j // 0 < b j} ↦ b j'.1)
              (fun i' : {i // 0 < a i} ↦ (sinkhornUV K a b u₀ v₀ 2).1 i'.1)
              (fun j' : {j // 0 < b j} ↦ (sinkhornUV K a b u₀ v₀ 2).2 j'.1) m)
            (fun i' : {i // 0 < a i} ↦ a i'.1) (fun j' : {j // 0 < b j} ↦ b j'.1)) := by
  classical
  let ιPos := {i : ι // 0 < a i}; let κPos := {j : κ // 0 < b j}
  let a_sub : ιPos → ℝ := fun i ↦ a i.1; let b_sub : κPos → ℝ := fun j ↦ b j.1
  let K_sub : Matrix ιPos κPos ℝ := Matrix.of fun i j ↦ K i.1 j.1
  let u₂_sub : ιPos → ℝ := fun i ↦ (sinkhornUV K a b u₀ v₀ 2).1 i.1
  let v₂_sub : κPos → ℝ := fun j ↦ (sinkhornUV K a b u₀ v₀ 2).2 j.1
  obtain ⟨ha_nonneg, _⟩ := (isProbVec_iff a).1 ha; obtain ⟨hb_nonneg, _⟩ := (isProbVec_iff b).1 hb
  have hsupp {k : ℕ} (hk2 : 2 ≤ k) := sinkhornUV_support_invariant ha hb hK hu₀ hv₀ hk2
  have huv_match : ∀ m : ℕ,
      (∀ i : ιPos, (sinkhornUV K a b u₀ v₀ (m + 2)).1 i.1 =
        (sinkhornUV K_sub a_sub b_sub u₂_sub v₂_sub m).1 i) ∧
      (∀ j : κPos, (sinkhornUV K a b u₀ v₀ (m + 2)).2 j.1 =
        (sinkhornUV K_sub a_sub b_sub u₂_sub v₂_sub m).2 j) := by
    intro m; induction m with
    | zero => exact ⟨fun _ ↦ by rw [sinkhornUV_zero], fun _ ↦ by rw [sinkhornUV_zero]⟩
    | succ d ih =>
      have heq : d + 1 + 2 = (d + 2) + 1 := by omega
      rw [heq]
      have hpar : Even (d + 2) ↔ Even d := by simp [Nat.even_add_one]
      by_cases hd : Even d
      · have hd2 : Even (d + 2) := hpar.mpr hd
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · simp only [sinkhornUV_succ_even _ _ _ _ _ hd2, sinkhornUV_succ_even _ _ _ _ _ hd,
            Matrix.sinkhornUpdate_apply, Matrix.mulVec, dotProduct, K_sub, Matrix.of_apply, a_sub]
          rw [sum_mul_eq_subtype_pos hb_nonneg (hsupp (by omega : 2 ≤ d + 2)).2.2.1]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [ih.2 j]
        · simp only [sinkhornUV_succ_even _ _ _ _ _ hd2, sinkhornUV_succ_even _ _ _ _ _ hd]
          exact ih.2 j
      · have hd2 : ¬Even (d + 2) := fun h ↦ hd (hpar.mp h)
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · simp only [sinkhornUV_succ_odd _ _ _ _ _ hd2, sinkhornUV_succ_odd _ _ _ _ _ hd]
          exact ih.1 i
        · simp only [sinkhornUV_succ_odd _ _ _ _ _ hd2, sinkhornUV_succ_odd _ _ _ _ _ hd,
            Matrix.sinkhornUpdate_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
            K_sub, Matrix.of_apply, b_sub]
          rw [sum_mul_eq_subtype_pos ha_nonneg (hsupp (by omega : 2 ≤ d + 2)).1]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [ih.1 i]
  refine ⟨(isPosProbVec_iff _).2 ⟨fun i ↦ i.2, subtype_pos_sum_eq_one_sk ha⟩,
    (isPosProbVec_iff _).2 ⟨fun j ↦ j.2, subtype_pos_sum_eq_one_sk hb⟩,
    fun i ↦ (hsupp le_rfl).2.1 i.1 i.2, fun j ↦ (hsupp le_rfl).2.2.2 j.1 j.2,
    fun k hk2 ↦ ?_, fun m ↦ ?_⟩
  · refine ⟨(hsupp hk2).1, (hsupp hk2).2.2.1, fun i j hij ↦ ?_⟩
    simp only [sinkhornPlanAt_apply]
    rcases hij with hai | hbj
    · simp [(hsupp hk2).1 i hai]
    · simp [(hsupp hk2).2.2.1 j hbj]
  · refine ⟨(huv_match m).1, (huv_match m).2, ?_⟩
    rw [marginalError_def, marginalError_def, l1NormVec_def, l1NormVec_def,
      l1NormVec_def, l1NormVec_def]
    have hrow_eq : ∑ i, |rowSums (sinkhornPlanAt K a b u₀ v₀ (m + 2)) i - a i| =
        ∑ i : ιPos, |rowSums (sinkhornPlanAt K_sub a_sub b_sub u₂_sub v₂_sub m) i - a_sub i| := by
      rw [sum_eq_subtype_pos_of_zero ha_nonneg (fun i hai ↦ by
        simp [hai, (hsupp (by omega : 2 ≤ m + 2)).1 i hai])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
      simp only [rowSums_apply, sinkhornPlanAt_apply, K_sub, Matrix.of_apply]
      rw [sum_mul_eq_subtype_pos hb_nonneg (hsupp (by omega : 2 ≤ m + 2)).2.2.1]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(huv_match m).1 i, (huv_match m).2 j]
    have hcol_eq : ∑ j, |colSums (sinkhornPlanAt K a b u₀ v₀ (m + 2)) j - b j| =
        ∑ j : κPos, |colSums (sinkhornPlanAt K_sub a_sub b_sub u₂_sub v₂_sub m) j - b_sub j| := by
      rw [sum_eq_subtype_pos_of_zero hb_nonneg (fun j hbj ↦ by
        simp [hbj, (hsupp (by omega : 2 ≤ m + 2)).2.2.1 j hbj])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
      simp only [colSums_apply, sinkhornPlanAt_apply]
      have hcomm : ∑ i, (sinkhornUV K a b u₀ v₀ (m + 2)).1 i * K i j.1 *
            (sinkhornUV K a b u₀ v₀ (m + 2)).2 j.1 =
          ∑ i, (K i j.1 * (sinkhornUV K a b u₀ v₀ (m + 2)).2 j.1) *
            (sinkhornUV K a b u₀ v₀ (m + 2)).1 i :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcomm, sum_mul_eq_subtype_pos ha_nonneg (hsupp (by omega : 2 ≤ m + 2)).1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(huv_match m).1 i, (huv_match m).2 j]; dsimp [K_sub, u₂_sub, v₂_sub]; ring
    rw [hrow_eq, hcol_eq]

/-- The `ℓ_∞` norm of the reduced positive-marginal cost matrix `C̃` is bounded by `‖C‖_∞`. -/
theorem linftyNormMat_sub_le [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : IsProbVec a) {b : κ → ℝ} (hb : IsProbVec b) (C : Matrix ι κ ℝ) :
    have : Nonempty {i : ι // 0 < a i} :=
      ((isPosProbVec_iff (fun i : {i : ι // 0 < a i} ↦ a i.1)).2
        ⟨fun i ↦ i.2, subtype_pos_sum_eq_one_sk ha⟩).nonempty
    have : Nonempty {j : κ // 0 < b j} :=
      ((isPosProbVec_iff (fun j : {j : κ // 0 < b j} ↦ b j.1)).2
        ⟨fun j ↦ j.2, subtype_pos_sum_eq_one_sk hb⟩).nonempty
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    linftyNormMat (Matrix.of fun (i : {i : ι // 0 < a i}) (j : {j : κ // 0 < b j}) ↦ C i.1 j.1) ≤
      linftyNormMat C := by
  intro _ _ _ _
  rw [linftyNormMat_def]; refine Finset.sup'_le _ _ fun p _ ↦ ?_
  simpa [Matrix.of_apply] using abs_le_linftyNormMat C p.1.1 p.2.1

/-- Any transport plan `P ∈ Π(a, b)` vanishes on rows/columns where `a_i = 0` or `b_j = 0`, and
restricts to a transport plan in `Π(ã, b̃)` with the same cost `⟨C, P⟩ = ⟨C̃, P̃⟩`. -/
theorem isTransportPlan_zero_support [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {P : Matrix ι κ ℝ} (hP : IsTransportPlan a b P) (C : Matrix ι κ ℝ) :
    (∀ i j, a i = 0 ∨ b j = 0 → P i j = 0) ∧
      IsTransportPlan (fun i : {i : ι // 0 < a i} ↦ a i.1) (fun j : {j : κ // 0 < b j} ↦ b j.1)
        (Matrix.of fun i j ↦ P i.1 j.1) ∧
      matInner C P =
        matInner (Matrix.of fun (i : {i : ι // 0 < a i}) (j : {j : κ // 0 < b j}) ↦ C i.1 j.1)
          (Matrix.of fun i j ↦ P i.1 j.1) := by
  obtain ⟨hP_nn, hP_marg⟩ := (isTransportPlan_iff a b P).1 hP
  rw [Matrix.hasMarginals_def] at hP_marg
  obtain ⟨hP_row, hP_col⟩ := hP_marg
  have hzero : ∀ i j, a i = 0 ∨ b j = 0 → P i j = 0 := by
    intro i j hij; rcases hij with hai | hbj
    · have hsum : ∑ j', P i j' = 0 := by simpa [hai] using hP_row i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hP_nn i j').mp hsum j (Finset.mem_univ j)
    · have hsum : ∑ i', P i' j = 0 := by simpa [hbj] using hP_col j
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hP_nn i' j).mp hsum i (Finset.mem_univ i)
  refine ⟨hzero, (isTransportPlan_iff _ _ _).2 ⟨fun i j ↦ hP_nn i.1 j.1,
    (Matrix.hasMarginals_def _ _ _).2 ⟨?_, ?_⟩⟩, ?_⟩
  · intro i; simp only [Matrix.of_apply]
    rw [← sum_eq_subtype_pos_of_zero hb fun j hbj ↦ hzero i.1 j (Or.inr hbj)]
    exact hP_row i.1
  · intro j; simp only [Matrix.of_apply]
    rw [← sum_eq_subtype_pos_of_zero ha fun i hai ↦ hzero i j.1 (Or.inl hai)]
    exact hP_col j.1
  · simp only [matInner_def, Matrix.of_apply]
    rw [sum_eq_subtype_pos_of_zero ha fun i hai ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [hzero i j (Or.inl hai)]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_subtype_pos_of_zero hb fun j hbj ↦ by simp [hzero i.1 j (Or.inr hbj)]]

/-- A plan `P* ∈ Π(a, b)` is Kantorovich-optimal for `(C, a, b)` if and only if its restriction
`P̃*` to `supp(a) × supp(b)` is Kantorovich-optimal for `(C̃, ã, b̃)` (`\eqref{entroKantilde}`). -/
theorem sinkhorn_zero_marginal_kantorovich_iff [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (C : Matrix ι κ ℝ) {Pstar : Matrix ι κ ℝ} (hPstar : IsTransportPlan a b Pstar) :
    IsKantorovichOptimal C a b Pstar ↔
      IsKantorovichOptimal
        (Matrix.of fun (i : {i : ι // 0 < a i}) (j : {j : κ // 0 < b j}) ↦ C i.1 j.1)
        (fun i : {i : ι // 0 < a i} ↦ a i.1) (fun j : {j : κ // 0 < b j} ↦ b j.1)
        (Matrix.of fun i j ↦ Pstar i.1 j.1) := by
  classical
  obtain ⟨_, hP_sub, hcost_eq⟩ := isTransportPlan_zero_support ha hb hPstar C
  rw [isKantorovichOptimal_iff, isKantorovichOptimal_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ⟨hP_sub, fun Q hQ ↦ ?_⟩, fun ⟨_, hmin⟩ ↦ ⟨hPstar, fun Q hQ ↦ ?_⟩⟩
  · obtain ⟨hQ_nn, hQ_marg⟩ := (isTransportPlan_iff _ _ Q).1 hQ
    rw [Matrix.hasMarginals_def] at hQ_marg
    obtain ⟨hQ_row, hQ_col⟩ := hQ_marg
    let Qext : Matrix ι κ ℝ := Matrix.of fun i j ↦
      if hi : 0 < a i then if hj : 0 < b j then Q ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
    have hQext_plan : IsTransportPlan a b Qext := by
      rw [isTransportPlan_iff]; refine ⟨fun i j ↦ ?_, (Matrix.hasMarginals_def _ _ _).2 ⟨?_, ?_⟩⟩
      · simp only [Qext, Matrix.of_apply]
        split_ifs <;> [exact hQ_nn _ _; exact le_rfl; exact le_rfl]
      · intro i; dsimp only [Qext]; simp only [Matrix.of_apply]
        by_cases hi : 0 < a i
        · simp only [hi, ↓reduceDIte]
          rw [sum_eq_subtype_pos_of_zero hb fun j hbj ↦ by simp [hbj]]
          have hsum :
              ∑ j : {j : κ // 0 < b j}, (if h : 0 < b j.1 then Q ⟨i, hi⟩ ⟨j.1, h⟩ else 0) =
              ∑ j : {j : κ // 0 < b j}, Q ⟨i, hi⟩ j :=
            Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
          rw [hsum]; exact hQ_row ⟨i, hi⟩
        · have hai : a i = 0 := le_antisymm (not_lt.mp hi) (ha i)
          simp [hai]
      · intro j; dsimp only [Qext]; simp only [Matrix.of_apply]
        by_cases hj : 0 < b j
        · rw [sum_eq_subtype_pos_of_zero ha fun i hai ↦ by simp [hai]]
          have hsum : ∑ i : {i : ι // 0 < a i},
              (if h : 0 < a i.1 then if h' : 0 < b j then Q ⟨i.1, h⟩ ⟨j, h'⟩ else 0 else 0) =
              ∑ i : {i : ι // 0 < a i}, Q i ⟨j, hj⟩ :=
            Finset.sum_congr rfl fun i _ ↦ by simp [i.2, hj]
          rw [hsum]; exact hQ_col ⟨j, hj⟩
        · have hbj : b j = 0 := le_antisymm (not_lt.mp hj) (hb j)
          simp [hbj]
    have hQext_cost : matInner C Qext = matInner
        (Matrix.of fun (i : {i : ι // 0 < a i}) (j : {j : κ // 0 < b j}) ↦ C i.1 j.1) Q := by
      rw [(isTransportPlan_zero_support ha hb hQext_plan C).2.2]
      dsimp only [Qext]; simp only [matInner_def, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [i.2, j.2]
    linarith [hmin Qext hQext_plan]
  · obtain ⟨_, hQ_sub, hQ_cost⟩ := isTransportPlan_zero_support ha hb hQ C
    linarith [hmin _ hQ_sub]

/-- When `P ≥ 0` vanishes off `supp(a) × supp(b)`, `roundMatrix P a b` also vanishes off
`supp(a) × supp(b)` and agrees with `roundMatrix P̃ ã b̃` on `supp(a) × supp(b)`. -/
theorem roundMatrix_zero_support_eq [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : IsProbVec a) {b : κ → ℝ} (hb : IsProbVec b)
    {P : Matrix ι κ ℝ} (hP_nn : ∀ i j, 0 ≤ P i j) (hP_zero : ∀ i j, a i = 0 ∨ b j = 0 → P i j = 0)
    (C : Matrix ι κ ℝ) :
    let ιPos := {i : ι // 0 < a i}
    let κPos := {j : κ // 0 < b j}
    let a_sub : ιPos → ℝ := fun i ↦ a i.1
    let b_sub : κPos → ℝ := fun j ↦ b j.1
    let P_sub : Matrix ιPos κPos ℝ := Matrix.of fun i j ↦ P i.1 j.1
    (∀ i j, a i = 0 ∨ b j = 0 → roundMatrix P a b i j = 0) ∧
      (∀ (i : ιPos) (j : κPos), roundMatrix P a b i.1 j.1 = roundMatrix P_sub a_sub b_sub i j) ∧
      matInner C (roundMatrix P a b) =
        matInner (Matrix.of fun (i : ιPos) (j : κPos) ↦ C i.1 j.1)
          (roundMatrix P_sub a_sub b_sub) := by
  classical
  intro ιPos κPos a_sub b_sub P_sub
  obtain ⟨ha_nn, ha_sum⟩ := (isProbVec_iff a).1 ha; obtain ⟨hb_nn, hb_sum⟩ := (isProbVec_iff b).1 hb
  have hP1_zero : ∀ i j, a i = 0 ∨ b j = 0 → roundStepOne P a i j = 0 := fun i j hij ↦ by
    simp [roundStepOne_apply, hP_zero i j hij]
  have hP2_zero : ∀ i j, a i = 0 ∨ b j = 0 → roundStepTwo P a b i j = 0 := fun i j hij ↦ by
    simp [roundStepTwo_apply, hP1_zero i j hij]
  have hrowP_eq : ∀ i : ιPos, rowSums P i.1 = rowSums P_sub i := fun i ↦ by
    simp only [rowSums_apply, P_sub, Matrix.of_apply]
    exact sum_eq_subtype_pos_of_zero hb_nn fun j hbj ↦ hP_zero i.1 j (Or.inr hbj)
  have hP1_eq : ∀ (i : ιPos) (j : κPos), roundStepOne P a i.1 j.1 = roundStepOne P_sub a_sub i j :=
    fun i j ↦ by simp only [roundStepOne_apply, roundRowScale_def, hrowP_eq i, a_sub, P_sub,
      Matrix.of_apply]
  have hcolP1_eq : ∀ j : κPos,
      colSums (roundStepOne P a) j.1 = colSums (roundStepOne P_sub a_sub) j := fun j ↦ by
      simp only [colSums_apply]
      rw [sum_eq_subtype_pos_of_zero ha_nn fun i hai ↦ hP1_zero i j.1 (Or.inl hai)]
      exact Finset.sum_congr rfl fun i _ ↦ hP1_eq i j
  have hP2_eq : ∀ (i : ιPos) (j : κPos),
      roundStepTwo P a b i.1 j.1 = roundStepTwo P_sub a_sub b_sub i j := fun i j ↦ by
    simp only [roundStepTwo_apply, roundColScale_def, hcolP1_eq j, hP1_eq i j, b_sub]
  have hrowP2_eq : ∀ i : ιPos,
      rowSums (roundStepTwo P a b) i.1 = rowSums (roundStepTwo P_sub a_sub b_sub) i := fun i ↦ by
    simp only [rowSums_apply]
    rw [sum_eq_subtype_pos_of_zero hb_nn fun j hbj ↦ hP2_zero i.1 j (Or.inr hbj)]
    exact Finset.sum_congr rfl fun j _ ↦ hP2_eq i j
  have hcolP2_eq : ∀ j : κPos,
      colSums (roundStepTwo P a b) j.1 = colSums (roundStepTwo P_sub a_sub b_sub) j := fun j ↦ by
    simp only [colSums_apply]
    rw [sum_eq_subtype_pos_of_zero ha_nn fun i hai ↦ hP2_zero i j.1 (Or.inl hai)]
    exact Finset.sum_congr rfl fun i _ ↦ hP2_eq i j
  have hl1_eq : l1NormVec (fun i ↦ a i - rowSums (roundStepTwo P a b) i) =
      l1NormVec (fun i : ιPos ↦ a_sub i - rowSums (roundStepTwo P_sub a_sub b_sub) i) := by
    rw [l1NormVec_def, l1NormVec_def]
    rw [sum_eq_subtype_pos_of_zero ha_nn fun i hai ↦ by
      have hr0 : ∑ j, roundStepTwo P a b i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hP2_zero i j (Or.inl hai)
      simp [rowSums_apply, hai, hr0]]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hrowP2_eq i]
  have hround_zero : ∀ i j, a i = 0 ∨ b j = 0 → roundMatrix P a b i j = 0 := by
    intro i j hij; rw [roundMatrix_apply]; rcases hij with hai | hbj
    · have hr0 : ∑ j', roundStepTwo P a b i j' = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ hP2_zero i j' (Or.inl hai)
      simp [hP2_zero i j (Or.inl hai), hai, hr0]
    · have hc0 : ∑ i', roundStepTwo P a b i' j = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ hP2_zero i' j (Or.inr hbj)
      simp [hP2_zero i j (Or.inr hbj), hbj, hc0]
  have hround_eq : ∀ (i : ιPos) (j : κPos),
      roundMatrix P a b i.1 j.1 = roundMatrix P_sub a_sub b_sub i j := fun i j ↦ by
    simp only [roundMatrix_apply, hP2_eq i j, hrowP2_eq i, hcolP2_eq j, hl1_eq, a_sub, b_sub]
  have hplan := roundMatrix_isTransportPlan ha_nn hb_nn (ha_sum.trans hb_sum.symm) hP_nn
  have hinner := (isTransportPlan_zero_support ha_nn hb_nn hplan C).2.2
  have hmat_eq : (Matrix.of fun (i : ιPos) (j : κPos) ↦ roundMatrix P a b i.1 j.1) =
      roundMatrix P_sub a_sub b_sub := Matrix.ext fun i j ↦ hround_eq i j
  rw [hmat_eq] at hinner
  exact ⟨hround_zero, hround_eq, hinner⟩

/-- End-to-end `ε`-accuracy complexity of the Sinkhorn algorithm when `a` and `b` may contain zero
entries (Remark 2.13, `\eqref{entroKantilde}`). -/
theorem sinkhorn_zero_marginal_complexity {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n → ℝ} (ha : IsProbVec a) (hb : IsProbVec b)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {Pstar : Matrix (Fin n) (Fin n) ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {M ε γ δ : ℝ} (hMpos : 0 < M) (hε : 0 < ε)
    (hM_ge : ∀ (i : {i : Fin n // 0 < a i}) (j : {j : Fin n // 0 < b j}), C i.1 j.1 ≤ M)
    (hγ_eq : γ = ε / (4 * Real.log n))
    (hδ_eq : δ = ε / (8 * M)) :
    let iterBound := Nat.ceil (128 * M ^ 2 * Real.log n / ε ^ 2) + 4
    ∃ k ≤ iterBound,
      IsTransportPlan a b
        (roundMatrix (sinkhornPlanAt (gibbsKernel C γ) a b (fun _ ↦ 1) (fun _ ↦ 1) k) a b) ∧
      matInner C
        (roundMatrix (sinkhornPlanAt (gibbsKernel C γ) a b (fun _ ↦ 1) (fun _ ↦ 1) k) a b) ≤
        matInner C Pstar + ε ∧
      k * n ^ 2 ≤ iterBound * n ^ 2 := by
  classical
  intro iterBound
  let ιPos := {i : Fin n // 0 < a i}; let κPos := {j : Fin n // 0 < b j}
  let a_sub : ιPos → ℝ := fun i ↦ a i.1; let b_sub : κPos → ℝ := fun j ↦ b j.1
  let C_sub : Matrix ιPos κPos ℝ := Matrix.of fun i j ↦ C i.1 j.1
  let K := gibbsKernel C γ
  let u₂_sub : ιPos → ℝ := fun i ↦ (sinkhornUV K a b (fun _ ↦ 1) (fun _ ↦ 1) 2).1 i.1
  let v₂_sub : κPos → ℝ := fun j ↦ (sinkhornUV K a b (fun _ ↦ 1) (fun _ ↦ 1) 2).2 j.1
  let Pstar_sub : Matrix ιPos κPos ℝ := Matrix.of fun i j ↦ Pstar i.1 j.1
  obtain ⟨ha_nn, ha_sum⟩ := (isProbVec_iff a).1 ha; obtain ⟨hb_nn, hb_sum⟩ := (isProbVec_iff b).1 hb
  obtain ⟨ha_sub, hb_sub, hu₂_pos, hv₂_pos, hsupp_all, hmatch_all⟩ :=
    sinkhorn_zero_marginal_reduction ha hb (gibbsKernel_pos C γ)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
  have : Nonempty ιPos := ha_sub.nonempty; have : Nonempty κPos := hb_sub.nonempty
  have hPstar_sub : IsKantorovichOptimal C_sub a_sub b_sub Pstar_sub :=
    (sinkhorn_zero_marginal_kantorovich_iff ha_nn hb_nn C
      ((isKantorovichOptimal_iff _ _ _ _).1 hPstar).1).mp hPstar
  have hKsub : (Matrix.of fun (i : ιPos) (j : κPos) ↦ K i.1 j.1) = gibbsKernel C_sub γ :=
    Matrix.ext fun i j ↦ by simp [K, gibbsKernel_apply, C_sub]
  have hiN : Fintype.card ιPos ≤ n :=
    (Fintype.card_subtype_le (fun i : Fin n ↦ 0 < a i)).trans_eq (Fintype.card_fin n)
  have hjN : Fintype.card κPos ≤ n :=
    (Fintype.card_subtype_le (fun j : Fin n ↦ 0 < b j)).trans_eq (Fintype.card_fin n)
  have hCsub_le_M : linftyNormMat C_sub ≤ M := by
    rw [linftyNormMat_def]; refine Finset.sup'_le _ _ fun p _ ↦ ?_
    simp only [C_sub, Matrix.of_apply, abs_of_nonneg (hC p.1.1 p.2.1)]
    exact hM_ge p.1 p.2
  obtain ⟨m, _, hm_le, _, hm_cost⟩ := sinkhorn_eps_complexity_rect ha_sub hb_sub
    (fun i j ↦ hC i.1 j.1) hPstar_sub hu₂_pos hv₂_pos hn hiN hjN hCsub_le_M hMpos hε hγ_eq hδ_eq
  let k := m + 2
  have hk_le : k ≤ iterBound := by dsimp [k, iterBound]; omega
  obtain ⟨hu_k0, hv_k0, hPk_zero⟩ := hsupp_all k (by omega : 2 ≤ k)
  obtain ⟨hum, hvm, _⟩ := hmatch_all m
  let Pk := sinkhornPlanAt K a b (fun _ ↦ 1) (fun _ ↦ 1) k
  let Pm_sub := sinkhornPlanAt (gibbsKernel C_sub γ) a_sub b_sub u₂_sub v₂_sub m
  have hPk_nn : ∀ i j, 0 ≤ Pk i j := by
    intro i j; dsimp only [Pk]; rcases eq_or_lt_of_le (ha_nn i) with hai0 | haipos
    · rw [hPk_zero i j (Or.inl hai0.symm)]
    · rcases eq_or_lt_of_le (hb_nn j) with hbj0 | hbjpos
      · rw [hPk_zero i j (Or.inr hbj0.symm)]
      · obtain ⟨_, hu_kpos, _, hv_kpos⟩ :=
          sinkhornUV_support_invariant ha hb (gibbsKernel_pos C γ)
            (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (by omega : 2 ≤ k)
        simp only [sinkhornPlanAt_apply]
        exact (mul_pos (mul_pos (hu_kpos i haipos) (gibbsKernel_pos C γ i j))
          (hv_kpos j hbjpos)).le
  have hPk_sub_eq : (Matrix.of fun (i : ιPos) (j : κPos) ↦ Pk i.1 j.1) = Pm_sub := by
    ext i j
    dsimp only [Pk, Pm_sub, k, K]
    simp only [Matrix.of_apply, sinkhornPlanAt_apply, hum i, hvm j]
    have hKeq : (Matrix.of fun (i' : ιPos) (j' : κPos) ↦ gibbsKernel C γ i'.1 j'.1) =
        gibbsKernel C_sub γ := hKsub
    have hKij : gibbsKernel C γ i.1 j.1 = gibbsKernel C_sub γ i j := by
      simpa using congr_fun (congr_fun hKeq i) j
    rw [hKeq, hKij]
  have hplan := roundMatrix_isTransportPlan ha_nn hb_nn (ha_sum.trans hb_sum.symm) hPk_nn
  obtain ⟨_, _, hround_inner⟩ := roundMatrix_zero_support_eq ha hb hPk_nn hPk_zero C
  rw [hPk_sub_eq] at hround_inner
  have hPstar_cost := (isTransportPlan_zero_support ha_nn hb_nn
    ((isKantorovichOptimal_iff _ _ _ _).1 hPstar).1 C).2.2
  have hCsub_def : (fun (i : ιPos) (j : κPos) ↦ C i.1 j.1) = C_sub := rfl
  rw [hCsub_def] at hm_cost
  have hcost : matInner C (roundMatrix Pk a b) ≤ matInner C Pstar + ε := by
    dsimp only [Pm_sub, a_sub, b_sub, Pstar_sub, u₂_sub, v₂_sub, K] at hround_inner hPstar_cost
    linarith
  exact ⟨k, hk_le, hplan, hcost, Nat.mul_le_mul_right _ hk_le⟩

end ZeroMarginalSupport

end Papers.arxiv_2305_14939
