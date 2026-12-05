

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, "Exact
   convergence rate of the last iterate in subgradient methods", arXiv:2307.11134v1,
   https://arxiv.org/abs/2307.11134v1. Original paper copyright (c) 2023 Moslem Zamani, François
   Glineur, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11134.ConstantStepSize

/-!
# Constant Step-Length Projected Subgradient Last-Iterate Convergence

Constant normalized step-length schedules `t_k = t * R` for projected normalized subgradient
descent, the parameterized last-iterate convergence inequality via backward moving-reference
weights, the exact piecewise worst-case last-iterate rate `B * R * constStepLastRate N t`, optimal
constant step-length bounds at `optConstStep N` (including logarithmic asymptotics for `1 ≤ N`),
and a `[Nontrivial H]` non-vacuity witness.

## Main declarations

- **Constant normalized step-length schedule**:
  `Papers.arxiv_2307_11134.constNormLength`, `Papers.arxiv_2307_11134.constNormLength_def`,
  `Papers.arxiv_2307_11134.constNormLength_apply`.
- **Parameterized & exact last-iterate convergence rates**:
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormLength_of_alpha`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormLength`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormLength_of_le`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormLength_of_ge`.
- **Optimal constant step-length bounds and witness**:
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optConstLength`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optConstLength_log`,
  `Papers.arxiv_2307_11134.exists_constNormLength_traj_witness`.

## Source correspondence

Read against Section 4 of `subgradient-last-arxiv.tex`
(Moslem Zamani and François Glineur, *Exact convergence rate of the last iterate in subgradient
methods*, arXiv:2307.11134v1); see `README.md#formalization-notes` for Hilbert-space domain and
expository proof notes:
- Algorithm 3: `Papers.arxiv_2307_11134.constNormLength` with `Optimization.IsProjNormSubgradTraj`.
- Theorem 4.1 (lines 523–566):
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormLength_of_alpha`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormLength`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormLength_of_le`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormLength_of_ge`.
- Optimal constant step-length specialization (Section 3.4 & Section 4):
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optConstLength`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optConstLength_log`.
-/

@[expose] public section

open Set BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2307_11134

private lemma finset_Icc_one_succ_recip (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma le_recipStepSeq {α : ℝ} (hα : 0 < α) (k : ℕ) : α ≤ recipStepSeq α k := by
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact le_rfl
    | succ n =>
      rw [recipStepSeq_add_two]
      exact ih.trans (le_add_of_nonneg_right (inv_nonneg.mpr (recipStepSeq_pos hα (n + 1)).le))

private lemma one_le_recipStepSeq {α : ℝ} (hα : 1 ≤ α) (k : ℕ) : 1 ≤ recipStepSeq α k :=
  hα.trans (le_recipStepSeq (lt_of_lt_of_le zero_lt_one hα) k)

private lemma stdRecipStepSeq_pos (k : ℕ) : 0 < stdRecipStepSeq k :=
  recipStepSeq_pos zero_lt_one k

private lemma recipStepSeq_succ_sq_eq {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (recipStepSeq α (k + 1)) ^ 2 =
      α ^ 2 + 2 * (k : ℝ) + ∑ i ∈ Finset.Icc 1 k, ((recipStepSeq α i) ^ 2)⁻¹ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hs_pos : 0 < recipStepSeq α (m + 1) := recipStepSeq_pos hα (m + 1)
    rw [recipStepSeq_add_two, add_sq, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one, inv_pow,
      finset_Icc_one_succ_recip m, Finset.sum_insert (by simp)]
    push_cast; linarith [ih]

/-! ### 1. Constant normalized step-length schedule -/

/-- Constant normalized step-length schedule `k ↦ t * R` scaling the initial distance bound `R`
by the dimensionless step-length parameter `t`. -/
noncomputable def constNormLength (R t : ℝ) : ℕ → ℝ := fun _ ↦ t * R

/-- Definitional unfolding of `constNormLength`. -/
theorem constNormLength_def (R t : ℝ) : constNormLength R t = fun _ ↦ t * R := rfl

@[simp, grind =]
theorem constNormLength_apply (R t : ℝ) (k : ℕ) : constNormLength R t k = t * R := rfl

/-! ### 2. Backward step-length moving-reference weights -/

section StepLengthWeights

private lemma finset_Icc_insert_left_len {a b : ℕ} (hab : a ≤ b) :
    Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma finset_Icc_succ_right_len {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private noncomputable def auxLenInvWeight (N : ℕ) (γ : ℕ → ℝ) (α : ℝ) : ℕ → ℝ
  | 0 => α
  | r + 1 => auxLenInvWeight N γ α r + γ (N - r) / auxLenInvWeight N γ α r

private noncomputable def lenRefWeight (N : ℕ) (γ : ℕ → ℝ) (α : ℝ) (k : ℕ) : ℝ :=
  if k ≤ N then (auxLenInvWeight N γ α (N - k))⁻¹ else α

private lemma recipStepSeq_le_auxLenInvWeight {N : ℕ} {γ : ℕ → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (hγ : ∀ k ∈ Finset.Icc 1 N, 1 ≤ γ k) {r : ℕ} (hr : r ≤ N) :
    recipStepSeq α (r + 1) ≤ auxLenInvWeight N γ α r := by
  induction r with
  | zero => simp [auxLenInvWeight]
  | succ m ih =>
    have hm_mem : N - m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hx_one : 1 ≤ recipStepSeq α (m + 1) := one_le_recipStepSeq hα (m + 1)
    have hx_pos : 0 < recipStepSeq α (m + 1) := lt_of_lt_of_le zero_lt_one hx_one
    have hx_sq : 1 ≤ (recipStepSeq α (m + 1)) ^ 2 := by nlinarith
    have hstep :=
      add_div_le_add_div zero_le_one (hγ (N - m) hm_mem) hx_pos (ih (by omega)) hx_sq
    rw [recipStepSeq_add_two]
    rw [one_div] at hstep
    simpa [auxLenInvWeight] using hstep

private lemma one_le_auxLenInvWeight {N : ℕ} {γ : ℕ → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (hγ : ∀ k ∈ Finset.Icc 1 N, 1 ≤ γ k) {r : ℕ} (hr : r ≤ N) :
    1 ≤ auxLenInvWeight N γ α r :=
  (one_le_recipStepSeq hα (r + 1)).trans (recipStepSeq_le_auxLenInvWeight hα hγ hr)

private lemma lenRefWeight_pos {N : ℕ} {γ : ℕ → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (hγ : ∀ k ∈ Finset.Icc 1 N, 1 ≤ γ k) (k : ℕ) :
    0 < lenRefWeight N γ α k := by
  dsimp only [lenRefWeight]
  split_ifs with hk
  · exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_auxLenInvWeight hα hγ (Nat.sub_le N k)))
  · exact lt_of_lt_of_le zero_lt_one hα

private lemma lenRefWeight_le_inv_recipStepSeq {N : ℕ} {γ : ℕ → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (hγ : ∀ k ∈ Finset.Icc 1 N, 1 ≤ γ k) {k : ℕ} (hk : k ≤ N) :
    lenRefWeight N γ α k ≤ (recipStepSeq α (N + 1 - k))⁻¹ := by
  simp only [lenRefWeight, hk, ↓reduceIte]
  rw [show N + 1 - k = (N - k) + 1 by omega]
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  exact inv_anti₀ (recipStepSeq_pos hα_pos (N - k + 1))
    (recipStepSeq_le_auxLenInvWeight hα hγ (Nat.sub_le N k))

private lemma lenRefWeight_mono {N : ℕ} {γ : ℕ → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (hγ : ∀ k ∈ Finset.Icc 1 N, 1 ≤ γ k) {k : ℕ} (hk : k ≤ N) :
    lenRefWeight N γ α k ≤ lenRefWeight N γ α (k + 1) := by
  rcases eq_or_lt_of_le hk with hk_eq | hlt
  · rw [hk_eq]
    simp only [lenRefWeight, le_rfl, ↓reduceIte, Nat.sub_self, auxLenInvWeight,
      show ¬(N + 1 ≤ N) by omega]
    exact (inv_le_one_of_one_le₀ hα).trans hα
  · have hk1 : k + 1 ≤ N := hlt
    simp only [lenRefWeight, hk, hk1, ↓reduceIte]
    have hm1_pos : 0 < auxLenInvWeight N γ α (N - (k + 1)) :=
      lt_of_lt_of_le zero_lt_one (one_le_auxLenInvWeight hα hγ (Nat.sub_le N (k + 1)))
    have hsub_eq : N - k = (N - (k + 1)) + 1 := by omega
    have hidx : N - (N - (k + 1)) = k + 1 := by omega
    have hγ_nn : 0 ≤ γ (k + 1) :=
      zero_le_one.trans (hγ (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk1⟩))
    have hle : auxLenInvWeight N γ α (N - (k + 1)) ≤ auxLenInvWeight N γ α (N - k) := by
      rw [hsub_eq]
      dsimp only [auxLenInvWeight]
      rw [hidx]
      exact le_add_of_nonneg_right (div_nonneg hγ_nn hm1_pos.le)
    exact inv_anti₀ hm1_pos hle

private lemma sum_mul_lenRefWeight {N : ℕ} {hEff γ : ℕ → ℝ} {α η : ℝ}
    (hh_last : hEff (N + 1) = η) (hh_eq : ∀ i ∈ Finset.Icc 1 N, hEff i = η * γ i)
    {d : ℕ} (hd : d ≤ N) :
    ∑ i ∈ Finset.Icc (N + 1 - d) (N + 1), hEff i * lenRefWeight N γ α i =
      η * auxLenInvWeight N γ α d := by
  induction d with
  | zero =>
    simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, hh_last, lenRefWeight,
      show ¬(N + 1 ≤ N) by omega, ↓reduceIte, auxLenInvWeight]
  | succ r ih =>
    set m : ℕ := N + 1 - (r + 1)
    have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm_le : m ≤ N := (Finset.mem_Icc.mp hm_mem).2
    have hm_succ : m + 1 = N + 1 - r := by omega
    have hsub_r : N - m = r := by omega
    have hN_sub : N - r = m := by omega
    rw [finset_Icc_insert_left_len (show m ≤ N + 1 by omega), Finset.sum_insert (by simp),
      hm_succ, ih (by omega), hh_eq m hm_mem]
    simp only [lenRefWeight, hm_le, ↓reduceIte, hsub_r, auxLenInvWeight, hN_sub]
    ring

private lemma subgradRefCoeff_lenRefWeight_eq_zero {N : ℕ} {hEff γ : ℕ → ℝ} {α η : ℝ}
    (hα : 1 ≤ α) (hγ : ∀ k ∈ Finset.Icc 1 N, 1 ≤ γ k) (hh_last : hEff (N + 1) = η)
    (hh_eq : ∀ i ∈ Finset.Icc 1 N, hEff i = η * γ i) {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    subgradRefCoeff N hEff (lenRefWeight N γ α) k = 0 := by
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  set r : ℕ := N - k
  have hr1_le : r + 1 ≤ N := by omega
  have hsum_idx : N + 1 - (r + 1) = k := by omega
  have hsum := sum_mul_lenRefWeight (α := α) hh_last hh_eq hr1_le
  rw [hsum_idx] at hsum
  have hk_pred : k - 1 ≤ N := by omega
  have hk_pred_sub : N - (k - 1) = r + 1 := by omega
  have hvk : lenRefWeight N γ α k = (auxLenInvWeight N γ α r)⁻¹ := by
    simp [lenRefWeight, hkN, r]
  have hvk_pred : lenRefWeight N γ α (k - 1) = (auxLenInvWeight N γ α (r + 1))⁻¹ := by
    simp [lenRefWeight, hk_pred, hk_pred_sub]
  have ha_pos : 0 < auxLenInvWeight N γ α r :=
    lt_of_lt_of_le zero_lt_one (one_le_auxLenInvWeight hα hγ (Nat.sub_le N k))
  have hb_pos : 0 < auxLenInvWeight N γ α (r + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_auxLenInvWeight hα hγ hr1_le)
  have hrec : auxLenInvWeight N γ α (r + 1) =
      auxLenInvWeight N γ α r + γ k / auxLenInvWeight N γ α r := by
    dsimp only [auxLenInvWeight]
    rw [show N - r = k by omega]
  rw [subgradRefCoeff_def, hsum, hh_eq k hk, hvk, hvk_pred]
  set a : ℝ := auxLenInvWeight N γ α r
  set b : ℝ := auxLenInvWeight N γ α (r + 1)
  have hvanish : γ k * (a⁻¹) ^ 2 - (a⁻¹ - b⁻¹) * b = 0 := by
    field_simp [ha_pos.ne', hb_pos.ne']
    rw [hrec]
    field_simp [ha_pos.ne']
    ring
  calc η * γ k * (a⁻¹) ^ 2 - (a⁻¹ - b⁻¹) * (η * b)
      = η * (γ k * (a⁻¹) ^ 2 - (a⁻¹ - b⁻¹) * b) := by ring
    _ = 0 := by rw [hvanish, mul_zero]

private lemma subgradRefCoeff_lenRefWeight_last {N : ℕ} {hEff γ : ℕ → ℝ} {α η : ℝ}
    (hα : 1 ≤ α) (hh_last : hEff (N + 1) = η) :
    subgradRefCoeff N hEff (lenRefWeight N γ α) (N + 1) = η := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  rw [subgradRefCoeff_last, hh_last]
  simp only [lenRefWeight, show ¬(N + 1 ≤ N) by omega, ↓reduceIte, le_rfl, Nat.sub_self,
    auxLenInvWeight]
  rw [mul_assoc, mul_inv_cancel₀ hα_pos.ne', mul_one]

private lemma sum_lenRefWeight_sq_le {N : ℕ} {γ : ℕ → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (hγ : ∀ k ∈ Finset.Icc 1 N, 1 ≤ γ k) :
    ∑ k ∈ Finset.Icc 1 (N + 1), (lenRefWeight N γ α k) ^ 2 ≤
      (recipStepSeq α (N + 1)) ^ 2 - 2 * (N : ℝ) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  rw [finset_Icc_succ_right_len (Nat.le_add_left 1 N), Finset.sum_insert (by simp)]
  have hv_last : lenRefWeight N γ α (N + 1) = α := by
    simp [lenRefWeight, show ¬(N + 1 ≤ N) by omega]
  have hsum_prefix : ∑ k ∈ Finset.Icc 1 N, (lenRefWeight N γ α k) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 N, ((recipStepSeq α (N + 1 - k)) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hvk_pos : 0 < lenRefWeight N γ α k := lenRefWeight_pos hα hγ k
    have hvk_le := lenRefWeight_le_inv_recipStepSeq hα hγ hkN
    have hsq : (lenRefWeight N γ α k) ^ 2 ≤ ((recipStepSeq α (N + 1 - k))⁻¹) ^ 2 :=
      sq_le_sq' (by linarith) hvk_le
    rwa [inv_pow] at hsq
  have hbij_sq : ∑ k ∈ Finset.Icc 1 N, ((recipStepSeq α (N + 1 - k)) ^ 2)⁻¹ =
      ∑ j ∈ Finset.Icc 1 N, ((recipStepSeq α j) ^ 2)⁻¹ := by
    refine Finset.sum_bij (fun k _ ↦ N + 1 - k)
      (fun k hk ↦ by
        obtain ⟨a, b⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := (Finset.mem_Icc.mp hk₁).2; have := (Finset.mem_Icc.mp hk₂).2; omega)
      (fun j hj ↦ by
        obtain ⟨a, b⟩ := Finset.mem_Icc.mp hj
        exact ⟨N + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hv_last]
  linarith [recipStepSeq_succ_sq_eq hα_pos N]

end StepLengthWeights

/-! ### 3. Hilbert-space last-iterate convergence and optimal constant step-length bounds -/

section HilbertConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Parameterized last-iterate suboptimality bound along a constant normalized step-length
projected subgradient trajectory on a closed convex set `X` for any `1 ≤ α` and `0 < t`. -/
theorem last_iterate_sub_le_constNormLength_of_alpha {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R t α : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjNormSubgradTraj X f N (constNormLength R t) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hα : 1 ≤ α) (ht : 0 < t) :
    f (x (N + 1)) - f xHat ≤
      B * R * ((1 / 2) * (recipStepSeq α (N + 1) * Real.sqrt t -
        1 / (recipStepSeq α (N + 1) * Real.sqrt t)) ^ 2 + 1 - (N : ℝ) * t) := by
  have hB_nn : 0 ≤ B := hb.nonneg htraj.nonempty hsub
  have hR_nn : 0 ≤ R := (norm_nonneg (x 1 - xHat)).trans hR
  have hx_last : x (N + 1) ∈ X := htraj.mem_of_le hclosed hconv (by simp)
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · simp only [zero_mul]
    linarith [hb.eq_of_zero hsub hx_last hxHat]
  · rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
    · simp only [mul_zero, zero_mul]
      have hx1_eq : x 1 = xHat := sub_eq_zero.mp (norm_le_zero_iff.mp hR)
      have hx_eq : x (N + 1) = x 1 :=
        htraj.eq_init_of_forall_step_eq_zero (fun k _ ↦ by simp) (by simp)
      rw [hx_eq, hx1_eq, sub_self]
    · set η : ℝ := t * R / B
      have hη_pos : 0 < η := by positivity
      obtain ⟨gLast, hgLast⟩ := isSubdifferentiableOn_iff.mp hsub (x (N + 1)) hx_last
      let gExt : ℕ → H := fun k ↦ if k = N + 1 then gLast else g k
      let hEff : ℕ → ℝ := fun k ↦
        if k = N + 1 then η
        else @ite ℝ (g k = 0) (Classical.propDecidable _) η (t * R / ‖g k‖)
      let γ : ℕ → ℝ := fun k ↦ hEff k / η
      obtain ⟨hx1, hg_mem, hstep⟩ := isProjSubgradTraj_iff.mp (htraj.isProjSubgradTraj (fun _ ↦ η))
      have htraj_ext : IsProjSubgradTraj X f N hEff x gExt := isProjSubgradTraj_iff.mpr
        ⟨hx1, fun k hk ↦ by
          have hk_ne : k ≠ N + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
          simpa [gExt, hk_ne] using hg_mem k hk, fun k hk ↦ by
          have hk_ne : k ≠ N + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
          simpa [hEff, gExt, hk_ne] using hstep k hk⟩
      have hgLast_mem : gExt (N + 1) ∈ hilbertSubdiff f (x (N + 1)) := by simp [gExt, hgLast]
      have hhEff_last : hEff (N + 1) = η := by simp [hEff]
      have hhEff_eq : ∀ i ∈ Finset.Icc 1 N, hEff i = η * γ i := fun i _ ↦ by
        dsimp only [γ]; rw [mul_div_cancel₀ _ hη_pos.ne']
      have hγ_ge_one : ∀ k ∈ Finset.Icc 1 N, 1 ≤ γ k := fun k hk ↦ by
        obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        have hk_ne : k ≠ N + 1 := by omega
        have hxk : x k ∈ X := htraj.mem_of_le hclosed hconv (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
        have hgk_le : ‖g k‖ ≤ B := hasBoundedSubgradOn_iff.mp hb (x k) hxk (g k) (htraj.2.1 k hk)
        dsimp only [γ, hEff]; simp only [hk_ne, ↓reduceIte]
        by_cases hg0 : g k = 0
        · simp [hg0, hη_pos.ne']
        · simp only [hg0, ↓reduceIte]
          exact (one_le_div hη_pos).mpr
            (div_le_div_of_nonneg_left (mul_pos ht hR_pos).le (norm_pos_iff.mpr hg0) hgk_le)
      have hhEff_nn : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ hEff k := fun k _ ↦ by
        dsimp only [hEff]; split_ifs <;> positivity
      set v := lenRefWeight N γ α
      have hv0 : 0 < v 0 := lenRefWeight_pos hα hγ_ge_one 0
      have hv_mono : ∀ k ≤ N, v k ≤ v (k + 1) := fun k hk ↦ lenRefWeight_mono hα hγ_ge_one hk
      have hgap := weighted_subgrad_ref_gap_ineq (v := v) hclosed (hsub.convexOn hconv) hxHat
        htraj_ext hgLast_mem hhEff_nn hv0 hv_mono
      have hlhs : ∑ k ∈ Finset.Icc 1 (N + 1),
          subgradRefCoeff N hEff v k * (f (x k) - f xHat) = η * (f (x (N + 1)) - f xHat) := by
        rw [finset_Icc_succ_right_len (Nat.le_add_left 1 N), Finset.sum_insert (by simp),
          subgradRefCoeff_lenRefWeight_last hα hhEff_last,
          Finset.sum_eq_zero fun k hk ↦ by
            rw [subgradRefCoeff_lenRefWeight_eq_zero hα hγ_ge_one hhEff_last hhEff_eq hk,
              zero_mul],
          add_zero]
      have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
      set S : ℝ := recipStepSeq α (N + 1)
      have hS_pos : 0 < S := recipStepSeq_pos hα_pos (N + 1)
      have hv0_le : v 0 ≤ S⁻¹ := by
        simpa [S] using lenRefWeight_le_inv_recipStepSeq hα hγ_ge_one (Nat.zero_le N)
      have hv0_sq : (v 0) ^ 2 ≤ (S⁻¹) ^ 2 := sq_le_sq' (by linarith) hv0_le
      have hR_sq : ‖x 1 - xHat‖ ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x 1 - xHat)]) hR
      have hinit_le : (v 0) ^ 2 / 2 * ‖x 1 - xHat‖ ^ 2 ≤ (S⁻¹) ^ 2 / 2 * R ^ 2 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg ‖x 1 - xHat‖]
      have hterm_quad : ∀ k ∈ Finset.Icc 1 (N + 1),
          (hEff k) ^ 2 * ‖gExt k‖ ^ 2 ≤ (t * R) ^ 2 := fun k hk ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | hlt
        · have hgLast_le : ‖gLast‖ ≤ B :=
            hasBoundedSubgradOn_iff.mp hb (x (N + 1)) hx_last gLast hgLast
          have hgLast_sq : ‖gLast‖ ^ 2 ≤ B ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg gLast, hgLast_le]) hgLast_le
          have hstep_sq : η ^ 2 * B ^ 2 = (t * R) ^ 2 := by dsimp only [η]; field_simp [hB_pos.ne']
          simp only [hEff, gExt, ↓reduceIte]
          nlinarith [sq_nonneg η]
        · have hk_ne : k ≠ N + 1 := by omega
          simp only [hEff, gExt, hk_ne, ↓reduceIte]
          by_cases hg0 : g k = 0
          · simp only [hg0, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, mul_zero]
            exact sq_nonneg (t * R)
          · simp only [hg0, ↓reduceIte]
            have hgn : ‖g k‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
            have hprod : (t * R / ‖g k‖) ^ 2 * ‖g k‖ ^ 2 = (t * R) ^ 2 := by field_simp [hgn]
            exact hprod.le
      have hsum_v_le : ∑ k ∈ Finset.Icc 1 (N + 1), (v k) ^ 2 ≤ S ^ 2 - 2 * (N : ℝ) :=
        sum_lenRefWeight_sq_le hα hγ_ge_one
      have hg_sq : ∑ k ∈ Finset.Icc 1 (N + 1), (hEff k) ^ 2 * (v k) ^ 2 * ‖gExt k‖ ^ 2 ≤
          (t * R) ^ 2 * (S ^ 2 - 2 * (N : ℝ)) := by
        have hterm_le : ∑ k ∈ Finset.Icc 1 (N + 1), (hEff k) ^ 2 * (v k) ^ 2 * ‖gExt k‖ ^ 2 ≤
            (t * R) ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (v k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hq := mul_le_mul_of_nonneg_right (hterm_quad k hk) (sq_nonneg (v k))
          linarith
        exact hterm_le.trans (mul_le_mul_of_nonneg_left hsum_v_le (sq_nonneg (t * R)))
      rw [hlhs] at hgap
      have hcomb : η * (f (x (N + 1)) - f xHat) ≤
          (S⁻¹) ^ 2 / 2 * R ^ 2 + (1 / 2) * ((t * R) ^ 2 * (S ^ 2 - 2 * (N : ℝ))) := by
        linarith
      have hdiv : f (x (N + 1)) - f xHat ≤
          ((S⁻¹) ^ 2 / 2 * R ^ 2 + (1 / 2) * ((t * R) ^ 2 * (S ^ 2 - 2 * (N : ℝ)))) / η :=
        (le_div_iff₀ hη_pos).mpr (by linarith [hcomb])
      have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hst_sq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      have halg :
          ((S⁻¹) ^ 2 / 2 * R ^ 2 + (1 / 2) * ((t * R) ^ 2 * (S ^ 2 - 2 * (N : ℝ)))) / η =
            B * R * ((1 / 2) * (S * Real.sqrt t - 1 / (S * Real.sqrt t)) ^ 2 + 1 -
              (N : ℝ) * t) := by
        dsimp only [η]
        field_simp [hB_pos.ne', hR_pos.ne', ht.ne', hS_pos.ne', hst_pos.ne']
        rw [hst_sq]
        ring
      linarith [hdiv, halg]

/-- Exact worst-case last-iterate suboptimality bound `B * R * constStepLastRate N t` along any
constant normalized step-length projected subgradient trajectory on a closed convex set `X` for an
arbitrary feasible reference point `xHat ∈ X`. -/
theorem last_iterate_sub_le_constNormLength {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R t : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjNormSubgradTraj X f N (constNormLength R t) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (ht : 0 < t) :
    f (x (N + 1)) - f xHat ≤ B * R * constStepLastRate N t := by
  obtain ⟨α, hα, hrate⟩ := exists_ge_one_recipStepSeq_rate_eq_constStepLastRate (N := N) ht
  rw [← hrate]
  exact last_iterate_sub_le_constNormLength_of_alpha hclosed hconv hsub hb hxHat htraj hR hα ht

/-- Short-step last-iterate convergence bound `B * R * (1 - N * t)` along a constant normalized
step-length projected subgradient trajectory when `0 < t ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`. -/
theorem last_iterate_sub_le_constNormLength_of_le {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R t : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjNormSubgradTraj X f N (constNormLength R t) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (ht : 0 < t) (ht_le : t ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹) :
    f (x (N + 1)) - f xHat ≤ B * R * (1 - (N : ℝ) * t) := by
  rw [← constStepLastRate_of_le ht_le]
  exact last_iterate_sub_le_constNormLength hclosed hconv hsub hb hxHat htraj hR ht

/-- Long-step last-iterate convergence bound along a constant normalized step-length projected
subgradient trajectory when `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ t`. -/
theorem last_iterate_sub_le_constNormLength_of_ge {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R t : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjNormSubgradTraj X f N (constNormLength R t) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (ht_ge : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ t) :
    f (x (N + 1)) - f xHat ≤
      B * R * (((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ)) * t +
        1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * t)) := by
  have ht : 0 < t :=
    (inv_pos.mpr (sq_pos_of_pos (stdRecipStepSeq_pos (N + 1)))).trans_le ht_ge
  rw [← constStepLastRate_of_ge ht_ge]
  exact last_iterate_sub_le_constNormLength hclosed hconv hsub hb hxHat htraj hR ht

/-- Last-iterate convergence rate `B * R * √(1 - 2 * N / (stdRecipStepSeq (N + 1)) ^ 2)` at the
optimal constant step-length parameter `optConstStep N`. -/
theorem last_iterate_sub_le_optConstLength {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjNormSubgradTraj X f N (constNormLength R (optConstStep N)) x g)
    (hR : ‖x 1 - xHat‖ ≤ R) :
    f (x (N + 1)) - f xHat ≤
      B * R * Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) := by
  rw [← constStepLastRate_optConstStep N]
  exact last_iterate_sub_le_constNormLength hclosed hconv hsub hb hxHat htraj hR
    (optConstStep_pos N)

/-- Logarithmic optimal constant step-length bound
`f (x (N + 1)) - f xHat ≤ (B * R / √(N + 1)) * √(1 + (1 / 4) * Real.log N)` for `1 ≤ N`. -/
theorem last_iterate_sub_le_optConstLength_log {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjNormSubgradTraj X f N (constNormLength R (optConstStep N)) x g)
    (hR : ‖x 1 - xHat‖ ≤ R) (hN : 1 ≤ N) :
    f (x (N + 1)) - f xHat ≤
      (B * R / Real.sqrt ((N : ℝ) + 1)) * Real.sqrt (1 + (1 / 4) * Real.log (N : ℝ)) := by
  have hbase := last_iterate_sub_le_optConstLength hclosed hconv hsub hb hxHat htraj hR
  have hBR_nn : 0 ≤ B * R :=
    mul_nonneg (hb.nonneg htraj.nonempty hsub) ((norm_nonneg (x 1 - xHat)).trans hR)
  have hmul := mul_le_mul_of_nonneg_left (constStepLastRate_optConstStep_le_sqrt_log hN) hBR_nn
  linarith [hbase, hmul, show B * R * (Real.sqrt (1 + (1 / 4) * Real.log (N : ℝ)) /
      Real.sqrt ((N : ℝ) + 1)) =
    (B * R / Real.sqrt ((N : ℝ) + 1)) * Real.sqrt (1 + (1 / 4) * Real.log (N : ℝ)) by ring]

/-- `[Nontrivial H]` witness exhibiting a nontrivial constant step-length trajectory (`x 2 ≠ x 1`
and `g 1 ≠ 0`) for the norm objective `f z = ‖z‖` on the proper closed unit ball `X ≠ Set.univ`
with constrained minimizer `0 ∈ X` satisfying every hypothesis of
`last_iterate_sub_le_optConstLength`. -/
theorem exists_constNormLength_traj_witness [Nontrivial H] :
    ∃ (X : Set H) (f : H → ℝ) (x g : ℕ → H),
      X ≠ Set.univ ∧ IsClosed X ∧ Convex ℝ X ∧ IsSubdifferentiableOn X f ∧
        HasBoundedSubgradOn X f 1 ∧ (0 : H) ∈ X ∧ IsMinOn f X 0 ∧
        IsProjNormSubgradTraj X f 1 (constNormLength 1 (optConstStep 1)) x g ∧
        ‖x 1 - (0 : H)‖ ≤ 1 ∧ g 1 ≠ 0 ∧ x 2 ≠ x 1 := by
  obtain ⟨X, f, x, g, hX_ne, hcl, hcv, hsub, hb, h0, hmin, htraj, hR, hg1, hx2_ne⟩ :=
    exists_constNormStep_traj_witness (H := H)
  obtain ⟨hx1, hg_mem, hstep⟩ := isProjSubgradTraj_iff.mp htraj
  have hg1_ne : g 1 ≠ 0 := fun h0_g ↦ by rw [h0_g, norm_zero] at hg1; norm_num at hg1
  have hnorm_traj : IsProjNormSubgradTraj X f 1 (constNormLength 1 (optConstStep 1)) x g :=
    isProjNormSubgradTraj_iff.mpr ⟨hx1, hg_mem, fun k hk ↦ by
      obtain rfl : k = 1 := by simpa using hk
      rw [hstep 1 hk, projSubgradStep_def, projNormSubgradStep_def, constNormStep_apply,
        constNormLength_apply, hg1]⟩
  exact ⟨X, f, x, g, hX_ne, hcl, hcv, hsub, hb, h0, hmin, hnorm_traj, hR, hg1_ne, hx2_ne⟩

end HilbertConvergence

end Papers.arxiv_2307_11134
