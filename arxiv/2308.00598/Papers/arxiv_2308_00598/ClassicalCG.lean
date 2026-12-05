module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zexian Liu and Qiao Li,
"On the properties of the linear conjugate gradient method", arXiv:2308.00598 (2023-08-01),
https://arxiv.org/abs/2308.00598. Original paper copyright (c) 2023 Zexian Liu and Qiao Li,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2308_00598.Defs

/-!
# Classical Properties of the Linear Conjugate Gradient Method

Formalization of the classical orthogonality, conjugacy, step-size optimality, parameter
equivalence, and finite-termination properties of the linear conjugate gradient method on a real
Hilbert space `E` with a symmetric positive definite (SPD) bounded linear operator `A : E →L[ℝ] E`,
together with finite-dimensional and Euclidean matrix specializations.

## Main declarations

- **Termination stability**: `Papers.arxiv_2308_00598.cgIter_d_eq_zero_of_g_eq_zero`,
  `Papers.arxiv_2308_00598.cgIter_eq_of_g_eq_zero`, `Papers.arxiv_2308_00598.cgX_eq_of_g_eq_zero`,
  `cgG_eq_zero_of_le`, `cgD_eq_zero_of_g_eq_zero_le`,
  `Papers.arxiv_2308_00598.cgIter_g_ne_zero_of_le`.
- **Orthogonality, conjugacy, and descent identities**:
  `Papers.arxiv_2308_00598.cgIter_inner_g_d_self`,
  `Papers.arxiv_2308_00598.cgIter_d_ne_zero_of_g_ne_zero`,
  `Papers.arxiv_2308_00598.cgIter_alpha_pos`, `Papers.arxiv_2308_00598.cgIter_alpha_eq_norm_sq_div`,
  `Papers.arxiv_2308_00598.cgIter_alpha_isPositiveExactLineSearchStep`,
  `Papers.arxiv_2308_00598.cgIter_inner_d_A_d_eq_zero`,
  `Papers.arxiv_2308_00598.cgIter_inner_g_d_eq_zero`,
  `Papers.arxiv_2308_00598.cgIter_inner_g_g_eq_zero`.
- **Equivalence of FR, HS, PRP, and DY parameter formulas**:
  `Papers.arxiv_2308_00598.cgBeta_succ_eq_betaFR`, `Papers.arxiv_2308_00598.cgBeta_succ_eq_betaHS`,
  `Papers.arxiv_2308_00598.cgBeta_succ_eq_betaPRP`, `Papers.arxiv_2308_00598.cgBeta_succ_eq_betaDY`,
  `Papers.arxiv_2308_00598.cgBeta_formulas_eq`.
- **Finite termination**: `Papers.arxiv_2308_00598.cgIter_g_finrank_eq_zero`,
  `Papers.arxiv_2308_00598.cgIter_x_finrank_isMinOn`,
  `Papers.arxiv_2308_00598.cgIter_x_finrank_eq_sol`,
  `Papers.arxiv_2308_00598.cgIter_x_eq_sol_of_finrank_le`,
  `Papers.arxiv_2308_00598.cgIter_matrix_terminates`.

## Source correspondence

- `NewCGQM.tex`:
  - Section 1 (FR, HS, PRP, DY parameter equivalence): `cgBeta_succ_eq_betaFR`,
    `cgBeta_succ_eq_betaHS`, `cgBeta_succ_eq_betaPRP`, `cgBeta_succ_eq_betaDY`,
    `cgBeta_formulas_eq`.
  - Theorem 1.1: `cgIter_inner_g_d_self`, `cgIter_inner_d_A_d_eq_zero`,
    `cgIter_inner_g_d_eq_zero`, `cgIter_inner_g_g_eq_zero`,
    `cgIter_g_finrank_eq_zero`, `cgIter_x_finrank_isMinOn`, `cgIter_x_finrank_eq_sol`,
    `cgIter_matrix_terminates`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2308_00598

section TerminationStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Termination stability once a stationary point is reached -/

/-- Whenever the `k`-th gradient vanishes, the `k`-th CG search direction also vanishes. -/
theorem cgIter_d_eq_zero_of_g_eq_zero (A : E →L[ℝ] E) (b x₀ : E) {k : ℕ}
    (hg : cgG A b x₀ k = 0) :
    cgD A b x₀ k = 0 := by
  cases k with
  | zero =>
    rw [cgD_zero, hg, neg_zero]
  | succ m =>
    rw [cgD_succ, hg, neg_zero, zero_add, cgBeta_succ, hg, betaConj_zero_left, zero_smul]

/-- Once the `k`-th gradient vanishes, the CG state remains stationary for all `m ≥ k`. -/
theorem cgIter_eq_of_g_eq_zero (A : E →L[ℝ] E) (b x₀ : E) {k m : ℕ}
    (hg : cgG A b x₀ k = 0) (hkm : k ≤ m) :
    cgIter A b x₀ m = cgIter A b x₀ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, cgIter_succ, ih]
    have hd : cgD A b x₀ k = 0 := cgIter_d_eq_zero_of_g_eq_zero A b x₀ hg
    ext
    · simp [cgStep_x, ← cgX_def, ← cgG_def, ← cgD_def, hg, hd]
    · simp only [cgStep_d, cgStep_x]
      have hx : (cgIter A b x₀ k).x +
          exactStep A (quadGrad A b (cgIter A b x₀ k).x) (cgIter A b x₀ k).d •
            (cgIter A b x₀ k).d = (cgIter A b x₀ k).x := by
        rw [← cgX_def, ← cgG_def, ← cgD_def, hg, exactStep_zero_left, zero_smul, add_zero]
      rw [hx, ← cgX_def, ← cgG_def, ← cgD_def, hg, hd, betaConj_zero_left, neg_zero, zero_smul,
        add_zero]

/-- Once the `k`-th gradient vanishes, the iterate `cgX` stays constant for all `m ≥ k`. -/
theorem cgX_eq_of_g_eq_zero (A : E →L[ℝ] E) (b x₀ : E) {k m : ℕ}
    (hg : cgG A b x₀ k = 0) (hkm : k ≤ m) :
    cgX A b x₀ m = cgX A b x₀ k := by
  rw [cgX_def, cgX_def, cgIter_eq_of_g_eq_zero A b x₀ hg hkm]

/-- Once the `k`-th gradient vanishes, all subsequent gradients `m ≥ k` also vanish. -/
theorem cgG_eq_zero_of_le (A : E →L[ℝ] E) (b x₀ : E) {k m : ℕ}
    (hg : cgG A b x₀ k = 0) (hkm : k ≤ m) :
    cgG A b x₀ m = 0 := by
  rw [cgG_def, cgX_eq_of_g_eq_zero A b x₀ hg hkm, ← cgG_def, hg]

/-- Once the `k`-th gradient vanishes, all subsequent search directions `m ≥ k` vanish. -/
theorem cgD_eq_zero_of_g_eq_zero_le (A : E →L[ℝ] E) (b x₀ : E) {k m : ℕ}
    (hg : cgG A b x₀ k = 0) (hkm : k ≤ m) :
    cgD A b x₀ m = 0 :=
  cgIter_d_eq_zero_of_g_eq_zero A b x₀ (cgG_eq_zero_of_le A b x₀ hg hkm)

/-- If the `k`-th gradient is nonzero, then every earlier gradient `j ≤ k` is also nonzero. -/
theorem cgIter_g_ne_zero_of_le (A : E →L[ℝ] E) (b x₀ : E) {j k : ℕ}
    (hgk : cgG A b x₀ k ≠ 0) (hjk : j ≤ k) :
    cgG A b x₀ j ≠ 0 :=
  fun hgj ↦ hgk (cgG_eq_zero_of_le A b x₀ hgj hjk)

end TerminationStability

section ClassicalProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Mutual orthogonality of gradients and `A`-conjugacy of search directions -/

/-- Simultaneous inductive invariant bundling all classical linear CG identities up to step `n`. -/
private theorem cgIter_classical_invariant {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) :
    ∀ n : ℕ,
      ⟪cgG A b x₀ n, cgD A b x₀ n⟫_ℝ = -‖cgG A b x₀ n‖ ^ 2 ∧
      (∀ j < n, ⟪cgG A b x₀ n, cgD A b x₀ j⟫_ℝ = 0) ∧
      (∀ j < n, ⟪cgG A b x₀ n, cgG A b x₀ j⟫_ℝ = 0) ∧
      (∀ j < n, ⟪cgD A b x₀ n, A (cgD A b x₀ j)⟫_ℝ = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_, fun j hj ↦ (Nat.not_lt_zero j hj).elim,
        fun j hj ↦ (Nat.not_lt_zero j hj).elim, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      rw [cgD_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    | succ k =>
      have hk := ih k (Nat.lt_succ_self k)
      by_cases hgk : cgG A b x₀ k = 0
      · have hgsucc : cgG A b x₀ (k + 1) = 0 :=
          cgG_eq_zero_of_le A b x₀ hgk (Nat.le_succ k)
        have hdsucc : cgD A b x₀ (k + 1) = 0 :=
          cgIter_d_eq_zero_of_g_eq_zero A b x₀ hgsucc
        refine ⟨by rw [hgsucc, hdsucc]; simp, fun j _ ↦ by rw [hgsucc]; simp,
          fun j _ ↦ by rw [hgsucc]; simp, fun j _ ↦ by rw [hdsucc]; simp⟩
      · have hdk : cgD A b x₀ k ≠ 0 := by
          intro h0
          have hself := hk.1
          rw [h0, inner_zero_right] at hself
          have hpos : 0 < ‖cgG A b x₀ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgk)
          linarith
        have hgd : ∀ j < k + 1, ⟪cgG A b x₀ (k + 1), cgD A b x₀ j⟫_ℝ = 0 := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · rw [cgG_succ, inner_add_left, inner_smul_left]
            simp only [conj_trivial]
            have h1 : ⟪cgG A b x₀ k, cgD A b x₀ j⟫_ℝ = 0 := hk.2.1 j hlt
            have h2 : ⟪A (cgD A b x₀ k), cgD A b x₀ j⟫_ℝ = 0 := by
              rw [← hA.inner_symm]
              exact hk.2.2.2 j hlt
            rw [h1, h2, mul_zero, add_zero]
          · rw [cgG_def, cgX_succ, cgAlpha_def, cgG_def]
            exact quadGrad_add_exactStep_inner_eq_zero hA b (cgX A b x₀ j) hdk
        have hgg : ∀ j < k + 1, ⟪cgG A b x₀ (k + 1), cgG A b x₀ j⟫_ℝ = 0 := by
          intro j hj
          cases j with
          | zero =>
            have h0 := hgd 0 hj
            rw [cgD_zero, inner_neg_right, neg_eq_zero] at h0
            exact h0
          | succ m =>
            have hgj : cgG A b x₀ (m + 1) =
                -cgD A b x₀ (m + 1) + cgBeta A b x₀ (m + 1) • cgD A b x₀ m := by
              rw [cgD_succ]
              abel
            rw [hgj, inner_add_right, inner_neg_right, inner_smul_right,
              hgd (m + 1) hj, hgd m (Nat.lt_trans (Nat.lt_succ_self m) hj)]
            ring
        have hself : ⟪cgG A b x₀ (k + 1), cgD A b x₀ (k + 1)⟫_ℝ =
            -‖cgG A b x₀ (k + 1)‖ ^ 2 := by
          rw [cgD_succ, inner_add_right, inner_neg_right, inner_smul_right,
            real_inner_self_eq_norm_sq, hgd k (Nat.lt_succ_self k)]
          ring
        have hdAd : ∀ j < k + 1, ⟪cgD A b x₀ (k + 1), A (cgD A b x₀ j)⟫_ℝ = 0 := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · have hgj : cgG A b x₀ j ≠ 0 :=
              cgIter_g_ne_zero_of_le A b x₀ hgk (Nat.le_of_lt hlt)
            have hj_inv := ih j (Nat.lt_trans hlt (Nat.lt_succ_self k))
            have hdj : cgD A b x₀ j ≠ 0 := by
              intro h0
              have hs := hj_inv.1
              rw [h0, inner_zero_right] at hs
              have hpos : 0 < ‖cgG A b x₀ j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgj)
              linarith
            have hdescj : ⟪cgG A b x₀ j, cgD A b x₀ j⟫_ℝ < 0 := by
              rw [hj_inv.1]
              have hpos : 0 < ‖cgG A b x₀ j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgj)
              linarith
            have hαj : cgAlpha A b x₀ j ≠ 0 :=
              (exactStep_pos_of_inner_neg hA hdj hdescj).ne'
            have hAd : A (cgD A b x₀ j) =
                (cgAlpha A b x₀ j)⁻¹ • (cgG A b x₀ (j + 1) - cgG A b x₀ j) := by
              rw [cgG_succ_sub, smul_smul, inv_mul_cancel₀ hαj, one_smul]
            have hgAd : ⟪cgG A b x₀ (k + 1), A (cgD A b x₀ j)⟫_ℝ = 0 := by
              rw [hAd, inner_smul_right, inner_sub_right,
                hgg (j + 1) (Nat.succ_lt_succ hlt), hgg j hj, sub_self, mul_zero]
            rw [cgD_succ, inner_add_left, inner_neg_left, inner_smul_left]
            simp only [conj_trivial]
            rw [hgAd, hk.2.2.2 j hlt]
            ring
          · rw [cgD_succ, cgBeta_succ]
            exact inner_neg_add_smul_betaConj_eq_zero hA (cgG A b x₀ (j + 1)) hdk
        exact ⟨hself, hgd, hgg, hdAd⟩

/-- For an SPD operator `A`, the directional derivative identity `⟪g_i, d_i⟫_ℝ = -‖g_i‖ ^ 2` holds
at every iteration `i`. -/
theorem cgIter_inner_g_d_self {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) (i : ℕ) :
    ⟪cgG A b x₀ i, cgD A b x₀ i⟫_ℝ = -‖cgG A b x₀ i‖ ^ 2 :=
  (cgIter_classical_invariant hA b x₀ i).1

/-- Whenever `g_i ≠ 0` and `A` is SPD, the CG search direction `d_i` is nonzero. -/
theorem cgIter_d_ne_zero_of_g_ne_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {i : ℕ} (hg : cgG A b x₀ i ≠ 0) :
    cgD A b x₀ i ≠ 0 := by
  intro hd
  have hself := cgIter_inner_g_d_self hA b x₀ i
  rw [hd, inner_zero_right] at hself
  have hpos : 0 < ‖cgG A b x₀ i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  linarith

/-- Whenever `g_i ≠ 0` and `A` is SPD, the CG exact step size `α_i` is strictly positive. -/
theorem cgIter_alpha_pos {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) {i : ℕ}
    (hg : cgG A b x₀ i ≠ 0) :
    0 < cgAlpha A b x₀ i := by
  rw [cgAlpha_def]
  have hd := cgIter_d_ne_zero_of_g_ne_zero hA b x₀ hg
  have hdesc : ⟪cgG A b x₀ i, cgD A b x₀ i⟫_ℝ < 0 := by
    rw [cgIter_inner_g_d_self hA b x₀ i]
    have hpos : 0 < ‖cgG A b x₀ i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    linarith
  exact exactStep_pos_of_inner_neg hA hd hdesc

/-- Equivalent formula `α_i = ‖g_i‖ ^ 2 / ⟪d_i, A d_i⟫_ℝ` for the CG step size. -/
theorem cgIter_alpha_eq_norm_sq_div {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (i : ℕ) :
    cgAlpha A b x₀ i = ‖cgG A b x₀ i‖ ^ 2 / ⟪cgD A b x₀ i, A (cgD A b x₀ i)⟫_ℝ := by
  rw [cgAlpha_def, exactStep_def, cgIter_inner_g_d_self hA b x₀ i, neg_neg]

/-- Whenever `g_i ≠ 0` and `A` is SPD, `cgAlpha A b x₀ i` is a positive-ray exact line-search
minimizer of `quadObj A b` along `cgD A b x₀ i`. -/
theorem cgIter_alpha_isPositiveExactLineSearchStep {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {i : ℕ} (hg : cgG A b x₀ i ≠ 0) :
    Optimization.IsPositiveExactLineSearchStep
      (fun α ↦ quadObj A b (cgX A b x₀ i + α • cgD A b x₀ i)) (cgAlpha A b x₀ i) := by
  have hd := cgIter_d_ne_zero_of_g_ne_zero hA b x₀ hg
  have hdesc : ⟪quadGrad A b (cgX A b x₀ i), cgD A b x₀ i⟫_ℝ < 0 := by
    rw [← cgG_def, cgIter_inner_g_d_self hA b x₀ i]
    have hpos : 0 < ‖cgG A b x₀ i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    linarith
  exact (isPositiveExactLineSearchStep_quadObj_iff hA b (cgX A b x₀ i) hd hdesc _).mpr rfl

/-- Mutual `A`-conjugacy of linear CG search directions: `⟪d_i, A d_j⟫_ℝ = 0` for all `j < i`. -/
theorem cgIter_inner_d_A_d_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {i j : ℕ} (hji : j < i) :
    ⟪cgD A b x₀ i, A (cgD A b x₀ j)⟫_ℝ = 0 :=
  (cgIter_classical_invariant hA b x₀ i).2.2.2 j hji

/-- Orthogonality of linear CG gradients to all previous search directions: `⟪g_i, d_j⟫_ℝ = 0` for
all `j < i`. -/
theorem cgIter_inner_g_d_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {i j : ℕ} (hji : j < i) :
    ⟪cgG A b x₀ i, cgD A b x₀ j⟫_ℝ = 0 :=
  (cgIter_classical_invariant hA b x₀ i).2.1 j hji

/-- Mutual orthogonality of linear CG gradients: `⟪g_i, g_j⟫_ℝ = 0` for all `j < i`. -/
theorem cgIter_inner_g_g_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {i j : ℕ} (hji : j < i) :
    ⟪cgG A b x₀ i, cgG A b x₀ j⟫_ℝ = 0 :=
  (cgIter_classical_invariant hA b x₀ i).2.2.1 j hji

/-! ### Equivalence of the FR, HS, PRP, and DY formulas for `β` -/

/-- Exact identity `⟪d_k, g_{k+1} - g_k⟫_ℝ = ‖g_k‖ ^ 2` for linear CG. -/
private theorem cgIter_inner_d_sub_g {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    ⟪cgD A b x₀ k, cgG A b x₀ (k + 1) - cgG A b x₀ k⟫_ℝ = ‖cgG A b x₀ k‖ ^ 2 := by
  rw [inner_sub_right, real_inner_comm (cgG A b x₀ (k + 1)) (cgD A b x₀ k),
    cgIter_inner_g_d_eq_zero hA b x₀ (Nat.lt_succ_self k),
    real_inner_comm (cgG A b x₀ k) (cgD A b x₀ k),
    cgIter_inner_g_d_self hA b x₀ k]
  ring

/-- Exact identity `⟪g_{k+1}, g_{k+1} - g_k⟫_ℝ = ‖g_{k+1}‖ ^ 2` for linear CG. -/
private theorem cgIter_inner_g_succ_sub_g {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    ⟪cgG A b x₀ (k + 1), cgG A b x₀ (k + 1) - cgG A b x₀ k⟫_ℝ = ‖cgG A b x₀ (k + 1)‖ ^ 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq,
    cgIter_inner_g_g_eq_zero hA b x₀ (Nat.lt_succ_self k), sub_zero]

/-- For an SPD quadratic objective with exact line search and `g_k ≠ 0`, `cgBeta (k + 1)` coincides
with the Hestenes–Stiefel formula `betaHS`. -/
theorem cgBeta_succ_eq_betaHS {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k : ℕ} (hg : cgG A b x₀ k ≠ 0) :
    cgBeta A b x₀ (k + 1) = betaHS (cgG A b x₀ k) (cgG A b x₀ (k + 1)) (cgD A b x₀ k) := by
  have hα : cgAlpha A b x₀ k ≠ 0 := (cgIter_alpha_pos hA b x₀ hg).ne'
  rw [cgBeta_succ, betaConj_def, betaHS_def, cgG_succ_sub, inner_smul_right, inner_smul_right,
    mul_div_mul_left _ _ hα]

/-- For an SPD quadratic objective with exact line search and `g_k ≠ 0`, `cgBeta (k + 1)` coincides
with the Fletcher–Reeves formula `betaFR`. -/
theorem cgBeta_succ_eq_betaFR {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k : ℕ} (hg : cgG A b x₀ k ≠ 0) :
    cgBeta A b x₀ (k + 1) = betaFR (cgG A b x₀ k) (cgG A b x₀ (k + 1)) := by
  rw [cgBeta_succ_eq_betaHS hA b x₀ hg, betaHS_def, betaFR_def,
    cgIter_inner_g_succ_sub_g hA b x₀ k, cgIter_inner_d_sub_g hA b x₀ k]

/-- For an SPD quadratic objective with exact line search and `g_k ≠ 0`, `cgBeta (k + 1)` coincides
with the Polak–Ribière–Polyak formula `betaPRP`. -/
theorem cgBeta_succ_eq_betaPRP {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k : ℕ} (hg : cgG A b x₀ k ≠ 0) :
    cgBeta A b x₀ (k + 1) = betaPRP (cgG A b x₀ k) (cgG A b x₀ (k + 1)) := by
  rw [cgBeta_succ_eq_betaHS hA b x₀ hg, betaHS_def, betaPRP_def,
    cgIter_inner_d_sub_g hA b x₀ k]

/-- For an SPD quadratic objective with exact line search and `g_k ≠ 0`, `cgBeta (k + 1)` coincides
with the Dai–Yuan formula `betaDY`. -/
theorem cgBeta_succ_eq_betaDY {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k : ℕ} (hg : cgG A b x₀ k ≠ 0) :
    cgBeta A b x₀ (k + 1) = betaDY (cgG A b x₀ k) (cgG A b x₀ (k + 1)) (cgD A b x₀ k) := by
  rw [cgBeta_succ_eq_betaHS hA b x₀ hg, betaHS_def, betaDY_def,
    cgIter_inner_g_succ_sub_g hA b x₀ k]

/-- All four classical conjugate gradient parameter formulas (FR, HS, PRP, DY) coincide with
`cgBeta A b x₀ (k + 1)` whenever `A` is SPD and `g_k ≠ 0`. -/
theorem cgBeta_formulas_eq {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k : ℕ} (hg : cgG A b x₀ k ≠ 0) :
    cgBeta A b x₀ (k + 1) = betaFR (cgG A b x₀ k) (cgG A b x₀ (k + 1)) ∧
    cgBeta A b x₀ (k + 1) = betaHS (cgG A b x₀ k) (cgG A b x₀ (k + 1)) (cgD A b x₀ k) ∧
    cgBeta A b x₀ (k + 1) = betaPRP (cgG A b x₀ k) (cgG A b x₀ (k + 1)) ∧
    cgBeta A b x₀ (k + 1) = betaDY (cgG A b x₀ k) (cgG A b x₀ (k + 1)) (cgD A b x₀ k) :=
  ⟨cgBeta_succ_eq_betaFR hA b x₀ hg, cgBeta_succ_eq_betaHS hA b x₀ hg,
    cgBeta_succ_eq_betaPRP hA b x₀ hg, cgBeta_succ_eq_betaDY hA b x₀ hg⟩

/-! ### Finite termination in at most `Module.finrank ℝ E` steps -/

omit [CompleteSpace E] in
/-- Pairwise orthogonal nonzero vectors in a real inner product space are linearly independent. -/
private theorem linearIndependent_of_pairwise_inner_eq_zero {ι : Type*} {v : ι → E}
    (hne : ∀ i, v i ≠ 0) (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) :
    LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hinner : ⟪v i, ∑ j ∈ s, c j • v j⟫_ℝ = 0 := by
    rw [hsum, inner_zero_right]
  rw [inner_sum] at hinner
  have hterm : ∑ j ∈ s, ⟪v i, c j • v j⟫_ℝ = c i * ‖v i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    · intro j _ hji
      rw [inner_smul_right, horth i j hji.symm, mul_zero]
    · intro hnot
      exact (hnot hi).elim
  rw [hterm] at hinner
  have hnorm : ‖v i‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (hne i))).ne'
  exact (mul_eq_zero.mp hinner).resolve_right hnorm

/-- In any finite-dimensional real Hilbert space `E`, the linear conjugate gradient method achieves
zero gradient in at most `Module.finrank ℝ E` iterations. -/
theorem cgIter_g_finrank_eq_zero [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) (b x₀ : E) :
    cgG A b x₀ (Module.finrank ℝ E) = 0 := by
  set n := Module.finrank ℝ E
  by_contra hgn
  let v : Fin (n + 1) → E := fun i ↦ cgG A b x₀ i.1
  have hvne : ∀ i : Fin (n + 1), v i ≠ 0 := fun i ↦
    cgIter_g_ne_zero_of_le A b x₀ hgn (Nat.le_of_lt_succ i.2)
  have hvorth : ∀ i j : Fin (n + 1), i ≠ j → ⟪v i, v j⟫_ℝ = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [real_inner_comm]
      exact cgIter_inner_g_g_eq_zero hA b x₀ hlt
    · exact cgIter_inner_g_g_eq_zero hA b x₀ hgt
  have hli : LinearIndependent ℝ v := linearIndependent_of_pairwise_inner_eq_zero hvne hvorth
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- In any finite-dimensional real Hilbert space `E`, the iterate `cgX A b x₀ (Module.finrank ℝ E)`
globally minimizes `quadObj A b`. -/
theorem cgIter_x_finrank_isMinOn [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) (b x₀ : E) :
    IsMinOn (quadObj A b) Set.univ (cgX A b x₀ (Module.finrank ℝ E)) :=
  (isMinOn_quadObj_iff_quadGrad_eq_zero hA b _).mpr (cgIter_g_finrank_eq_zero hA b x₀)

/-- In any finite-dimensional real Hilbert space `E`, if `x_star` is the unique stationary point
satisfying `quadGrad A b x_star = 0`, then `cgX A b x₀ (Module.finrank ℝ E) = x_star`. -/
theorem cgIter_x_finrank_eq_sol [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) {b x_star : E} (x₀ : E) (hstar : quadGrad A b x_star = 0) :
    cgX A b x₀ (Module.finrank ℝ E) = x_star :=
  eq_of_quadGrad_eq_zero hA (cgIter_g_finrank_eq_zero hA b x₀) hstar

/-- In any finite-dimensional real Hilbert space `E`, once `k ≥ Module.finrank ℝ E`, every linear
CG iterate `cgX A b x₀ k` equals the unique minimizer `x_star`. -/
theorem cgIter_x_eq_sol_of_finrank_le [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) {b x_star : E} (x₀ : E) (hstar : quadGrad A b x_star = 0)
    {k : ℕ} (hk : Module.finrank ℝ E ≤ k) :
    cgX A b x₀ k = x_star := by
  rw [cgX_eq_of_g_eq_zero A b x₀ (cgIter_g_finrank_eq_zero hA b x₀) hk]
  exact cgIter_x_finrank_eq_sol hA x₀ hstar

end ClassicalProperties

section MatrixSpecialization

/-! ### Finite-dimensional Euclidean matrix specialization -/

/-- For a real symmetric positive definite matrix `A : Matrix (Fin n) (Fin n) ℝ` and any
`b, x₀ : EuclideanSpace ℝ (Fin n)`, the linear conjugate gradient method terminates in at most
`n` steps at the unique solution `-(A⁻¹.toEuclideanLin b)`, which globally minimizes
`matrixQuadObj A b`. -/
theorem cgIter_matrix_terminates {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    cgX A.toEuclideanLin.toContinuousLinearMap b x₀ n = -(A⁻¹.toEuclideanLin b) ∧
      IsMinOn (matrixQuadObj A b) Set.univ (cgX A.toEuclideanLin.toContinuousLinearMap b x₀ n) := by
  have hSPD : Optimization.IsSPD A.toEuclideanLin.toContinuousLinearMap :=
    Optimization.isSPD_toEuclideanCLM_of_posDef hA
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hstar : quadGrad A.toEuclideanLin.toContinuousLinearMap b (-(A⁻¹.toEuclideanLin b)) = 0 := by
    rw [quadGrad_def, map_neg]
    have hmul : A.toEuclideanLin.toContinuousLinearMap (A⁻¹.toEuclideanLin b) = b := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A hunit]
    rw [hmul, neg_add_cancel]
  have hx : cgX A.toEuclideanLin.toContinuousLinearMap b x₀ n = -(A⁻¹.toEuclideanLin b) := by
    have hsol := cgIter_x_finrank_eq_sol hSPD x₀ hstar
    rwa [hrank] at hsol
  have hmin : IsMinOn (quadObj A.toEuclideanLin.toContinuousLinearMap b) Set.univ
      (cgX A.toEuclideanLin.toContinuousLinearMap b x₀ n) := by
    have hmin' := cgIter_x_finrank_isMinOn hSPD b x₀
    rwa [hrank] at hmin'
  have hfun : quadObj A.toEuclideanLin.toContinuousLinearMap b = matrixQuadObj A b :=
    funext fun y ↦ quadObj_toEuclideanCLM A b y
  rw [hfun] at hmin
  exact ⟨hx, hmin⟩

end MatrixSpecialization

end Papers.arxiv_2308_00598
