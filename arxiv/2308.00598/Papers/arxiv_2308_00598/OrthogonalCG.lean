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

public import Papers.arxiv_2308_00598.GradientConjugacy

/-!
# Orthogonal-Gradient Derivation of the Linear Conjugate Gradient Method

Formalization of the alternative derivation of the linear conjugate gradient method based on
adjacent gradient orthogonality `⟪g_{k+1}, g_k⟫_ℝ = 0` and consecutive search-direction
`A`-conjugacy `⟪d_{k+1}, A d_k⟫_ℝ = 0`, rather than exact line search and `A`-conjugacy.

Proves that the resulting step size `α_k = -‖g_k‖ ^ 2 / ⟪g_k, A d_k⟫_ℝ` coincides at every
iteration with the exact line-search minimizer of `quadObj A b` along `d_k`, that the entire
trajectory coincides identically with `cgIter`, and that the method terminates in at most
`Module.finrank ℝ E` (respectively `n`) steps and inherits gradient conjugacy.

## Main declarations

- **Orthogonal-gradient step & recurrence**: `Papers.arxiv_2308_00598.orthStep`,
  `Papers.arxiv_2308_00598.inner_quadGrad_add_smul_eq_zero_iff_eq_orthStep`,
  `Papers.arxiv_2308_00598.orthCGStep`, `Papers.arxiv_2308_00598.orthCGIter`,
  `Papers.arxiv_2308_00598.orthCGX`, `Papers.arxiv_2308_00598.orthCGG`,
  `Papers.arxiv_2308_00598.orthCGD`, `Papers.arxiv_2308_00598.orthCGAlpha`,
  `Papers.arxiv_2308_00598.orthCGBeta`.
- **Termination stability**: `Papers.arxiv_2308_00598.orthCGIter_d_eq_zero_of_g_eq_zero`,
  `Papers.arxiv_2308_00598.orthCGIter_eq_of_g_eq_zero`,
  `Papers.arxiv_2308_00598.orthCGX_eq_of_g_eq_zero`,
  `Papers.arxiv_2308_00598.orthCGG_eq_zero_of_le`.
- **Exactness of the orthogonal-gradient step size**:
  `Papers.arxiv_2308_00598.orthCGIter_inner_g_A_d`,
  `Papers.arxiv_2308_00598.orthCGIter_alpha_eq_norm_sq_div`,
  `Papers.arxiv_2308_00598.orthCGIter_inner_g_d_self`,
  `Papers.arxiv_2308_00598.orthCGIter_inner_g_succ_g`,
  `Papers.arxiv_2308_00598.orthCGIter_inner_g_succ_d`,
  `Papers.arxiv_2308_00598.orthCGIter_inner_d_succ_A_d`,
  `Papers.arxiv_2308_00598.orthCGIter_alpha_eq_exactStep`,
  `Papers.arxiv_2308_00598.orthCGIter_alpha_isExactLineSearchStep`,
  `Papers.arxiv_2308_00598.orthCGIter_alpha_isPositiveExactLineSearchStep`.
- **Trajectory equivalence**: `Papers.arxiv_2308_00598.orthCGIter_eq_cgIter`,
  `Papers.arxiv_2308_00598.orthCGX_eq_cgX`, `Papers.arxiv_2308_00598.orthCGG_eq_cgG`,
  `Papers.arxiv_2308_00598.orthCGD_eq_cgD`, `Papers.arxiv_2308_00598.orthCGAlpha_eq_cgAlpha`,
  `Papers.arxiv_2308_00598.orthCGBeta_eq_cgBeta`.
- **Finite termination & inherited gradient conjugacy**:
  `Papers.arxiv_2308_00598.orthCGIter_g_finrank_eq_zero`,
  `Papers.arxiv_2308_00598.orthCGIter_x_finrank_isMinOn`,
  `Papers.arxiv_2308_00598.orthCGIter_x_finrank_eq_sol`,
  `Papers.arxiv_2308_00598.orthCGIter_matrix_terminates`,
  `Papers.arxiv_2308_00598.orthCGIter_inner_g_succ_A_g_eq_zero`.

## Source correspondence

- `NewCGQM.tex`:
  - Eq. (3.1), Eq. (3.2), Eq. (3.3): `orthStep`,
    `inner_quadGrad_add_smul_eq_zero_iff_eq_orthStep`, `orthCGStep`, `orthCGIter`,
    `orthCGIter_inner_g_succ_g`, `orthCGIter_inner_d_succ_A_d`.
  - Theorem 3.1: `orthCGIter_inner_g_A_d`, `orthCGIter_alpha_eq_norm_sq_div`,
    `orthCGIter_inner_g_succ_d`, `orthCGIter_alpha_eq_exactStep`,
    `orthCGIter_alpha_isExactLineSearchStep`, `orthCGIter_alpha_isPositiveExactLineSearchStep`.
  - Remark 2 (with Eq. (3.1)): `orthCGIter_eq_cgIter`, `orthCGX_eq_cgX`, `orthCGG_eq_cgG`,
    `orthCGD_eq_cgD`,
    `orthCGAlpha_eq_cgAlpha`, `orthCGBeta_eq_cgBeta`.
  - Corollary 1: `orthCGIter_g_finrank_eq_zero`, `orthCGIter_x_finrank_isMinOn`,
    `orthCGIter_x_finrank_eq_sol`, `orthCGIter_matrix_terminates`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2308_00598

section OrthStepDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Orthogonal-gradient step size and iteration -/

/-- Step size `-⟪g, g⟫_ℝ / ⟪g, A d⟫_ℝ` chosen so that the updated gradient `g + α • A d` is
orthogonal to the current gradient `g`. (Follows totalized real division `· / 0 = 0`;
nondegeneracy lemmas guard `⟪g, A d⟫_ℝ ≠ 0`.) -/
noncomputable def orthStep (A : E →L[ℝ] E) (g d : E) : ℝ :=
  -⟪g, g⟫_ℝ / ⟪g, A d⟫_ℝ

/-- Definitional unfolding of `orthStep`. -/
theorem orthStep_def (A : E →L[ℝ] E) (g d : E) :
    orthStep A g d = -⟪g, g⟫_ℝ / ⟪g, A d⟫_ℝ :=
  rfl

@[simp, grind =]
theorem orthStep_zero_left (A : E →L[ℝ] E) (d : E) : orthStep A 0 d = 0 := by
  simp [orthStep_def]

@[simp, grind =]
theorem orthStep_zero_right (A : E →L[ℝ] E) (g : E) : orthStep A g 0 = 0 := by
  simp [orthStep_def]

/-- Characterization of `orthStep`: whenever `⟪quadGrad A b x, A d⟫_ℝ ≠ 0`, the updated gradient
`quadGrad A b (x + α • d)` is orthogonal to `quadGrad A b x` if and only if
`α = orthStep A (quadGrad A b x) d`. -/
theorem inner_quadGrad_add_smul_eq_zero_iff_eq_orthStep (A : E →L[ℝ] E) (b x d : E)
    (hden : ⟪quadGrad A b x, A d⟫_ℝ ≠ 0) (α : ℝ) :
    ⟪quadGrad A b (x + α • d), quadGrad A b x⟫_ℝ = 0 ↔
      α = orthStep A (quadGrad A b x) d := by
  rw [quadGrad_add_smul, inner_add_left, inner_smul_left, real_inner_comm (quadGrad A b x) (A d),
    orthStep_def]
  simp only [conj_trivial]
  constructor
  · intro horth
    apply eq_div_of_mul_eq hden
    linarith
  · intro hα
    rw [hα]
    field_simp [hden]
    ring

/-- One iteration of the orthogonal-gradient conjugate direction method using `orthStep` and
`betaConj`. -/
noncomputable def orthCGStep (A : E →L[ℝ] E) (b : E) (st : CGState E) : CGState E :=
  let g := quadGrad A b st.x
  let α := orthStep A g st.d
  let x' := st.x + α • st.d
  let g' := quadGrad A b x'
  let β := betaConj A g' st.d
  ⟨x', -g' + β • st.d⟩

/-- Definitional unfolding of `orthCGStep`. -/
theorem orthCGStep_def (A : E →L[ℝ] E) (b : E) (st : CGState E) :
    orthCGStep A b st =
      ⟨st.x + orthStep A (quadGrad A b st.x) st.d • st.d,
        -quadGrad A b (st.x + orthStep A (quadGrad A b st.x) st.d • st.d) +
          betaConj A (quadGrad A b (st.x + orthStep A (quadGrad A b st.x) st.d • st.d)) st.d •
            st.d⟩ :=
  rfl

@[simp, grind =]
theorem orthCGStep_x (A : E →L[ℝ] E) (b : E) (st : CGState E) :
    (orthCGStep A b st).x = st.x + orthStep A (quadGrad A b st.x) st.d • st.d :=
  rfl

@[simp, grind =]
theorem orthCGStep_d (A : E →L[ℝ] E) (b : E) (st : CGState E) :
    (orthCGStep A b st).d =
      -quadGrad A b (orthCGStep A b st).x +
        betaConj A (quadGrad A b (orthCGStep A b st).x) st.d • st.d :=
  rfl

/-- The `k`-th state `CGState E` produced by the orthogonal-gradient conjugate direction method
starting from `x₀`. -/
noncomputable def orthCGIter (A : E →L[ℝ] E) (b x₀ : E) : ℕ → CGState E
  | 0 => cgInit A b x₀
  | k + 1 => orthCGStep A b (orthCGIter A b x₀ k)

@[simp, grind =]
theorem orthCGIter_zero (A : E →L[ℝ] E) (b x₀ : E) : orthCGIter A b x₀ 0 = cgInit A b x₀ :=
  rfl

@[simp, grind =]
theorem orthCGIter_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGIter A b x₀ (k + 1) = orthCGStep A b (orthCGIter A b x₀ k) :=
  rfl

/-- The `k`-th iterate `x_k` of the orthogonal-gradient method. -/
noncomputable def orthCGX (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : E :=
  (orthCGIter A b x₀ k).x

/-- Definitional unfolding of `orthCGX`. -/
theorem orthCGX_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGX A b x₀ k = (orthCGIter A b x₀ k).x :=
  rfl

/-- The `k`-th gradient `g_k = A x_k + b` of the orthogonal-gradient method. -/
noncomputable def orthCGG (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : E :=
  quadGrad A b (orthCGX A b x₀ k)

/-- Definitional unfolding of `orthCGG`. -/
theorem orthCGG_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGG A b x₀ k = quadGrad A b (orthCGX A b x₀ k) :=
  rfl

/-- The `k`-th search direction `d_k` of the orthogonal-gradient method. -/
noncomputable def orthCGD (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : E :=
  (orthCGIter A b x₀ k).d

/-- Definitional unfolding of `orthCGD`. -/
theorem orthCGD_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGD A b x₀ k = (orthCGIter A b x₀ k).d :=
  rfl

/-- The `k`-th orthogonal-gradient step size `α_k = orthStep A g_k d_k`. -/
noncomputable def orthCGAlpha (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : ℝ :=
  orthStep A (orthCGG A b x₀ k) (orthCGD A b x₀ k)

/-- Definitional unfolding of `orthCGAlpha`. -/
theorem orthCGAlpha_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGAlpha A b x₀ k = orthStep A (orthCGG A b x₀ k) (orthCGD A b x₀ k) :=
  rfl

/-- The `k`-th conjugacy parameter `β_k` of the orthogonal-gradient method. -/
noncomputable def orthCGBeta (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : ℝ :=
  betaConj A (orthCGG A b x₀ k) (orthCGD A b x₀ (k - 1))

/-- Definitional unfolding of `orthCGBeta`. -/
theorem orthCGBeta_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGBeta A b x₀ k = betaConj A (orthCGG A b x₀ k) (orthCGD A b x₀ (k - 1)) :=
  rfl

@[simp, grind =]
theorem orthCGX_zero (A : E →L[ℝ] E) (b x₀ : E) : orthCGX A b x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem orthCGG_zero (A : E →L[ℝ] E) (b x₀ : E) : orthCGG A b x₀ 0 = quadGrad A b x₀ :=
  rfl

@[simp, grind =]
theorem orthCGD_zero (A : E →L[ℝ] E) (b x₀ : E) : orthCGD A b x₀ 0 = -orthCGG A b x₀ 0 :=
  rfl

@[simp, grind =]
theorem orthCGBeta_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGBeta A b x₀ (k + 1) = betaConj A (orthCGG A b x₀ (k + 1)) (orthCGD A b x₀ k) :=
  rfl

@[simp, grind =]
theorem orthCGX_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGX A b x₀ (k + 1) = orthCGX A b x₀ k + orthCGAlpha A b x₀ k • orthCGD A b x₀ k :=
  rfl

@[simp, grind =]
theorem orthCGG_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGG A b x₀ (k + 1) = orthCGG A b x₀ k + orthCGAlpha A b x₀ k • A (orthCGD A b x₀ k) := by
  rw [orthCGG_def, orthCGX_succ, quadGrad_add_smul, ← orthCGG_def]

@[simp, grind =]
theorem orthCGD_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    orthCGD A b x₀ (k + 1) =
      -orthCGG A b x₀ (k + 1) + orthCGBeta A b x₀ (k + 1) • orthCGD A b x₀ k :=
  rfl

/-! ### Termination stability for `orthCGIter` -/

/-- Whenever the `k`-th gradient vanishes in `orthCGIter`, the `k`-th search direction vanishes. -/
theorem orthCGIter_d_eq_zero_of_g_eq_zero (A : E →L[ℝ] E) (b x₀ : E) {k : ℕ}
    (hg : orthCGG A b x₀ k = 0) :
    orthCGD A b x₀ k = 0 := by
  cases k with
  | zero =>
    rw [orthCGD_zero, hg, neg_zero]
  | succ m =>
    rw [orthCGD_succ, hg, neg_zero, zero_add, orthCGBeta_succ, hg, betaConj_zero_left, zero_smul]

/-- Once the `k`-th gradient vanishes in `orthCGIter`, the state remains stationary for `m ≥ k`. -/
theorem orthCGIter_eq_of_g_eq_zero (A : E →L[ℝ] E) (b x₀ : E) {k m : ℕ}
    (hg : orthCGG A b x₀ k = 0) (hkm : k ≤ m) :
    orthCGIter A b x₀ m = orthCGIter A b x₀ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, orthCGIter_succ, ih]
    have hd : orthCGD A b x₀ k = 0 := orthCGIter_d_eq_zero_of_g_eq_zero A b x₀ hg
    ext
    · simp [orthCGStep_x, ← orthCGX_def, ← orthCGG_def, ← orthCGD_def, hg, hd]
    · simp only [orthCGStep_d, orthCGStep_x]
      have hx : (orthCGIter A b x₀ k).x +
          orthStep A (quadGrad A b (orthCGIter A b x₀ k).x) (orthCGIter A b x₀ k).d •
            (orthCGIter A b x₀ k).d = (orthCGIter A b x₀ k).x := by
        rw [← orthCGX_def, ← orthCGG_def, ← orthCGD_def, hg, orthStep_zero_left, zero_smul,
          add_zero]
      rw [hx, ← orthCGX_def, ← orthCGG_def, ← orthCGD_def, hg, hd, betaConj_zero_left, neg_zero,
        zero_smul, add_zero]

/-- Once the `k`-th gradient vanishes in `orthCGIter`, `orthCGX` stays constant for `m ≥ k`. -/
theorem orthCGX_eq_of_g_eq_zero (A : E →L[ℝ] E) (b x₀ : E) {k m : ℕ}
    (hg : orthCGG A b x₀ k = 0) (hkm : k ≤ m) :
    orthCGX A b x₀ m = orthCGX A b x₀ k := by
  rw [orthCGX_def, orthCGX_def, orthCGIter_eq_of_g_eq_zero A b x₀ hg hkm]

/-- Once the `k`-th gradient vanishes in `orthCGIter`, all later gradients `m ≥ k` vanish. -/
theorem orthCGG_eq_zero_of_le (A : E →L[ℝ] E) (b x₀ : E) {k m : ℕ}
    (hg : orthCGG A b x₀ k = 0) (hkm : k ≤ m) :
    orthCGG A b x₀ m = 0 := by
  rw [orthCGG_def, orthCGX_eq_of_g_eq_zero A b x₀ hg hkm, ← orthCGG_def, hg]

end OrthStepDef

section EquivalenceProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Direct inductive proof that `orthStep` is the exact line-search step -/

/-- Simultaneous inductive invariant establishing the direct proof that `orthCGIter` satisfies
consecutive `A`-conjugacy, `⟪g_k, A d_k⟫_ℝ = -⟪d_k, A d_k⟫_ℝ`, `⟪g_k, d_k⟫_ℝ = -‖g_k‖ ^ 2`,
adjacent gradient orthogonality `⟪g_{k+1}, g_k⟫_ℝ = 0`, and exact line-search stationarity
`⟪g_{k+1}, d_k⟫_ℝ = 0` at every iteration `k`. -/
private theorem orthCGIter_invariant {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) :
    ∀ k : ℕ,
      ⟪orthCGG A b x₀ k, A (orthCGD A b x₀ k)⟫_ℝ = -⟪orthCGD A b x₀ k, A (orthCGD A b x₀ k)⟫_ℝ ∧
      ⟪orthCGG A b x₀ k, orthCGD A b x₀ k⟫_ℝ = -‖orthCGG A b x₀ k‖ ^ 2 ∧
      ⟪orthCGG A b x₀ (k + 1), orthCGG A b x₀ k⟫_ℝ = 0 ∧
      ⟪orthCGG A b x₀ (k + 1), orthCGD A b x₀ k⟫_ℝ = 0 ∧
      ⟪orthCGD A b x₀ (k + 1), A (orthCGD A b x₀ k)⟫_ℝ = 0 := by
  intro k
  induction k with
  | zero =>
    have hgAd : ⟪orthCGG A b x₀ 0, A (orthCGD A b x₀ 0)⟫_ℝ =
        -⟪orthCGD A b x₀ 0, A (orthCGD A b x₀ 0)⟫_ℝ := by
      have hg0 : orthCGG A b x₀ 0 = -orthCGD A b x₀ 0 := by rw [orthCGD_zero, neg_neg]
      rw [hg0, inner_neg_left]
    have hself : ⟪orthCGG A b x₀ 0, orthCGD A b x₀ 0⟫_ℝ = -‖orthCGG A b x₀ 0‖ ^ 2 := by
      rw [orthCGD_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    by_cases hg0 : orthCGG A b x₀ 0 = 0
    · have hd0 : orthCGD A b x₀ 0 = 0 := orthCGIter_d_eq_zero_of_g_eq_zero A b x₀ hg0
      have hg1 : orthCGG A b x₀ 1 = 0 := orthCGG_eq_zero_of_le A b x₀ hg0 (Nat.zero_le 1)
      have hd1 : orthCGD A b x₀ 1 = 0 := orthCGIter_d_eq_zero_of_g_eq_zero A b x₀ hg1
      exact ⟨hgAd, hself, by rw [hg1]; simp, by rw [hg1]; simp, by rw [hd1]; simp⟩
    · have hd0 : orthCGD A b x₀ 0 ≠ 0 := by
        rw [orthCGD_zero]
        exact neg_ne_zero.mpr hg0
      have hden : ⟪orthCGG A b x₀ 0, A (orthCGD A b x₀ 0)⟫_ℝ ≠ 0 := by
        rw [hgAd, neg_ne_zero]
        exact (hA.inner_pos hd0).ne'
      have hgg : ⟪orthCGG A b x₀ 1, orthCGG A b x₀ 0⟫_ℝ = 0 := by
        rw [orthCGG_def, orthCGX_succ, orthCGAlpha_def, orthCGG_def]
        exact (inner_quadGrad_add_smul_eq_zero_iff_eq_orthStep A b (orthCGX A b x₀ 0)
          (orthCGD A b x₀ 0) hden _).mpr rfl
      have hgd : ⟪orthCGG A b x₀ 1, orthCGD A b x₀ 0⟫_ℝ = 0 := by
        rw [orthCGD_zero, inner_neg_right, hgg, neg_zero]
      have hdAd : ⟪orthCGD A b x₀ 1, A (orthCGD A b x₀ 0)⟫_ℝ = 0 := by
        rw [orthCGD_succ, orthCGBeta_succ]
        exact inner_neg_add_smul_betaConj_eq_zero hA (orthCGG A b x₀ 1) hd0
      exact ⟨hgAd, hself, hgg, hgd, hdAd⟩
  | succ k ih =>
    rcases ih with ⟨_, _, _, hgd_prev, hdAd_prev⟩
    have hself : ⟪orthCGG A b x₀ (k + 1), orthCGD A b x₀ (k + 1)⟫_ℝ =
        -‖orthCGG A b x₀ (k + 1)‖ ^ 2 := by
      rw [orthCGD_succ, inner_add_right, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hgd_prev]
      ring
    have hgAd : ⟪orthCGG A b x₀ (k + 1), A (orthCGD A b x₀ (k + 1))⟫_ℝ =
        -⟪orthCGD A b x₀ (k + 1), A (orthCGD A b x₀ (k + 1))⟫_ℝ := by
      have hg_eq : orthCGG A b x₀ (k + 1) =
          -orthCGD A b x₀ (k + 1) + orthCGBeta A b x₀ (k + 1) • orthCGD A b x₀ k := by
        rw [orthCGD_succ]
        abel
      rw [hg_eq, inner_add_left, inner_neg_left, inner_smul_left]
      simp only [conj_trivial]
      have hsymm : ⟪orthCGD A b x₀ k, A (orthCGD A b x₀ (k + 1))⟫_ℝ = 0 := by
        rw [hA.inner_symm, real_inner_comm]
        exact hdAd_prev
      rw [hsymm, mul_zero, add_zero]
    by_cases hg : orthCGG A b x₀ (k + 1) = 0
    · have hg_next : orthCGG A b x₀ (k + 2) = 0 :=
        orthCGG_eq_zero_of_le A b x₀ hg (Nat.le_succ (k + 1))
      have hd_next : orthCGD A b x₀ (k + 2) = 0 :=
        orthCGIter_d_eq_zero_of_g_eq_zero A b x₀ hg_next
      exact ⟨hgAd, hself, by rw [hg_next]; simp, by rw [hg_next]; simp, by rw [hd_next]; simp⟩
    · have hd : orthCGD A b x₀ (k + 1) ≠ 0 := by
        intro h0
        rw [h0, inner_zero_right] at hself
        have hpos : 0 < ‖orthCGG A b x₀ (k + 1)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
        linarith
      have hdAd_pos : 0 < ⟪orthCGD A b x₀ (k + 1), A (orthCGD A b x₀ (k + 1))⟫_ℝ :=
        hA.inner_pos hd
      have hden : ⟪orthCGG A b x₀ (k + 1), A (orthCGD A b x₀ (k + 1))⟫_ℝ ≠ 0 := by
        rw [hgAd, neg_ne_zero]
        exact hdAd_pos.ne'
      have hgg : ⟪orthCGG A b x₀ (k + 2), orthCGG A b x₀ (k + 1)⟫_ℝ = 0 := by
        rw [orthCGG_def, orthCGX_succ, orthCGAlpha_def, orthCGG_def]
        exact (inner_quadGrad_add_smul_eq_zero_iff_eq_orthStep A b (orthCGX A b x₀ (k + 1))
          (orthCGD A b x₀ (k + 1)) hden _).mpr rfl
      have hα : orthCGAlpha A b x₀ (k + 1) =
          ‖orthCGG A b x₀ (k + 1)‖ ^ 2 /
            ⟪orthCGD A b x₀ (k + 1), A (orthCGD A b x₀ (k + 1))⟫_ℝ := by
        rw [orthCGAlpha_def, orthStep_def, hgAd, neg_div_neg_eq, real_inner_self_eq_norm_sq]
      have hgd : ⟪orthCGG A b x₀ (k + 2), orthCGD A b x₀ (k + 1)⟫_ℝ = 0 := by
        rw [orthCGG_succ, inner_add_left, inner_smul_left, ← hA.inner_symm]
        simp only [conj_trivial]
        rw [hself, hα, div_mul_cancel₀ _ hdAd_pos.ne']
        ring
      have hdAd : ⟪orthCGD A b x₀ (k + 2), A (orthCGD A b x₀ (k + 1))⟫_ℝ = 0 := by
        rw [orthCGD_succ, orthCGBeta_succ]
        exact inner_neg_add_smul_betaConj_eq_zero hA (orthCGG A b x₀ (k + 2)) hd
      exact ⟨hgAd, hself, hgg, hgd, hdAd⟩

/-- In the orthogonal-gradient method for an SPD operator `A`,
`⟪g_k, A d_k⟫_ℝ = -⟪d_k, A d_k⟫_ℝ` at every iteration `k`. -/
theorem orthCGIter_inner_g_A_d {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) (k : ℕ) :
    ⟪orthCGG A b x₀ k, A (orthCGD A b x₀ k)⟫_ℝ = -⟪orthCGD A b x₀ k, A (orthCGD A b x₀ k)⟫_ℝ :=
  (orthCGIter_invariant hA b x₀ k).1

/-- In the orthogonal-gradient method for an SPD operator `A`,
`α_k = ‖g_k‖ ^ 2 / ⟪d_k, A d_k⟫_ℝ` at every iteration `k`. -/
theorem orthCGIter_alpha_eq_norm_sq_div {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    orthCGAlpha A b x₀ k =
      ‖orthCGG A b x₀ k‖ ^ 2 / ⟪orthCGD A b x₀ k, A (orthCGD A b x₀ k)⟫_ℝ := by
  rw [orthCGAlpha_def, orthStep_def, orthCGIter_inner_g_A_d hA b x₀ k, neg_div_neg_eq,
    real_inner_self_eq_norm_sq]

/-- In the orthogonal-gradient method for an SPD operator `A`,
`⟪g_k, d_k⟫_ℝ = -‖g_k‖ ^ 2` at every iteration `k`. -/
theorem orthCGIter_inner_g_d_self {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    ⟪orthCGG A b x₀ k, orthCGD A b x₀ k⟫_ℝ = -‖orthCGG A b x₀ k‖ ^ 2 :=
  (orthCGIter_invariant hA b x₀ k).2.1

/-- Adjacent gradient orthogonality `⟪g_{k+1}, g_k⟫_ℝ = 0` holds at every iteration `k` of the
orthogonal-gradient method for an SPD operator `A`. -/
theorem orthCGIter_inner_g_succ_g {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    ⟪orthCGG A b x₀ (k + 1), orthCGG A b x₀ k⟫_ℝ = 0 :=
  (orthCGIter_invariant hA b x₀ k).2.2.1

/-- Exact line-search stationarity `⟪g_{k+1}, d_k⟫_ℝ = 0` holds at every iteration `k` of the
orthogonal-gradient method for an SPD operator `A`. -/
theorem orthCGIter_inner_g_succ_d {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    ⟪orthCGG A b x₀ (k + 1), orthCGD A b x₀ k⟫_ℝ = 0 :=
  (orthCGIter_invariant hA b x₀ k).2.2.2.1

/-- Consecutive search-direction `A`-conjugacy `⟪d_{k+1}, A d_k⟫_ℝ = 0` holds at every iteration
`k` of the orthogonal-gradient method for an SPD operator `A`. -/
theorem orthCGIter_inner_d_succ_A_d {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    ⟪orthCGD A b x₀ (k + 1), A (orthCGD A b x₀ k)⟫_ℝ = 0 :=
  (orthCGIter_invariant hA b x₀ k).2.2.2.2

/-- The orthogonal-gradient step size `orthCGAlpha A b x₀ k` coincides algebraically with the
exact line-search formula `exactStep A (orthCGG A b x₀ k) (orthCGD A b x₀ k)`. -/
theorem orthCGIter_alpha_eq_exactStep {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) (k : ℕ) :
    orthCGAlpha A b x₀ k = exactStep A (orthCGG A b x₀ k) (orthCGD A b x₀ k) := by
  rw [orthCGIter_alpha_eq_norm_sq_div hA b x₀ k, exactStep_def,
    orthCGIter_inner_g_d_self hA b x₀ k, neg_neg]

/-- Whenever `g_k ≠ 0` and `A` is SPD, the orthogonal-gradient step size `orthCGAlpha A b x₀ k` is
a global exact line-search minimizer of `quadObj A b` along `orthCGD A b x₀ k`. -/
theorem orthCGIter_alpha_isExactLineSearchStep {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k : ℕ} (hg : orthCGG A b x₀ k ≠ 0) :
    Optimization.IsExactLineSearchStep
      (fun α ↦ quadObj A b (orthCGX A b x₀ k + α • orthCGD A b x₀ k))
      (orthCGAlpha A b x₀ k) := by
  have hd : orthCGD A b x₀ k ≠ 0 := by
    intro h0
    have hself := orthCGIter_inner_g_d_self hA b x₀ k
    rw [h0, inner_zero_right] at hself
    have hpos : 0 < ‖orthCGG A b x₀ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    linarith
  rw [isExactLineSearchStep_quadObj_iff_inner_grad_eq_zero hA b (orthCGX A b x₀ k) hd]
  simpa only [← orthCGX_succ, ← orthCGG_def] using orthCGIter_inner_g_succ_d hA b x₀ k

/-- Whenever `g_k ≠ 0` and `A` is SPD, the orthogonal-gradient step size `orthCGAlpha A b x₀ k` is
the unique positive-ray exact line-search minimizer of `quadObj A b` along `orthCGD A b x₀ k`. -/
theorem orthCGIter_alpha_isPositiveExactLineSearchStep {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k : ℕ} (hg : orthCGG A b x₀ k ≠ 0) :
    Optimization.IsPositiveExactLineSearchStep
      (fun α ↦ quadObj A b (orthCGX A b x₀ k + α • orthCGD A b x₀ k))
      (orthCGAlpha A b x₀ k) := by
  have hd : orthCGD A b x₀ k ≠ 0 := by
    intro h0
    have hself := orthCGIter_inner_g_d_self hA b x₀ k
    rw [h0, inner_zero_right] at hself
    have hpos : 0 < ‖orthCGG A b x₀ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    linarith
  have hdesc : ⟪quadGrad A b (orthCGX A b x₀ k), orthCGD A b x₀ k⟫_ℝ < 0 := by
    rw [← orthCGG_def, orthCGIter_inner_g_d_self hA b x₀ k]
    have hpos : 0 < ‖orthCGG A b x₀ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    linarith
  rw [isPositiveExactLineSearchStep_quadObj_iff hA b (orthCGX A b x₀ k) hd hdesc]
  exact orthCGIter_alpha_eq_exactStep hA b x₀ k

/-! ### Exact equivalence of the orthogonal-gradient and classical linear CG methods -/

/-- For an SPD operator `A`, the orthogonal-gradient method `orthCGIter` produces the exact same
sequence of states as the classical linear conjugate gradient method `cgIter`. -/
theorem orthCGIter_eq_cgIter {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) :
    ∀ k : ℕ, orthCGIter A b x₀ k = cgIter A b x₀ k
  | 0 => rfl
  | k + 1 => by
    have ih := orthCGIter_eq_cgIter hA b x₀ k
    have hα : orthStep A (quadGrad A b (orthCGIter A b x₀ k).x) (orthCGIter A b x₀ k).d =
        exactStep A (quadGrad A b (cgIter A b x₀ k).x) (cgIter A b x₀ k).d := by
      have hstep := orthCGIter_alpha_eq_exactStep hA b x₀ k
      rw [orthCGAlpha_def, orthCGG_def, orthCGX_def, orthCGD_def] at hstep
      rw [hstep, ih]
    rw [orthCGIter_succ, cgIter_succ, orthCGStep_def, cgStep_def, hα, ih]

/-- Iterate equivalence `orthCGX = cgX` for any SPD operator `A`. -/
theorem orthCGX_eq_cgX {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) (k : ℕ) :
    orthCGX A b x₀ k = cgX A b x₀ k := by
  rw [orthCGX_def, cgX_def, orthCGIter_eq_cgIter hA b x₀ k]

/-- Gradient equivalence `orthCGG = cgG` for any SPD operator `A`. -/
theorem orthCGG_eq_cgG {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) (k : ℕ) :
    orthCGG A b x₀ k = cgG A b x₀ k := by
  rw [orthCGG_def, cgG_def, orthCGX_eq_cgX hA b x₀ k]

/-- Search-direction equivalence `orthCGD = cgD` for any SPD operator `A`. -/
theorem orthCGD_eq_cgD {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) (k : ℕ) :
    orthCGD A b x₀ k = cgD A b x₀ k := by
  rw [orthCGD_def, cgD_def, orthCGIter_eq_cgIter hA b x₀ k]

/-- Step-size equivalence `orthCGAlpha = cgAlpha` for any SPD operator `A`. -/
theorem orthCGAlpha_eq_cgAlpha {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) (k : ℕ) :
    orthCGAlpha A b x₀ k = cgAlpha A b x₀ k := by
  rw [orthCGIter_alpha_eq_exactStep hA b x₀ k, cgAlpha_def, orthCGG_eq_cgG hA b x₀ k,
    orthCGD_eq_cgD hA b x₀ k]

/-- Parameter equivalence `orthCGBeta = cgBeta` for any SPD operator `A`. -/
theorem orthCGBeta_eq_cgBeta {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) (b x₀ : E) (k : ℕ) :
    orthCGBeta A b x₀ k = cgBeta A b x₀ k := by
  rw [orthCGBeta_def, cgBeta_def, orthCGG_eq_cgG hA b x₀ k, orthCGD_eq_cgD hA b x₀ (k - 1)]

/-! ### Finite termination and inherited gradient conjugacy -/

/-- In any finite-dimensional real Hilbert space `E`, the orthogonal-gradient method terminates
with zero gradient in at most `Module.finrank ℝ E` steps. -/
theorem orthCGIter_g_finrank_eq_zero [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) (b x₀ : E) :
    orthCGG A b x₀ (Module.finrank ℝ E) = 0 := by
  rw [orthCGG_eq_cgG hA b x₀]
  exact cgIter_g_finrank_eq_zero hA b x₀

/-- In any finite-dimensional real Hilbert space `E`, `orthCGX A b x₀ (Module.finrank ℝ E)`
globally minimizes `quadObj A b`. -/
theorem orthCGIter_x_finrank_isMinOn [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) (b x₀ : E) :
    IsMinOn (quadObj A b) Set.univ (orthCGX A b x₀ (Module.finrank ℝ E)) := by
  rw [orthCGX_eq_cgX hA b x₀]
  exact cgIter_x_finrank_isMinOn hA b x₀

/-- In any finite-dimensional real Hilbert space `E`, if `quadGrad A b x_star = 0`, then
`orthCGX A b x₀ (Module.finrank ℝ E) = x_star`. -/
theorem orthCGIter_x_finrank_eq_sol [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) {b x_star : E} (x₀ : E) (hstar : quadGrad A b x_star = 0) :
    orthCGX A b x₀ (Module.finrank ℝ E) = x_star := by
  rw [orthCGX_eq_cgX hA b x₀]
  exact cgIter_x_finrank_eq_sol hA x₀ hstar

/-- Non-adjacent gradient `A`-conjugacy transferred to `orthCGIter`: for all `i < k`,
`⟪orthCGG A b x₀ (k + 1), A (orthCGG A b x₀ i)⟫_ℝ = 0`. -/
theorem orthCGIter_inner_g_succ_A_g_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x₀ : E) {k i : ℕ} (hik : i < k) :
    ⟪orthCGG A b x₀ (k + 1), A (orthCGG A b x₀ i)⟫_ℝ = 0 := by
  rw [orthCGG_eq_cgG hA b x₀ (k + 1), orthCGG_eq_cgG hA b x₀ i]
  exact cgIter_inner_g_succ_A_g_eq_zero hA b x₀ hik

end EquivalenceProof

section MatrixSpecialization

/-! ### Finite-dimensional Euclidean matrix specialization -/

/-- For a real symmetric positive definite matrix `A : Matrix (Fin n) (Fin n) ℝ` and any
`b, x₀ : EuclideanSpace ℝ (Fin n)`, the orthogonal-gradient method terminates in at most `n`
steps at the unique solution `-(A⁻¹.toEuclideanLin b)`, which globally minimizes
`matrixQuadObj A b`. -/
theorem orthCGIter_matrix_terminates {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    orthCGX A.toEuclideanLin.toContinuousLinearMap b x₀ n = -(A⁻¹.toEuclideanLin b) ∧
      IsMinOn (matrixQuadObj A b) Set.univ
        (orthCGX A.toEuclideanLin.toContinuousLinearMap b x₀ n) := by
  have hSPD := Optimization.isSPD_toEuclideanCLM_of_posDef hA
  rw [orthCGX_eq_cgX hSPD b x₀ n]
  exact cgIter_matrix_terminates hA b x₀

end MatrixSpecialization

end Papers.arxiv_2308_00598
