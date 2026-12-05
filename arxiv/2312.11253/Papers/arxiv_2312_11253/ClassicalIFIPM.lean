module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.ChebyshevSolver
public import Papers.arxiv_2312_11253.InexactFeasibleQIPM
public import Papers.arxiv_2312_11253.FeasibleIR
public import Papers.arxiv_2312_11253.OssConditioningWitnesses

/-!
# Appendix B (Part 1): Classical IF-IPM Complexity (Theorem 11)

Formalizes the Chebyshev normal-equation step cost and Theorem 11 from Appendix B (`\label{sec:
CGM}`, `sn-article.tex`, lines 1433–1448) of Mohammadisiahroudi, Augustino, Sampourmahani, and
Terlaky (`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for Semidefinite
Optimization*, under standard Lean axioms. Theorem 12 (classical IR-IF-IPM complexity) and the
unified `Fin 2` Chebyshev/IF-IPM/IR witness live in `Papers.arxiv_2312_11253.ClassicalIrIfIpm`.

## Main declarations

- **Chebyshev solver step cost and OSS dimensions**: `chebyshevDegBound`,
  `chebyshevDegBound_def`, `classicalIfIpmStepCost`, `classicalIfIpmStepCost_def`,
  `chebyshevNormalApprox_scaled_err_of_degBound`, `ossMatrixM_dim_le_sq`,
  `isSoftOCost_classicalIfIpmStepCost`.
- **Theorem 11 (Classical IF-IPM complexity and errata)**: `classicalIfIpm_thm11_complexity`,
  `spectralCond_ossMatrixM_aho_le_of_trace_ge`, `exists_ossMatrixM_cond_eq_n_div_eps_of_two_le`,
  `classicalIfIpm_thm11_aho_complexity`.

## Source correspondence

`sn-article.tex`, Appendix B (`\label{sec: CGM}`, lines 1433–1448):
- Line 1435: `chebyshevDegBound`, `chebyshevNormalApprox_scaled_err_of_degBound`, and
  `classicalIfIpmStepCost` connect the degree $\lceil \kappa \ln(2 / \xi) \rceil$ Chebyshev
  normal-equation solver (`ChebyshevSolver`) and the $N_{\mathrm{oss}} \le n^2$ OSS dimensions to
  per-step arithmetic complexity $\widetilde{\mathcal{O}}(n^4 \kappa)$.
- Lines 1438–1447 (Theorem 11): `classicalIfIpm_thm11_complexity` establishes
  $\widetilde{\mathcal{O}}_{n, \kappa, 1/\epsilon}(n^{4.5} \kappa)$ arithmetic operations;
  `classicalIfIpm_thm11_aho_complexity` substitutes the repaired Theorem 5 AHO conditioning
  $\kappa = \Theta(n \omega^2 \kappa_T / \epsilon)$ to obtain
  $\widetilde{\mathcal{O}}_{n, \omega, \kappa_T, 1/\epsilon}(n^{5.5} \omega^2 \kappa_T / \epsilon)$.

## Formalization Notes

1. **Line 1443 (`polylog` argument)**: omits $n$ inside $\mathrm{polylog}(\kappa, 1/\epsilon)$;
   `classicalIfIpm_thm11_complexity` refutes `IsSoftOCost` with polylog base $\max(\kappa,
   1/\epsilon)$.
2. **Line 1447 ($\kappa$ substitution)**: writes $\kappa = \omega^2 \kappa_T / \epsilon$ instead
   of $\kappa = n \omega^2 \kappa_T / \epsilon$ ($\mathrm{tr}(X S) \le \epsilon$ means $\mu =
   \epsilon / n$). For $n \ge 2$ and $0 < \epsilon \le n$,
   `exists_ossMatrixM_cond_eq_n_div_eps_of_two_le` builds a central-path SDO with $\omega =
   \kappa_T = 1$ and $\kappa_2(M) = n / \epsilon$, and `classicalIfIpm_thm11_aho_complexity`
   refutes $\widetilde{\mathcal{O}}(n^{4.5} \omega^2 \kappa_T / \epsilon)$.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Chebyshev Normal-Equation Step Cost and OSS Dimensions -/

section ChebyshevStepCost

/-- Chebyshev polynomial degree bound $\lceil \kappa \ln(2 / \xi) \rceil$ required to achieve
relative normal-equation accuracy $\xi \in (0, 1]$ at condition bound $\kappa \ge 1$. -/
noncomputable def chebyshevDegBound (κ ξ : ℝ) : ℕ :=
  Nat.ceil (κ * Real.log (2 / ξ))

/-- Definitional expansion of `chebyshevDegBound`. -/
lemma chebyshevDegBound_def (κ ξ : ℝ) :
    chebyshevDegBound κ ξ = Nat.ceil (κ * Real.log (2 / ξ)) := by rfl

/-- Per-iteration arithmetic operation bound $(2 d + 1) n^4$ for solving the $N_{\mathrm{oss}}
\le n^2$ orthogonal subspaces system via `normalHornerEval` at `d = chebyshevDegBound κ ξ`. -/
noncomputable def classicalIfIpmStepCost (n : ℕ) (κ ξ : ℝ) : ℝ :=
  ((2 * chebyshevDegBound κ ξ + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4

/-- Definitional expansion of `classicalIfIpmStepCost`. -/
lemma classicalIfIpmStepCost_def (n : ℕ) (κ ξ : ℝ) :
    classicalIfIpmStepCost n κ ξ =
      ((2 * chebyshevDegBound κ ξ + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 := by rfl

/-- **Scaled Chebyshev normal-equation error and Horner depth at `chebyshevDegBound`**: for
invertible `M` with `M.l2CondNumber ≤ κ` and `0 < ξ ≤ 1`, evaluating
`chebyshevNormalApprox (‖M‖⁻¹ • M) (‖M‖⁻¹ • v) κ (chebyshevDegBound κ ξ)` achieves relative
error `≤ ξ` via `normalHornerEval` of depth `≤ d - 1 ≤ d` (at most `2 * d + 1` matvecs). -/
theorem chebyshevNormalApprox_scaled_err_of_degBound {N : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (v : Fin N → ℝ) {κ ξ : ℝ}
    (hM : IsUnit M) (hM_cond : M.l2CondNumber ≤ κ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    let s : ℝ := ‖M‖⁻¹
    let d : ℕ := chebyshevDegBound κ ξ
    ‖WithLp.toLp 2 (chebyshevNormalApprox (s • M) (s • v) κ d - M⁻¹ *ᵥ v)‖ ≤
        ξ * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ ∧
      chebyshevNormalApprox (s • M) (s • v) κ d =
        normalHornerEval (s • M) ((s • M)ᵀ *ᵥ (s • v))
          (chebyshevInvApproxPoly κ d).natDegree (chebyshevInvApproxPoly κ d) ∧
      (chebyshevInvApproxPoly κ d).natDegree ≤ d - 1 ∧
      (chebyshevInvApproxPoly κ d).natDegree ≤ d := by
  intro s d
  exact ⟨(chebyshevNormalApprox_scaled_err v hM hM_cond (d := d)).2 hξ0 hξ1 le_rfl,
    chebyshevNormalApprox_eq_normalHornerEval (s • M) (s • v) κ d,
    chebyshevInvApproxPoly_natDegree_le_sub_one κ d, chebyshevInvApproxPoly_natDegree_le κ d⟩

/-- **OSS matrix dimension and arithmetic step bound**: for symmetric linearly independent
constraints `A` and nullspace basis `Q₂` with `1 ≤ n`, `ossMatrixM A Q₂ P X S` is square of
dimension $n(n+1)/2 \le n^2$, so `2 * chebyshevDegBound κ ξ + 1` matvecs take at most
`classicalIfIpmStepCost n κ ξ` scalar multiplications. -/
theorem ossMatrixM_dim_le_sq {n : ℕ} {m k : Type*} [Fintype m] [Fintype k] (hn : 1 ≤ n)
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (κ ξ : ℝ) :
    Fintype.card (UpperTriIdx n) = n * (n + 1) / 2 ∧
      Fintype.card (m ⊕ k) = n * (n + 1) / 2 ∧
      Fintype.card (UpperTriIdx n) * Fintype.card (m ⊕ k) ≤ n ^ 4 ∧
      (((2 * chebyshevDegBound κ ξ + 1) *
          (Fintype.card (UpperTriIdx n) * Fintype.card (m ⊕ k)) : ℕ) : ℝ) ≤
        classicalIfIpmStepCost n κ ξ := by
  have hrow : Fintype.card (UpperTriIdx n) = n * (n + 1) / 2 := card_upperTriIdx n
  have hcol : Fintype.card (m ⊕ k) = n * (n + 1) / 2 := by
    rw [Fintype.card_sum, card_add_eq_card_upperTriIdx_of_isSdoNullspaceBasis hA hAli hQ₂, hrow]
  have hle_sq : n * (n + 1) / 2 ≤ n ^ 2 :=
    Nat.div_le_iff_le_mul_add_pred zero_lt_two |>.mpr (by nlinarith)
  have hprod : Fintype.card (UpperTriIdx n) * Fintype.card (m ⊕ k) ≤ n ^ 4 := by
    rw [hrow, hcol]
    calc (n * (n + 1) / 2) * (n * (n + 1) / 2) ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul hle_sq hle_sq
      _ = n ^ 4 := by ring
  refine ⟨hrow, hcol, hprod, ?_⟩
  rw [classicalIfIpmStepCost_def, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hprod) (Nat.cast_nonneg _)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hbd := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, one_div] at hbd
  norm_num at hbd
  exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr (by linarith [(abs_le.mp hbd).2])

/-- Lower bound $2 n^4 \kappa \ln(2 / \xi) \le \text{classicalIfIpmStepCost}(n, \kappa, \xi)$. -/
lemma classicalIfIpmStepCost_ge_mul_log {n : ℕ} {κ ξ : ℝ} :
    2 * (n : ℝ) ^ 4 * κ * Real.log (2 / ξ) ≤ classicalIfIpmStepCost n κ ξ := by
  rw [classicalIfIpmStepCost_def]
  have hceil : κ * Real.log (2 / ξ) ≤ (chebyshevDegBound κ ξ : ℝ) := by
    rw [chebyshevDegBound_def]; exact Nat.le_ceil _
  have hcast : 2 * (κ * Real.log (2 / ξ)) ≤ ((2 * chebyshevDegBound κ ξ + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  rw [show 2 * (n : ℝ) ^ 4 * κ * Real.log (2 / ξ) = 2 * (κ * Real.log (2 / ξ)) * (n : ℝ) ^ 4
    by ring]
  exact mul_le_mul_of_nonneg_right hcast (pow_nonneg (Nat.cast_nonneg _) 4)

/-- Lower bound $n^4 \kappa \le \text{classicalIfIpmStepCost}(n, \kappa, \xi)$ for
`1 ≤ κ` and `0 < ξ ≤ 1`. -/
lemma classicalIfIpmStepCost_ge {n : ℕ} {κ ξ : ℝ}
    (hκ : 1 ≤ κ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    (n : ℝ) ^ 4 * κ ≤ classicalIfIpmStepCost n κ ξ := by
  have h2_le : (2 : ℝ) ≤ 2 / ξ := by
    calc (2 : ℝ) = 2 * 1 := (mul_one _).symm
      _ ≤ 2 * (1 / ξ) := mul_le_mul_of_nonneg_left (one_le_one_div hξ0 hξ1) zero_le_two
      _ = 2 / ξ := by ring
  have hlog_ge : 1 ≤ 2 * Real.log (2 / ξ) := by
    linarith [Real.log_le_log zero_lt_two h2_le, log_two_gt_half]
  calc (n : ℝ) ^ 4 * κ ≤ (n : ℝ) ^ 4 * κ * (2 * Real.log (2 / ξ)) :=
        le_mul_of_one_le_right (by positivity) hlog_ge
    _ = 2 * (n : ℝ) ^ 4 * κ * Real.log (2 / ξ) := by ring
    _ ≤ classicalIfIpmStepCost n κ ξ := classicalIfIpmStepCost_ge_mul_log

/-- General polylogarithmic step-cost bound: whenever `1 / ξ x` is bounded polynomially in
`max 2 (L x)` and `1 ≤ κ x`, `classicalIfIpmStepCost (n x) (κ x) (ξ x)` is
$\widetilde{\mathcal{O}}_L(n(x)^4 \kappa(x))$. -/
theorem isSoftOCost_classicalIfIpmStepCost {α : Type*} {D : Set α}
    {n : α → ℕ} {κ ξ L : α → ℝ} {Cξ : ℝ} {dξ : ℕ}
    (hbound : ∀ x ∈ D, 1 ≤ κ x ∧ 0 < ξ x ∧ ξ x ≤ 1 ∧
      1 / ξ x ≤ Cξ * (max 2 (L x)) ^ dξ) :
    IsSoftOCost D (fun x ↦ classicalIfIpmStepCost (n x) (κ x) (ξ x))
      (fun x ↦ (n x : ℝ) ^ (4 : ℝ) * κ x) L := by
  let A : ℝ := 2 * (Real.log (2 * max 1 Cξ) + (dξ : ℝ)) + 3
  have hlog_pos : 0 < Real.log (2 * max 1 Cξ) := Real.log_pos (by linarith [le_max_left 1 Cξ])
  refine isSoftOCost_iff.mpr ⟨A, 1, by positivity, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hκ1, hξ0, hξ1, hξ_poly⟩
  set M : ℝ := max 2 (L x)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hMlog1 : 1 ≤ max 1 (Real.log M) := le_max_left _ _
  have h2ξ_le : 2 / ξ x ≤ (2 * max 1 Cξ) * M ^ dξ := by
    calc 2 / ξ x = 2 * (1 / ξ x) := by ring
      _ ≤ (2 * Cξ) * M ^ dξ := by linarith [mul_le_mul_of_nonneg_left hξ_poly zero_le_two]
      _ ≤ (2 * max 1 Cξ) * M ^ dξ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right 1 Cξ) zero_le_two) (pow_nonneg hM_pos.le dξ)
  have hlog_2ξ : Real.log (2 / ξ x) ≤
      (Real.log (2 * max 1 Cξ) + (dξ : ℝ)) * max 1 (Real.log M) := by
    have h1 := Real.log_le_log (by positivity) h2ξ_le
    rw [Real.log_mul (by positivity) (pow_pos hM_pos dξ).ne', Real.log_pow] at h1
    have hA1 := le_mul_of_one_le_right hlog_pos.le hMlog1
    have hA2 := mul_le_mul_of_nonneg_left (le_max_right 1 (Real.log M)) (Nat.cast_nonneg dξ)
    linarith
  have h1_2ξ : 1 ≤ 2 / ξ x :=
    (one_le_one_div hξ0 hξ1).trans (div_le_div_of_nonneg_right (by norm_num) hξ0.le)
  have hdeg_le : (chebyshevDegBound (κ x) (ξ x) : ℝ) ≤ κ x * Real.log (2 / ξ x) + 1 := by
    rw [chebyshevDegBound_def]
    exact (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hκ1) (Real.log_nonneg h1_2ξ))).le
  have hfac_le : ((2 * chebyshevDegBound (κ x) (ξ x) + 1 : ℕ) : ℝ) ≤
      A * κ x * max 1 (Real.log M) := by
    have hcast : ((2 * chebyshevDegBound (κ x) (ξ x) + 1 : ℕ) : ℝ) =
        2 * (chebyshevDegBound (κ x) (ξ x) : ℝ) + 1 := by push_cast; ring
    have h3 : 3 ≤ 3 * κ x * max 1 (Real.log M) := by
      have := one_le_mul_of_one_le_of_one_le hκ1 hMlog1; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_2ξ (zero_le_one.trans hκ1)
    rw [hcast]; dsimp [A] at *; linarith
  rw [abs_of_nonneg (by rw [classicalIfIpmStepCost_def]; positivity),
    abs_of_nonneg (by positivity), pow_one, classicalIfIpmStepCost_def,
    ← Real.rpow_natCast (n x : ℝ) 4]
  calc ((2 * chebyshevDegBound (κ x) (ξ x) + 1 : ℕ) : ℝ) * (n x : ℝ) ^ (4 : ℝ)
    _ ≤ (A * κ x * max 1 (Real.log M)) * (n x : ℝ) ^ (4 : ℝ) :=
        mul_le_mul_of_nonneg_right hfac_le (Real.rpow_nonneg (Nat.cast_nonneg _) 4)
    _ = A * ((n x : ℝ) ^ (4 : ℝ) * κ x) * max 1 (Real.log M) := by ring

end ChebyshevStepCost

/-! ### 2. Shared Soft-O Composition & Polylogarithmic Separation Helpers -/

section SoftOHelpers

/-- Product closure for `IsSoftOCost` up to a positive constant scale factor `C`. -/
lemma isSoftOCost_mul_scale {α : Type*} {D : Set α}
    {f₁ f₂ g₁ g₂ g L : α → ℝ} {C : ℝ} (hC : 0 < C)
    (h₁ : IsSoftOCost D f₁ g₁ L) (h₂ : IsSoftOCost D f₂ g₂ L)
    (hscale : ∀ x ∈ D, |g₁ x * g₂ x| ≤ C * |g x|) :
    IsSoftOCost D (fun x ↦ f₁ x * f₂ x) g L := by
  obtain ⟨c₁, k₁, hc₁, hb₁⟩ := isSoftOCost_iff.mp h₁
  obtain ⟨c₂, k₂, hc₂, hb₂⟩ := isSoftOCost_iff.mp h₂
  refine isSoftOCost_iff.mpr ⟨c₁ * c₂ * C, k₁ + k₂, by positivity, fun x hx ↦ ?_⟩
  set M : ℝ := max 1 (Real.log (max 2 (L x)))
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  calc |f₁ x * f₂ x| = |f₁ x| * |f₂ x| := abs_mul _ _
    _ ≤ (c₁ * |g₁ x| * M ^ k₁) * (c₂ * |g₂ x| * M ^ k₂) :=
        mul_le_mul (hb₁ x hx) (hb₂ x hx) (abs_nonneg _) (by positivity)
    _ = (c₁ * c₂) * |g₁ x * g₂ x| * M ^ (k₁ + k₂) := by rw [abs_mul, pow_add]; ring
    _ ≤ (c₁ * c₂) * (C * |g x|) * M ^ (k₁ + k₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hscale x hx) (by positivity))
          (pow_nonneg hM _)
    _ = (c₁ * c₂ * C) * |g x| * M ^ (k₁ + k₂) := by ring

/-- Change of polylogarithmic base for `IsSoftOCost` under polynomial dominance. -/
lemma isSoftOCost_base_change {α : Type*} {D : Set α} {f g L₁ L₂ : α → ℝ}
    {C : ℝ} {d : ℕ} (hL : ∀ x ∈ D, max 2 (L₁ x) ≤ C * (max 2 (L₂ x)) ^ d)
    (h : IsSoftOCost D f g L₁) : IsSoftOCost D f g L₂ := by
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp h
  let B : ℝ := 1 + Real.log (max 1 C) + (d : ℝ)
  have hB_ge1 : 1 ≤ B := by
    have : 0 ≤ Real.log (max 1 C) := Real.log_nonneg (le_max_left 1 C)
    linarith [show (0 : ℝ) ≤ d by positivity]
  refine isSoftOCost_iff.mpr ⟨c * B ^ k, k, mul_pos hc (pow_pos (by linarith) k), fun x hx ↦ ?_⟩
  set M₁ : ℝ := max 2 (L₁ x); set M₂ : ℝ := max 2 (L₂ x)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have h1_le : 1 ≤ max 1 (Real.log M₂) := le_max_left _ _
  have hlog_M₁ : Real.log M₁ ≤ B * max 1 (Real.log M₂) := by
    have hle := (hL x hx).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C)
      (pow_nonneg hM₂_pos.le d))
    have hlg := Real.log_le_log hM₁_pos hle
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left 1 C)).ne'
      (pow_pos hM₂_pos d).ne', Real.log_pow] at hlg
    have h1 := le_mul_of_one_le_right (Real.log_nonneg (le_max_left 1 C)) h1_le
    have h2 := mul_le_mul_of_nonneg_left (le_max_right 1 (Real.log M₂)) (Nat.cast_nonneg d)
    linarith
  have hmax_le := max_le (one_le_mul_of_one_le_of_one_le hB_ge1 h1_le) hlog_M₁
  have hpow_le : (max 1 (Real.log M₁)) ^ k ≤ B ^ k * (max 1 (Real.log M₂)) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_le k
  calc |f x| ≤ c * |g x| * (max 1 (Real.log M₁)) ^ k := hb x hx
    _ ≤ c * |g x| * (B ^ k * (max 1 (Real.log M₂)) ^ k) :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hc.le (abs_nonneg _))
    _ = (c * B ^ k) * |g x| * (max 1 (Real.log M₂)) ^ k := by ring

/-- Pullback of `ifQipmIterBound`'s $\widetilde{\mathcal{O}}(\sqrt{n})$ bound to any domain `D`
whose dimension `n` and inverse accuracy `1 / ε` are polynomially dominated by `max 2 (L x)`. -/
lemma ifQipmIterBound_isSoftOCost_of_dom {α : Type*} {D : Set α}
    {n : α → ℕ} {ε L : α → ℝ} {δ β μ₀ C : ℝ} {d : ℕ}
    (hβδ : β < δ) (hμ₀ : 0 < μ₀)
    (hdom : ∀ x ∈ D, 1 ≤ n x ∧ 0 < ε x ∧ ε x ≤ 1 ∧
      (n x : ℝ) ≤ C * (max 2 (L x)) ^ d ∧ 1 / ε x ≤ C * (max 2 (L x)) ^ d) :
    IsSoftOCost D (fun x ↦ (ifQipmIterBound (n x) δ β μ₀ (ε x) : ℝ))
      (fun x ↦ Real.sqrt (n x)) L := by
  let S : Set (ℕ × ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1}
  let L₀ : ℕ × ℝ × ℝ → ℝ := fun p ↦ max (p.1 : ℝ) (max p.2.1 (1 / p.2.2))
  have hbase := (isSoftOCost_ifQipm_qram_and_arith (δ := δ) (β := β) (μ₀ := μ₀) hβδ hμ₀
    ((IsBigOCost.refl S _).isSoftOCost L₀) ((IsBigOCost.refl S _).isSoftOCost L₀)).1
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hbase
  have hpull : IsSoftOCost D (fun x ↦ (ifQipmIterBound (n x) δ β μ₀ (ε x) : ℝ))
      (fun x ↦ Real.sqrt (n x)) (fun x ↦ L₀ (n x, 1, ε x)) :=
    isSoftOCost_iff.mpr ⟨c, k, hc, fun x hx ↦
      hb (n x, 1, ε x) ⟨(hdom x hx).1, le_rfl, (hdom x hx).2.1, (hdom x hx).2.2.1⟩⟩
  refine isSoftOCost_base_change (C := max 2 C) (d := d) (fun x hx ↦ ?_) hpull
  rcases hdom x hx with ⟨_, _, _, hnL, hεL⟩
  have hMd : 1 ≤ (max 2 (L x)) ^ d := one_le_pow₀ (le_trans one_le_two (le_max_left 2 (L x)))
  have h2C : 2 ≤ max 2 C * (max 2 (L x)) ^ d :=
    (le_mul_of_one_le_right (by positivity) hMd).trans' (by linarith [le_max_left (2 : ℝ) C])
  refine max_le h2C (max_le (hnL.trans (mul_le_mul_of_nonneg_right (le_max_right 2 C)
    (by positivity))) (max_le (by linarith) (hεL.trans (mul_le_mul_of_nonneg_right
    (le_max_right 2 C) (by positivity)))))

/-- Polylogarithmic separation: for any `k : ℕ`, `A M₀ : ℝ`, there exists `n ≥ 2` with
`M₀ < n` and `A * (max 1 (Real.log (max 2 n))) ^ k < n`. -/
lemma exists_nat_gt_mul_log_pow (k : ℕ) (A M₀ : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ M₀ < (n : ℝ) ∧ A * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k < (n : ℝ) := by
  let F : ℝ := (Nat.factorial (k + 1) : ℝ) * Real.exp 1
  let t : ℝ := max 1 (max (Real.log (max 1 (M₀ + 1))) (max A 0 * F))
  have ht1 : 1 ≤ t := le_max_left _ _
  let n : ℕ := Nat.ceil (Real.exp t)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hn_ge_exp : Real.exp t ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : 2 ≤ n := by
    exact_mod_cast (lt_of_lt_of_le (he_gt2.trans_le (Real.exp_le_exp.mpr ht1)) hn_ge_exp).le
  have hn_pos : (0 : ℝ) < n := by positivity
  have hM₀_lt : M₀ < (n : ℝ) := by
    have hexp_M : max 1 (M₀ + 1) ≤ Real.exp t := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (M₀ + 1)))]
      exact Real.exp_le_exp.mpr ((le_max_left _ (max A 0 * F)).trans (le_max_right 1 _))
    linarith [le_max_right 1 (M₀ + 1)]
  have hn_le_2exp : (n : ℝ) ≤ 2 * Real.exp t := by
    have hceil := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith [Real.one_le_exp (zero_le_one.trans ht1)]
  have hlog2_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))])
  have hlog_le : max 1 (Real.log (max 2 (n : ℝ))) ≤ 1 + t := by
    rw [max_eq_right (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)]
    have h1 := Real.log_le_log hn_pos hn_le_2exp
    rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp] at h1
    exact max_le (by linarith) (by linarith)
  have hpow_fac : (1 + t) ^ (k + 1) ≤ F * (n : ℝ) := by
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))).mp
      (Real.pow_div_factorial_le_exp (1 + t) (by positivity) (k + 1))
    rw [Real.exp_add] at h1
    calc (1 + t) ^ (k + 1) ≤ F * Real.exp t := by dsimp [F]; linarith
      _ ≤ F * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_exp (by positivity)
  refine ⟨n, hn2, hM₀_lt, ?_⟩
  have hpos_1t : 0 < 1 + t := by positivity
  have hlog_nn : 0 ≤ max 1 (Real.log (max 2 (n : ℝ))) := le_trans zero_le_one (le_max_left _ _)
  have hA_le : A * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k * (1 + t) < (n : ℝ) * (1 + t) := by
    calc A * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k * (1 + t)
      _ ≤ max A 0 * (1 + t) ^ k * (1 + t) := mul_le_mul_of_nonneg_right (mul_le_mul
          (le_max_left A 0) (pow_le_pow_left₀ hlog_nn hlog_le k) (pow_nonneg hlog_nn k)
          (le_max_right A 0)) hpos_1t.le
      _ = max A 0 * (1 + t) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ max A 0 * (F * (n : ℝ)) := mul_le_mul_of_nonneg_left hpow_fac (le_max_right A 0)
      _ ≤ t * (n : ℝ) := by
          have : max A 0 * F ≤ t := (le_max_right _ _).trans (le_max_right _ _); nlinarith
      _ < (1 + t) * (n : ℝ) := mul_lt_mul_of_pos_right (by linarith) hn_pos
      _ = (n : ℝ) * (1 + t) := by ring
  exact lt_of_mul_lt_mul_right hA_le hpos_1t.le

end SoftOHelpers

/-! ### 3. Theorem 11: Classical IF-IPM Complexity and Literal Line 1443 / 1447 Errata -/

section Theorem11

/-- Power-combining identity $\sqrt{n} \cdot (n^4 r) = n^{9/2} r$ for `0 < n`. -/
lemma sqrt_mul_pow4_mul {n : ℕ} (hn : 0 < n) (r : ℝ) :
    Real.sqrt n * ((n : ℝ) ^ (4 : ℝ) * r) = (n : ℝ) ^ (9 / 2 : ℝ) * r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow]
  have hsum : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (4 : ℝ) * r)
    _ = ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (4 : ℝ)) * r := by ring
    _ = (n : ℝ) ^ (9 / 2 : ℝ) * r := by rw [hsum]

/-- **Repaired Theorem 11 (`sn-article.tex`, lines 1438–1445)**:
1. Over all `(n, κ, ε, ξ)` with `1 ≤ n`, `1 ≤ κ`, `0 < ε ≤ 1`, `0 < ξ ≤ 1`, the total arithmetic
   cost `(ifQipmIterBound n δ β μ₀ ε : ℝ) * classicalIfIpmStepCost n κ ξ` is
   $\widetilde{\mathcal{O}}_{n, \kappa, 1/\epsilon, 1/\xi}(n^{4.5} \kappa)$;
2. For any polynomial Chebyshev precision schedule $1 / \xi(n, \kappa, \epsilon) \le C_\xi L^d$,
   the complexity simplifies to $\widetilde{\mathcal{O}}_{n, \kappa, 1/\epsilon}(n^{4.5} \kappa)$;
3. Literal line 1443's omission of `n` from $\mathrm{polylog}(\kappa, 1/\epsilon)$ fails. -/
theorem classicalIfIpm_thm11_complexity {δ β μ₀ Cξ : ℝ} {dξ : ℕ}
    (hβδ : β < δ) (hμ₀ : 0 < μ₀) (hCξ : 0 < Cξ)
    {ξ : ℕ × ℝ × ℝ → ℝ}
    (hξ : ∀ p ∈ {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1},
      0 < ξ p ∧ ξ p ≤ 1 ∧ 1 / ξ p ≤ Cξ * (max (p.1 : ℝ) (max p.2.1 (1 / p.2.2))) ^ dξ) :
    let D₄ : Set (ℕ × ℝ × ℝ × ℝ) :=
      {q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 0 < q.2.2.1 ∧ q.2.2.1 ≤ 1 ∧ 0 < q.2.2.2 ∧ q.2.2.2 ≤ 1}
    let L₄ : ℕ × ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ max (q.1 : ℝ) (max q.2.1 (max (1 / q.2.2.1) (1 / q.2.2.2)))
    let D₃ : Set (ℕ × ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 1}
    let L₃ : ℕ × ℝ × ℝ → ℝ := fun p ↦ max (p.1 : ℝ) (max p.2.1 (1 / p.2.2))
    IsSoftOCost D₄
      (fun q ↦ (ifQipmIterBound q.1 δ β μ₀ q.2.2.1 : ℝ) *
        classicalIfIpmStepCost q.1 q.2.1 q.2.2.2)
      (fun q ↦ (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1) L₄ ∧
    IsSoftOCost D₃
      (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) *
        classicalIfIpmStepCost p.1 p.2.1 (ξ p))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ) * p.2.1) L₃ ∧
    ¬ IsSoftOCost D₃
      (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) *
        classicalIfIpmStepCost p.1 p.2.1 (ξ p))
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ) * p.2.1) (fun p ↦ max p.2.1 (1 / p.2.2)) := by
  intro D₄ L₄ D₃ L₃
  have hiter₄ : IsSoftOCost D₄ (fun q ↦ (ifQipmIterBound q.1 δ β μ₀ q.2.2.1 : ℝ))
      (fun q ↦ Real.sqrt q.1) L₄ :=
    ifQipmIterBound_isSoftOCost_of_dom (C := 1) (d := 1) hβδ hμ₀ fun q hq ↦
      ⟨hq.1, hq.2.2.1, hq.2.2.2.1, by simp [L₄], by simp [L₄]⟩
  have hstep₄ : IsSoftOCost D₄ (fun q ↦ classicalIfIpmStepCost q.1 q.2.1 q.2.2.2)
      (fun q ↦ (q.1 : ℝ) ^ (4 : ℝ) * q.2.1) L₄ :=
    isSoftOCost_classicalIfIpmStepCost (Cξ := 1) (dξ := 1) fun q hq ↦
      ⟨hq.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, by simp [L₄]⟩
  have hiter₃ : IsSoftOCost D₃ (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ))
      (fun p ↦ Real.sqrt p.1) L₃ :=
    ifQipmIterBound_isSoftOCost_of_dom (C := 1) (d := 1) hβδ hμ₀ fun p hp ↦
      ⟨hp.1, hp.2.2.1, hp.2.2.2, by simp [L₃], by simp [L₃]⟩
  have hstep₃ : IsSoftOCost D₃ (fun p ↦ classicalIfIpmStepCost p.1 p.2.1 (ξ p))
      (fun p ↦ (p.1 : ℝ) ^ (4 : ℝ) * p.2.1) L₃ :=
    isSoftOCost_classicalIfIpmStepCost fun p hp ↦ by
      obtain ⟨h1, h2, h3⟩ := hξ p hp
      refine ⟨hp.2.1, h1, h2, h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        have : (1 : ℝ) ≤ p.1 := Nat.one_le_cast.mpr hp.1
        exact le_trans zero_le_one (this.trans (le_max_left _ _)))
        (le_max_right 2 (L₃ p)) dξ) hCξ.le)⟩
  refine ⟨isSoftOCost_mul_scale zero_lt_one hiter₄ hstep₄ fun q hq ↦ by
      rw [sqrt_mul_pow4_mul (lt_of_lt_of_le Nat.zero_lt_one hq.1) q.2.1, one_mul],
    isSoftOCost_mul_scale zero_lt_one hiter₃ hstep₃ fun p hp ↦ by
      rw [sqrt_mul_pow4_mul (lt_of_lt_of_le Nat.zero_lt_one hp.1) p.2.1, one_mul],
    fun hbad ↦ ?_⟩
  have hcor := (isSoftOCost_ifQipm_qram_and_arith (δ := δ) (β := β) (μ₀ := μ₀) hβδ hμ₀
    ((IsBigOCost.refl D₃ _).isSoftOCost L₃) ((IsBigOCost.refl D₃ _).isSoftOCost L₃)).2.2.2
  apply hcor
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hbad
  refine isSoftOCost_iff.mpr ⟨c, k, hc, fun p hp ↦ ?_⟩
  obtain ⟨hξ0, hξ1, _⟩ := hξ p hp
  have hκ_pos : 0 < p.2.1 := lt_of_lt_of_le zero_lt_one hp.2.1
  have hn_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp.1)
  have hmul : (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) * ((p.1 : ℝ) ^ (4 : ℝ) * p.2.1) ≤
      (ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) * classicalIfIpmStepCost p.1 p.2.1 (ξ p) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (classicalIfIpmStepCost_ge hp.2.1 hξ0 hξ1) (Nat.cast_nonneg _)
  have hbd := hb p hp
  rw [abs_of_nonneg (by rw [classicalIfIpmStepCost_def]; positivity),
    abs_of_nonneg (by positivity)] at hbd
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have htot : ((ifQipmIterBound p.1 δ β μ₀ p.2.2 : ℝ) * (p.1 : ℝ) ^ (4 : ℝ)) * p.2.1 ≤
      (c * (p.1 : ℝ) ^ (9 / 2 : ℝ) *
        (max 1 (Real.log (max 2 (max p.2.1 (1 / p.2.2))))) ^ k) * p.2.1 := by linarith [hmul, hbd]
  exact le_of_mul_le_mul_right htot hκ_pos

/-- **Repaired Theorem 5 precision bridge (`sn-article.tex`, line 1447)**: whenever
`(X, y, S) ∈ \mathcal{N}_F(\gamma)` (`γ < 1 / 2`) satisfies `(X * S).trace ≥ ε > 0`, we have
`μ = (X * S).trace / n ≥ ε / n`, so the AHO OSS condition number bound from
`spectralCond_ossMatrixM_aho_le_sharp` carries the factor `n`:
$\kappa_2(M) \le \frac{2}{1 - 2\gamma} \cdot \frac{n \omega^2 \kappa_T}{\epsilon}$. -/
theorem spectralCond_ossMatrixM_aho_le_of_trace_ge {n : ℕ} {m k : Type*} [NeZero n]
    [Fintype m] [Fintype k] {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C X S : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ} {γ ε ω : ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A) (hQ₂ : IsSdoNullspaceBasis A Q₂)
    (hX : X.PosDef) (hS : S.PosDef) (hNF : IsInFrobeniusNeighborhood A b C γ X y S)
    (hγ : γ < 1 / 2) (hε : 0 < ε) (htr : ε ≤ (X * S).trace) (hω : 0 < ω)
    (hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω) :
    let hT := posDef_transpose_ossBlockT_mul_ossBlockT hA hAli hQ₂
    let hG := posDef_transpose_ossMatrixM_mul_ossMatrixM_aho hA hAli hQ₂ hNF hγ
    Real.sqrt hG.spectralCond ≤
      (2 / (1 - 2 * γ)) * ((n : ℝ) * ω ^ 2 * Real.sqrt hT.spectralCond / ε) := by
  intro hT hG
  set μ : ℝ := (X * S).trace / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsharp := spectralCond_ossMatrixM_aho_le_sharp hA hAli hQ₂ hX hS hNF hγ rfl hω hω_max
  have hinv : 1 / μ ≤ (n : ℝ) / ε := by
    calc 1 / μ ≤ 1 / (ε / (n : ℝ)) :=
          one_div_le_one_div_of_le (div_pos hε hn_pos) (div_le_div_of_nonneg_right htr hn_pos.le)
      _ = (n : ℝ) / ε := one_div_div ε (n : ℝ)
  have hT_nn : 0 ≤ Real.sqrt hT.spectralCond := Real.sqrt_nonneg _
  have h12 : 0 ≤ 2 / (1 - 2 * γ) := div_nonneg zero_le_two (by linarith)
  calc Real.sqrt hG.spectralCond
    _ ≤ (2 / (1 - 2 * γ)) * (ω ^ 2 / μ) * Real.sqrt hT.spectralCond := hsharp
    _ = (2 / (1 - 2 * γ)) * (ω ^ 2 * (1 / μ)) * Real.sqrt hT.spectralCond := by ring
    _ ≤ (2 / (1 - 2 * γ)) * (ω ^ 2 * ((n : ℝ) / ε)) * Real.sqrt hT.spectralCond := by gcongr
    _ = (2 / (1 - 2 * γ)) * ((n : ℝ) * ω ^ 2 * Real.sqrt hT.spectralCond / ε) := by ring

private lemma sum_fin_two_support {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : ℝ) :
    ∑ i : Fin n, (if (i : ℕ) = 0 then c₀ else if (i : ℕ) = 1 then c₁ else 0) = c₀ + c₁ := by
  have hpt : ∀ i : Fin n,
      (if (i : ℕ) = 0 then c₀ else if (i : ℕ) = 1 then c₁ else 0) =
        (if i = ⟨0, by omega⟩ then c₀ else 0) + (if i = ⟨1, by omega⟩ then c₁ else 0) :=
    fun i ↦ by rcases i with ⟨_ | _ | k, hk⟩ <;> simp [Fin.ext_iff]
  simp [hpt, Finset.sum_add_distrib]

private lemma posDef_spectralCond_congr {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hAB : A = B) (hA : A.PosDef) (hB : B.PosDef) :
    hA.spectralCond = hB.spectralCond := by subst hAB; rfl

private lemma spectralCond_diagonal_eq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {d : I → ℝ} {lo hi : ℝ} (hlo_pos : 0 < lo) (hlo : ∀ i, lo ≤ d i) (hhi : ∀ i, d i ≤ hi)
    (hmin_ex : ∃ i, d i = lo) (hmax_ex : ∃ i, d i = hi) :
    ∃ hpd : (diagonal d).PosDef, hpd.spectralCond = hi / lo := by
  have hpd : (diagonal d).PosDef := posDef_diagonal_iff.mpr fun i ↦ hlo_pos.trans_le (hlo i)
  have hsym : (diagonal d).IsSymm := hpd.isHermitian.isSymm
  have hmin_ge : lo ≤ hsym.minEigenvalue :=
    hsym.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [mul_le_mul_of_nonneg_right (hlo i) (mul_self_nonneg (c i))]
  have hmax_le : hsym.maxEigenvalue ≤ hi :=
    hsym.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [mul_le_mul_of_nonneg_right (hhi i) (mul_self_nonneg (c i))]
  obtain ⟨i0, hi0⟩ := hmin_ex; obtain ⟨i1, hi1⟩ := hmax_ex
  have hmin_le : hsym.minEigenvalue ≤ lo := (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul
    (v := Pi.single i0 1) (fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h i0))
    (by
      ext i; rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h <;> [simp [h, hi0]; simp])).1
  have hmax_ge : hi ≤ hsym.maxEigenvalue := (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul
    (v := Pi.single i1 1) (fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h i1))
    (by
      ext i; rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h <;> [simp [h, hi1]; simp])).2
  refine ⟨hpd, ?_⟩
  rw [PosDef.spectralCond_def, le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge]

private lemma maxEigenvalue_smul_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {c : ℝ} {M : Matrix ι ι ℝ} (hM : M = c • (1 : Matrix ι ι ℝ)) (h : M.PosDef) :
    h.isHermitian.isSymm.maxEigenvalue = c := by
  subst hM; have hsym := h.isHermitian.isSymm
  have hle : hsym.maxEigenvalue ≤ c := hsym.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ by
    simp only [dotProduct, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_antisymm hle (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul (v := fun _ ↦ 1)
    (fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 i₀))
    (by simp [smul_mulVec, one_mulVec])).2

private lemma ossMatrixF_one_smul_one {n : ℕ} (a : ℝ) :
    ossMatrixF (1 : Matrix (Fin n) (Fin n) ℝ) (a • 1) = a • 1 := by
  apply ext_of_mulVec_single; intro v
  conv_lhs => rw [← svec_svecInv (Pi.single v 1)]
  rw [ossMatrixF_def, inv_one, transpose_one, Matrix.one_mul,
    symmKronecker_mulVec_svec (a • 1) 1 (isSymm_svecInv _), transpose_smul, transpose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    svec_smul, svec_svecInv, smul_mulVec, one_mulVec]

/-- Normalized traceless diagonal constraint `A 0 = (1 / √2) diag(1, -1, 0, …, 0)` in `Fin n`. -/
noncomputable def normDiffDiagA (n : ℕ) : Fin 1 → Matrix (Fin n) (Fin n) ℝ :=
  fun _ ↦ (1 / Real.sqrt 2) •
    diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0)

/-- Structural properties of `normDiffDiagA n` for `n ≥ 2`: symmetric, linearly independent,
traceless, orthonormal row (`A_mat * A_matᵀ = 1`), and `HasSdoIPC (normDiffDiagA n) 0 1`. -/
lemma normDiffDiagA_props {n : ℕ} (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    let A := normDiffDiagA n
    (∀ i, (A i).IsSymm) ∧ LinearIndependent ℝ A ∧ (∀ i, (A i).trace = 0) ∧
      sdoConstraintMatrix A * (sdoConstraintMatrix A)ᵀ = 1 ∧ HasSdoIPC A 0 1 := by
  have : NeZero n := ⟨by omega⟩
  have hsym : ∀ i, (normDiffDiagA n i).IsSymm := fun _ ↦ (isSymm_diagonal _).smul _
  have hli : LinearIndependent ℝ (normDiffDiagA n) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    fin_cases i
    exact (by simpa [normDiffDiagA] using congrFun (congrFun hg 0) 0 : g 0 = 0)
  have htr : ∀ i : Fin 1, (normDiffDiagA n i).trace = 0 := fun i ↦ by
    fin_cases i; simp only [normDiffDiagA, trace_smul, trace_diagonal, smul_eq_mul]
    rw [sum_fin_two_support hn 1 (-1)]; norm_num
  have hAAt : sdoConstraintMatrix (normDiffDiagA n) * (sdoConstraintMatrix (normDiffDiagA n))ᵀ =
      1 := by
    ext i j; obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hsum : ∑ u : UpperTriIdx n, sdoConstraintMatrix (normDiffDiagA n) 0 u *
        (sdoConstraintMatrix (normDiffDiagA n))ᵀ u 0 =
        (normDiffDiagA n 0).svec ⬝ᵥ (normDiffDiagA n 0).svec := by
      simp only [dotProduct, sdoConstraintMatrix_apply, transpose_apply]
    rw [Matrix.mul_apply, hsum, dotProduct_svec_eq_trace_mul (hsym 0) (hsym 0), Matrix.one_apply_eq]
    simp only [normDiffDiagA, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      diagonal_mul_diagonal, trace_smul, trace_diagonal, smul_eq_mul]
    have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    have hpt : ∀ x : Fin n,
        (if (x : ℕ) = 0 then (1 : ℝ) else if (x : ℕ) = 1 then -1 else 0) *
        (if (x : ℕ) = 0 then 1 else if (x : ℕ) = 1 then -1 else 0) =
          if (x : ℕ) = 0 then 1 else if (x : ℕ) = 1 then 1 else 0 := fun x ↦ by
      split_ifs <;> norm_num
    simp_rw [hpt]; rw [sum_fin_two_support hn 1 1, hsq]; norm_num
  have hipc : HasSdoIPC (normDiffDiagA n) 0 1 := hasSdoIPC_iff.mpr
    ⟨⟨1, isSdoPrimalInterior_iff.mpr ⟨PosDef.one, fun i ↦ by simp [htr i]⟩⟩,
    ⟨0, 1, isSdoDualInterior_iff.mpr ⟨(sdoDualSlack_zero (normDiffDiagA n) 1).symm, PosDef.one⟩⟩⟩
  exact ⟨hsym, hli, htr, hAAt, hipc⟩

/-- Exact OSS matrix and diagonal Gram matrix for `normDiffDiagA n` at `(P, X, S) = (1, c • 1, 1)`
with an orthonormal nullspace basis `Q₂`. -/
lemma normDiffDiagA_ossGram {n d : ℕ} (hn : 2 ≤ n)
    {Q₂ : Matrix (UpperTriIdx n) (Fin d) ℝ}
    (hQ₂_orth : Q₂ᵀ * Q₂ = 1) (hQ₂ : IsSdoNullspaceBasis (normDiffDiagA n) Q₂) (c : ℝ) :
    ossMatrixM (normDiffDiagA n) Q₂ 1 (c • 1) 1 =
      Matrix.fromCols (-(c • (sdoConstraintMatrix (normDiffDiagA n))ᵀ)) Q₂ ∧
    (ossMatrixM (normDiffDiagA n) Q₂ 1 (c • 1) 1)ᵀ *
        ossMatrixM (normDiffDiagA n) Q₂ 1 (c • 1) 1 =
      diagonal (Sum.elim (fun _ : Fin 1 ↦ c ^ 2) (fun _ : Fin d ↦ 1)) := by
  obtain ⟨-, -, -, hAAt, -⟩ := normDiffDiagA_props hn
  have hE1 : ossMatrixE (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
    simp [ossMatrixE_def, symmKronecker_one_one]
  have hM_eq : ossMatrixM (normDiffDiagA n) Q₂ 1 (c • 1) 1 =
      Matrix.fromCols (-(c • (sdoConstraintMatrix (normDiffDiagA n))ᵀ)) Q₂ := by
    rw [ossMatrixM_def, hE1, Matrix.one_mul, ossMatrixF_one_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
  refine ⟨hM_eq, ?_⟩; rw [hM_eq]
  have hQ_null : sdoConstraintMatrix (normDiffDiagA n) * Q₂ = 0 :=
    (isSdoNullspaceBasis_iff.mp hQ₂).1
  ext (i | i) (j | j)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have h00 := congrFun (congrFun hAAt 0) 0
    simp only [Matrix.mul_apply, transpose_apply, Matrix.fromCols_apply_inl, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, diagonal_apply, ↓reduceIte, Sum.elim_inl,
      Matrix.one_apply_eq] at h00 ⊢
    calc ∑ u : UpperTriIdx n, -(c * sdoConstraintMatrix (normDiffDiagA n) 0 u) *
          -(c * sdoConstraintMatrix (normDiffDiagA n) 0 u)
      _ = c ^ 2 * ∑ u : UpperTriIdx n, sdoConstraintMatrix (normDiffDiagA n) 0 u *
            sdoConstraintMatrix (normDiffDiagA n) 0 u := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = c ^ 2 := by rw [h00, mul_one]
  · have hij := congrFun (congrFun hQ_null i) j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
      Matrix.zero_apply, reduceCtorEq, ↓reduceIte] at hij ⊢
    calc ∑ u : UpperTriIdx n, -(c * (sdoConstraintMatrix (normDiffDiagA n))ᵀ u i) * Q₂ u j
      _ = -c * ∑ u : UpperTriIdx n, sdoConstraintMatrix (normDiffDiagA n) i u * Q₂ u j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [transpose_apply]; ring
      _ = 0 := by rw [hij, mul_zero]
  · have hji := congrFun (congrFun hQ_null j) i
    simp only [Matrix.mul_apply, transpose_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
      Matrix.zero_apply, reduceCtorEq, ↓reduceIte] at hji ⊢
    calc ∑ u : UpperTriIdx n, Q₂ u i * -(c * (sdoConstraintMatrix (normDiffDiagA n))ᵀ u j)
      _ = -c * ∑ u : UpperTriIdx n, sdoConstraintMatrix (normDiffDiagA n) j u * Q₂ u i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [transpose_apply]; ring
      _ = 0 := by rw [hji, mul_zero]
  · simpa [Matrix.mul_apply, transpose_apply, Matrix.fromCols_apply_inr, diagonal_apply,
      Matrix.one_apply] using congrFun (congrFun hQ₂_orth i) j

/-- **Sharp `Ω(n / ε)` witness refuting literal line 1447 (`κ = ω^2 κ_T / ε`)**: for every
dimension `n ≥ 2` and tolerance `0 < ε ≤ n`, there exist a symmetric linearly independent
constraint family `A`, orthonormal nullspace basis `Q₂` (`κ_T = 1`), and strictly feasible
central-path pair `(X, y, S)` with `HasSdoIPC A 0 1`, `(X * S).trace = ε`, `ω = 1`, and
$\kappa_2(M) = n / \epsilon = n \cdot (\omega^2 \kappa_T / \epsilon) >
\omega^2 \kappa_T / \epsilon$. -/
theorem exists_ossMatrixM_cond_eq_n_div_eps_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hεn : ε ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    ∃ (A : Fin 1 → Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (Q₂ : Matrix (UpperTriIdx n) (Fin d) ℝ)
      (X S : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, (A i).IsSymm) ∧ LinearIndependent ℝ A ∧ HasSdoIPC A 0 1 ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      (∃ hT : ((ossBlockT A Q₂)ᵀ * ossBlockT A Q₂).PosDef, hT.spectralCond = 1) ∧
      IsSdoCentralPath A 0 1 (ε / n) X 0 S ∧
      (X * S).trace = ε ∧ X.PosDef ∧ S.PosDef ∧
      (∃ hX : X.PosDef, ∃ hS : S.PosDef,
        max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue = 1) ∧
      ∃ hG : ((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S).PosDef,
        Real.sqrt hG.spectralCond = (n : ℝ) / ε ∧
        1 ^ 2 * 1 / ε < Real.sqrt hG.spectralCond := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨hA_symm, hA_li, hA_tr, hAAt, hipc⟩ := normDiffDiagA_props hn
  obtain ⟨d, Q₂, hQ₂_orth, hQ₂⟩ := exists_orthonormal_isSdoNullspaceBasis (normDiffDiagA n)
  have hd_eq : d = n * (n + 1) / 2 - 1 := by
    simpa using card_eq_sub_of_isSdoNullspaceBasis hA_symm hA_li hQ₂
  have hd_pos : 0 < d := by
    have : 3 ≤ n * (n + 1) / 2 := Nat.le_div_iff_mul_le zero_lt_two |>.mpr (by nlinarith)
    omega
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hT_eq : (ossBlockT (normDiffDiagA n) Q₂)ᵀ * ossBlockT (normDiffDiagA n) Q₂ = 1 := by
    have hQ_null : sdoConstraintMatrix (normDiffDiagA n) * Q₂ = 0 :=
      (isSdoNullspaceBasis_iff.mp hQ₂).1
    have hQ_null_t : Q₂ᵀ * (sdoConstraintMatrix (normDiffDiagA n))ᵀ = 0 := by
      rw [← transpose_mul, hQ_null, transpose_zero]
    rw [ossBlockT_def, fromBlocks_transpose, transpose_transpose, transpose_zero,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, transpose_zero, add_zero, zero_add, hQ₂_orth]
    rw [hAAt, fromBlocks_one]
  have hT_pd : ((ossBlockT (normDiffDiagA n) Q₂)ᵀ * ossBlockT (normDiffDiagA n) Q₂).PosDef :=
    hT_eq ▸ PosDef.one
  have hT_cond : hT_pd.spectralCond = 1 := by
    obtain ⟨h1, hsc1⟩ := spectralCond_diagonal_eq (d := fun _ : Fin 1 ⊕ Fin d ↦ (1 : ℝ))
      zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ⟨Sum.inl 0, rfl⟩ ⟨Sum.inl 0, rfl⟩
    exact (posDef_spectralCond_congr (hT_eq.trans diagonal_one.symm) hT_pd h1).trans
      (hsc1.trans (div_one 1))
  let X : Matrix (Fin n) (Fin n) ℝ := (ε / n) • 1; let S : Matrix (Fin n) (Fin n) ℝ := 1
  have hX_pd : X.PosDef := PosDef.one.smul (div_pos hε0 hn_pos); have hS_pd : S.PosDef := PosDef.one
  have hcp : IsSdoCentralPath (normDiffDiagA n) 0 1 (ε / n) X 0 S :=
    isSdoCentralPath_iff.mpr
      ⟨isSdoPrimalInterior_iff.mpr ⟨hX_pd, fun i ↦ by
        simp only [X, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, Pi.zero_apply,
          hA_tr i, mul_zero]⟩,
        isSdoDualInterior_iff.mpr ⟨(sdoDualSlack_zero (normDiffDiagA n) 1).symm, PosDef.one⟩,
        by simp [X, S]⟩
  have htr : (X * S).trace = ε := by
    simp only [X, S, Matrix.mul_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    exact div_mul_cancel₀ ε hn_pos.ne'
  have hω_max : max hX_pd.isHermitian.isSymm.maxEigenvalue
      hS_pd.isHermitian.isSymm.maxEigenvalue = 1 := by
    rw [maxEigenvalue_smul_one rfl hX_pd, maxEigenvalue_smul_one (one_smul ℝ 1).symm hS_pd,
      max_eq_right ((div_le_one hn_pos).mpr hεn)]
  have hG_eq := (normDiffDiagA_ossGram hn hQ₂_orth hQ₂ (ε / n)).2
  have hab : (ε / n) ^ 2 ≤ 1 := by
    have : ε / n ≤ 1 := (div_le_one hn_pos).mpr hεn
    nlinarith [div_nonneg hε0.le hn_pos.le]
  obtain ⟨hpd_d, hsc_d⟩ := spectralCond_diagonal_eq
    (d := Sum.elim (fun _ : Fin 1 ↦ (ε / n) ^ 2) (fun _ : Fin d ↦ (1 : ℝ)))
    (pow_pos (div_pos hε0 hn_pos) 2) (fun x ↦ by rcases x with _ | _ <;> simp [hab])
    (fun x ↦ by rcases x with _ | _ <;> simp [hab]) ⟨Sum.inl 0, rfl⟩ ⟨Sum.inr 0, rfl⟩
  have hG_pd : ((ossMatrixM (normDiffDiagA n) Q₂ 1 X S)ᵀ *
      ossMatrixM (normDiffDiagA n) Q₂ 1 X S).PosDef := hG_eq ▸ hpd_d
  have hG_sc : hG_pd.spectralCond = ((n : ℝ) / ε) ^ 2 := by
    rw [posDef_spectralCond_congr hG_eq hG_pd hpd_d, hsc_d, Sum.elim_inr]
    field_simp [hε0.ne', hn_pos.ne']
  have hsqrt_sc : Real.sqrt hG_pd.spectralCond = (n : ℝ) / ε := by
    rw [hG_sc, Real.sqrt_sq (div_nonneg hn_pos.le hε0.le)]
  exact ⟨normDiffDiagA n, d, Q₂, X, S, hA_symm, hA_li, hipc, hQ₂_orth, hQ₂, ⟨hT_pd, hT_cond⟩,
    hcp, htr, hX_pd, hS_pd, ⟨hX_pd, hS_pd, hω_max⟩, ⟨hG_pd, hsqrt_sc, by
      rw [hsqrt_sc]; simpa using div_lt_div_of_pos_right (by exact_mod_cast hn : (1 : ℝ) < n) hε0⟩⟩

/-- **Theorem 11 with repaired Theorem 5 conditioning (`sn-article.tex`, line 1447)**:
substituting $\kappa = c_\kappa n \omega^2 \kappa_T / \epsilon$ (`1 ≤ cκ`, from
$\mu = \epsilon / n$) with polynomial Chebyshev accuracy yields
$\widetilde{\mathcal{O}}_{n, \omega, \kappa_T, 1/\epsilon}(n^{5.5} \omega^2 \kappa_T / \epsilon)$
arithmetic operations, refuting literal line 1447's
$\widetilde{\mathcal{O}}(n^{4.5} \omega^2 \kappa_T / \epsilon)$ claim. -/
theorem classicalIfIpm_thm11_aho_complexity {δ β μ₀ cκ Cξ : ℝ} {dξ : ℕ}
    (hβδ : β < δ) (hμ₀ : 0 < μ₀) (hcκ : 1 ≤ cκ) (hCξ : 0 < Cξ)
    {ξ : ℕ × ℝ × ℝ × ℝ → ℝ}
    (hξ : ∀ q ∈ {q : ℕ × ℝ × ℝ × ℝ | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧
        0 < q.2.2.2 ∧ q.2.2.2 ≤ 1},
      0 < ξ q ∧ ξ q ≤ 1 ∧
        1 / ξ q ≤ Cξ * (max (q.1 : ℝ) (max q.2.1 (max q.2.2.1 (1 / q.2.2.2)))) ^ dξ) :
    let D_sub : Set (ℕ × ℝ × ℝ × ℝ) :=
      {q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧ 0 < q.2.2.2 ∧ q.2.2.2 ≤ 1}
    let L_sub : ℕ × ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ max (q.1 : ℝ) (max q.2.1 (max q.2.2.1 (1 / q.2.2.2)))
    let cost : ℕ × ℝ × ℝ × ℝ → ℝ := fun q ↦
      (ifQipmIterBound q.1 δ β μ₀ q.2.2.2 : ℝ) *
        classicalIfIpmStepCost q.1 (cκ * q.1 * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2) (ξ q)
    IsSoftOCost D_sub cost
      (fun q ↦ (q.1 : ℝ) ^ (11 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2) L_sub ∧
    ¬ IsSoftOCost D_sub cost
      (fun q ↦ (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2) L_sub := by
  intro D_sub L_sub cost
  have hiter : IsSoftOCost D_sub (fun q ↦ (ifQipmIterBound q.1 δ β μ₀ q.2.2.2 : ℝ))
      (fun q ↦ Real.sqrt q.1) L_sub :=
    ifQipmIterBound_isSoftOCost_of_dom (C := 1) (d := 1) hβδ hμ₀ fun q hq ↦
      ⟨hq.1, hq.2.2.2.1, hq.2.2.2.2, by simp [L_sub], by simp [L_sub]⟩
  have hstep : IsSoftOCost D_sub
      (fun q ↦ classicalIfIpmStepCost q.1 (cκ * q.1 * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2) (ξ q))
      (fun q ↦ (q.1 : ℝ) ^ (4 : ℝ) * (cκ * q.1 * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2)) L_sub :=
    isSoftOCost_classicalIfIpmStepCost fun q hq ↦ by
      rcases hq with ⟨hn1, hω1, hκT1, hε0, hε1⟩
      have hκ_ge1 : 1 ≤ cκ * q.1 * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2 := by
        have h1 : 1 ≤ cκ * q.1 := one_le_mul_of_one_le_of_one_le hcκ (Nat.one_le_cast.mpr hn1)
        have h3 : 1 ≤ q.2.2.1 * (1 / q.2.2.2) :=
          one_le_mul_of_one_le_of_one_le hκT1 (one_le_one_div hε0 hε1)
        calc (1 : ℝ) ≤ (cκ * q.1 * q.2.1 ^ 2) * (q.2.2.1 * (1 / q.2.2.2)) :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hω1))
                h3
          _ = cκ * q.1 * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2 := by ring
      obtain ⟨h1, h2, h3⟩ := hξ q ⟨hn1, hω1, hκT1, hε0, hε1⟩
      refine ⟨hκ_ge1, h1, h2, h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (le_trans zero_le_one ((Nat.one_le_cast.mpr hn1).trans (le_max_left _ _)))
        (le_max_right 2 (L_sub q)) dξ) hCξ.le)⟩
  have htot : IsSoftOCost D_sub cost
      (fun q ↦ (q.1 : ℝ) ^ (11 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2) L_sub :=
    isSoftOCost_mul_scale (C := cκ) (by linarith) hiter hstep fun q hq ↦ by
      have hn_pos : (0 : ℝ) < q.1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hq.1)
      have h11 : Real.sqrt q.1 * (q.1 : ℝ) ^ (4 : ℝ) * q.1 = (q.1 : ℝ) ^ (11 / 2 : ℝ) := by
        rw [mul_assoc, sqrt_mul_pow4_mul (lt_of_lt_of_le Nat.zero_lt_one hq.1),
          show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
      rw [show Real.sqrt q.1 * ((q.1 : ℝ) ^ (4 : ℝ) *
            (cκ * q.1 * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2)) =
          cκ * ((Real.sqrt q.1 * (q.1 : ℝ) ^ (4 : ℝ) * q.1) * q.2.1 ^ 2 * q.2.2.1 / q.2.2.2)
          by ring, h11, abs_mul, abs_of_pos (by linarith : 0 < cκ)]
  refine ⟨htot, fun hbad ↦ ?_⟩
  obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hbad
  have hdiff : 0 < δ - β := sub_pos.mpr hβδ
  obtain ⟨n, hn2, hn_gt_M0, hn_gt_pow⟩ :=
    exists_nat_gt_mul_log_pow k (c / cκ) (Real.exp (δ - β) / μ₀)
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hqD : (n, (1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ D_sub := ⟨hn1, le_rfl, le_rfl, zero_lt_one, le_rfl⟩
  have hbn := hb (n, 1, 1, 1) hqD
  have hL_eq : L_sub (n, 1, 1, 1) = (n : ℝ) := by
    dsimp [L_sub]; simp [max_eq_left (Nat.one_le_cast.mpr hn1)]
  have hiter_ge : Real.sqrt n ≤ (ifQipmIterBound n δ β μ₀ 1 : ℝ) := by
    rw [ifQipmIterBound_def, div_one]
    have hlog : δ - β < Real.log ((n : ℝ) * μ₀) :=
      (Real.lt_log_iff_exp_lt (mul_pos hn_pos hμ₀)).mpr ((div_lt_iff₀ hμ₀).mp hn_gt_M0)
    have h1 : 1 ≤ Real.log ((n : ℝ) * μ₀) / (δ - β) := (one_le_div hdiff).mpr hlog.le
    calc Real.sqrt n ≤ Real.sqrt n * (Real.log ((n : ℝ) * μ₀) / (δ - β)) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) h1
      _ = (Real.sqrt n / (δ - β)) * Real.log ((n : ℝ) * μ₀) := by ring
      _ ≤ (Nat.ceil ((Real.sqrt n / (δ - β)) * Real.log ((n : ℝ) * μ₀)) : ℝ) := Nat.le_ceil _
  obtain ⟨hξ0, hξ1, _⟩ := hξ (n, 1, 1, 1) hqD
  have hκ_ge1 : 1 ≤ cκ * n * (1 : ℝ) ^ 2 * 1 / 1 := by
    simpa using one_le_mul_of_one_le_of_one_le hcκ (Nat.one_le_cast.mpr hn1)
  have hrpow11 : (n : ℝ) ^ (11 / 2 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) * n := by
    rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
  have hcost_ge : cκ * (n : ℝ) ^ (11 / 2 : ℝ) ≤ cost (n, 1, 1, 1) := by
    have hrpow : Real.sqrt n * ((n : ℝ) ^ 4 * (cκ * n)) = cκ * (n : ℝ) ^ (11 / 2 : ℝ) := by
      rw [show (n : ℝ) ^ (4 : ℕ) = (n : ℝ) ^ (4 : ℝ) by norm_num,
        show Real.sqrt n * ((n : ℝ) ^ (4 : ℝ) * (cκ * n)) =
          cκ * ((Real.sqrt n * ((n : ℝ) ^ (4 : ℝ) * 1)) * n) by ring,
        sqrt_mul_pow4_mul (lt_of_lt_of_le Nat.zero_lt_one hn1) 1, mul_one, hrpow11]
    rw [← hrpow]
    exact mul_le_mul hiter_ge (by simpa using classicalIfIpmStepCost_ge (n := n) hκ_ge1 hξ0 hξ1)
      (by positivity) (Nat.cast_nonneg _)
  rw [hL_eq, abs_of_nonneg (le_trans (by positivity) hcost_ge),
    abs_of_nonneg (by positivity)] at hbn
  have hcκ_pos : 0 < cκ := by linarith
  have hmul : (cκ * (n : ℝ) ^ (9 / 2 : ℝ)) * (n : ℝ) ≤
      (cκ * (n : ℝ) ^ (9 / 2 : ℝ)) * ((c / cκ) * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k) := by
    calc (cκ * (n : ℝ) ^ (9 / 2 : ℝ)) * (n : ℝ) = cκ * (n : ℝ) ^ (11 / 2 : ℝ) := by
          rw [hrpow11]; ring
      _ ≤ c * (n : ℝ) ^ (9 / 2 : ℝ) * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k := by
          simpa only [one_pow, mul_one, div_one] using hcost_ge.trans hbn
      _ = _ := by field_simp [hcκ_pos.ne']
  have hn_le := le_of_mul_le_mul_left hmul (mul_pos hcκ_pos (Real.rpow_pos_of_pos hn_pos _))
  linarith

end Theorem11

end Papers.arxiv_2312_11253
