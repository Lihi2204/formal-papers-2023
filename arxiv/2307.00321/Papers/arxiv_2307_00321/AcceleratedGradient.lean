
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Michael Persiianov,
   Pavel Dvurechensky, Alexander Gasnikov, "Algorithms for Euclidean-regularised Optimal
   Transport", arXiv:2307.00321 (v1), https://arxiv.org/abs/2307.00321. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00321.Rounding

/-!
# Adaptive Primal-Dual Accelerated Gradient Descent (APDAGD)

Formalizes Section 3.3 of Pasechnyuk–Persiianov–Dvurechensky–Gasnikov (`arXiv:2307.00321v1`):
repaired Algorithm 3 (Adaptive Primal-Dual Accelerated Gradient Descent), a direct proof of
Theorem 3.3 (`main.tex:340-345`, Dvurechensky et al. 2018 Theorem 3) under standard Lean axioms,
Algorithm 4 (`main.tex:407-421`, rounded approximate OT via APDAGD), and Theorem 3.4
(`main.tex:400-405`).

## Main declarations

* `Papers.arxiv_2307_00321.ApdagdState`, `Papers.arxiv_2307_00321.apdagdStep`,
  `Papers.arxiv_2307_00321.apdagdIter`, `Papers.arxiv_2307_00321.apdagdPlan`:
  repaired Algorithm 3 state, adaptive backtracking step, iterate sequence, and primal plan.
* `Papers.arxiv_2307_00321.exists_apdagdTrial_descent`,
  `Papers.arxiv_2307_00321.apdagdIter_L_le`,
  `Papers.arxiv_2307_00321.apdagdIter_X_nonneg`:
  finite termination of the quadratic upper-bound line search, global adaptive smoothness cap
  `L_k ≤ max L_0 (2 * (card ι + card κ) / γ)`, and entrywise nonnegativity of `X_k`.
* `Papers.arxiv_2307_00321.apdagd_lyapunov_invariant`,
  `Papers.arxiv_2307_00321.apdagd_beta_ge`:
  master primal-dual Lyapunov invariant and quadratic weight growth `β_k ≥ γ k^2 / (8 (n + m))`.
* `Papers.arxiv_2307_00321.apdagd_convergence`,
  `Papers.arxiv_2307_00321.apdagd_convergence_bounded`:
  direct proof of Theorem 3.3 giving `O(1/k^2)` primal-dual gap, `O(1/k^2)` marginal violation,
  and `O(1/k)` primal distance bounds.
* `Papers.arxiv_2307_00321.approxOTApdagd`,
  `Papers.arxiv_2307_00321.approxOT_apdagd_mem_transportPolytope`,
  `Papers.arxiv_2307_00321.isEpsOTOptimal_approxOT_apdagd`,
  `Papers.arxiv_2307_00321.isEpsOTOptimal_approxOT_apdagd_min`:
  Algorithm 4 and Theorem 3.4 yielding an `eps`-optimal feasible transport plan in
  `O((n + m) (‖C‖_∞ + eps) / eps)` and `O(min((n + m)^(3/2) ‖C‖_∞^2 / eps^2, (n + m) ‖C‖_∞ / eps))`
  iterations.

## Source correspondence

* Section 3.3 (`main.tex:347-373`): `ApdagdState`, `apdagdStep`, `apdagdIter`, `apdagdPlan`,
  `exists_apdagdTrial_descent`, `apdagdIter_L_le`, `apdagdIter_X_nonneg`.
* Section 3.3 (`main.tex:340-345`): `apdagd_lyapunov_invariant`, `apdagd_beta_ge`,
  `apdagd_convergence`, `apdagd_convergence_bounded`.
* Section 3.3 (`main.tex:400-421`):
  `approxOTApdagd`, `approxOT_apdagd_mem_transportPolytope`,
  `isEpsOTOptimal_approxOT_apdagd`, `isEpsOTOptimal_approxOT_apdagd_min`.

## Formalization Notes

Algorithm 3 in `main.tex` contains four typographical discrepancies that
are repaired here:
1. Step-size equation: `L_{k+1} α_{k+1}^2 - α_{k+1} - β_k = 0` (repaired `- β_k` in place of
   `+ β_k`, matching `β_{k+1} = β_k + α_{k+1}` and `L_{k+1} α_{k+1}^2 = β_{k+1}`).
2. Gradient accumulator: `z_{k+1} = z_k + α_{k+1} ∇φ(\tilde λ_k, \tilde μ_k)` (uses `z_k`
   rather than `v_k`).
3. Line-search inequality: `- (L_{k+1} / 2) ‖·‖^2` on the concave dual `φ`, equivalently
   `ψ(v_{k+1}) ≤ ψ(x_{k+1}) + ⟪g(x_{k+1}), v_{k+1} - x_{k+1}⟫ + (L_{k+1} / 2) ‖v_{k+1} - x_{k+1}‖^2`
   for `ψ = -φ` (repairing `+ (L_{k+1} / 2)`).
4. Primal iterate update: evaluates `primalFromDual` at `x_{k+1} = (\tilde λ_k, \tilde μ_k)`
   rather than `v_{k+1} = (λ_{k+1}, μ_{k+1})`.
Theorem 3.3 uses `R_2` (`‖(λ^*, μ^*)‖_2 ≤ R_2`) and assumes `0 < L₀ ≤ 2 (n + m) / γ`.
Theorem 3.4 closes directly from the `1 / k^2` marginal residual branch (avoiding the unproved
`1 / k` primal-distance step in `main.tex:385`), and `isEpsOTOptimal_approxOT_apdagd_min` gives
the full `min` bound of `main.tex:400-405`.
-/

public section

noncomputable section

open scoped BigOperators Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2307_00321

/-! ### Repaired Algorithm 3: state, backtracking step, termination, and invariants -/

section AlgorithmDefs

variable {ι κ : Type*}

/-- Iterate state `(L, β, v, z, X)` of repaired Algorithm 3 (APDAGD), where `v` represents
`(λ_k, μ_k)`, `z` represents `(λ'_k, μ'_k)`, and `X` is the averaged primal matrix. -/
@[ext]
structure ApdagdState (ι κ : Type*) where
  /-- Current adaptive smoothness estimate `L_k`. -/
  L : ℝ
  /-- Accumulated step weight `β_k`. -/
  beta : ℝ
  /-- Dual iterate `(λ_k, μ_k)`. -/
  v : EuclideanSpace ℝ (ι ⊕ κ)
  /-- Mirror/gradient-accumulated dual iterate `(λ'_k, μ'_k)`. -/
  z : EuclideanSpace ℝ (ι ⊕ κ)
  /-- Averaged primal matrix iterate `X_k`. -/
  X : Matrix ι κ ℝ

/-- Repaired step-size root `α_{k+1} = (1 + √(1 + 4 L_{k+1} β_k)) / (2 L_{k+1})` solving
`L_{k+1} α^2 - α - β_k = 0`. -/
def apdagdAlpha (L beta : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * L * beta)) / (2 * L)

theorem apdagdAlpha_def (L beta : ℝ) :
    apdagdAlpha L beta = (1 + Real.sqrt (1 + 4 * L * beta)) / (2 * L) := (rfl)

/-- Accumulated weight `β_{k+1} = β_k + α_{k+1}`. -/
def apdagdBetaNext (L beta : ℝ) : ℝ :=
  beta + apdagdAlpha L beta

theorem apdagdBetaNext_def (L beta : ℝ) :
    apdagdBetaNext L beta = beta + apdagdAlpha L beta := (rfl)

/-- Extrapolated dual query point `x_{k+1} = v_k + (α_{k+1} / β_{k+1}) • (z_k - v_k)`. -/
def apdagdTrialX (beta : ℝ) (v z : EuclideanSpace ℝ (ι ⊕ κ)) (L : ℝ) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  v + (apdagdAlpha L beta / apdagdBetaNext L beta) • (z - v)

theorem apdagdTrialX_def (beta : ℝ) (v z : EuclideanSpace ℝ (ι ⊕ κ)) (L : ℝ) :
    apdagdTrialX beta v z L =
      v + (apdagdAlpha L beta / apdagdBetaNext L beta) • (z - v) := (rfl)

/-- Trial smoothness constant `2^i * (L / 2)` for backtracking index `i : ℕ`. -/
def apdagdTrialL (L : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ i * (L / 2)

theorem apdagdTrialL_def (L : ℝ) (i : ℕ) :
    apdagdTrialL L i = (2 : ℝ) ^ i * (L / 2) := (rfl)

@[simp, grind =]
theorem apdagdTrialL_zero (L : ℝ) : apdagdTrialL L 0 = L / 2 := by
  simp [apdagdTrialL_def]

@[simp, grind =]
theorem apdagdTrialL_succ (L : ℝ) (i : ℕ) :
    apdagdTrialL L (i + 1) = 2 * apdagdTrialL L i := by
  simp [apdagdTrialL_def, pow_succ']
  ring

variable [Fintype ι] [Fintype κ]

/-- Single candidate APDAGD update at trial smoothness parameter `L`. -/
def apdagdTrialStep (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : ApdagdState ι κ) (L : ℝ) : ApdagdState ι κ :=
  let α := apdagdAlpha L s.beta
  let β' := apdagdBetaNext L s.beta
  let x := apdagdTrialX s.beta s.v s.z L
  let z' := s.z - α • negDualGrad C γ a b x
  let v' := s.v + (α / β') • (z' - s.v)
  let X' := s.X + (α / β') • (primalFromDual C γ (vecLam x) (vecMu x) - s.X)
  ⟨L, β', v', z', X'⟩

theorem apdagdTrialStep_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : ApdagdState ι κ) (L : ℝ) :
    apdagdTrialStep C γ a b s L =
      ⟨L, apdagdBetaNext L s.beta,
        s.v + (apdagdAlpha L s.beta / apdagdBetaNext L s.beta) •
          ((s.z - apdagdAlpha L s.beta •
            negDualGrad C γ a b (apdagdTrialX s.beta s.v s.z L)) - s.v),
        s.z - apdagdAlpha L s.beta •
          negDualGrad C γ a b (apdagdTrialX s.beta s.v s.z L),
        s.X + (apdagdAlpha L s.beta / apdagdBetaNext L s.beta) •
          (primalFromDual C γ (vecLam (apdagdTrialX s.beta s.v s.z L))
            (vecMu (apdagdTrialX s.beta s.v s.z L)) - s.X)⟩ := by rfl

/-- Repaired quadratic upper-bound line-search acceptance condition for `ψ = negDualFun C γ a b`
at trial parameter `L`. -/
def apdagdDescentCond (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : ApdagdState ι κ) (L : ℝ) : Prop :=
  let x := apdagdTrialX s.beta s.v s.z L
  let v' := (apdagdTrialStep C γ a b s L).v
  negDualFun C γ a b v' ≤
    negDualFun C γ a b x + ⟪negDualGrad C γ a b x, v' - x⟫ + (L / 2) * ‖v' - x‖ ^ 2

theorem apdagdDescentCond_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : ApdagdState ι κ) (L : ℝ) :
    apdagdDescentCond C γ a b s L =
      (negDualFun C γ a b (apdagdTrialStep C γ a b s L).v ≤
        negDualFun C γ a b (apdagdTrialX s.beta s.v s.z L) +
          ⟪negDualGrad C γ a b (apdagdTrialX s.beta s.v s.z L),
            (apdagdTrialStep C γ a b s L).v - apdagdTrialX s.beta s.v s.z L⟫ +
          (L / 2) *
            ‖(apdagdTrialStep C γ a b s L).v - apdagdTrialX s.beta s.v s.z L‖ ^ 2) := by rfl

/-- Any `L` at least `((card ι + card κ) : ℝ) / γ` satisfies `apdagdDescentCond`. -/
theorem apdagdDescentCond_of_le (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) (s : ApdagdState ι κ) {L : ℝ}
    (hL : ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ ≤ L) :
    apdagdDescentCond C γ a b s L := by
  rw [apdagdDescentCond_def]
  set Ltrue : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ
  set x := apdagdTrialX s.beta s.v s.z L
  set v' := (apdagdTrialStep C γ a b s L).v
  have hsmooth := hasLipschitzGrad_negDualFun (C := C) hγ a b
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x v'
  have hquad : Ltrue / 2 * ‖v' - x‖ ^ 2 ≤ (L / 2) * ‖v' - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL (by norm_num)) (sq_nonneg _)
  linarith

/-- **Line-search termination**: whenever `0 < γ` and `0 < s.L`, there exists `i : ℕ` such that
the quadratic upper-bound test `apdagdDescentCond` holds at `2^i * (s.L / 2)`. -/
theorem exists_apdagdTrial_descent (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) (s : ApdagdState ι κ) (hsL : 0 < s.L) :
    ∃ i : ℕ, apdagdDescentCond C γ a b s (apdagdTrialL s.L i) := by
  set Ltrue : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ
  obtain ⟨i, hi⟩ := exists_nat_gt (Ltrue / (s.L / 2))
  refine ⟨i, apdagdDescentCond_of_le C hγ a b s ?_⟩
  have hpow : (i : ℝ) ≤ (2 : ℝ) ^ i := by
    have hnat : i < 2 ^ i := Nat.lt_pow_self (by norm_num : 1 < 2)
    exact_mod_cast hnat.le
  have hs2 : 0 < s.L / 2 := half_pos hsL
  have h1 : Ltrue < (i : ℝ) * (s.L / 2) := (div_lt_iff₀ hs2).1 hi
  have h2 : (i : ℝ) * (s.L / 2) ≤ apdagdTrialL s.L i := by
    rw [apdagdTrialL_def]
    exact mul_le_mul_of_nonneg_right hpow hs2.le
  exact (h1.trans_le h2).le

/-- Smallest backtracking index `i : ℕ` where `apdagdDescentCond` holds (defaults to `0` if
`γ ≤ 0` or `s.L ≤ 0`). -/
def apdagdBacktrackIdx (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : ApdagdState ι κ) : ℕ := by
  classical
  exact if h : 0 < γ ∧ 0 < s.L then
    Nat.find (exists_apdagdTrial_descent C h.1 a b s h.2)
  else 0

theorem apdagdBacktrackIdx_def (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {s : ApdagdState ι κ} (hsL : 0 < s.L) :
    apdagdBacktrackIdx C γ a b s =
      @Nat.find (fun i ↦ apdagdDescentCond C γ a b s (apdagdTrialL s.L i))
        (Classical.decPred _) (exists_apdagdTrial_descent C hγ a b s hsL) := by
  classical
  simp [apdagdBacktrackIdx, hγ, hsL]

/-- Repaired Algorithm 3 adaptive transition `apdagdStep`. -/
def apdagdStep (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : ApdagdState ι κ) : ApdagdState ι κ :=
  apdagdTrialStep C γ a b s (apdagdTrialL s.L (apdagdBacktrackIdx C γ a b s))

theorem apdagdStep_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : ApdagdState ι κ) :
    apdagdStep C γ a b s =
      apdagdTrialStep C γ a b s (apdagdTrialL s.L (apdagdBacktrackIdx C γ a b s)) := by rfl

/-- Iterate sequence `k ↦ (L_k, β_k, v_k, z_k, X_k)` of repaired Algorithm 3 starting from
`L_0` and `(β_0, v_0, z_0, X_0) = (0, 0, 0, 0)`. -/
def apdagdIter (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ : ℝ) : ℕ → ApdagdState ι κ
  | 0 => ⟨L₀, 0, 0, 0, 0⟩
  | k + 1 => apdagdStep C γ a b (apdagdIter C γ a b L₀ k)

@[simp, grind =]
theorem apdagdIter_zero (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (L₀ : ℝ) :
    apdagdIter C γ a b L₀ 0 = ⟨L₀, 0, 0, 0, 0⟩ := (rfl)

@[simp, grind =]
theorem apdagdIter_succ (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (L₀ : ℝ) (k : ℕ) :
    apdagdIter C γ a b L₀ (k + 1) = apdagdStep C γ a b (apdagdIter C γ a b L₀ k) := (rfl)

theorem apdagdIter_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ : ℝ) (k : ℕ) :
    apdagdIter C γ a b L₀ k =
      Nat.casesOn k ⟨L₀, 0, 0, 0, 0⟩ fun m ↦ apdagdStep C γ a b (apdagdIter C γ a b L₀ m) := by
  cases k <;> rfl

/-- Primal matrix iterate `X_k` produced by repaired Algorithm 3 after `k` steps. -/
def apdagdPlan (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ : ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  (apdagdIter C γ a b L₀ k).X

theorem apdagdPlan_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ : ℝ) (k : ℕ) :
    apdagdPlan C γ a b L₀ k = (apdagdIter C γ a b L₀ k).X := (rfl)

@[simp, grind =]
theorem apdagdPlan_zero (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (L₀ : ℝ) :
    apdagdPlan C γ a b L₀ 0 = 0 := (rfl)

end AlgorithmDefs

/-! ### Step-size algebra, adaptive smoothness bound, and nonnegativity -/

section StepProperties

variable {ι κ : Type*}

private lemma apdagdAlpha_pos {L beta : ℝ} (hL : 0 < L) (hbeta : 0 ≤ beta) :
    0 < apdagdAlpha L beta := by
  rw [apdagdAlpha_def]
  have hrad : 0 ≤ 1 + 4 * L * beta := by nlinarith
  have hnum : 0 < 1 + Real.sqrt (1 + 4 * L * beta) := by
    linarith [Real.sqrt_nonneg (1 + 4 * L * beta)]
  exact div_pos hnum (by linarith)

private lemma apdagdBetaNext_pos {L beta : ℝ} (hL : 0 < L) (hbeta : 0 ≤ beta) :
    0 < apdagdBetaNext L beta := by
  rw [apdagdBetaNext_def]
  linarith [apdagdAlpha_pos hL hbeta]

private lemma mul_sq_apdagdAlpha {L beta : ℝ} (hL : 0 < L) (hbeta : 0 ≤ beta) :
    L * (apdagdAlpha L beta) ^ 2 = apdagdBetaNext L beta := by
  rw [apdagdBetaNext_def, apdagdAlpha_def]
  set s := Real.sqrt (1 + 4 * L * beta)
  have hs : s ^ 2 = 1 + 4 * L * beta := Real.sq_sqrt (by nlinarith)
  have hdiff : L * ((1 + s) / (2 * L)) ^ 2 - (beta + (1 + s) / (2 * L)) =
      (s ^ 2 - (1 + 4 * L * beta)) / (4 * L) := by
    field_simp [hL.ne']; ring
  rw [hs, sub_self, zero_div] at hdiff
  linarith

private lemma apdagdTrialL_pos {L : ℝ} (hL : 0 < L) (i : ℕ) : 0 < apdagdTrialL L i := by
  rw [apdagdTrialL_def]
  positivity

variable [Fintype ι] [Fintype κ]

/-- Accepted step satisfies the quadratic upper-bound descent inequality. -/
theorem apdagdStep_descent (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {s : ApdagdState ι κ} (hsL : 0 < s.L) :
    let s' := apdagdStep C γ a b s
    let x := apdagdTrialX s.beta s.v s.z s'.L
    negDualFun C γ a b s'.v ≤
      negDualFun C γ a b x + ⟪negDualGrad C γ a b x, s'.v - x⟫ +
        (s'.L / 2) * ‖s'.v - x‖ ^ 2 := by
  classical
  have hspec :=
    @Nat.find_spec (fun i ↦ apdagdDescentCond C γ a b s (apdagdTrialL s.L i))
      (Classical.decPred _) (exists_apdagdTrial_descent C hγ a b s hsL)
  rw [← apdagdBacktrackIdx_def C hγ a b hsL, apdagdDescentCond_def] at hspec
  exact hspec

/-- Positivity of `L` is preserved by `apdagdStep`. -/
theorem apdagdStep_L_pos (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {s : ApdagdState ι κ} (hsL : 0 < s.L) : 0 < (apdagdStep C γ a b s).L := by
  rw [apdagdStep_def, apdagdTrialStep_def]
  exact apdagdTrialL_pos hsL _

/-- Adaptive upper bound on `L_{k+1}` after one backtracking step:
`L_{k+1} ≤ max L_k (2 * ((card ι + card κ) / γ))`. -/
theorem apdagdStep_L_le (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {s : ApdagdState ι κ} (hsL : 0 < s.L) :
    (apdagdStep C γ a b s).L ≤
      max s.L (2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)) := by
  classical
  set Ltrue : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ
  have hL_eq : (apdagdStep C γ a b s).L = apdagdTrialL s.L (apdagdBacktrackIdx C γ a b s) := by
    rw [apdagdStep_def, apdagdTrialStep_def]
  rw [hL_eq]
  cases hidx : apdagdBacktrackIdx C γ a b s with
  | zero =>
    rw [apdagdTrialL_zero]
    exact (half_le_self hsL.le).trans (le_max_left _ _)
  | succ j =>
    have hj_lt : j < @Nat.find (fun i ↦ apdagdDescentCond C γ a b s (apdagdTrialL s.L i))
        (Classical.decPred _) (exists_apdagdTrial_descent C hγ a b s hsL) := by
      rw [← apdagdBacktrackIdx_def C hγ a b hsL, hidx]
      exact Nat.lt_succ_self j
    have hj_fail : ¬ apdagdDescentCond C γ a b s (apdagdTrialL s.L j) :=
      Nat.find_min (exists_apdagdTrial_descent C hγ a b s hsL) hj_lt
    have hj_lt_true : apdagdTrialL s.L j < Ltrue := by
      by_contra! hge
      exact hj_fail (apdagdDescentCond_of_le C hγ a b s hge)
    rw [apdagdTrialL_succ]
    exact (by linarith : 2 * apdagdTrialL s.L j ≤ 2 * Ltrue).trans (le_max_right _ _)

/-- Positivity of `L_k` along `apdagdIter`. -/
theorem apdagdIter_L_pos (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) : 0 < (apdagdIter C γ a b L₀ k).L := by
  induction k with
  | zero => simpa [apdagdIter_zero] using hL₀
  | succ k ih => exact apdagdStep_L_pos C γ a b ih

/-- Global adaptive bound `L_k ≤ max L₀ (2 * ((card ι + card κ) / γ))` for all `k`. -/
theorem apdagdIter_L_le (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) :
    (apdagdIter C γ a b L₀ k).L ≤
      max L₀ (2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)) := by
  induction k with
  | zero =>
    rw [apdagdIter_zero]
    exact le_max_left _ _
  | succ k ih =>
    rw [apdagdIter_succ]
    have hk_pos := apdagdIter_L_pos C γ a b hL₀ k
    exact (apdagdStep_L_le C hγ a b hk_pos).trans (max_le ih (le_max_right _ _))

/-- Nonnegativity of `β_k` along `apdagdIter`. -/
theorem apdagdIter_beta_nonneg (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) : 0 ≤ (apdagdIter C γ a b L₀ k).beta := by
  induction k with
  | zero => simp [apdagdIter_zero]
  | succ k ih =>
    rw [apdagdIter_succ, apdagdStep_def, apdagdTrialStep_def]
    exact (apdagdBetaNext_pos (apdagdTrialL_pos (apdagdIter_L_pos C γ a b hL₀ k) _) ih).le

/-- Strict positivity of `β_k` for all `k ≥ 1`. -/
theorem apdagdIter_beta_pos (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {L₀ : ℝ} (hL₀ : 0 < L₀) {k : ℕ} (hk : 1 ≤ k) :
    0 < (apdagdIter C γ a b L₀ k).beta := by
  cases k with
  | zero => omega
  | succ m =>
    rw [apdagdIter_succ, apdagdStep_def, apdagdTrialStep_def]
    exact apdagdBetaNext_pos (apdagdTrialL_pos (apdagdIter_L_pos C γ a b hL₀ m) _)
      (apdagdIter_beta_nonneg C γ a b hL₀ m)

private lemma matrix_convex_step_eq {ι κ : Type*} {α β : ℝ} (hβα : β + α ≠ 0)
    (X Y : Matrix ι κ ℝ) :
    X + (α / (β + α)) • (Y - X) = (β / (β + α)) • X + (α / (β + α)) • Y := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have h1 : 1 - α / (β + α) = β / (β + α) := by
    apply sub_eq_zero.1
    field_simp [hβα]
    ring
  calc X i j + (α / (β + α)) * (Y i j - X i j)
      = (1 - α / (β + α)) * X i j + (α / (β + α)) * Y i j := by ring
    _ = (β / (β + α)) * X i j + (α / (β + α)) * Y i j := by rw [h1]

/-- Entrywise nonnegativity of `X_k` along `apdagdIter` when `0 < γ` and `0 < L₀`. -/
theorem apdagdIter_X_nonneg (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) (i : ι) (j : κ) :
    0 ≤ (apdagdIter C γ a b L₀ k).X i j := by
  induction k with
  | zero => simp [apdagdIter_zero]
  | succ k ih =>
    rw [apdagdIter_succ, apdagdStep_def, apdagdTrialStep_def]
    dsimp only
    set sk := apdagdIter C γ a b L₀ k
    set Lk' := apdagdTrialL sk.L (apdagdBacktrackIdx C γ a b sk)
    have hLk' : 0 < Lk' := apdagdTrialL_pos (apdagdIter_L_pos C γ a b hL₀ k) _
    have hbk : 0 ≤ sk.beta := apdagdIter_beta_nonneg C γ a b hL₀ k
    set α := apdagdAlpha Lk' sk.beta
    set β' := apdagdBetaNext Lk' sk.beta
    have hα : 0 < α := apdagdAlpha_pos hLk' hbk
    have hβ' : 0 < β' := apdagdBetaNext_pos hLk' hbk
    have hβ'_eq : β' = sk.beta + α := apdagdBetaNext_def Lk' sk.beta
    set Y := primalFromDual C γ (vecLam (apdagdTrialX sk.beta sk.v sk.z Lk'))
      (vecMu (apdagdTrialX sk.beta sk.v sk.z Lk'))
    have hcomb : sk.X + (α / β') • (Y - sk.X) = (sk.beta / β') • sk.X + (α / β') • Y := by
      rw [hβ'_eq]
      exact matrix_convex_step_eq (by linarith) sk.X Y
    rw [hcomb, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg (div_nonneg hbk hβ'.le) ih)
      (mul_nonneg (div_nonneg hα.le hβ'.le) (primalFromDual_nonneg hγ _ _ i j))

/-- Entrywise nonnegativity of `apdagdPlan C γ a b L₀ k`. -/
theorem apdagdPlan_nonneg (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) (i : ι) (j : κ) :
    0 ≤ apdagdPlan C γ a b L₀ k i j :=
  apdagdIter_X_nonneg C hγ a b hL₀ k i j

end StepProperties

/-! ### Master Lyapunov invariant, weight growth, and direct proof of Theorem 3.3 -/

section LyapunovAndTheorem3

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma negDualGrad_eq_pairToVec_sub_margOp (C : Matrix ι κ ℝ) (γ : ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    negDualGrad C γ a b v =
      pairToVec a b - margOp (primalFromDual C γ (vecLam v) (vecMu v)) := by
  rw [negDualGrad_def, margOp_eq_pairToVec, pairToVec_sub]

private lemma lagrangian_eq_regObj_sub_inner (C : Matrix ι κ ℝ) (γ : ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (X : Matrix ι κ ℝ) (lam : ι → ℝ) (mu : κ → ℝ) :
    lagrangian C γ a b X lam mu =
      regObj C γ X - ⟪pairToVec a b - margOp X, pairToVec lam mu⟫ := by
  rw [lagrangian_def, margOp_eq_pairToVec, pairToVec_sub, inner_pairToVec]
  have h1 : ∑ i, lam i * ((∑ j, X i j) - a i) = -∑ i, (a i - ∑ j, X i j) * lam i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ j, mu j * ((∑ i, X i j) - b j) = -∑ j, (b j - ∑ i, X i j) * mu j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  ring

private lemma negDualFun_sub_inner_negDualGrad_self (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    negDualFun C γ a b x - ⟪negDualGrad C γ a b x, x⟫ =
      -regObj C γ (primalFromDual C γ (vecLam x) (vecMu x)) := by
  rw [negDualFun_def, ← lagrangian_primalFromDual C hγ a b (vecLam x) (vecMu x),
    lagrangian_eq_regObj_sub_inner, pairToVec_vecLam_vecMu,
    negDualGrad_eq_pairToVec_sub_margOp]
  ring

private lemma regObj_convex_comb (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (X Y : Matrix ι κ ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    regObj C γ (u • X + v • Y) ≤ u * regObj C γ X + v * regObj C γ Y := by
  have hsc := (strongConvexOn_regObj C γ).2 (Set.mem_univ X) (Set.mem_univ Y) hu hv huv
  dsimp only [smul_eq_mul] at hsc
  have hnn : 0 ≤ γ / 2 * u * v * ‖X - Y‖ ^ 2 := by positivity
  linarith

private lemma apdagd_lyapunov_step (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {s : ApdagdState ι κ} (hsL : 0 < s.L) (hsb : 0 ≤ s.beta)
    (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    let s' := apdagdStep C γ a b s
    s'.beta * (regObj C γ s'.X - dualObj C γ a b (vecLam s'.v) (vecMu s'.v)) +
        (1 / 2 : ℝ) * ‖s'.z - v‖ ^ 2 -
      s'.beta * ⟪pairToVec a b - margOp s'.X, v⟫ ≤
    s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) +
        (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2 -
      s.beta * ⟪pairToVec a b - margOp s.X, v⟫ := by
  set L' := apdagdTrialL s.L (apdagdBacktrackIdx C γ a b s)
  set α := apdagdAlpha L' s.beta
  set β' := apdagdBetaNext L' s.beta
  set x := apdagdTrialX s.beta s.v s.z L'
  set g := negDualGrad C γ a b
  set ψ := negDualFun C γ a b
  set Y := primalFromDual C γ (vecLam x) (vecMu x)
  set s' := apdagdStep C γ a b s
  have hL'_eq : s'.L = L' := rfl
  have hL' : 0 < L' := hL'_eq ▸ apdagdStep_L_pos C γ a b hsL
  have hα : 0 < α := apdagdAlpha_pos hL' hsb
  have hβ' : 0 < β' := apdagdBetaNext_pos hL' hsb
  have hβ'_eq : β' = s.beta + α := apdagdBetaNext_def L' s.beta
  have hLα2 : L' * α ^ 2 = β' := mul_sq_apdagdAlpha hL' hsb
  have hs'_beta : s'.beta = β' := rfl
  have hs'_z : s'.z = s.z - α • g x := rfl
  have hs'_v : s'.v = s.v + (α / β') • (s'.z - s.v) := rfl
  have hs'_X : s'.X = s.X + (α / β') • (Y - s.X) := rfl
  have hv'_sub_x : s'.v - x = (α / β') • (s'.z - s.z) := by
    rw [hs'_v]
    change s.v + (α / β') • (s'.z - s.v) - (s.v + (α / β') • (s.z - s.v)) = (α / β') • (s'.z - s.z)
    module
  have hdesc : ψ s'.v ≤ ψ x + ⟪g x, s'.v - x⟫ + (L' / 2) * ‖s'.v - x‖ ^ 2 := by
    have hraw := apdagdStep_descent C hγ a b hsL
    dsimp only at hraw
    rwa [hL'_eq] at hraw
  have hnorm_vx : (L' / 2) * ‖s'.v - x‖ ^ 2 = (1 / (2 * β')) * ‖s'.z - s.z‖ ^ 2 := by
    rw [hv'_sub_x, norm_smul, Real.norm_of_nonneg (div_nonneg hα.le hβ'.le), mul_pow]
    calc (L' / 2) * ((α / β') ^ 2 * ‖s'.z - s.z‖ ^ 2)
        = ((L' * α ^ 2) / (2 * β' ^ 2)) * ‖s'.z - s.z‖ ^ 2 := by ring
      _ = (β' / (2 * β' ^ 2)) * ‖s'.z - s.z‖ ^ 2 := by rw [hLα2]
      _ = (1 / (2 * β')) * ‖s'.z - s.z‖ ^ 2 := by field_simp [hβ'.ne']
  have hβ'_desc : β' * ψ s'.v ≤ β' * ψ x + α * ⟪g x, s'.z - s.z⟫ + (1 / 2) * ‖s'.z - s.z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdesc hβ'.le
    rw [hnorm_vx] at hmul
    have h1 : β' * ⟪g x, s'.v - x⟫ = α * ⟪g x, s'.z - s.z⟫ := by
      rw [hv'_sub_x, real_inner_smul_right]
      field_simp [hβ'.ne']
    have h2 : β' * ((1 / (2 * β')) * ‖s'.z - s.z‖ ^ 2) = (1 / 2) * ‖s'.z - s.z‖ ^ 2 := by
      field_simp [hβ'.ne']
    linarith
  have hconv_v : ψ x + ⟪g x, s.v - x⟫ ≤ ψ s.v :=
    ConvexOn.add_inner_le_of_hasFDerivAt (convexOn_negDualFun hγ a b)
      ((hasLipschitzGrad_negDualFun (C := C) hγ a b).hasFDerivAt x) s.v
  have hself : ψ x - ⟪g x, x⟫ = -regObj C γ Y :=
    negDualFun_sub_inner_negDualGrad_self C hγ a b x
  have hlin_x : β' • x - s.beta • s.v = α • s.z := by
    have hx_eq : x = s.v + (α / β') • (s.z - s.v) := apdagdTrialX_def s.beta s.v s.z L'
    rw [hx_eq]
    have hc : β' * (α / β') = α := mul_div_cancel₀ _ hβ'.ne'
    calc β' • (s.v + (α / β') • (s.z - s.v)) - s.beta • s.v
        = (β' - s.beta) • s.v + (β' * (α / β')) • (s.z - s.v) := by module
      _ = α • s.v + α • (s.z - s.v) := by rw [show β' - s.beta = α by linarith [hβ'_eq], hc]
      _ = α • s.z := by module
  have hβ'_x : β' * ψ x ≤ s.beta * ψ s.v - α * regObj C γ Y + α * ⟪g x, s.z⟫ := by
    have hbv : s.beta * ψ x ≤ s.beta * ψ s.v - s.beta * ⟪g x, s.v - x⟫ := by
      linarith [mul_le_mul_of_nonneg_left hconv_v hsb]
    have hax : α * ψ x = -α * regObj C γ Y + α * ⟪g x, x⟫ := by linear_combination α * hself
    have hin : -s.beta * ⟪g x, s.v - x⟫ + α * ⟪g x, x⟫ = α * ⟪g x, s.z⟫ := by
      have hl : ⟪g x, β' • x - s.beta • s.v⟫ = β' * ⟪g x, x⟫ - s.beta * ⟪g x, s.v⟫ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have hr : ⟪g x, β' • x - s.beta • s.v⟫ = α * ⟪g x, s.z⟫ := by
        rw [hlin_x, real_inner_smul_right]
      have hsub : ⟪g x, s.v - x⟫ = ⟪g x, s.v⟫ - ⟪g x, x⟫ := inner_sub_right _ _ _
      have hcoef : β' * ⟪g x, x⟫ - s.beta * ⟪g x, s.v⟫ =
          -s.beta * (⟪g x, s.v⟫ - ⟪g x, x⟫) + α * ⟪g x, x⟫ := by
        rw [hβ'_eq]; ring
      rw [hsub]
      linarith
    linarith [show β' * ψ x = s.beta * ψ x + α * ψ x by rw [hβ'_eq]; ring]
  have hz_id : α * ⟪g x, s'.z⟫ + (1 / 2 : ℝ) * ‖s'.z - s.z‖ ^ 2 =
      (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2 - (1 / 2 : ℝ) * ‖s'.z - v‖ ^ 2 + α * ⟪g x, v⟫ := by
    have h3 : ‖s.z - v‖ ^ 2 = ‖s.z - s'.z‖ ^ 2 + 2 * ⟪s.z - s'.z, s'.z - v⟫ + ‖s'.z - v‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (s.z - s'.z) (s'.z - v)
    have hgz : s.z - s'.z = α • g x := by rw [hs'_z]; abel
    have hnorm_eq : ‖s'.z - s.z‖ = ‖s.z - s'.z‖ := norm_sub_rev s'.z s.z
    rw [hgz, real_inner_smul_left, inner_sub_right] at h3
    rw [hnorm_eq, hgz]
    linarith
  have hX_conv : β' * regObj C γ s'.X ≤ s.beta * regObj C γ s.X + α * regObj C γ Y := by
    have hX_comb : s'.X = (s.beta / β') • s.X + (α / β') • Y := by
      rw [hs'_X, hβ'_eq]
      exact matrix_convex_step_eq (by linarith) s.X Y
    have hcv := regObj_convex_comb C hγ.le s.X Y (div_nonneg hsb hβ'.le) (div_nonneg hα.le hβ'.le)
      (by rw [← add_div, ← hβ'_eq, div_self hβ'.ne'])
    rw [← hX_comb] at hcv
    have hmul := mul_le_mul_of_nonneg_left hcv hβ'.le
    have hb1 : β' * (s.beta / β' * regObj C γ s.X) = s.beta * regObj C γ s.X := by
      field_simp [hβ'.ne']
    have ha1 : β' * (α / β' * regObj C γ Y) = α * regObj C γ Y := by
      field_simp [hβ'.ne']
    linarith
  have hmarg : β' * ⟪pairToVec a b - margOp s'.X, v⟫ =
      s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + α * ⟪g x, v⟫ := by
    have hgx : g x = pairToVec a b - margOp Y := negDualGrad_eq_pairToVec_sub_margOp C γ a b x
    have hc : β' * (α / β') = α := mul_div_cancel₀ _ hβ'.ne'
    have hlin : β' • (pairToVec a b - margOp s'.X) =
        s.beta • (pairToVec a b - margOp s.X) + α • (pairToVec a b - margOp Y) := by
      rw [hs'_X, map_add, map_smul, map_sub]
      calc β' • (pairToVec a b - (margOp s.X + (α / β') • (margOp Y - margOp s.X)))
          = β' • (pairToVec a b - margOp s.X) - (β' * (α / β')) • (margOp Y - margOp s.X) := by
            module
        _ = (s.beta + α) • (pairToVec a b - margOp s.X) - α • (margOp Y - margOp s.X) := by
            rw [hβ'_eq, mul_div_cancel₀ _ (show s.beta + α ≠ 0 by linarith)]
        _ = s.beta • (pairToVec a b - margOp s.X) + α • (pairToVec a b - margOp Y) := by module
    calc β' * ⟪pairToVec a b - margOp s'.X, v⟫
        = ⟪β' • (pairToVec a b - margOp s'.X), v⟫ := (real_inner_smul_left _ _ _).symm
      _ = ⟪s.beta • (pairToVec a b - margOp s.X) + α • (pairToVec a b - margOp Y), v⟫ := by
          rw [hlin]
      _ = s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + α * ⟪g x, v⟫ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hgx]
  have hψs' : ψ s'.v = -dualObj C γ a b (vecLam s'.v) (vecMu s'.v) := negDualFun_def C γ a b s'.v
  have hψs : ψ s.v = -dualObj C γ a b (vecLam s.v) (vecMu s.v) := negDualFun_def C γ a b s.v
  have hcomb : β' * ψ s'.v ≤
      s.beta * ψ s.v - α * regObj C γ Y +
        ((1 / 2 : ℝ) * ‖s.z - v‖ ^ 2 - (1 / 2 : ℝ) * ‖s'.z - v‖ ^ 2 + α * ⟪g x, v⟫) := by
    have hstep1 : α * ⟪g x, s.z⟫ + α * ⟪g x, s'.z - s.z⟫ = α * ⟪g x, s'.z⟫ := by
      rw [inner_sub_right]; ring
    linarith
  dsimp only
  rw [hs'_beta]
  have h1 : β' * (regObj C γ s'.X - dualObj C γ a b (vecLam s'.v) (vecMu s'.v)) =
      β' * regObj C γ s'.X + β' * ψ s'.v := by
    rw [hψs']; ring
  have h2 : s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) =
      s.beta * regObj C γ s.X + s.beta * ψ s.v := by
    rw [hψs]; ring
  linarith

/-- Scaled master Lyapunov invariant holding for every `k : ℕ` (including `k = 0`). -/
theorem apdagd_lyapunov_scaled (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    (v : EuclideanSpace ℝ (ι ⊕ κ)) (k : ℕ) :
    let s := apdagdIter C γ a b L₀ k
    s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) +
        (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2 ≤
      s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  induction k with
  | zero =>
    simp [apdagdIter_zero]
  | succ k ih =>
    have hstep := apdagd_lyapunov_step C hγ a b
      (apdagdIter_L_pos C γ a b hL₀ k) (apdagdIter_beta_nonneg C γ a b hL₀ k) v
    change (apdagdIter C γ a b L₀ (k + 1)).beta *
        (regObj C γ (apdagdIter C γ a b L₀ (k + 1)).X -
          dualObj C γ a b (vecLam (apdagdIter C γ a b L₀ (k + 1)).v)
            (vecMu (apdagdIter C γ a b L₀ (k + 1)).v)) +
        (1 / 2 : ℝ) * ‖(apdagdIter C γ a b L₀ (k + 1)).z - v‖ ^ 2 ≤
      (apdagdIter C γ a b L₀ (k + 1)).beta *
        ⟪pairToVec a b - margOp (apdagdIter C γ a b L₀ (k + 1)).X, v⟫ +
        (1 / 2 : ℝ) * ‖v‖ ^ 2
    rw [apdagdIter_succ]
    linarith

/-- **Master Lyapunov invariant** for repaired Algorithm 3 (for every `k ≥ 1` and every test
vector `v : EuclideanSpace ℝ (ι ⊕ κ)`):
`regObj C γ X_k - dualObj C γ a b (vecLam v_k) (vecMu v_k) + (1 / (2 * β_k)) * ‖z_k - v‖^2 ≤`
`⟪pairToVec a b - margOp X_k, v⟫ + (1 / (2 * β_k)) * ‖v‖^2`. -/
theorem apdagd_lyapunov_invariant (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    {k : ℕ} (hk : 1 ≤ k) (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    let s := apdagdIter C γ a b L₀ k
    regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) +
        (1 / (2 * s.beta)) * ‖s.z - v‖ ^ 2 ≤
      ⟪pairToVec a b - margOp s.X, v⟫ + (1 / (2 * s.beta)) * ‖v‖ ^ 2 := by
  set s := apdagdIter C γ a b L₀ k
  have hβ : 0 < s.beta := apdagdIter_beta_pos C γ a b hL₀ hk
  have hsc := apdagd_lyapunov_scaled C hγ a b hL₀ v k
  have hdiv : (s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) +
      (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2) / s.beta ≤
      (s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + (1 / 2 : ℝ) * ‖v‖ ^ 2) / s.beta :=
    div_le_div_of_nonneg_right hsc hβ.le
  have hl : (s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) +
      (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2) / s.beta =
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) +
        (1 / (2 * s.beta)) * ‖s.z - v‖ ^ 2 := by
    field_simp [hβ.ne']
  have hr : (s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + (1 / 2 : ℝ) * ‖v‖ ^ 2) / s.beta =
      ⟪pairToVec a b - margOp s.X, v⟫ + (1 / (2 * s.beta)) * ‖v‖ ^ 2 := by
    field_simp [hβ.ne']
  rwa [hl, hr] at hdiv

/-- Quadratic weight growth whenever every iterate `L_m ≤ M` (`M > 0`):
`k^2 / (4 * M) ≤ β_k`. -/
theorem apdagd_beta_ge_of_L_le (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {L₀ M : ℝ} (hL₀ : 0 < L₀) (hM : 0 < M)
    (hbound : ∀ m : ℕ, (apdagdIter C γ a b L₀ m).L ≤ M) (k : ℕ) :
    (k : ℝ) ^ 2 / (4 * M) ≤ (apdagdIter C γ a b L₀ k).beta := by
  induction k with
  | zero => simp [apdagdIter_zero]
  | succ k ih =>
    set sk := apdagdIter C γ a b L₀ k
    set L' := (apdagdIter C γ a b L₀ (k + 1)).L
    have hL'pos : 0 < L' := apdagdIter_L_pos C γ a b hL₀ (k + 1)
    have hL'le : L' ≤ M := hbound (k + 1)
    have hbk : 0 ≤ sk.beta := apdagdIter_beta_nonneg C γ a b hL₀ k
    have hL'_eq : L' = apdagdTrialL sk.L (apdagdBacktrackIdx C γ a b sk) := rfl
    have hβ_eq : (apdagdIter C γ a b L₀ (k + 1)).beta = sk.beta + apdagdAlpha L' sk.beta := rfl
    have hsq : (L' * (k : ℝ) / M) ^ 2 ≤ 1 + 4 * L' * sk.beta := by
      have hratio : L' / M ≤ 1 := (div_le_one hM).2 hL'le
      have hratio_sq : (L' / M) ^ 2 ≤ L' / M := by nlinarith [div_nonneg hL'pos.le hM.le]
      have h4 : (L' / M) * (k : ℝ) ^ 2 ≤ 4 * L' * sk.beta := by
        have hmul := mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL'pos.le)
        have hrew1 : 4 * L' * ((k : ℝ) ^ 2 / (4 * M)) = (L' / M) * (k : ℝ) ^ 2 := by
          field_simp [hM.ne']
        linarith
      calc (L' * (k : ℝ) / M) ^ 2
          = (L' / M) ^ 2 * (k : ℝ) ^ 2 := by ring
        _ ≤ (L' / M) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hratio_sq (sq_nonneg _)
        _ ≤ 4 * L' * sk.beta := h4
        _ ≤ 1 + 4 * L' * sk.beta := by linarith
    have hsqrt : L' * (k : ℝ) / M ≤ Real.sqrt (1 + 4 * L' * sk.beta) :=
      Real.le_sqrt_of_sq_le hsq
    have hα_ge : ((k : ℝ) + 1) / (2 * M) ≤ apdagdAlpha L' sk.beta := by
      rw [apdagdAlpha_def]
      have h1 : 1 / (2 * M) ≤ 1 / (2 * L') :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : (1 + L' * (k : ℝ) / M) / (2 * L') = 1 / (2 * L') + (k : ℝ) / (2 * M) := by
        field_simp [hL'pos.ne', hM.ne']
      have h3 : (1 + L' * (k : ℝ) / M) / (2 * L') ≤
          (1 + Real.sqrt (1 + 4 * L' * sk.beta)) / (2 * L') :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith [show ((k : ℝ) + 1) / (2 * M) = 1 / (2 * M) + (k : ℝ) / (2 * M) by ring]
    rw [hβ_eq, Nat.cast_add, Nat.cast_one]
    have hquad : ((k : ℝ) + 1) ^ 2 / (4 * M) ≤ (k : ℝ) ^ 2 / (4 * M) + ((k : ℝ) + 1) / (2 * M) := by
      have hdiff : ((k : ℝ) ^ 2 / (4 * M) + ((k : ℝ) + 1) / (2 * M)) - ((k : ℝ) + 1) ^ 2 / (4 * M) =
          1 / (4 * M) := by field_simp [hM.ne']; ring
      linarith [show (0 : ℝ) ≤ 1 / (4 * M) by positivity]
    linarith

/-- Quadratic weight growth under `0 < L₀ ≤ 2 * (card ι + card κ) / γ`:
`γ * k^2 / (8 * (card ι + card κ)) ≤ β_k`. -/
theorem apdagd_beta_ge (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)) (k : ℕ) :
    γ * (k : ℝ) ^ 2 / (8 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)) ≤
      (apdagdIter C γ a b L₀ k).beta := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  set M : ℝ := 2 * (N / γ)
  have hM : 0 < M := by positivity
  have hbound : ∀ m, (apdagdIter C γ a b L₀ m).L ≤ M := fun m ↦
    (apdagdIter_L_le C hγ a b hL₀ m).trans (max_le hL₀_le le_rfl)
  have hge := apdagd_beta_ge_of_L_le C γ a b hL₀ hM hbound k
  have heq : (k : ℝ) ^ 2 / (4 * M) = γ * (k : ℝ) ^ 2 / (8 * N) := by
    dsimp [M]; field_simp [hγ.ne', hN.ne']; ring
  rwa [heq] at hge

/-- **Theorem 3.3 (`main.tex:340-345`, Dvurechensky et al. 2018 Theorem 3)**: under
`0 < L₀ ≤ 2 * (n + m) / γ` and an optimal dual pair `(lamStar, muStar)` with
`‖pairToVec lamStar muStar‖ ≤ R_2`, repaired Algorithm 3 satisfies all three `O(1/k^2)` / `O(1/k)`
primal-dual convergence bounds for `k ≥ 1`. -/
theorem apdagd_convergence (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ))
    {lamStar : ι → ℝ} {muStar : κ → ℝ} {R_2 : ℝ}
    (hopt : primalFromDual C γ lamStar muStar = regOptPlan C γ a b)
    (hR2 : ‖pairToVec lamStar muStar‖ ≤ R_2) {k : ℕ} (hk : 1 ≤ k) :
    let s := apdagdIter C γ a b L₀ k
    let N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    regObj C γ s.X - regObj C γ (regOptPlan C γ a b) ≤
        regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ∧
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤ 0 ∧
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤
        16 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      |regObj C γ s.X - regObj C γ (regOptPlan C γ a b)| ≤
        16 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      ‖margOp s.X - pairToVec a b‖ ≤ 16 * N * R_2 / (γ * (k : ℝ) ^ 2) ∧
      ‖s.X - regOptPlan C γ a b‖ ≤ 8 * Real.sqrt N * R_2 / (γ * (k : ℝ)) := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  set s := apdagdIter C γ a b L₀ k
  set XStar := regOptPlan C γ a b
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  set r : EuclideanSpace ℝ (ι ⊕ κ) := pairToVec a b - margOp s.X
  set vStar : EuclideanSpace ℝ (ι ⊕ κ) := pairToVec lamStar muStar
  have hN : 0 < N := by positivity
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hR2_nonneg : 0 ≤ R_2 := (norm_nonneg _).trans hR2
  have hX_nn : ∀ i j, 0 ≤ s.X i j := apdagdIter_X_nonneg C hγ a b hL₀ k
  have hXStar_mem : XStar ∈ Matrix.transportPolytope a b :=
    regOptPlan_mem_transportPolytope C hγ ha hb
  have hβ_pos : 0 < s.beta := apdagdIter_beta_pos C γ a b hL₀ hk
  have hβ_ge : γ * (k : ℝ) ^ 2 / (8 * N) ≤ s.beta :=
    apdagd_beta_ge C hγ ha hb hL₀ hL₀_le k
  have hinv_β : 1 / s.beta ≤ 8 * N / (γ * (k : ℝ) ^ 2) := by
    rw [one_div_le hβ_pos (by positivity)]
    have hdiv : 1 / (8 * N / (γ * (k : ℝ) ^ 2)) = γ * (k : ℝ) ^ 2 / (8 * N) := by
      field_simp [hγ.ne', hN.ne', hk0.ne']
    linarith
  have hdualStar : dualObj C γ a b lamStar muStar = regObj C γ XStar := by
    rw [← lagrangian_primalFromDual C hγ a b lamStar muStar, hopt,
      lagrangian_eq_regObj_of_hasMarginals C γ (Matrix.mem_transportPolytope.1 hXStar_mem).2]
  have hdual_le_Star : dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤ regObj C γ XStar :=
    weak_duality C hγ a b hXStar_mem (vecLam s.v) (vecMu s.v)
  have h1 : regObj C γ s.X - regObj C γ XStar ≤
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) := by linarith
  have hlyap0 := apdagd_lyapunov_invariant C hγ a b hL₀ hk 0
  simp only [sub_zero, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hlyap0
  have hz0 : 0 ≤ (1 / (2 * s.beta)) * ‖s.z‖ ^ 2 := by positivity
  have h2 : regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤ 0 := by linarith
  have h3 : regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤
      16 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) :=
    h2.trans (by positivity)
  have hgap_norm : (γ / 2) * ‖s.X - XStar‖ ^ 2 ≤
      regObj C γ s.X - ⟪r, vStar⟫ - regObj C γ XStar := by
    have h := half_mul_norm_sq_sub_regOptPlan_le_of_dual C hγ a b hX_nn lamStar muStar hopt
    rw [lagrangian_eq_regObj_sub_inner, hdualStar] at h
    exact h
  have hinner_bd : -⟪r, vStar⟫ ≤ ‖r‖ * R_2 := by
    have hneg : -⟪r, vStar⟫ = ⟪-r, vStar⟫ := (inner_neg_left r vStar).symm
    have hcs : ⟪-r, vStar⟫ ≤ ‖-r‖ * ‖vStar‖ := real_inner_le_norm (-r) vStar
    rw [norm_neg] at hcs
    exact hneg ▸ hcs.trans (mul_le_mul_of_nonneg_left hR2 (norm_nonneg r))
  have hmarg_norm : ‖margOp s.X - pairToVec a b‖ ≤ 16 * N * R_2 / (γ * (k : ℝ) ^ 2) := by
    rw [norm_sub_rev]
    change ‖r‖ ≤ 16 * N * R_2 / (γ * (k : ℝ) ^ 2)
    by_cases hr0 : r = 0
    · rw [hr0, norm_zero]; positivity
    · rcases hR2_nonneg.eq_or_lt with hR0 | hRpos
      · have hv0 : vStar = 0 := norm_eq_zero.1 (le_antisymm (hR0 ▸ hR2) (norm_nonneg _))
        have hnorm0 : (γ / 2) * ‖s.X - XStar‖ ^ 2 ≤ 0 := by
          have := hgap_norm
          rw [hv0, inner_zero_right, sub_zero] at this
          linarith [h1, h2]
        have hXeq : s.X = XStar := by
          have hsq0 : ‖s.X - XStar‖ ^ 2 ≤ 0 := by nlinarith
          exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
            (by nlinarith [norm_nonneg (s.X - XStar)]) (norm_nonneg _)))
        have hr_zero : r = 0 := by
          have hm :=
            (Matrix.hasMarginals_def XStar a b).1 (Matrix.mem_transportPolytope.1 hXStar_mem).2
          have hm_eq : margOp XStar = pairToVec a b := by
            rw [margOp_eq_pairToVec]
            congr 1 <;> funext idx
            · exact hm.1 idx
            · exact hm.2 idx
          dsimp only [r]
          rw [hXeq, hm_eq, sub_self]
        exact absurd hr_zero hr0
      · have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr0
        set v := -(2 * R_2 / ‖r‖) • r
        have hlyap_v : regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) +
            (1 / (2 * s.beta)) * ‖s.z - v‖ ^ 2 ≤
            ⟪r, v⟫ + (1 / (2 * s.beta)) * ‖v‖ ^ 2 :=
          apdagd_lyapunov_invariant C hγ a b hL₀ hk v
        have hzv : 0 ≤ (1 / (2 * s.beta)) * ‖s.z - v‖ ^ 2 := by positivity
        have hir : ⟪r, v⟫ = -2 * R_2 * ‖r‖ := by
          dsimp only [v]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hr_pos.ne']
        have hvn : ‖v‖ ^ 2 = 4 * R_2 ^ 2 := by
          dsimp only [v]
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), mul_pow]
          field_simp [hr_pos.ne']; ring
        rw [hvn, hir] at hlyap_v
        have hlyap_ub : regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤
            -2 * R_2 * ‖r‖ + (2 / s.beta) * R_2 ^ 2 := by
          have heq_coef : (1 / (2 * s.beta)) * (4 * R_2 ^ 2) = (2 / s.beta) * R_2 ^ 2 := by
            field_simp [hβ_pos.ne']; ring
          linarith [hlyap_v, hzv, heq_coef]
        have hlow : -R_2 * ‖r‖ ≤ regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) := by
          have hnn_norm : 0 ≤ (γ / 2) * ‖s.X - XStar‖ ^ 2 := by positivity
          linarith [h1, hgap_norm, hinner_bd]
        have hmul : R_2 * ‖r‖ ≤ (2 / s.beta) * R_2 ^ 2 := by linarith
        have hdiv_r : ‖r‖ ≤ (2 / s.beta) * R_2 := by
          have := div_le_div_of_nonneg_right hmul hRpos.le
          have hr1 : R_2 * ‖r‖ / R_2 = ‖r‖ := by field_simp [hRpos.ne']
          have hr2 : (2 / s.beta) * R_2 ^ 2 / R_2 = (2 / s.beta) * R_2 := by
            field_simp [hRpos.ne', hβ_pos.ne']
          rwa [hr1, hr2] at this
        have hbd2 : 2 / s.beta ≤ 16 * N / (γ * (k : ℝ) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hinv_β (by norm_num : (0 : ℝ) ≤ 2)
          linarith [show (2 : ℝ) * (1 / s.beta) = 2 / s.beta by ring,
            show (2 : ℝ) * (8 * N / (γ * (k : ℝ) ^ 2)) = 16 * N / (γ * (k : ℝ) ^ 2) by ring]
        calc ‖r‖ ≤ (2 / s.beta) * R_2 := hdiv_r
          _ ≤ (16 * N / (γ * (k : ℝ) ^ 2)) * R_2 := mul_le_mul_of_nonneg_right hbd2 hRpos.le
          _ = 16 * N * R_2 / (γ * (k : ℝ) ^ 2) := by ring
  have h4 : |regObj C γ s.X - regObj C γ XStar| ≤ 16 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have hnn_norm : 0 ≤ (γ / 2) * ‖s.X - XStar‖ ^ 2 := by positivity
      have hmarg_r : ‖r‖ ≤ 16 * N * R_2 / (γ * (k : ℝ) ^ 2) := by
        simpa only [r, norm_sub_rev] using hmarg_norm
      have hprod : ‖r‖ * R_2 ≤ 16 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) := by
        calc ‖r‖ * R_2 ≤ (16 * N * R_2 / (γ * (k : ℝ) ^ 2)) * R_2 :=
              mul_le_mul_of_nonneg_right hmarg_r hR2_nonneg
          _ = 16 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) := by ring
      linarith [hgap_norm, hinner_bd]
    · exact (h1.trans h3)
  have h6 : ‖s.X - XStar‖ ≤ 8 * Real.sqrt N * R_2 / (γ * (k : ℝ)) := by
    have hlyap_star := apdagd_lyapunov_invariant C hγ a b hL₀ hk vStar
    dsimp only at hlyap_star
    have hzv_star : 0 ≤ (1 / (2 * s.beta)) * ‖s.z - vStar‖ ^ 2 := by positivity
    have hgap_star : (γ / 2) * ‖s.X - XStar‖ ^ 2 ≤ (1 / (2 * s.beta)) * R_2 ^ 2 := by
      have hvs_sq : ‖vStar‖ ^ 2 ≤ R_2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR2 2
      have hvs_term : (1 / (2 * s.beta)) * ‖vStar‖ ^ 2 ≤ (1 / (2 * s.beta)) * R_2 ^ 2 :=
        mul_le_mul_of_nonneg_left hvs_sq (by positivity)
      have hlyap_vstar : regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤
          ⟪r, vStar⟫ + (1 / (2 * s.beta)) * R_2 ^ 2 := by
        linarith [hlyap_star, hzv_star, hvs_term]
      linarith [hgap_norm, h1]
    have hhalf_inv : 1 / (2 * s.beta) ≤ 4 * N / (γ * (k : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hinv_β (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [show (1 / 2 : ℝ) * (1 / s.beta) = 1 / (2 * s.beta) by ring,
        show (1 / 2 : ℝ) * (8 * N / (γ * (k : ℝ) ^ 2)) = 4 * N / (γ * (k : ℝ) ^ 2) by ring]
    have hsq_bd : ‖s.X - XStar‖ ^ 2 ≤ (8 * Real.sqrt N * R_2 / (γ * (k : ℝ))) ^ 2 := by
      have hmul2 : ‖s.X - XStar‖ ^ 2 ≤ (2 / γ) * ((4 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2) := by
        have hstep1 : (γ / 2) * ‖s.X - XStar‖ ^ 2 ≤ (4 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2 :=
          hgap_star.trans (mul_le_mul_of_nonneg_right hhalf_inv (sq_nonneg R_2))
        have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 2 / γ)
        have hleft : (2 / γ) * ((γ / 2) * ‖s.X - XStar‖ ^ 2) = ‖s.X - XStar‖ ^ 2 := by
          field_simp [hγ.ne']
        rwa [hleft] at hmul
      have hrhs : (8 * Real.sqrt N * R_2 / (γ * (k : ℝ))) ^ 2 =
          64 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN.le]
        ring
      have h2gam : (2 / γ) * ((4 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2) =
          8 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) := by
        field_simp [hγ.ne', hk0.ne']; ring
      rw [hrhs]
      have h8le64 : 8 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) ≤
          64 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) := by
        gcongr; norm_num
      exact hmul2.trans (h2gam ▸ h8le64)
    exact le_of_sq_le_sq hsq_bd (by positivity)
  exact ⟨h1, h2, h3, h4, hmarg_norm, h6⟩

/-- Specialization of Theorem 3.3 (`apdagd_convergence`) using `exists_optimal_dual_bounded`,
taking `R_2 = √(card ι + card κ) * (infNorm C + γ)` explicitly from `0 ≤ C` and `0 < γ`. -/
theorem apdagd_convergence_bounded {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ))
    {k : ℕ} (hk : 1 ≤ k) :
    let s := apdagdIter C γ a b L₀ k
    let N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    let R_2 : ℝ := Real.sqrt N * (infNorm C + γ)
    regObj C γ s.X - regObj C γ (regOptPlan C γ a b) ≤
        regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ∧
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤ 0 ∧
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤
        16 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      |regObj C γ s.X - regObj C γ (regOptPlan C γ a b)| ≤
        16 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      ‖margOp s.X - pairToVec a b‖ ≤ 16 * N * R_2 / (γ * (k : ℝ) ^ 2) ∧
      ‖s.X - regOptPlan C γ a b‖ ≤ 8 * Real.sqrt N * R_2 / (γ * (k : ℝ)) := by
  obtain ⟨lamStar, muStar, hopt, _, hlam, hmu, _⟩ :=
    exists_optimal_dual_bounded hC hγ ha hb
  have hM : 0 ≤ infNorm C + γ := add_nonneg (infNorm_nonneg C) hγ.le
  have hR2 : ‖pairToVec lamStar muStar‖ ≤
      Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + γ) :=
    norm_pairToVec_le_of_abs_le hM hlam hmu
  exact apdagd_convergence C hγ ha hb hL₀ hL₀_le hopt hR2 hk

end LyapunovAndTheorem3

/-! ### Algorithm 4 and Theorem 3.4: `ε`-optimal feasible transport via APDAGD + rounding -/

section Algorithm4AndTheorem4

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Algorithm 4 (`main.tex:407-421`)**: runs repaired Algorithm 3 with
regularisation parameter `γ = eps / 3` for `K` iterations and rounds the resulting primal matrix
onto `Matrix.transportPolytope a b` via `roundPlan`. -/
def approxOTApdagd (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ eps : ℝ) (K : ℕ) : Matrix ι κ ℝ :=
  roundPlan (apdagdPlan C (eps / 3) a b L₀ K) a b

theorem approxOT_apdagd_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ eps : ℝ) (K : ℕ) :
    approxOTApdagd C a b L₀ eps K = roundPlan (apdagdPlan C (eps / 3) a b L₀ K) a b := (rfl)

/-- Feasibility of Algorithm 4 (`approxOTApdagd C a b L₀ eps K ∈ Matrix.transportPolytope a b`)
whenever `0 < eps`, `0 < L₀`, and `(a, b)` are probability simplex vectors. -/
theorem approxOT_apdagd_mem_transportPolytope (C : Matrix ι κ ℝ) (L₀ : ℝ) {eps : ℝ}
    (heps : 0 < eps) (hL₀ : 0 < L₀) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) (K : ℕ) :
    approxOTApdagd C a b L₀ eps K ∈ Matrix.transportPolytope a b := by
  rw [approxOT_apdagd_def]
  exact roundPlan_mem_transportPolytope (apdagdPlan_nonneg C (by linarith) a b hL₀ K) ha hb

/-- **Theorem 3.4 (`main.tex:400-405`)**: for `0 ≤ C`, `0 < eps`, simplex marginals `(a, b)`,
initial smoothness `0 < L₀ ≤ 2 * (card ι + card κ) / (eps / 3)`, and
`17 * (card ι + card κ) * (infNorm C + eps) / eps ≤ K`, Algorithm 4 returns an `eps`-optimal
feasible transportation plan `IsEpsOTOptimal C a b eps (approxOTApdagd C a b L₀ eps K)`. -/
theorem isEpsOTOptimal_approxOT_apdagd {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ eps : ℝ} (heps : 0 < eps) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / (eps / 3)))
    {K : ℕ}
    (hK : 17 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + eps) / eps ≤ (K : ℝ)) :
    IsEpsOTOptimal C a b eps (approxOTApdagd C a b L₀ eps K) := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  have hγ : 0 < eps / 3 := by linarith
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card κ := Fintype.card_pos
    have h12 : (2 : ℝ) ≤ ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ Fintype.card ι + Fintype.card κ)
    exact h12
  have hN : 0 < N := by linarith
  have hK1 : 1 ≤ K := by
    have hK_ge : (34 : ℝ) ≤ (K : ℝ) := by
      have hfrac : 1 ≤ (infNorm C + eps) / eps := by
        rw [one_le_div heps]
        linarith [infNorm_nonneg C]
      calc (34 : ℝ) = 17 * 2 * 1 := by norm_num
        _ ≤ 17 * N * ((infNorm C + eps) / eps) := by
            gcongr
        _ = 17 * N * (infNorm C + eps) / eps := by ring
        _ ≤ (K : ℝ) := hK
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (K : ℝ))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK1
  refine isEpsOTOptimal_iff.2 ⟨approxOT_apdagd_mem_transportPolytope C L₀ heps hL₀ ha hb K, ?_⟩
  intro XStar hXStar
  set XK := apdagdPlan C (eps / 3) a b L₀ K
  have hXK_nn : ∀ i j, 0 ≤ XK i j := apdagdPlan_nonneg C hγ a b hL₀ K
  have hconv := apdagd_convergence_bounded hC hγ ha hb hL₀ hL₀_le hK1
  have hreg_le_dual : regObj C (eps / 3) XK ≤
      dualObj C (eps / 3) a b
        (vecLam (apdagdIter C (eps / 3) a b L₀ K).v)
        (vecMu (apdagdIter C (eps / 3) a b L₀ K).v) := by
    have h21 : regObj C (eps / 3) XK -
        dualObj C (eps / 3) a b
          (vecLam (apdagdIter C (eps / 3) a b L₀ K).v)
          (vecMu (apdagdIter C (eps / 3) a b L₀ K).v) ≤ 0 :=
      hconv.2.1
    linarith
  have hdual_le_opt :
      dualObj C (eps / 3) a b
          (vecLam (apdagdIter C (eps / 3) a b L₀ K).v)
          (vecMu (apdagdIter C (eps / 3) a b L₀ K).v) ≤
        regObj C (eps / 3) (regOptPlan C (eps / 3) a b) :=
    weak_duality C hγ a b (regOptPlan_mem_transportPolytope C hγ ha hb) _ _
  have hXK_cost_le : otCost C XK ≤ regObj C (eps / 3) XK := by
    rw [regObj_def]
    have hnn : 0 ≤ (eps / 3 / 2) * ∑ i, ∑ j, (XK i j) ^ 2 :=
      mul_nonneg (half_pos hγ).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hopt_reg_gap : regObj C (eps / 3) (regOptPlan C (eps / 3) a b) - otCost C XStar ≤
      eps / 3 := by
    rw [regObj_def]
    have hcost := otCost_regOptPlan_sub_le C hγ ha hb hXStar
    have hsq : ∑ i, ∑ j, (regOptPlan C (eps / 3) a b i j) ^ 2 ≤ 1 :=
      sum_sq_le_one_of_mem_transportPolytope ha (regOptPlan_mem_transportPolytope C hγ ha hb)
    have hterm : (eps / 3 / 2) * ∑ i, ∑ j, (regOptPlan C (eps / 3) a b i j) ^ 2 ≤
        (eps / 3) / 2 :=
      mul_le_of_le_one_right (half_pos hγ).le hsq
    linarith
  have hround_err : otCost C (approxOTApdagd C a b L₀ eps K) - otCost C XK ≤ eps / 3 := by
    rw [approxOT_apdagd_def]
    have h1 := otCost_roundPlan_sub_le C hXK_nn ha hb
    have h2 := l1_marginal_err_le_sqrt_mul_norm XK a b
    have h3 : ‖margOp XK - pairToVec a b‖ ≤
        16 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2) :=
      hconv.2.2.2.2.1
    have hC_nn : 0 ≤ infNorm C := infNorm_nonneg C
    have hchain : otCost C (roundPlan XK a b) - otCost C XK ≤
        2 * infNorm C * (Real.sqrt N *
          (16 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2))) := by
      have h23 : (∑ i, |∑ j, XK i j - a i|) + ∑ j, |∑ i, XK i j - b j| ≤
          Real.sqrt N *
            (16 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
      exact h1.trans (mul_le_mul_of_nonneg_left h23 (by linarith))
    have hsimp : 2 * infNorm C * (Real.sqrt N *
        (16 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2))) =
        96 * N ^ 2 * infNorm C * (infNorm C + eps / 3) / (eps * (K : ℝ) ^ 2) := by
      have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
      calc 2 * infNorm C * (Real.sqrt N *
            (16 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2)))
          = 32 * infNorm C * N * (Real.sqrt N * Real.sqrt N) * (infNorm C + eps / 3) /
              ((eps / 3) * (K : ℝ) ^ 2) := by ring
        _ = 32 * infNorm C * N * N * (infNorm C + eps / 3) / ((eps / 3) * (K : ℝ) ^ 2) := by
            rw [hsqN]
        _ = 96 * N ^ 2 * infNorm C * (infNorm C + eps / 3) / (eps * (K : ℝ) ^ 2) := by
            field_simp [heps.ne', hKpos.ne']; ring
    have hnum_le : 96 * N ^ 2 * infNorm C * (infNorm C + eps / 3) ≤
        96 * N ^ 2 * (infNorm C + eps) ^ 2 := by
      have h1_le : infNorm C ≤ infNorm C + eps := by linarith
      have h2_le : infNorm C + eps / 3 ≤ infNorm C + eps := by linarith
      have hprod : infNorm C * (infNorm C + eps / 3) ≤ (infNorm C + eps) ^ 2 := by
        rw [sq]
        exact mul_le_mul h1_le h2_le (by linarith) (by linarith)
      calc 96 * N ^ 2 * infNorm C * (infNorm C + eps / 3)
          = (96 * N ^ 2) * (infNorm C * (infNorm C + eps / 3)) := by ring
        _ ≤ (96 * N ^ 2) * (infNorm C + eps) ^ 2 :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 96 * N ^ 2 * (infNorm C + eps) ^ 2 := by ring
    have hK_sq : 288 * N ^ 2 * (infNorm C + eps) ^ 2 ≤ eps ^ 2 * (K : ℝ) ^ 2 := by
      have hKeps : 17 * N * (infNorm C + eps) ≤ eps * (K : ℝ) := by
        have h := (div_le_iff₀ heps).1 hK
        linarith
      have hsq_K := pow_le_pow_left₀ (by positivity) hKeps 2
      have h288 : 288 * N ^ 2 * (infNorm C + eps) ^ 2 ≤ (17 * N * (infNorm C + eps)) ^ 2 := by
        nlinarith [sq_nonneg N, sq_nonneg (infNorm C + eps)]
      calc 288 * N ^ 2 * (infNorm C + eps) ^ 2
          ≤ (17 * N * (infNorm C + eps)) ^ 2 := h288
        _ ≤ (eps * (K : ℝ)) ^ 2 := hsq_K
        _ = eps ^ 2 * (K : ℝ) ^ 2 := by ring
    have hden_pos : 0 < eps * (K : ℝ) ^ 2 := by positivity
    have hfinal : 96 * N ^ 2 * (infNorm C + eps) ^ 2 / (eps * (K : ℝ) ^ 2) ≤ eps / 3 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    exact hchain.trans (hsimp ▸ ((div_le_div_of_nonneg_right hnum_le hden_pos.le).trans hfinal))
  linarith

/-- **Theorem 3.4 (min-complexity form matching `main.tex:400-405`)**: for `0 ≤ C`, `0 < eps`,
simplex marginals `(a, b)`, initial smoothness `0 < L₀ ≤ 2 * (card ι + card κ) / (eps / 3)`, and
`K ≥ min (34 (n + m)^{3/2} ‖C‖_∞^2 / ε^2, 34 (n + m) ‖C‖_∞ / ε)`, Algorithm 4 returns an
`eps`-optimal feasible transportation plan
`IsEpsOTOptimal C a b eps (approxOTApdagd C a b L₀ eps K)`. -/
theorem isEpsOTOptimal_approxOT_apdagd_min {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ eps : ℝ} (heps : 0 < eps) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / (eps / 3)))
    {K : ℕ}
    (hK : min
      (34 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
        (infNorm C) ^ 2 / eps ^ 2)
      (34 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * infNorm C / eps) ≤ (K : ℝ)) :
    IsEpsOTOptimal C a b eps (approxOTApdagd C a b L₀ eps K) := by
  by_cases hC_le : infNorm C ≤ eps
  · refine isEpsOTOptimal_iff.2 ⟨approxOT_apdagd_mem_transportPolytope C L₀ heps hL₀ ha hb K, ?_⟩
    intro XStar hXStar
    have hcost := otCost_sub_le_infNorm hC ha
      (approxOT_apdagd_mem_transportPolytope C L₀ heps hL₀ ha hb K) hXStar
    linarith
  · push Not at hC_le
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    have hNge2 : 2 ≤ N := by
      simpa [N] using (Nat.cast_le (α := ℝ)).2 (Nat.add_le_add Fintype.card_pos Fintype.card_pos)
    have hNpos : 0 < N := by linarith
    have hN_rpow : N ^ (3 / 2 : ℝ) = N * Real.sqrt N := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsqrt_gt1 : 1 < Real.sqrt N := by rw [Real.lt_sqrt zero_le_one]; linarith
    have hmin_eq : min (34 * N ^ (3 / 2 : ℝ) * (infNorm C) ^ 2 / eps ^ 2)
        (34 * N * infNorm C / eps) = 34 * N * infNorm C / eps := by
      rw [hN_rpow]
      refine min_eq_right ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : eps < Real.sqrt N * infNorm C := by nlinarith
      have hpos1 : 0 ≤ 34 * N * infNorm C * eps :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNpos.le) (infNorm_nonneg C)) heps.le
      calc 34 * N * infNorm C * eps ^ 2 = (34 * N * infNorm C * eps) * eps := by ring
        _ ≤ (34 * N * infNorm C * eps) * (Real.sqrt N * infNorm C) :=
            mul_le_mul_of_nonneg_left hmul.le hpos1
        _ = 34 * (N * Real.sqrt N) * (infNorm C) ^ 2 * eps := by ring
    rw [hmin_eq] at hK
    have hK' : 17 * N * (infNorm C + eps) / eps ≤ (K : ℝ) := by
      have hle : 17 * N * (infNorm C + eps) / eps ≤ 34 * N * infNorm C / eps := by
        refine div_le_div_of_nonneg_right ?_ heps.le
        nlinarith [hNpos]
      exact hle.trans hK
    exact isEpsOTOptimal_approxOT_apdagd hC ha hb heps hL₀ hL₀_le hK'

end Algorithm4AndTheorem4

end Papers.arxiv_2307_00321

end
