module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Yulong Gao, Siyi Wang, Michael
   M. Zavlanos, Alessandro Abate, Karl H. Johansson, "Policy Evaluation in Distributional LQR",
   arXiv:2303.13657, https://arxiv.org/abs/2303.13657. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13657.TailBounds

/-!
# Discounted Lyapunov Uniqueness and Pathwise Bellman Decomposition

This module provides:

1. **Existence, uniqueness, and positive definiteness for the discounted Lyapunov equation**
   (`2_Proble.tex` line 33, `3_Main.tex` line 20):
   When $A_K$ is Schur stable (`A_K.IsSchurStable`) and $\gamma \in [0, 1]$, the scaled transition
   matrix $\sqrt{\gamma} A_K$ is Schur stable (`isSchurStable_smul_sqrt`), so
   $P = \mathrm{steinSeries}(\sqrt{\gamma} A_K, Q_K)$ is the unique solution to
   $P = Q_K + \gamma A_K^\top P A_K$ (`existsUnique_isDiscountedLyapunovSol`,
   `existsUnique_posDef_isDiscountedLyapunovSol`), inheriting symmetry and positive
   (semi)definiteness from $Q_K$.

2. **Sequence prepending $\xi_0 = v_0, \xi_{t+1} = w_t$ and pathwise decomposition
   $T_1, T_2, T_3$** (`3_Main.tex`, Proof of Theorem 1, lines 25–70):
   - Sequence prepending operator `prependDisturbance`,
   - Decomposition terms `bellmanT1`, `bellmanT2`, `bellmanT3`,
   - Index-shift identities `bellmanT1_eq_tsum_prependDisturbance`,
     `bellmanT2_eq_two_mul_tsum_prependDisturbance`,
     `bellmanT3_eq_two_mul_tsum_prependDisturbance`,
   - Pathwise Bellman fixed-point identity (`3_Main.tex` Eq. (8), `\eqref{eq:proof:P1:temp1}`):
     `bellmanRHS_returnExactPath_eq_prependDisturbance` and its finite-horizon counterpart
     `bellmanRHS_returnApproxPath_eq_prependDisturbance`.

## Source correspondence

- `2_Proble.tex`, line 33 (`IsDiscountedLyapunovSol` existence).
- `3_Main.tex`, lines 9–70 (Eqs. (6) and (8)).
-/

public section

namespace Papers.arxiv_2303_13657

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix Topology

/-! ### 1. Existence, Uniqueness, and Positivity for the Discounted Lyapunov Equation -/

section DiscountedLyapunovExistence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When $A_K$ is Schur stable and $\gamma \in [0, 1]$, the discounted matrix $\sqrt{\gamma} A_K$
is also Schur stable. -/
theorem isSchurStable_smul_sqrt {A_K : Matrix n n ℝ} {γ : ℝ}
    (hAK : A_K.IsSchurStable) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (Real.sqrt γ • A_K).IsSchurStable := by
  rcases hγ1.eq_or_lt with rfl | hγ_lt
  · simpa only [Real.sqrt_one, one_smul] using hAK
  · have hr0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    have hr1 : Real.sqrt γ < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hγ0 hγ_lt
    rw [Matrix.isSchurStable_iff] at hAK ⊢
    simp_rw [smul_pow]
    simpa only [zero_smul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).smul hAK

/-- Canonical series solution
$P = \sum_{k=0}^\infty \gamma^k (A_K^\top)^k Q_K A_K^k
  = \mathrm{steinSeries}(\sqrt{\gamma} A_K, Q_K)$
to the discounted Lyapunov equation $P = Q_K + \gamma A_K^\top P A_K$. -/
noncomputable def discountedLyapunovSol (Q_K A_K : Matrix n n ℝ) (γ : ℝ) : Matrix n n ℝ :=
  steinSeries (Real.sqrt γ • A_K) Q_K

/-- Definitional formula for `discountedLyapunovSol`. -/
theorem discountedLyapunovSol_def (Q_K A_K : Matrix n n ℝ) (γ : ℝ) :
    discountedLyapunovSol Q_K A_K γ = steinSeries (Real.sqrt γ • A_K) Q_K := by
  rfl

/-- `discountedLyapunovSol Q_K A_K γ` solves `IsDiscountedLyapunovSol Q_K A_K γ` whenever $A_K$ is
Schur stable and $\gamma \in [0, 1]$. -/
theorem isDiscountedLyapunovSol_discountedLyapunovSol {Q_K A_K : Matrix n n ℝ} {γ : ℝ}
    (hAK : A_K.IsSchurStable) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsDiscountedLyapunovSol Q_K A_K γ (discountedLyapunovSol Q_K A_K γ) := by
  rw [isDiscountedLyapunovSol_iff_steinLinearMap hγ0, discountedLyapunovSol_def]
  exact (isSchurStable_smul_sqrt hAK hγ0 hγ1).steinLinearMap_steinSeries Q_K

/-- Any solution $P$ to `IsDiscountedLyapunovSol Q_K A_K γ P` coincides with
`discountedLyapunovSol Q_K A_K γ` when $A_K$ is Schur stable and $\gamma \in [0, 1]$. -/
theorem eq_discountedLyapunovSol_of_isDiscountedLyapunovSol {Q_K A_K P : Matrix n n ℝ} {γ : ℝ}
    (hAK : A_K.IsSchurStable) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP : IsDiscountedLyapunovSol Q_K A_K γ P) :
    P = discountedLyapunovSol Q_K A_K γ := by
  rw [isDiscountedLyapunovSol_iff_steinLinearMap hγ0] at hP
  exact (isSchurStable_smul_sqrt hAK hγ0 hγ1).eq_steinSeries_of_steinLinearMap_eq hP

/-- Symmetry of `discountedLyapunovSol Q_K A_K γ` when $Q_K$ is symmetric. -/
theorem isSymm_discountedLyapunovSol {Q_K A_K : Matrix n n ℝ} {γ : ℝ}
    (hAK : A_K.IsSchurStable) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hQ : Q_K.IsSymm) :
    (discountedLyapunovSol Q_K A_K γ).IsSymm :=
  (isSchurStable_smul_sqrt hAK hγ0 hγ1).isSymm_steinSeries hQ

/-- Positive semidefiniteness of `discountedLyapunovSol Q_K A_K γ` when $Q_K \ge 0$. -/
theorem posSemidef_discountedLyapunovSol {Q_K A_K : Matrix n n ℝ} {γ : ℝ}
    (hAK : A_K.IsSchurStable) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hQ : Q_K.PosSemidef) :
    (discountedLyapunovSol Q_K A_K γ).PosSemidef :=
  (isSchurStable_smul_sqrt hAK hγ0 hγ1).posSemidef_steinSeries hQ

/-- Positive definiteness of `discountedLyapunovSol Q_K A_K γ` when $Q_K > 0$. -/
theorem posDef_discountedLyapunovSol {Q_K A_K : Matrix n n ℝ} {γ : ℝ}
    (hAK : A_K.IsSchurStable) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hQ : Q_K.PosDef) :
    (discountedLyapunovSol Q_K A_K γ).PosDef :=
  (isSchurStable_smul_sqrt hAK hγ0 hγ1).posDef_steinSeries hQ

/-- **Unique solvability of the discounted Lyapunov equation (`2_Proble.tex` line 33)**:
For any Schur-stable $A_K$ and $\gamma \in [0, 1]$, $P = Q_K + \gamma A_K^\top P A_K$ has a unique
solution `P`. -/
theorem existsUnique_isDiscountedLyapunovSol (Q_K A_K : Matrix n n ℝ) {γ : ℝ}
    (hAK : A_K.IsSchurStable) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃! P : Matrix n n ℝ, IsDiscountedLyapunovSol Q_K A_K γ P :=
  ⟨discountedLyapunovSol Q_K A_K γ,
    isDiscountedLyapunovSol_discountedLyapunovSol hAK hγ0 hγ1,
    fun _ hP ↦ eq_discountedLyapunovSol_of_isDiscountedLyapunovSol hAK hγ0 hγ1 hP⟩

/-- **Unique positive-definite solution to the discounted Lyapunov equation (`2_Proble.tex`
line 33)**: when $Q_K > 0$ (e.g. $Q > 0, R \ge 0$ via `posDef_closedLoopCostMatrix`), $A_K$ is
Schur stable, and $\gamma \in [0, 1]$, there is a unique positive-definite matrix $P > 0$ solving
$P = Q_K + \gamma A_K^\top P A_K$. -/
theorem existsUnique_posDef_isDiscountedLyapunovSol {Q_K A_K : Matrix n n ℝ} {γ : ℝ}
    (hAK : A_K.IsSchurStable) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hQ : Q_K.PosDef) :
    ∃! P : Matrix n n ℝ, IsDiscountedLyapunovSol Q_K A_K γ P ∧ P.PosDef :=
  ⟨discountedLyapunovSol Q_K A_K γ,
    ⟨isDiscountedLyapunovSol_discountedLyapunovSol hAK hγ0 hγ1,
      posDef_discountedLyapunovSol hAK hγ0 hγ1 hQ⟩,
    fun _ hP ↦ eq_discountedLyapunovSol_of_isDiscountedLyapunovSol hAK hγ0 hγ1 hP.1⟩

end DiscountedLyapunovExistence

/-! ### 2. Sequence Prepending $\xi_0 = v_0$, $\xi_{t+1} = w_t$ and Decomposition $T_1, T_2, T_3$ -/

section PathwiseBellmanDecomposition

variable {n : Type*} [Fintype n]

/-- Prepend a single disturbance vector $v_0$ to a sequence $w : \mathbb{N} \to \alpha$, producing
$\xi_0 = v_0$ and $\xi_{t+1} = w_t$ (`3_Main.tex` line 35). -/
def prependDisturbance {α : Type*} (v₀ : α) (w : ℕ → α) : ℕ → α
  | 0 => v₀
  | t + 1 => w t

@[simp, grind =]
lemma prependDisturbance_zero {α : Type*} (v₀ : α) (w : ℕ → α) :
    prependDisturbance v₀ w 0 = v₀ := by rfl

@[simp, grind =]
lemma prependDisturbance_succ {α : Type*} (v₀ : α) (w : ℕ → α) (t : ℕ) :
    prependDisturbance v₀ w (t + 1) = w t := by rfl

/-- Term $T_1 = \gamma v_0^\top P v_0 + \gamma^2 \sum_{t=0}^\infty \gamma^t w_t^\top P w_t$ in the
proof of Theorem 1 (`3_Main.tex` line 32 and lines 37–41). -/
noncomputable def bellmanT1 (P : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  γ * (v₀ ⬝ᵥ (P *ᵥ v₀)) + γ * (∑' t : ℕ, quadNoiseTerm P γ w t)

/-- Definitional formula for `bellmanT1`. -/
theorem bellmanT1_def (P : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ) (w : ℕ → n → ℝ) :
    bellmanT1 P γ v₀ w = γ * (v₀ ⬝ᵥ (P *ᵥ v₀)) + γ * (∑' t : ℕ, quadNoiseTerm P γ w t) := by
  rfl

/-- Step shift for `quadNoiseTerm` under `prependDisturbance`:
$\gamma \cdot \mathrm{quadNoiseTerm}\ P\ \gamma\ w\ t =
\mathrm{quadNoiseTerm}\ P\ \gamma\ (\mathrm{prependDisturbance}\ v_0\ w)\ (t + 1)$. -/
theorem mul_quadNoiseTerm_eq_prependDisturbance_succ (P : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ)
    (w : ℕ → n → ℝ) (t : ℕ) :
    γ * quadNoiseTerm P γ w t =
      quadNoiseTerm P γ (prependDisturbance v₀ w) (t + 1) := by
  simp only [quadNoiseTerm_def, prependDisturbance_succ, pow_succ']
  ring

/-- **Index-shift identity for $T_1$** (`3_Main.tex` lines 37–41):
$$T_1 = \gamma v_0^\top P v_0 + \gamma^2 \sum_{t=0}^\infty \gamma^t w_t^\top P w_t
  = \sum_{k=0}^\infty \gamma^{k+1} \xi_k^\top P \xi_k.$$ -/
theorem bellmanT1_eq_tsum_prependDisturbance (P : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ)
    (w : ℕ → n → ℝ) (h1 : Summable (quadNoiseTerm P γ w)) :
    bellmanT1 P γ v₀ w = ∑' k : ℕ, quadNoiseTerm P γ (prependDisturbance v₀ w) k := by
  have hshift : Summable (fun t ↦ quadNoiseTerm P γ (prependDisturbance v₀ w) (t + 1)) := by
    simp_rw [← mul_quadNoiseTerm_eq_prependDisturbance_succ]
    exact h1.mul_left γ
  have hfull : Summable (quadNoiseTerm P γ (prependDisturbance v₀ w)) :=
    (summable_nat_add_iff 1).mp hshift
  rw [hfull.tsum_eq_zero_add, bellmanT1_def]
  congr 1
  · simp [quadNoiseTerm_def]
  · rw [← tsum_mul_left]
    congr 1 with t
    exact mul_quadNoiseTerm_eq_prependDisturbance_succ P γ v₀ w t

variable [DecidableEq n]

/-- Term $T_2 = 2 \gamma v_0^\top P A_K x
+ 2 \gamma^2 \sum_{t=0}^\infty \gamma^t w_t^\top P A_K^{t+2} x$
in the proof of Theorem 1 (`3_Main.tex` line 32 and lines 43–49). -/
noncomputable def bellmanT2 (P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ) (w : ℕ → n → ℝ)
    (x : n → ℝ) : ℝ :=
  2 * γ * (v₀ ⬝ᵥ (P *ᵥ (A_K *ᵥ x))) +
    2 * γ * (∑' t : ℕ, linearStateTerm P A_K γ w (A_K *ᵥ x) t)

/-- Definitional formula for `bellmanT2`. -/
theorem bellmanT2_def (P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ) (w : ℕ → n → ℝ) (x : n → ℝ) :
    bellmanT2 P A_K γ v₀ w x =
      2 * γ * (v₀ ⬝ᵥ (P *ᵥ (A_K *ᵥ x))) +
        2 * γ * (∑' t : ℕ, linearStateTerm P A_K γ w (A_K *ᵥ x) t) := by
  rfl

/-- Term $T_3 = 2 \gamma^2 \sum_{t=1}^\infty \gamma^t w_t^\top P \sum_{i=0}^{t-1} A_K^{t-i} w_i
+ 2 \gamma^2 \sum_{t=0}^\infty \gamma^t w_t^\top P A_K^{t+1} v_0$ in the proof of Theorem 1
(`3_Main.tex` line 33 and lines 55–64). -/
noncomputable def bellmanT3 (P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  2 * γ * (∑' t : ℕ, crossNoiseTerm P A_K γ w t) +
    2 * γ * (∑' t : ℕ, linearStateTerm P A_K γ w v₀ t)

/-- Definitional formula for `bellmanT3`. -/
theorem bellmanT3_def (P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ) (w : ℕ → n → ℝ) :
    bellmanT3 P A_K γ v₀ w =
      2 * γ * (∑' t : ℕ, crossNoiseTerm P A_K γ w t) +
        2 * γ * (∑' t : ℕ, linearStateTerm P A_K γ w v₀ t) := by
  rfl

/-- Step shift for `linearStateTerm` evaluated at $A_K x$ under `prependDisturbance`:
$\gamma \cdot \mathrm{linearStateTerm}\ P\ A_K\ \gamma\ w\ (A_K x)\ t =
\mathrm{linearStateTerm}\ P\ A_K\ \gamma\ (\mathrm{prependDisturbance}\ v_0\ w)\ x\ (t + 1)$. -/
theorem mul_linearStateTerm_mulVec_eq_prependDisturbance_succ (P A_K : Matrix n n ℝ) (γ : ℝ)
    (v₀ : n → ℝ) (w : ℕ → n → ℝ) (x : n → ℝ) (t : ℕ) :
    γ * linearStateTerm P A_K γ w (A_K *ᵥ x) t =
      linearStateTerm P A_K γ (prependDisturbance v₀ w) x (t + 1) := by
  simp only [linearStateTerm_def, prependDisturbance_succ]
  rw [mulVec_mulVec x (A_K ^ (t + 1)) A_K, ← pow_succ A_K (t + 1), pow_succ' γ (t + 1),
    mul_assoc]

/-- Convolution shift for `crossNoiseInnerSum` under `prependDisturbance`:
$\mathrm{crossNoiseInnerSum}\ A_K\ (\mathrm{prependDisturbance}\ v_0\ w)\ (t + 1) =
(A_K^{t+1} v_0) + \mathrm{crossNoiseInnerSum}\ A_K\ w\ t$. -/
theorem crossNoiseInnerSum_prependDisturbance_succ (A_K : Matrix n n ℝ) (v₀ : n → ℝ)
    (w : ℕ → n → ℝ) (t : ℕ) :
    crossNoiseInnerSum A_K (prependDisturbance v₀ w) (t + 1) =
      (A_K ^ (t + 1)) *ᵥ v₀ + crossNoiseInnerSum A_K w t := by
  rw [crossNoiseInnerSum_def, Finset.sum_range_succ', prependDisturbance_zero, Nat.sub_zero]
  rw [add_comm]
  congr 1
  rw [crossNoiseInnerSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prependDisturbance_succ, Nat.succ_sub_succ]

/-- Step shift for `crossNoiseTerm` + `linearStateTerm` at $v_0$ under `prependDisturbance`:
$\gamma \cdot (\mathrm{crossNoiseTerm}\ P\ A_K\ \gamma\ w\ t +
\mathrm{linearStateTerm}\ P\ A_K\ \gamma\ w\ v_0\ t) =
\mathrm{crossNoiseTerm}\ P\ A_K\ \gamma\ (\mathrm{prependDisturbance}\ v_0\ w)\ (t + 1)$. -/
theorem mul_crossNoiseTerm_add_linearStateTerm_eq_prependDisturbance_succ (P A_K : Matrix n n ℝ)
    (γ : ℝ) (v₀ : n → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    γ * (crossNoiseTerm P A_K γ w t + linearStateTerm P A_K γ w v₀ t) =
      crossNoiseTerm P A_K γ (prependDisturbance v₀ w) (t + 1) := by
  simp only [crossNoiseTerm_def, linearStateTerm_def, prependDisturbance_succ]
  rw [crossNoiseInnerSum_prependDisturbance_succ, mulVec_add, dotProduct_add,
    pow_succ' γ (t + 1)]
  ring

/-- **Index-shift identity for $T_2$** (`3_Main.tex` lines 43–49):
$$T_2 = 2 \gamma v_0^\top P A_K x + 2 \gamma^2 \sum_{t=0}^\infty \gamma^t w_t^\top P A_K^{t+2} x
  = 2 \sum_{k=0}^\infty \gamma^{k+1} \xi_k^\top P A_K^{k+1} x.$$ -/
theorem bellmanT2_eq_two_mul_tsum_prependDisturbance (P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ)
    (w : ℕ → n → ℝ) (x : n → ℝ)
    (h2 : Summable (linearStateTerm P A_K γ w (A_K *ᵥ x))) :
    bellmanT2 P A_K γ v₀ w x =
      2 * ∑' k : ℕ, linearStateTerm P A_K γ (prependDisturbance v₀ w) x k := by
  have hshift :
      Summable (fun t ↦ linearStateTerm P A_K γ (prependDisturbance v₀ w) x (t + 1)) := by
    simp_rw [← mul_linearStateTerm_mulVec_eq_prependDisturbance_succ]
    exact h2.mul_left γ
  have hfull : Summable (linearStateTerm P A_K γ (prependDisturbance v₀ w) x) :=
    (summable_nat_add_iff 1).mp hshift
  rw [hfull.tsum_eq_zero_add, bellmanT2_def, mul_add]
  congr 1
  · simp [linearStateTerm_def, mul_assoc]
  · rw [mul_assoc, ← tsum_mul_left]
    congr 2 with t
    exact mul_linearStateTerm_mulVec_eq_prependDisturbance_succ P A_K γ v₀ w x t

/-- **Index-shift identity for $T_3$** (`3_Main.tex` lines 55–64):
$$T_3 = 2 \gamma^2 \sum_{t=1}^\infty \gamma^t w_t^\top P \sum_{i=0}^{t-1} A_K^{t-i} w_i
  + 2 \gamma^2 \sum_{t=0}^\infty \gamma^t w_t^\top P A_K^{t+1} v_0
  = 2 \sum_{k=1}^\infty \gamma^{k+1} \xi_k^\top P \sum_{i=0}^{k-1} A_K^{k-i} \xi_i.$$ -/
theorem bellmanT3_eq_two_mul_tsum_prependDisturbance (P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ)
    (w : ℕ → n → ℝ)
    (h3 : Summable (crossNoiseTerm P A_K γ w))
    (h2v : Summable (linearStateTerm P A_K γ w v₀)) :
    bellmanT3 P A_K γ v₀ w =
      2 * ∑' k : ℕ, crossNoiseTerm P A_K γ (prependDisturbance v₀ w) k := by
  have hshift :
      Summable (fun t ↦ crossNoiseTerm P A_K γ (prependDisturbance v₀ w) (t + 1)) := by
    simp_rw [← mul_crossNoiseTerm_add_linearStateTerm_eq_prependDisturbance_succ]
    exact (h3.add h2v).mul_left γ
  have hfull : Summable (crossNoiseTerm P A_K γ (prependDisturbance v₀ w)) :=
    (summable_nat_add_iff 1).mp hshift
  rw [hfull.tsum_eq_zero_add, crossNoiseTerm_zero, zero_add, bellmanT3_def]
  have hcombine :
      2 * γ * (∑' t : ℕ, crossNoiseTerm P A_K γ w t) +
        2 * γ * (∑' t : ℕ, linearStateTerm P A_K γ w v₀ t) =
      2 * (γ * ((∑' t : ℕ, crossNoiseTerm P A_K γ w t) +
        (∑' t : ℕ, linearStateTerm P A_K γ w v₀ t))) := by ring
  rw [hcombine, ← h3.tsum_add h2v, ← tsum_mul_left]
  congr 2 with t
  exact mul_crossNoiseTerm_add_linearStateTerm_eq_prependDisturbance_succ P A_K γ v₀ w t

/-- Right-hand side of the distributional Bellman equation (`3_Main.tex` Eq. (6) & line 27):
$x^\top Q_K x + \gamma G^K(A_K x + v_0; w)$. -/
noncomputable def bellmanRHSPath (Q_K P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ)
    (w : ℕ → n → ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (Q_K *ᵥ x) + γ * returnExactPath P A_K γ w (A_K *ᵥ x + v₀)

/-- Definitional formula for `bellmanRHSPath`. -/
theorem bellmanRHSPath_def (Q_K P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : n → ℝ)
    (w : ℕ → n → ℝ) (x : n → ℝ) :
    bellmanRHSPath Q_K P A_K γ v₀ w x =
      x ⬝ᵥ (Q_K *ᵥ x) + γ * returnExactPath P A_K γ w (A_K *ᵥ x + v₀) := by rfl

/-- Random-variable right-hand side of the distributional Bellman equation (`3_Main.tex` Eq. (6)):
$\omega \mapsto x^\top Q_K x + \gamma G^K(A_K x + v_0(\omega))(\omega)$. -/
noncomputable def bellmanRHS {Ω : Type*} (Q_K P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (ω : Ω) : ℝ :=
  bellmanRHSPath Q_K P A_K γ (v₀ ω) (fun k ↦ w k ω) x

/-- Definitional formula for `bellmanRHS`. -/
theorem bellmanRHS_def {Ω : Type*} (Q_K P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) :
    bellmanRHS Q_K P A_K γ v₀ w x =
      fun ω ↦ bellmanRHSPath Q_K P A_K γ (v₀ ω) (fun k ↦ w k ω) x := by rfl

@[simp, grind =]
lemma bellmanRHS_apply {Ω : Type*} (Q_K P A_K : Matrix n n ℝ) (γ : ℝ) (v₀ : Ω → n → ℝ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (ω : Ω) :
    bellmanRHS Q_K P A_K γ v₀ w x ω =
      bellmanRHSPath Q_K P A_K γ (v₀ ω) (fun k ↦ w k ω) x := by rfl

private lemma linearStateTerm_add (P A_K : Matrix n n ℝ) (γ : ℝ) (w : ℕ → n → ℝ)
    (u v : n → ℝ) (t : ℕ) :
    linearStateTerm P A_K γ w (u + v) t =
      linearStateTerm P A_K γ w u t + linearStateTerm P A_K γ w v t := by
  simp only [linearStateTerm_def, mulVec_add, dotProduct_add]
  ring

/-- **Finite-horizon pathwise Bellman identity**: for any $N \in \mathbb{N}$, if $P$ is symmetric
and satisfies the discounted Lyapunov equation $P = Q_K + \gamma A_K^\top P A_K$, then
$$x^\top Q_K x + \gamma G^K_N(A_K x + v_0; w) = G^K_{N+1}(x; \xi),$$
where $\xi = \mathrm{prependDisturbance}\ v_0\ w$. -/
theorem bellmanRHS_returnApproxPath_eq_prependDisturbance {Q_K P A_K : Matrix n n ℝ} {γ : ℝ}
    (hPsymm : P.IsSymm) (hLyap : IsDiscountedLyapunovSol Q_K A_K γ P)
    (v₀ : n → ℝ) (w : ℕ → n → ℝ) (x : n → ℝ) (N : ℕ) :
    x ⬝ᵥ (Q_K *ᵥ x) + γ * returnApproxPath P A_K γ N w (A_K *ᵥ x + v₀) =
      returnApproxPath P A_K γ (N + 1) (prependDisturbance v₀ w) x := by
  have hQ := hLyap.dotProduct_closedLoopCost_eq x
  have hquad :
      (A_K *ᵥ x + v₀) ⬝ᵥ (P *ᵥ (A_K *ᵥ x + v₀)) =
        (A_K *ᵥ x) ⬝ᵥ (P *ᵥ (A_K *ᵥ x)) + v₀ ⬝ᵥ (P *ᵥ v₀) +
          2 * (v₀ ⬝ᵥ (P *ᵥ (A_K *ᵥ x))) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hsym : (A_K *ᵥ x) ⬝ᵥ (P *ᵥ v₀) = v₀ ⬝ᵥ (P *ᵥ (A_K *ᵥ x)) := by
      rw [dotProduct_mulVec (A_K *ᵥ x) P v₀, ← vecMul_transpose P (A_K *ᵥ x), hPsymm.eq,
        dotProduct_comm]
    linarith
  have hS1 :
      γ * (v₀ ⬝ᵥ (P *ᵥ v₀)) + γ * (∑ t ∈ Finset.range N, quadNoiseTerm P γ w t) =
        ∑ k ∈ Finset.range (N + 1), quadNoiseTerm P γ (prependDisturbance v₀ w) k := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have hsum :
        ∑ t ∈ Finset.range N, γ * quadNoiseTerm P γ w t =
          ∑ t ∈ Finset.range N, quadNoiseTerm P γ (prependDisturbance v₀ w) (t + 1) :=
      Finset.sum_congr rfl fun t _ ↦ mul_quadNoiseTerm_eq_prependDisturbance_succ P γ v₀ w t
    have h0 : quadNoiseTerm P γ (prependDisturbance v₀ w) 0 = γ * (v₀ ⬝ᵥ (P *ᵥ v₀)) := by
      simp [quadNoiseTerm_def]
    linarith
  have hS2_split :
      (∑ t ∈ Finset.range N, linearStateTerm P A_K γ w (A_K *ᵥ x + v₀) t) =
        (∑ t ∈ Finset.range N, linearStateTerm P A_K γ w (A_K *ᵥ x) t) +
          (∑ t ∈ Finset.range N, linearStateTerm P A_K γ w v₀ t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ linearStateTerm_add P A_K γ w (A_K *ᵥ x) v₀ t
  have hS2 :
      2 * γ * (v₀ ⬝ᵥ (P *ᵥ (A_K *ᵥ x))) +
        2 * γ * (∑ t ∈ Finset.range N, linearStateTerm P A_K γ w (A_K *ᵥ x) t) =
        2 * ∑ k ∈ Finset.range (N + 1),
          linearStateTerm P A_K γ (prependDisturbance v₀ w) x k := by
    rw [Finset.sum_range_succ']
    have hsum :
        γ * (∑ t ∈ Finset.range N, linearStateTerm P A_K γ w (A_K *ᵥ x) t) =
          ∑ t ∈ Finset.range N,
            linearStateTerm P A_K γ (prependDisturbance v₀ w) x (t + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦
        mul_linearStateTerm_mulVec_eq_prependDisturbance_succ P A_K γ v₀ w x t
    have h0 : linearStateTerm P A_K γ (prependDisturbance v₀ w) x 0 =
        γ * (v₀ ⬝ᵥ (P *ᵥ (A_K *ᵥ x))) := by
      simp [linearStateTerm_def]
    linarith
  have hS3 :
      2 * γ * (∑ t ∈ Finset.range N, crossNoiseTerm P A_K γ w t) +
        2 * γ * (∑ t ∈ Finset.range N, linearStateTerm P A_K γ w v₀ t) =
        2 * ∑ k ∈ Finset.range (N + 1),
          crossNoiseTerm P A_K γ (prependDisturbance v₀ w) k := by
    rw [Finset.sum_range_succ', crossNoiseTerm_zero, add_zero]
    have hsum :
        γ * ((∑ t ∈ Finset.range N, crossNoiseTerm P A_K γ w t) +
          (∑ t ∈ Finset.range N, linearStateTerm P A_K γ w v₀ t)) =
          ∑ t ∈ Finset.range N,
            crossNoiseTerm P A_K γ (prependDisturbance v₀ w) (t + 1) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦
        mul_crossNoiseTerm_add_linearStateTerm_eq_prependDisturbance_succ P A_K γ v₀ w t
    linarith
  rw [returnApproxPath_def P A_K γ N w (A_K *ᵥ x + v₀),
    returnApproxPath_def P A_K γ (N + 1) (prependDisturbance v₀ w) x,
    hQ, hquad, hS2_split]
  linarith

/-- **Pathwise Bellman fixed-point identity** (`3_Main.tex` lines 25–70,
`\eqref{eq:proof:P1:temp1}`): if $P$ is symmetric and satisfies
$P = Q_K + \gamma A_K^\top P A_K$, and the component series for $w$ are summable, then
$$x^\top Q_K x + \gamma G^K(A_K x + v_0; w)
  = x^\top P x + T_1 + T_2 + T_3
  = G^K(x; \xi),$$
where $\xi = \mathrm{prependDisturbance}\ v_0\ w$. -/
theorem bellmanRHS_returnExactPath_eq_prependDisturbance {Q_K P A_K : Matrix n n ℝ} {γ : ℝ}
    (hPsymm : P.IsSymm) (hLyap : IsDiscountedLyapunovSol Q_K A_K γ P)
    (v₀ : n → ℝ) (w : ℕ → n → ℝ) (x : n → ℝ)
    (h1 : Summable (quadNoiseTerm P γ w))
    (h2x : Summable (linearStateTerm P A_K γ w (A_K *ᵥ x)))
    (h2v : Summable (linearStateTerm P A_K γ w v₀))
    (h3 : Summable (crossNoiseTerm P A_K γ w)) :
    bellmanRHSPath Q_K P A_K γ v₀ w x =
      x ⬝ᵥ (P *ᵥ x) + bellmanT1 P γ v₀ w + bellmanT2 P A_K γ v₀ w x +
        bellmanT3 P A_K γ v₀ w ∧
    bellmanRHSPath Q_K P A_K γ v₀ w x =
      returnExactPath P A_K γ (prependDisturbance v₀ w) x := by
  have hQ := hLyap.dotProduct_closedLoopCost_eq x
  have hquad :
      (A_K *ᵥ x + v₀) ⬝ᵥ (P *ᵥ (A_K *ᵥ x + v₀)) =
        (A_K *ᵥ x) ⬝ᵥ (P *ᵥ (A_K *ᵥ x)) + v₀ ⬝ᵥ (P *ᵥ v₀) +
          2 * (v₀ ⬝ᵥ (P *ᵥ (A_K *ᵥ x))) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hsym : (A_K *ᵥ x) ⬝ᵥ (P *ᵥ v₀) = v₀ ⬝ᵥ (P *ᵥ (A_K *ᵥ x)) := by
      rw [dotProduct_mulVec (A_K *ᵥ x) P v₀, ← vecMul_transpose P (A_K *ᵥ x), hPsymm.eq,
        dotProduct_comm]
    linarith
  have hlin_split :
      (∑' t : ℕ, linearStateTerm P A_K γ w (A_K *ᵥ x + v₀) t) =
        (∑' t : ℕ, linearStateTerm P A_K γ w (A_K *ᵥ x) t) +
          (∑' t : ℕ, linearStateTerm P A_K γ w v₀ t) := by
    rw [← h2x.tsum_add h2v]
    congr 1 with t
    exact linearStateTerm_add P A_K γ w (A_K *ᵥ x) v₀ t
  have hdecomp :
      bellmanRHSPath Q_K P A_K γ v₀ w x =
        x ⬝ᵥ (P *ᵥ x) + bellmanT1 P γ v₀ w + bellmanT2 P A_K γ v₀ w x +
          bellmanT3 P A_K γ v₀ w := by
    rw [bellmanRHSPath_def, returnExactPath_def, hQ, hquad, hlin_split,
      bellmanT1_def, bellmanT2_def, bellmanT3_def]
    ring
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp, returnExactPath_def,
    bellmanT1_eq_tsum_prependDisturbance P γ v₀ w h1,
    bellmanT2_eq_two_mul_tsum_prependDisturbance P A_K γ v₀ w x h2x,
    bellmanT3_eq_two_mul_tsum_prependDisturbance P A_K γ v₀ w h3 h2v]

end PathwiseBellmanDecomposition

end Papers.arxiv_2303_13657
