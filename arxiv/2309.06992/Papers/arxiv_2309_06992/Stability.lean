module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Mohamed Maghenem,
and Emmanuel Witrant, "On the Intelligent Proportional Controller Applied to Linear Systems",
arXiv:2309.06992, https://arxiv.org/abs/2309.06992. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.NeutralDelay.Stability
public import Papers.arxiv_2309_06992.ClosedLoop

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Sufficient Conditions for Exponential Stability of the Closed-Loop iP Controller

Formalization of Section IV-C (`\label{prop2}`, Theorem 2: Sufficient Conditions for Exponential
Stability) of Mohamed Camil Belhadjoudja, Mohamed Maghenem, and Emmanuel Witrant, *On the
Intelligent Proportional Controller Applied to Linear Systems* (`arXiv:2309.06992`,
`MFC.tex`): companion state-space matrices $(D, B, A, \hat{A})$ for
relative-degree-one linear plants ($a = b + 1$), exact Euclidean operator $2$-norm identities for
$D$, $B$, $\hat{A}^\top B$, and $\hat{A}^\top D$, the state-space trajectory lift of closed-loop
solutions to a neutral delay differential system, and delay-dependent sufficient conditions for
exponential stability via the Chen--Lien--Fan--Cheng criterion.

## Main declarations

* Companion matrices (`\eqref{prop2condition2}`, `\eqref{prop2proof2}`): `ipTailVec`,
  `ipCompanionARow`, `ipCompanionD`, `ipCompanionB`, `ipCompanionA`, `ipCompanionAHat`,
  `ipCompanionA_add_ipCompanionB`.
* Operator $2$-norm identities: `norm_toLpCLM_two_ipCompanionD`,
  `norm_toLpCLM_two_ipCompanionB`, `transpose_ipCompanionAHat_mul_ipCompanionB`,
  `norm_toLpCLM_two_transpose_ipCompanionAHat_mul_ipCompanionB`,
  `transpose_ipCompanionAHat_mul_ipCompanionD`,
  `norm_toLpCLM_two_transpose_ipCompanionAHat_mul_ipCompanionD`.
* State-space trajectory lift: `companionStateVec`, `hasDerivAt_companionStateVec`,
  `companionStateVec_neutral_ode`.
* Theorem 2: `ipClosedLoop_expStable_state`,
  `ipClosedLoop_expStable_of_order_one`, `isExpStableIPClosedLoop_example_order_one`.

## Source correspondence

* `MFC.tex` (`arXiv:2309.06992`):
  * Section IV-C (`\label{prop2}`, `\eqref{prop2condition1}`--`\eqref{prop2condition4}`,
    `\eqref{prop2proof1}`--`\eqref{prop2proof4}`): `ipTailVec`, `ipCompanionARow`,
    `ipCompanionD`, `ipCompanionB`, `ipCompanionA`, `ipCompanionAHat`,
    `norm_toLpCLM_two_ipCompanionD`, `norm_toLpCLM_two_ipCompanionB`,
    `norm_toLpCLM_two_transpose_ipCompanionAHat_mul_ipCompanionB`,
    `norm_toLpCLM_two_transpose_ipCompanionAHat_mul_ipCompanionD`, `companionStateVec`,
    `companionStateVec_neutral_ode`, `ipClosedLoop_expStable_state`,
    `ipClosedLoop_expStable_of_order_one`.

## Formalization Notes

* Standing assumptions $\alpha_1 \neq 0$, $\alpha \neq 0$, and $\tau > 0$ from Sections I--II
  are stated explicitly as `(hα0 : α 0 ≠ 0)`, `(hαCtrl : αCtrl ≠ 0)`, and `(hτ : 0 < τ)`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2309_06992

section CompanionMatrices

/-- Reversed lower-order plant coefficient vector $(\alpha_{a+1}, \dots, \alpha_2)$ in 1-based
indexing, i.e., $j \mapsto \alpha_{b + 1 - j}$ for $j \in \mathrm{Fin}(b + 1)$ when $a = b + 1$. -/
def ipTailVec {b : ℕ} (α : Fin (b + 2) → ℝ) : Fin (b + 1) → ℝ :=
  fun j ↦ α ⟨b + 1 - (j : ℕ), by omega⟩

theorem ipTailVec_def {b : ℕ} (α : Fin (b + 2) → ℝ) :
    ipTailVec α = fun j : Fin (b + 1) ↦ α ⟨b + 1 - (j : ℕ), by omega⟩ := rfl

@[simp, grind =]
theorem ipTailVec_apply {b : ℕ} (α : Fin (b + 2) → ℝ) (j : Fin (b + 1)) :
    ipTailVec α j = α ⟨b + 1 - (j : ℕ), by omega⟩ := rfl

/-- Last row $(A_{a+1}, \dots, A_2)$ of the companion matrix $\hat{A}$ in `\eqref{prop2condition2}`,
where $A_i = (-\bar{\alpha}_i + \alpha_i) / \bar{\alpha}_1$. -/
noncomputable def ipCompanionARow {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) : Fin (b + 1) → ℝ :=
  let αbar := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
  fun j ↦ (α ⟨b + 1 - (j : ℕ), by omega⟩ - αbar ⟨b + 1 - (j : ℕ), by omega⟩) / αbar 0

theorem ipCompanionARow_def {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    ipCompanionARow α β αCtrl K = fun j : Fin (b + 1) ↦
      let αbar := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
      (α ⟨b + 1 - (j : ℕ), by omega⟩ - αbar ⟨b + 1 - (j : ℕ), by omega⟩) / αbar 0 := rfl

@[simp, grind =]
theorem ipCompanionARow_apply {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) (j : Fin (b + 1)) :
    ipCompanionARow α β αCtrl K j =
      (α ⟨b + 1 - (j : ℕ), by omega⟩ -
        neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) ⟨b + 1 - (j : ℕ), by omega⟩) /
        neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0 := rfl

/-- Companion neutral difference matrix $D \in \mathbb{R}^{a \times a}$ (`a = b + 1`) from
`\eqref{prop2proof2}`, with single nonzero entry $\alpha_1 / \bar{\alpha}_1$ at the bottom-right
corner `(Fin.last b, Fin.last b)`. -/
noncomputable def ipCompanionD {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ :=
  let αbar := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
  Matrix.of fun i j ↦ if i = Fin.last b ∧ j = Fin.last b then α 0 / αbar 0 else 0

theorem ipCompanionD_def {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    ipCompanionD α β αCtrl K =
      let αbar := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
      Matrix.of fun i j ↦ if i = Fin.last b ∧ j = Fin.last b then α 0 / αbar 0 else 0 := rfl

@[simp, grind =]
theorem ipCompanionD_apply {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) (i j : Fin (b + 1)) :
    ipCompanionD α β αCtrl K i j =
      if i = Fin.last b ∧ j = Fin.last b then
        α 0 / neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0
      else 0 := rfl

/-- Companion delayed state matrix $B \in \mathbb{R}^{a \times a}$ (`a = b + 1`) from
`\eqref{prop2proof2}`, supported in the last row with entries $\alpha_{a - j} / \bar{\alpha}_0$.
-/
noncomputable def ipCompanionB {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ :=
  let αbar := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
  Matrix.of fun i j ↦ if i = Fin.last b then ipTailVec α j / αbar 0 else 0

theorem ipCompanionB_def {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    ipCompanionB α β αCtrl K =
      let αbar := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
      Matrix.of fun i j ↦ if i = Fin.last b then ipTailVec α j / αbar 0 else 0 := rfl

@[simp, grind =]
theorem ipCompanionB_apply {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) (i j : Fin (b + 1)) :
    ipCompanionB α β αCtrl K i j =
      if i = Fin.last b then
        ipTailVec α j / neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0
      else 0 := rfl

/-- Companion undelayed state matrix $A \in \mathbb{R}^{a \times a}$ (`a = b + 1`) from
`\eqref{prop2proof2}`, with superdiagonal `1` and last row $-\bar{\alpha}_{a - j} / \bar{\alpha}_0$.
-/
noncomputable def ipCompanionA {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ :=
  let αbar := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
  Matrix.of fun (i j : Fin (b + 1)) ↦
    if i = Fin.last b then -αbar ⟨b + 1 - (j : ℕ), by omega⟩ / αbar 0
    else if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

theorem ipCompanionA_def {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    ipCompanionA α β αCtrl K =
      let αbar := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
      Matrix.of fun (i j : Fin (b + 1)) ↦
        if i = Fin.last b then -αbar ⟨b + 1 - (j : ℕ), by omega⟩ / αbar 0
        else if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem ipCompanionA_apply {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) (i j : Fin (b + 1)) :
    ipCompanionA α β αCtrl K i j =
      if i = Fin.last b then
        -neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)
          ⟨b + 1 - (j : ℕ), by omega⟩ /
          neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0
      else if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

/-- Summed companion matrix $\hat{A} = A + B \in \mathbb{R}^{a \times a}$ (`a = b + 1`) from
`\eqref{prop2condition2}`, with superdiagonal `1` and last row `ipCompanionARow α β αCtrl K`. -/
noncomputable def ipCompanionAHat {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ :=
  Matrix.of fun (i j : Fin (b + 1)) ↦
    if i = Fin.last b then ipCompanionARow α β αCtrl K j
    else if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

theorem ipCompanionAHat_def {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    ipCompanionAHat α β αCtrl K =
      Matrix.of fun (i j : Fin (b + 1)) ↦
        if i = Fin.last b then ipCompanionARow α β αCtrl K j
        else if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem ipCompanionAHat_apply {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) (i j : Fin (b + 1)) :
    ipCompanionAHat α β αCtrl K i j =
      if i = Fin.last b then ipCompanionARow α β αCtrl K j
      else if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

/-- Matrix identity `ipCompanionA + ipCompanionB = ipCompanionAHat`. -/
theorem ipCompanionA_add_ipCompanionB {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    ipCompanionA α β αCtrl K + ipCompanionB α β αCtrl K = ipCompanionAHat α β αCtrl K := by
  ext i j
  simp only [Matrix.add_apply, ipCompanionA_apply, ipCompanionB_apply, ipCompanionAHat_apply,
    ipCompanionARow_apply, ipTailVec_apply]
  split_ifs with hi hstep
  · ring
  · ring
  · ring

/-- Explicit formula $\bar{\alpha}_0 = \alpha_0 + \beta_0 / \alpha_{\mathrm{ctrl}}$ for the
leading closed-loop coefficient when $a = b + 1$. -/
theorem ipClosedLoop_coeff_zero_eq {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0 = α 0 + β 0 / αCtrl := by
  rw [neutralPDClosedLoopCoeff_of_eq (rfl : b + 1 = b + 1), ipEquivalentPDGains_zero]
  ring

/-- Nonvanishing of $\bar{\alpha}_0 = \alpha_0 + \beta_0 / \alpha_{\mathrm{ctrl}}$ when
$\alpha_0 \neq 0$, $\alpha_{\mathrm{ctrl}} \neq 0$, and
$\alpha_{\mathrm{ctrl}} \neq -\beta_0 / \alpha_0$. -/
theorem ipClosedLoop_coeff_zero_ne_zero {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    {αCtrl : ℝ} (hα0 : α 0 ≠ 0) (hαCtrl : αCtrl ≠ 0) (hαCtrl_ne : αCtrl ≠ -β 0 / α 0)
    (K : ℝ) :
    neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0 ≠ 0 := by
  rw [ipClosedLoop_coeff_zero_eq]
  intro hzero
  apply hαCtrl_ne
  have h1 := congrArg (· * αCtrl) hzero
  rw [add_mul, div_mul_cancel₀ _ hαCtrl, zero_mul] at h1
  rw [eq_div_iff hα0]
  linarith

end CompanionMatrices

section CompanionNorms

private lemma norm_toLp_two_smul_fun {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 (fun j : Fin m ↦ c * v j)‖ = |c| * ‖WithLp.toLp 2 v‖ := by
  have heq : WithLp.toLp 2 (fun j : Fin m ↦ c * v j) = c • WithLp.toLp 2 v := by
    ext j; simp
  rw [heq, norm_smul, Real.norm_eq_abs]

/-- Exact Euclidean operator $2$-norm of `ipCompanionD`:
$\|D\|_2 = |\alpha_1| / |\bar{\alpha}_1|$. -/
theorem norm_toLpCLM_two_ipCompanionD {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    ‖Matrix.toLpCLM 2 (ipCompanionD α β αCtrl K)‖ =
      |α 0| / |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0| := by
  rw [ipCompanionD_def]
  dsimp only
  rw [PaperLib.Matrix.norm_toLpCLM_two_singleEntry, abs_div]

/-- Exact Euclidean operator $2$-norm of `ipCompanionB`:
$\|B\|_2 = \|(\alpha_{a+1}, \dots, \alpha_2)\|_2 / |\bar{\alpha}_1|$. -/
theorem norm_toLpCLM_two_ipCompanionB {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) :
    ‖Matrix.toLpCLM 2 (ipCompanionB α β αCtrl K)‖ =
      ‖WithLp.toLp 2 (ipTailVec α)‖ /
        |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0| := by
  let αbar0 := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0
  have heq : ipCompanionB α β αCtrl K =
      Matrix.of fun i j ↦ if i = Fin.last b then (1 / αbar0) * ipTailVec α j else 0 := by
    ext i j
    simp only [ipCompanionB_apply, Matrix.of_apply, αbar0]
    split_ifs with hi
    · rw [div_eq_inv_mul, one_div]
    · rfl
  rw [heq, PaperLib.Matrix.norm_toLpCLM_two_singleRow, norm_toLp_two_smul_fun, abs_div,
    abs_one, one_div_mul_eq_div]

/-- Rank-one outer-product factorization of $\hat{A}^\top B$ from `\eqref{prop2proof2}`. -/
theorem transpose_ipCompanionAHat_mul_ipCompanionB {b : ℕ} (α : Fin (b + 2) → ℝ)
    (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    (ipCompanionAHat α β αCtrl K)ᵀ * ipCompanionB α β αCtrl K =
      Matrix.vecMulVec (ipCompanionARow α β αCtrl K)
        (fun j ↦ (1 / neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0) *
          ipTailVec α j) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ipCompanionAHat_apply,
    ipCompanionB_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single (Fin.last b)]
  · simp only [↓reduceIte]
    ring
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Exact Euclidean operator $2$-norm of $\hat{A}^\top B$:
$\|\hat{A}^\top B\|_2 = \|(A_{a+1}, \dots, A_2)\|_2 \|(\alpha_{a+1}, \dots, \alpha_2)\|_2 /
|\bar{\alpha}_1|$. -/
theorem norm_toLpCLM_two_transpose_ipCompanionAHat_mul_ipCompanionB {b : ℕ}
    (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    ‖Matrix.toLpCLM 2 ((ipCompanionAHat α β αCtrl K)ᵀ * ipCompanionB α β αCtrl K)‖ =
      ‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ * ‖WithLp.toLp 2 (ipTailVec α)‖ /
        |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0| := by
  rw [transpose_ipCompanionAHat_mul_ipCompanionB, PaperLib.Matrix.norm_toLpCLM_two_vecMulVec,
    norm_toLp_two_smul_fun, abs_div, abs_one, one_div, mul_left_comm, inv_mul_eq_div]

/-- Single-column representation of $\hat{A}^\top D$ from `\eqref{prop2proof2}`. -/
theorem transpose_ipCompanionAHat_mul_ipCompanionD {b : ℕ} (α : Fin (b + 2) → ℝ)
    (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    (ipCompanionAHat α β αCtrl K)ᵀ * ipCompanionD α β αCtrl K =
      Matrix.of fun i j ↦
        if j = Fin.last b then
          (α 0 / neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0) *
            ipCompanionARow α β αCtrl K i
        else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ipCompanionAHat_apply,
    ipCompanionD_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.last b)]
  · by_cases hj : j = Fin.last b
    · simp only [hj, and_self, ↓reduceIte]
      ring
    · simp [hj]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Exact Euclidean operator $2$-norm of $\hat{A}^\top D$:
$\|\hat{A}^\top D\|_2 = (|\alpha_1| / |\bar{\alpha}_1|) \|(A_{a+1}, \dots, A_2)\|_2$. -/
theorem norm_toLpCLM_two_transpose_ipCompanionAHat_mul_ipCompanionD {b : ℕ}
    (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    ‖Matrix.toLpCLM 2 ((ipCompanionAHat α β αCtrl K)ᵀ * ipCompanionD α β αCtrl K)‖ =
      (|α 0| / |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0|) *
        ‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ := by
  rw [transpose_ipCompanionAHat_mul_ipCompanionD, PaperLib.Matrix.norm_toLpCLM_two_singleCol,
    norm_toLp_two_smul_fun, abs_div]

end CompanionNorms

section CompanionTrajectoryLift

/-- Companion state vector $Y(t) = [y(t), \dot{y}(t), \dots, y^{(a - 1)}(t)]^\top \in \mathbb{R}^a$.
-/
noncomputable def companionStateVec (a : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin a) :=
  WithLp.toLp 2 (fun j : Fin a ↦ iteratedDeriv (j : ℕ) y t)

theorem companionStateVec_def (a : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    companionStateVec a y t = WithLp.toLp 2 (fun j : Fin a ↦ iteratedDeriv (j : ℕ) y t) := rfl

@[simp, grind =]
theorem companionStateVec_apply (a : ℕ) (y : ℝ → ℝ) (t : ℝ) (j : Fin a) :
    companionStateVec a y t j = iteratedDeriv (j : ℕ) y t := rfl

/-- The scalar output magnitude `|y t|` is bounded by `‖companionStateVec (b + 1) y t‖`. -/
theorem norm_apply_le_norm_companionStateVec (b : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    |y t| ≤ ‖companionStateVec (b + 1) y t‖ := by
  have h0 : y t = companionStateVec (b + 1) y t 0 := by simp
  rw [h0, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (companionStateVec (b + 1) y t) 0

/-- For `a = 1`, `‖companionStateVec 1 y s‖ = |y s|`. -/
theorem norm_companionStateVec_fin_one (y : ℝ → ℝ) (s : ℝ) :
    ‖companionStateVec 1 y s‖ = |y s| := by
  have heq : companionStateVec 1 y s = PiLp.single 2 (0 : Fin 1) (y s) := by
    ext j
    fin_cases j
    simp
  rw [heq, PiLp.norm_single, Real.norm_eq_abs]

/-- For `a = 1`, the history supremum norm of `companionStateVec 1 y` equals
`ODE.historySupNorm τ y`. -/
theorem historySupNorm_companionStateVec_fin_one (τ : ℝ) (y : ℝ → ℝ) :
    ODE.historySupNorm τ (companionStateVec 1 y) = ODE.historySupNorm τ y := by
  simp only [ODE.historySupNorm_def, norm_companionStateVec_fin_one, Real.norm_eq_abs]

/-- Global classical derivative of `companionStateVec (b + 1) y` for $C^{b + 1}$ curves `y`. -/
theorem hasDerivAt_companionStateVec {b : ℕ} {y : ℝ → ℝ} (hy : ContDiff ℝ (b + 1 : ℕ) y)
    (t : ℝ) :
    HasDerivAt (companionStateVec (b + 1) y)
      (WithLp.toLp 2 (fun j : Fin (b + 1) ↦ iteratedDeriv ((j : ℕ) + 1) y t)) t := by
  have hpi_comp : ∀ j : Fin (b + 1),
      HasDerivAt (fun s : ℝ ↦ iteratedDeriv (j : ℕ) y s)
        (iteratedDeriv ((j : ℕ) + 1) y t) t := by
    intro j
    have hj_lt : ((j : ℕ) : WithTop ℕ∞) < (b + 1 : ℕ) := by exact_mod_cast j.isLt
    have hdiff : DifferentiableAt ℝ (iteratedDeriv (j : ℕ) y) t :=
      (hy.differentiable_iteratedDeriv (j : ℕ) hj_lt).differentiableAt
    have hd := hdiff.hasDerivAt
    rw [← iteratedDeriv_succ] at hd
    exact hd
  have hpi : HasDerivAt (fun s : ℝ ↦ fun j : Fin (b + 1) ↦ iteratedDeriv (j : ℕ) y s)
      (fun j : Fin (b + 1) ↦ iteratedDeriv ((j : ℕ) + 1) y t) t := by
    simpa using (hasFDerivAt_pi.mpr fun j ↦ (hpi_comp j).hasFDerivAt).hasDerivAt
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (b + 1) ↦ ℝ)).symm
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

private lemma linearDiffOp_eq_head_add_rev_sum {b : ℕ} (c : Fin (b + 2) → ℝ) (y : ℝ → ℝ)
    (s : ℝ) :
    linearDiffOp c y s = c 0 * iteratedDeriv (b + 1) y s +
      ∑ j : Fin (b + 1), c ⟨b + 1 - (j : ℕ), by omega⟩ * iteratedDeriv (j : ℕ) y s := by
  rw [linearDiffOp_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
  congr 1
  refine (Equiv.sum_comp Fin.revPerm (fun r : Fin (b + 1) ↦
    c r.succ * iteratedDeriv (b - (r : ℕ)) y s)).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have h1 : j.rev.succ = ⟨b + 1 - (j : ℕ), by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_rev]
    omega
  rw [h1, show b - (b + 1 - ((j : ℕ) + 1)) = (j : ℕ) by omega]

/-- **Companion state-space lift (`\eqref{prop2proof2}`)**: when $a = b + 1$, $\alpha_0 \neq 0$,
$\alpha_{\mathrm{ctrl}} \neq 0$, $\alpha_{\mathrm{ctrl}} \neq -\beta_0 / \alpha_0$, and $\tau > 0$,
every closed-loop iP solution `y` lifts via `Y := companionStateVec (b + 1) y` to a classical
solution of $\dot{Y}(t) - D \dot{Y}(t - \tau) = A Y(t) + B Y(t - \tau)$ on $t \ge 0$. -/
theorem companionStateVec_neutral_ode {b : ℕ} {α : Fin (b + 2) → ℝ} {β : Fin (b + 1) → ℝ}
    {αCtrl K τ : ℝ} (hα0 : α 0 ≠ 0) (hαCtrl : αCtrl ≠ 0) (hαCtrl_ne : αCtrl ≠ -β 0 / α 0)
    (hτ : 0 < τ) {y u : ℝ → ℝ} (hsol : IsIPClosedLoopSol α β αCtrl K τ y u) :
    let Y := companionStateVec (b + 1) y
    let Y' : ℝ → EuclideanSpace ℝ (Fin (b + 1)) :=
      fun t ↦ WithLp.toLp 2 (fun j : Fin (b + 1) ↦ iteratedDeriv ((j : ℕ) + 1) y t)
    (∀ t : ℝ, HasDerivAt Y (Y' t) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        Y' t - Matrix.toLpCLM 2 (ipCompanionD α β αCtrl K) (Y' (t - τ)) =
          Matrix.toLpCLM 2 (ipCompanionA α β αCtrl K) (Y t) +
            Matrix.toLpCLM 2 (ipCompanionB α β αCtrl K) (Y (t - τ))) := by
  intro Y Y'
  have hpd := isNeutralPDSol_of_isIPClosedLoopSol (by omega : b < b + 1) hαCtrl hτ hsol
  obtain ⟨hy, hpde⟩ := hpd
  refine ⟨hasDerivAt_companionStateVec hy, fun t ht ↦ ?_⟩
  let Kd := ipEquivalentPDGains β αCtrl K
  let αbar := neutralPDClosedLoopCoeff α Kd
  have hαbar0 : αbar 0 ≠ 0 := ipClosedLoop_coeff_zero_ne_zero α β hα0 hαCtrl hαCtrl_ne K
  have hscalar : linearDiffOp αbar y t = linearDiffOp α y (t - τ) := by
    have h1 : linearDiffOp α y t - linearDiffOp Kd y t = linearDiffOp α (fun s ↦ y (s - τ)) t := by
      linarith [hpde t ht]
    rw [← linearDiffOp_neutralPDClosedLoopCoeff (by omega : b < b + 1) α Kd y t,
      linearDiffOp_comp_sub_const] at h1
    exact h1
  ext i
  simp only [companionStateVec_def, WithLp.ofLp_sub, WithLp.ofLp_add, Matrix.toLpCLM_apply,
    Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Y, Y']
  by_cases hi : i = Fin.last b
  · subst hi
    have hD_sum : ∑ j : Fin (b + 1),
        ipCompanionD α β αCtrl K (Fin.last b) j * iteratedDeriv ((j : ℕ) + 1) y (t - τ) =
        (α 0 / αbar 0) * iteratedDeriv (b + 1) y (t - τ) := by
      rw [Finset.sum_eq_single (Fin.last b)]
      · simp [αbar, Kd]
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hA_sum : ∑ j : Fin (b + 1),
        ipCompanionA α β αCtrl K (Fin.last b) j * iteratedDeriv (j : ℕ) y t =
        -(linearDiffOp αbar y t - αbar 0 * iteratedDeriv (b + 1) y t) / αbar 0 := by
      have hterm : ∀ j : Fin (b + 1),
          ipCompanionA α β αCtrl K (Fin.last b) j * iteratedDeriv (j : ℕ) y t =
            -(αbar ⟨b + 1 - (j : ℕ), by omega⟩ * iteratedDeriv (j : ℕ) y t) / αbar 0 := by
        intro j
        simp only [ipCompanionA_apply, ↓reduceIte, αbar, Kd]
        ring
      simp_rw [hterm, ← Finset.sum_div]
      rw [Finset.sum_neg_distrib, linearDiffOp_eq_head_add_rev_sum αbar y t]
      ring
    have hB_sum : ∑ j : Fin (b + 1),
        ipCompanionB α β αCtrl K (Fin.last b) j * iteratedDeriv (j : ℕ) y (t - τ) =
        (linearDiffOp α y (t - τ) - α 0 * iteratedDeriv (b + 1) y (t - τ)) / αbar 0 := by
      have hterm : ∀ j : Fin (b + 1),
          ipCompanionB α β αCtrl K (Fin.last b) j * iteratedDeriv (j : ℕ) y (t - τ) =
            (α ⟨b + 1 - (j : ℕ), by omega⟩ * iteratedDeriv (j : ℕ) y (t - τ)) / αbar 0 := by
        intro j
        simp only [ipCompanionB_apply, ↓reduceIte, ipTailVec_apply, αbar, Kd]
        ring
      simp_rw [hterm, ← Finset.sum_div]
      rw [linearDiffOp_eq_head_add_rev_sum α y (t - τ)]
      ring
    rw [hD_sum, hA_sum, hB_sum, Fin.val_last, hscalar]
    field_simp [hαbar0]
    ring
  · have hi_lt : (i : ℕ) < b := by
      have hne : (i : ℕ) ≠ b := fun h ↦ hi (Fin.ext h)
      have hlt : (i : ℕ) < b + 1 := i.isLt
      omega
    have hD_zero : ∑ j : Fin (b + 1),
        ipCompanionD α β αCtrl K i j * iteratedDeriv ((j : ℕ) + 1) y (t - τ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    have hB_zero : ∑ j : Fin (b + 1),
        ipCompanionB α β αCtrl K i j * iteratedDeriv (j : ℕ) y (t - τ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    let jNext : Fin (b + 1) := ⟨(i : ℕ) + 1, by omega⟩
    have hA_one : ∑ j : Fin (b + 1),
        ipCompanionA α β αCtrl K i j * iteratedDeriv (j : ℕ) y t =
        iteratedDeriv ((i : ℕ) + 1) y t := by
      rw [Finset.sum_eq_single jNext]
      · simp [ipCompanionA_apply, hi, jNext]
      · intro j _ hj
        have hj_ne : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [ipCompanionA_apply, hi, hj_ne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hD_zero, hA_one, hB_zero]
    ring

end CompanionTrajectoryLift

section ExponentialStabilityTheorem

/-- **Theorem 2: Sufficient Conditions for Exponential Stability** (state-space
form for general $a = b + 1$). Under conditions
`\eqref{prop2condition1}`--`\eqref{prop2condition4}`, there exist $\kappa, \sigma > 0$ such that
every closed-loop iP trajectory decays exponentially in the companion state norm
`‖companionStateVec (b + 1) y t‖` (and hence in `|y t|`) relative to the initial state history norm
`ODE.historySupNorm τ (companionStateVec (b + 1) y)`. -/
theorem ipClosedLoop_expStable_state {b : ℕ} (α : Fin (b + 2) → ℝ) (β : Fin (b + 1) → ℝ)
    {αCtrl K τ : ℝ} (hα0 : α 0 ≠ 0) (hαCtrl : αCtrl ≠ 0) (hαCtrl_ne : αCtrl ≠ -β 0 / α 0)
    (hτ : 0 < τ)
    (_hcond1 : |α 0 / (α 0 + β 0 / αCtrl)| < 1)
    (_hcond2 : Matrix.spectralAbscissa (ipCompanionAHat α β αCtrl K) < 0)
    (hcond3 : τ * ‖WithLp.toLp 2 (ipTailVec α)‖ + |α 0| <
      |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0|)
    (hcond4 : ‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ *
        (|α 0| + τ * ‖WithLp.toLp 2 (ipTailVec α)‖) +
      |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0| *
        (ipCompanionAHat α β αCtrl K).lpLogNorm 2 < 0) :
    ∃ κ > 0, ∃ σ > 0, ∀ y u : ℝ → ℝ, IsIPClosedLoopSol α β αCtrl K τ y u →
      ∀ t : ℝ, 0 ≤ t →
        ‖companionStateVec (b + 1) y t‖ ≤
          ODE.historySupNorm τ (companionStateVec (b + 1) y) * κ * Real.exp (-σ * t) ∧
        |y t| ≤
          ODE.historySupNorm τ (companionStateVec (b + 1) y) * κ * Real.exp (-σ * t) := by
  let D := ipCompanionD α β αCtrl K
  let A := ipCompanionA α β αCtrl K
  let B := ipCompanionB α β αCtrl K
  let AHat := ipCompanionAHat α β αCtrl K
  let αbar0 := neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0
  have hαbar0_ne : αbar0 ≠ 0 := ipClosedLoop_coeff_zero_ne_zero α β hα0 hαCtrl hαCtrl_ne K
  have hαbar0_pos : 0 < |αbar0| := abs_pos.mpr hαbar0_ne
  have hAB_eq : A + B = AHat := ipCompanionA_add_ipCompanionB α β αCtrl K
  have hBD : τ * ‖Matrix.toLpCLM 2 B‖ + ‖Matrix.toLpCLM 2 D‖ < 1 := by
    rw [norm_toLpCLM_two_ipCompanionB, norm_toLpCLM_two_ipCompanionD]
    change τ * (‖WithLp.toLp 2 (ipTailVec α)‖ / |αbar0|) + |α 0| / |αbar0| < 1
    rw [mul_div_assoc', ← add_div, div_lt_one hαbar0_pos]
    exact hcond3
  have hmu : (A + B).lpLogNorm 2 + τ * ‖Matrix.toLpCLM 2 ((A + B)ᵀ * B)‖ +
      ‖Matrix.toLpCLM 2 ((A + B)ᵀ * D)‖ < 0 := by
    rw [hAB_eq, norm_toLpCLM_two_transpose_ipCompanionAHat_mul_ipCompanionB,
      norm_toLpCLM_two_transpose_ipCompanionAHat_mul_ipCompanionD]
    change AHat.lpLogNorm 2 +
      τ * (‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ * ‖WithLp.toLp 2 (ipTailVec α)‖ /
        |αbar0|) +
      (|α 0| / |αbar0|) * ‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ < 0
    have hdiv := div_neg_of_neg_of_pos hcond4 hαbar0_pos
    have hid : (‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ *
        (|α 0| + τ * ‖WithLp.toLp 2 (ipTailVec α)‖) +
      |αbar0| * AHat.lpLogNorm 2) / |αbar0| =
      AHat.lpLogNorm 2 +
        τ * (‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ * ‖WithLp.toLp 2 (ipTailVec α)‖ /
          |αbar0|) +
        (|α 0| / |αbar0|) * ‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ := by
      field_simp [hαbar0_pos.ne']
      ring
    rwa [← hid]
  obtain ⟨κ, hκ, σ, hσ, hdecay⟩ :=
    PaperLib.ODE.exists_exp_decay_of_neutralClassical D A B hτ hBD hmu
  refine ⟨κ, hκ, σ, hσ, fun y u hsol t ht ↦ ?_⟩
  obtain ⟨hderiv, heq⟩ := companionStateVec_neutral_ode hα0 hαCtrl hαCtrl_ne hτ hsol
  have hstate := hdecay (companionStateVec (b + 1) y) _ hderiv heq t ht
  exact ⟨hstate, (norm_apply_le_norm_companionStateVec b y t).trans hstate⟩

/-- **First-order (`a = 1, b = 0`) specialization of Theorem 2**: when $a = 1$
and $b = 0$, the companion state norm coincides with `|y|` and `IsExpStableIPClosedLoop` holds
directly in `ODE.historySupNorm τ y`. -/
theorem ipClosedLoop_expStable_of_order_one (α : Fin 2 → ℝ) (β : Fin 1 → ℝ)
    {αCtrl K τ : ℝ} (hα0 : α 0 ≠ 0) (hαCtrl : αCtrl ≠ 0) (hαCtrl_ne : αCtrl ≠ -β 0 / α 0)
    (hτ : 0 < τ)
    (hcond1 : |α 0 / (α 0 + β 0 / αCtrl)| < 1)
    (hcond2 : Matrix.spectralAbscissa (ipCompanionAHat α β αCtrl K) < 0)
    (hcond3 : τ * ‖WithLp.toLp 2 (ipTailVec α)‖ + |α 0| <
      |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0|)
    (hcond4 : ‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ *
        (|α 0| + τ * ‖WithLp.toLp 2 (ipTailVec α)‖) +
      |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0| *
        (ipCompanionAHat α β αCtrl K).lpLogNorm 2 < 0) :
    IsExpStableIPClosedLoop α β αCtrl K τ := by
  obtain ⟨κ, hκ, σ, hσ, hbound⟩ :=
    ipClosedLoop_expStable_state α β hα0 hαCtrl hαCtrl_ne hτ hcond1 hcond2 hcond3 hcond4
  refine ⟨κ, hκ, σ, hσ, fun y u hsol t ht ↦ ?_⟩
  have hyt := (hbound y u hsol t ht).2
  rwa [historySupNorm_companionStateVec_fin_one] at hyt

/-- **Non-vacuity witness for Theorem 2** on a first-order plant ($a = 1, b = 0$) with
$\alpha = (1, 2)$, $\beta = (1)$, $\alpha_{\mathrm{ctrl}} = 1$, $K = 1$, and $\tau = 1/10$. -/
theorem isExpStableIPClosedLoop_example_order_one :
    IsExpStableIPClosedLoop (![1, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) 1 1 (1 / 10) := by
  let α : Fin 2 → ℝ := ![1, 2]
  let β : Fin 1 → ℝ := ![1]
  have hαbar0 : neutralPDClosedLoopCoeff α (ipEquivalentPDGains β 1 1) 0 = 2 := by
    rw [ipClosedLoop_coeff_zero_eq]
    simp [α, β]
    norm_num
  have hαbar1 : neutralPDClosedLoopCoeff α (ipEquivalentPDGains β 1 1) 1 = 3 := by
    rw [neutralPDClosedLoopCoeff_of_eq (rfl : 1 = 0 + 1),
      show (1 : Fin 2) = Fin.last 1 from rfl, ipEquivalentPDGains_last]
    simp [α, β]
    norm_num
  have htail_norm : ‖WithLp.toLp 2 (ipTailVec α)‖ = 2 := by
    have heq : WithLp.toLp 2 (ipTailVec α) = PiLp.single 2 (0 : Fin 1) (2 : ℝ) := by
      ext j; fin_cases j; simp [ipTailVec_apply, α]
    rw [heq, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hrow_norm : ‖WithLp.toLp 2 (ipCompanionARow α β 1 1)‖ = 1 / 2 := by
    have heq : WithLp.toLp 2 (ipCompanionARow α β 1 1) =
        PiLp.single 2 (0 : Fin 1) (-1 / 2 : ℝ) := by
      ext j; fin_cases j
      simp only [ipCompanionARow_apply, PiLp.single_apply, Nat.sub_zero]
      rw [show (⟨0 + 1, by omega⟩ : Fin 2) = 1 from rfl, hαbar0, hαbar1]
      simp [α]
      norm_num
    rw [heq, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  have hAHat_eq : ipCompanionAHat α β 1 1 = (-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [ipCompanionAHat_apply, ipCompanionARow_apply, Nat.sub_zero,
      ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
    rw [show (⟨0 + 1, by omega⟩ : Fin 2) = 1 from rfl, hαbar0, hαbar1]
    simp [α]
    norm_num
  have hspec : Matrix.spectralAbscissa (ipCompanionAHat α β 1 1) < 0 := by
    rw [PaperLib.ODE.spectralAbscissa_fin_one, hAHat_eq]
    simp
    norm_num
  have hlog : (ipCompanionAHat α β 1 1).lpLogNorm 2 = -1 / 2 := by
    rw [Matrix.lpLogNorm_def, hAHat_eq, Matrix.toLpCLM_smul, Matrix.toLpCLM_one,
      ContinuousLinearMap.logNorm_smul_one]
  refine ipClosedLoop_expStable_of_order_one α β (by simp [α]) (by norm_num)
    (by simp [α, β]; norm_num) (by norm_num) ?_ hspec ?_ ?_
  · simp [α, β]
    norm_num
  · rw [htail_norm, hαbar0]
    simp only [α, Matrix.cons_val_zero]
    norm_num
  · rw [hrow_norm, htail_norm, hαbar0, hlog]
    simp only [α, Matrix.cons_val_zero]
    norm_num

end ExponentialStabilityTheorem

end Papers.arxiv_2309_06992
