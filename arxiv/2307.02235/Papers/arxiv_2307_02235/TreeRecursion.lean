module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Obid Sh.
   Karshiboev, "The phase transition for the three-state SOS model with one-level competing
   interactions on the binary tree", arXiv:2307.02235 (v1), https://arxiv.org/abs/2307.02235.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02235.BoltzmannBridge

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Partition-Function Equations and Nonlinear Tree Recursion `F`

This module formalizes the binary-tree (`k = 2`) partition-function recursions and nonlinear
dynamical system from Section 3 (`\label{recur}`, eqs. `\eqref{eq4}`–`\eqref{eq6}`, Remark 1
`\eqref{equ}`) of Muzaffar M. Rahmatullaev and Obid Sh. Karshiboev, *The phase transition for the
three-state SOS model with one-level competing interactions on the binary tree*
(`arXiv:2307.02235v1`):

1. **Partial partition functions and decomposition** (`rootPartitionFunction`,
   `totalBallPartitionFunction`, `totalBallPartitionFunction_eq_sum_rootPartitionFunction`):
   formalizes $Z^{(n)} = Z_0^{(n)} + Z_1^{(n)} + Z_2^{(n)}$ (eqs. `\eqref{eq4}`–`\eqref{eq5}`),
   bridged to `finiteVolumePartitionFunction` (`\eqref{eq3}`) under homogeneous exterior boundary
   conditions via `finiteVolumePartitionFunction_ball_const_eq`.
2. **Exact binary-tree recursions**: establishes `rootPartitionFunction_succ` (Section 3, line 206)
   and its explicit component formulas `rootPartitionFunction_succ_zero`,
   `rootPartitionFunction_succ_one`, and `rootPartitionFunction_succ_two` in
   $\theta = \exp(\beta J)$ and $\theta_1 = \exp(\beta J_1)$.
3. **Nonlinear dynamical system `F` and Remark 1**: defines `treeRecursionMap` ($F$, eqs.
   `\eqref{eq61}` and `\eqref{eq7}`), `rootRatioU`, `rootRatioV`, proves
   `rootRatio_succ_eq_treeRecursionMap`, and establishes the $\theta_1 = 1$ ($J_1 = 0$) reduction
   `treeRecursionMap_thetaOne_eq_one` (Remark 1, eq. `\eqref{equ}`).

## Main declarations

- `rootPartitionFunction`, `totalBallPartitionFunction`,
  `finiteVolumePartitionFunction_ball_const_eq`,
  `totalBallPartitionFunction_eq_sum_rootPartitionFunction`.
- `rootPartitionFunction_zero`, `rootPartitionFunction_succ`, `rootPartitionFunction_succ_zero`,
  `rootPartitionFunction_succ_one`, `rootPartitionFunction_succ_two`, `rootPartitionFunction_pos`.
- `treeRecursionMap`, `treeRecursionMap_def`, `rootRatioU`, `rootRatioV`,
  `rootRatio_succ_eq_treeRecursionMap`, `treeRecursionMap_thetaOne_eq_one`.

## Source correspondence

- Section 3 (`\label{recur}`, eqs. `\eqref{eq4}`–`\eqref{eq6}`, Remark 1 `\eqref{equ}`):
  `rootPartitionFunction`, `totalBallPartitionFunction`,
  `totalBallPartitionFunction_eq_sum_rootPartitionFunction`, `rootPartitionFunction_succ_zero`,
  `rootPartitionFunction_succ_one`, `rootPartitionFunction_succ_two`, `treeRecursionMap`,
  `rootRatio_succ_eq_treeRecursionMap`, `treeRecursionMap_thetaOne_eq_one`.

## Formalization Notes

None. (In intermediate displays of Section 3, lines 215 and 219 of `Comp_Springer.tex` omit an
exponent `2` on `(Z_2^{(n-1)})^2` and repeat `Z_1^{(n-1)}` in `Z_1^{(n-1)} Z_2^{(n-1)}`, both of
which are immediately corrected in eq. `\eqref{eq61}`.)
-/

namespace Papers.arxiv_2307_02235

open Finset

section RecursionEquations

public section

/-- Partial partition function `Z_i^{(n)}` (eq. `\eqref{eq5}`) conditioned on `σ(x⁰) = i`. -/
noncomputable def rootPartitionFunction (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) (i : SOSState) :
    ℝ :=
  ∑ σ : ball 2 n → SOSState with rootSpin σ = i, subtreeWeight β J J₁ h n σ

theorem rootPartitionFunction_def (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) (i : SOSState) :
    rootPartitionFunction β J J₁ h n i =
      ∑ σ : ball 2 n → SOSState with rootSpin σ = i, subtreeWeight β J J₁ h n σ := by
  rw [rootPartitionFunction]

/-- Total ball partition function `Z^{(n)}` (eq. `\eqref{eq4}`). -/
noncomputable def totalBallPartitionFunction (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) : ℝ :=
  ∑ σ : ball 2 n → SOSState, subtreeWeight β J J₁ h n σ

theorem totalBallPartitionFunction_def (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) :
    totalBallPartitionFunction β J J₁ h n =
      ∑ σ : ball 2 n → SOSState, subtreeWeight β J J₁ h n σ := by
  rw [totalBallPartitionFunction]

theorem finiteVolumePartitionFunction_ball_const_eq (β J J₁ : ℝ) (c : SOSState) (n : ℕ) :
    finiteVolumePartitionFunction 2 β J J₁ (ball 2 n) (fun _ ↦ c) =
      totalBallPartitionFunction β J J₁ (fun j ↦ Real.exp (2 * β * J * spinDiff j c)) n := by
  rw [finiteVolumePartitionFunction_def, totalBallPartitionFunction]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact exp_conditionalHamiltonian_ball_const_eq_subtreeWeight β J J₁ c n σ

/-- Decomposition `Z^{(n)} = Z_0^{(n)} + Z_1^{(n)} + Z_2^{(n)}` (eq. `\eqref{eq4}`). -/
theorem totalBallPartitionFunction_eq_sum_rootPartitionFunction (β J J₁ : ℝ) (h : SOSState → ℝ)
    (n : ℕ) :
    totalBallPartitionFunction β J J₁ h n =
      rootPartitionFunction β J J₁ h n 0 + rootPartitionFunction β J J₁ h n 1 +
        rootPartitionFunction β J J₁ h n 2 := by
  have hpart :
      ∑ σ : ball 2 n → SOSState, subtreeWeight β J J₁ h n σ =
        ∑ i : SOSState, ∑ σ : ball 2 n → SOSState with rootSpin σ = i,
          subtreeWeight β J J₁ h n σ := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext σ
      simp
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact hij (h₁.symm.trans h₂)
  rw [totalBallPartitionFunction, hpart, Fin.sum_univ_three, rootPartitionFunction,
    rootPartitionFunction, rootPartitionFunction, add_assoc]

@[simp]
theorem rootPartitionFunction_zero (β J J₁ : ℝ) (h : SOSState → ℝ) (i : SOSState) :
    rootPartitionFunction β J J₁ h 0 i = h i := by
  rw [rootPartitionFunction]
  have huniv :
      (Finset.univ.filter fun σ : ball 2 0 → SOSState ↦ rootSpin σ = i) =
        {fun _ ↦ i} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hσ
      funext ⟨x, hx⟩
      rw [mem_ball_iff, Nat.le_zero] at hx
      cases x with
      | nil => exact hσ
      | cons _ _ => simp [vertexDepth_def] at hx
    · rintro rfl
      rfl
  rw [huniv, Finset.sum_singleton, subtreeWeight_zero]
  rfl

/-- General one-step recursion for `Z_i^{(n+1)}` on the binary tree (Section 3, line 206). -/
theorem rootPartitionFunction_succ (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) (i : SOSState) :
    rootPartitionFunction β J J₁ h (n + 1) i =
      ∑ j : SOSState, ∑ m : SOSState,
        Real.exp (β * J) ^ (|((i : ℤ) - j)|.toNat + |((i : ℤ) - m)|.toNat) *
          Real.exp (β * J₁) ^ (|((j : ℤ) - m)|.toNat) *
          rootPartitionFunction β J J₁ h n j * rootPartitionFunction β J J₁ h n m := by
  rw [rootPartitionFunction]
  have hbij :
      (∑ σ : ball 2 (n + 1) → SOSState with rootSpin σ = i, subtreeWeight β J J₁ h (n + 1) σ) =
        ∑ p : (ball 2 n → SOSState) × (ball 2 n → SOSState),
          subtreeWeight β J J₁ h (n + 1) (assembleBallCfg i p.1 p.2) := by
    refine Finset.sum_nbij' (fun σ ↦ (leftSubtreeCfg σ, rightSubtreeCfg σ))
      (fun p ↦ assembleBallCfg i p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro σ _
      exact mem_univ _
    · intro p _
      simp only [mem_filter, mem_univ, true_and, rootSpin_assembleBallCfg]
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ
      rw [← hσ]
      have hleft := (ballCfgSuccEquiv n).symm_apply_apply σ
      rw [ballCfgSuccEquiv_apply, ballCfgSuccEquiv_symm_apply] at hleft
      exact hleft
    · intro p _
      ext1 <;> simp
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ
      rw [← hσ]
      have hleft := (ballCfgSuccEquiv n).symm_apply_apply σ
      rw [ballCfgSuccEquiv_apply, ballCfgSuccEquiv_symm_apply] at hleft
      exact congrArg (subtreeWeight β J J₁ h (n + 1)) hleft.symm
  rw [hbij, Fintype.sum_prod_type]
  have hsplit :
      ∀ (F : (ball 2 n → SOSState) → (ball 2 n → SOSState) → ℝ),
        (∑ σL, ∑ σR, F σL σR) =
          ∑ j : SOSState, ∑ m : SOSState,
            ∑ σL with rootSpin σL = j, ∑ σR with rootSpin σR = m, F σL σR := by
    intro F
    have hpart :
        ∀ g : (ball 2 n → SOSState) → ℝ,
          (∑ σ, g σ) = ∑ j : SOSState, ∑ σ with rootSpin σ = j, g σ := by
      intro g
      rw [← Finset.sum_biUnion]
      · congr 1; ext σ; simp
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h₁ h₂
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        exact hab (h₁.symm.trans h₂)
    calc
      (∑ σL, ∑ σR, F σL σR)
        = ∑ σL, ∑ m : SOSState, ∑ σR with rootSpin σR = m, F σL σR :=
          Finset.sum_congr rfl fun σL _ ↦ hpart (fun σR ↦ F σL σR)
      _ = ∑ m : SOSState, ∑ σL, ∑ σR with rootSpin σR = m, F σL σR := Finset.sum_comm
      _ = ∑ m : SOSState, ∑ j : SOSState,
            ∑ σL with rootSpin σL = j, ∑ σR with rootSpin σR = m, F σL σR :=
          Finset.sum_congr rfl fun m _ ↦ hpart (fun σL ↦ ∑ σR with rootSpin σR = m, F σL σR)
      _ = ∑ j : SOSState, ∑ m : SOSState,
            ∑ σL with rootSpin σL = j, ∑ σR with rootSpin σR = m, F σL σR := Finset.sum_comm
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hexp :
      Real.exp (β * J * spinDiff i j + β * J * spinDiff i m + β * J₁ * spinDiff j m) =
        Real.exp (β * J) ^ (|((i : ℤ) - j)|.toNat + |((i : ℤ) - m)|.toNat) *
          Real.exp (β * J₁) ^ (|((j : ℤ) - m)|.toNat) := by
    have hsd : ∀ a b : SOSState, spinDiff a b = (|((a : ℤ) - b)|.toNat : ℝ) := by
      intro a b
      fin_cases a <;> fin_cases b <;> norm_num [spinDiff_def]
    rw [hsd i j, hsd i m, hsd j m, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    ∑ σL with rootSpin σL = j, ∑ σR with rootSpin σR = m,
        subtreeWeight β J J₁ h (n + 1) (assembleBallCfg i σL σR)
      = ∑ σL with rootSpin σL = j, ∑ σR with rootSpin σR = m,
          Real.exp (β * J * spinDiff i j + β * J * spinDiff i m + β * J₁ * spinDiff j m) *
            subtreeWeight β J J₁ h n σL * subtreeWeight β J J₁ h n σR := by
        refine Finset.sum_congr rfl fun σL hL ↦ Finset.sum_congr rfl fun σR hR ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hL hR
        rw [subtreeWeight_assemble, hL, hR]
    _ = Real.exp (β * J * spinDiff i j + β * J * spinDiff i m + β * J₁ * spinDiff j m) *
          (∑ σL with rootSpin σL = j, subtreeWeight β J J₁ h n σL) *
          (∑ σR with rootSpin σR = m, subtreeWeight β J J₁ h n σR) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = Real.exp (β * J) ^ (|((i : ℤ) - j)|.toNat + |((i : ℤ) - m)|.toNat) *
          Real.exp (β * J₁) ^ (|((j : ℤ) - m)|.toNat) *
          rootPartitionFunction β J J₁ h n j * rootPartitionFunction β J J₁ h n m := by
        rw [hexp, rootPartitionFunction, rootPartitionFunction]

private lemma rootPartitionFunction_succ_three (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ)
    (i : SOSState) :
    rootPartitionFunction β J J₁ h (n + 1) i =
      (Real.exp (β * J) ^ (|((i : ℤ) - 0)|.toNat + |((i : ℤ) - 0)|.toNat) *
          Real.exp (β * J₁) ^ (|(0 : ℤ) - 0|.toNat) *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 0 +
        Real.exp (β * J) ^ (|((i : ℤ) - 0)|.toNat + |((i : ℤ) - 1)|.toNat) *
          Real.exp (β * J₁) ^ (|(0 : ℤ) - 1|.toNat) *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 1 +
        Real.exp (β * J) ^ (|((i : ℤ) - 0)|.toNat + |((i : ℤ) - 2)|.toNat) *
          Real.exp (β * J₁) ^ (|(0 : ℤ) - 2|.toNat) *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 2) +
      (Real.exp (β * J) ^ (|((i : ℤ) - 1)|.toNat + |((i : ℤ) - 0)|.toNat) *
          Real.exp (β * J₁) ^ (|(1 : ℤ) - 0|.toNat) *
          rootPartitionFunction β J J₁ h n 1 * rootPartitionFunction β J J₁ h n 0 +
        Real.exp (β * J) ^ (|((i : ℤ) - 1)|.toNat + |((i : ℤ) - 1)|.toNat) *
          Real.exp (β * J₁) ^ (|(1 : ℤ) - 1|.toNat) *
          rootPartitionFunction β J J₁ h n 1 * rootPartitionFunction β J J₁ h n 1 +
        Real.exp (β * J) ^ (|((i : ℤ) - 1)|.toNat + |((i : ℤ) - 2)|.toNat) *
          Real.exp (β * J₁) ^ (|(1 : ℤ) - 2|.toNat) *
          rootPartitionFunction β J J₁ h n 1 * rootPartitionFunction β J J₁ h n 2) +
      (Real.exp (β * J) ^ (|((i : ℤ) - 2)|.toNat + |((i : ℤ) - 0)|.toNat) *
          Real.exp (β * J₁) ^ (|(2 : ℤ) - 0|.toNat) *
          rootPartitionFunction β J J₁ h n 2 * rootPartitionFunction β J J₁ h n 0 +
        Real.exp (β * J) ^ (|((i : ℤ) - 2)|.toNat + |((i : ℤ) - 1)|.toNat) *
          Real.exp (β * J₁) ^ (|(2 : ℤ) - 1|.toNat) *
          rootPartitionFunction β J J₁ h n 2 * rootPartitionFunction β J J₁ h n 1 +
        Real.exp (β * J) ^ (|((i : ℤ) - 2)|.toNat + |((i : ℤ) - 2)|.toNat) *
          Real.exp (β * J₁) ^ (|(2 : ℤ) - 2|.toNat) *
          rootPartitionFunction β J J₁ h n 2 * rootPartitionFunction β J J₁ h n 2) := by
  rw [rootPartitionFunction_succ, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
    Nat.one_mod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]

/-- Explicit recursive formula for `Z_0^{(n+1)}` (Section 3, line 210). -/
theorem rootPartitionFunction_succ_zero (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) :
    rootPartitionFunction β J J₁ h (n + 1) 0 =
      (rootPartitionFunction β J J₁ h n 0) ^ 2 +
        2 * Real.exp (β * J) * Real.exp (β * J₁) *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 1 +
        2 * Real.exp (β * J) ^ 2 * Real.exp (β * J₁) ^ 2 *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 2 +
        Real.exp (β * J) ^ 2 * (rootPartitionFunction β J J₁ h n 1) ^ 2 +
        2 * Real.exp (β * J) ^ 3 * Real.exp (β * J₁) *
          rootPartitionFunction β J J₁ h n 1 * rootPartitionFunction β J J₁ h n 2 +
        Real.exp (β * J) ^ 4 * (rootPartitionFunction β J J₁ h n 2) ^ 2 := by
  rw [rootPartitionFunction_succ_three]
  norm_num
  ring

/-- Explicit recursive formula for `Z_1^{(n+1)}` (Section 3, line 214). -/
theorem rootPartitionFunction_succ_one (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) :
    rootPartitionFunction β J J₁ h (n + 1) 1 =
      Real.exp (β * J) ^ 2 * (rootPartitionFunction β J J₁ h n 0) ^ 2 +
        2 * Real.exp (β * J) * Real.exp (β * J₁) *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 1 +
        2 * Real.exp (β * J) ^ 2 * Real.exp (β * J₁) ^ 2 *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 2 +
        (rootPartitionFunction β J J₁ h n 1) ^ 2 +
        2 * Real.exp (β * J) * Real.exp (β * J₁) *
          rootPartitionFunction β J J₁ h n 1 * rootPartitionFunction β J J₁ h n 2 +
        Real.exp (β * J) ^ 2 * (rootPartitionFunction β J J₁ h n 2) ^ 2 := by
  rw [rootPartitionFunction_succ_three]
  norm_num
  ring

/-- Explicit recursive formula for `Z_2^{(n+1)}` (Section 3, line 218). -/
theorem rootPartitionFunction_succ_two (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) :
    rootPartitionFunction β J J₁ h (n + 1) 2 =
      Real.exp (β * J) ^ 4 * (rootPartitionFunction β J J₁ h n 0) ^ 2 +
        2 * Real.exp (β * J) ^ 3 * Real.exp (β * J₁) *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 1 +
        2 * Real.exp (β * J) ^ 2 * Real.exp (β * J₁) ^ 2 *
          rootPartitionFunction β J J₁ h n 0 * rootPartitionFunction β J J₁ h n 2 +
        Real.exp (β * J) ^ 2 * (rootPartitionFunction β J J₁ h n 1) ^ 2 +
        2 * Real.exp (β * J) * Real.exp (β * J₁) *
          rootPartitionFunction β J J₁ h n 1 * rootPartitionFunction β J J₁ h n 2 +
        (rootPartitionFunction β J J₁ h n 2) ^ 2 := by
  rw [rootPartitionFunction_succ_three]
  norm_num
  ring

theorem rootPartitionFunction_pos (β J J₁ : ℝ) {h : SOSState → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ)
    (i : SOSState) :
    0 < rootPartitionFunction β J J₁ h n i := by
  induction n generalizing i with
  | zero =>
    rw [rootPartitionFunction_zero]
    exact hh i
  | succ n ih =>
    fin_cases i
    · change 0 < rootPartitionFunction β J J₁ h (n + 1) 0
      rw [rootPartitionFunction_succ_zero]
      have h0 := ih 0; have h1 := ih 1; have h2 := ih 2
      positivity
    · change 0 < rootPartitionFunction β J J₁ h (n + 1) 1
      rw [rootPartitionFunction_succ_one]
      have h0 := ih 0; have h1 := ih 1; have h2 := ih 2
      positivity
    · change 0 < rootPartitionFunction β J J₁ h (n + 1) 2
      rw [rootPartitionFunction_succ_two]
      have h0 := ih 0; have h1 := ih 1; have h2 := ih 2
      positivity

/-- The nonlinear two-dimensional dynamical system `F : ℝ² → ℝ²` (eqs. `\eqref{eq61}` and
`\eqref{eq7}`) governing the root partition-function ratios `(u, v) = (Z_1/Z_0, Z_2/Z_0)`. -/
noncomputable def treeRecursionMap (θ θ₁ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let u := p.1
  let v := p.2
  let den := 1 + 2 * θ * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
    θ ^ 2 * u ^ 2 + 2 * θ ^ 3 * θ₁ * u * v + θ ^ 4 * v ^ 2;
  ((θ ^ 2 + 2 * θ * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
      u ^ 2 + 2 * θ * θ₁ * u * v + θ ^ 2 * v ^ 2) / den,
   (θ ^ 4 + 2 * θ ^ 3 * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
      θ ^ 2 * u ^ 2 + 2 * θ * θ₁ * u * v + v ^ 2) / den)

theorem treeRecursionMap_def (θ θ₁ u v : ℝ) :
    treeRecursionMap θ θ₁ (u, v) =
      ((θ ^ 2 + 2 * θ * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
          u ^ 2 + 2 * θ * θ₁ * u * v + θ ^ 2 * v ^ 2) /
        (1 + 2 * θ * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
          θ ^ 2 * u ^ 2 + 2 * θ ^ 3 * θ₁ * u * v + θ ^ 4 * v ^ 2),
       (θ ^ 4 + 2 * θ ^ 3 * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
          θ ^ 2 * u ^ 2 + 2 * θ * θ₁ * u * v + v ^ 2) /
        (1 + 2 * θ * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
          θ ^ 2 * u ^ 2 + 2 * θ ^ 3 * θ₁ * u * v + θ ^ 4 * v ^ 2)) := by
  rw [treeRecursionMap]

/-- Root partition-function ratio `u_n = Z_1^{(n)} / Z_0^{(n)}`. -/
noncomputable def rootRatioU (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) : ℝ :=
  rootPartitionFunction β J J₁ h n 1 / rootPartitionFunction β J J₁ h n 0

theorem rootRatioU_def (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) :
    rootRatioU β J J₁ h n =
      rootPartitionFunction β J J₁ h n 1 / rootPartitionFunction β J J₁ h n 0 := by
  rw [rootRatioU]

/-- Root partition-function ratio `v_n = Z_2^{(n)} / Z_0^{(n)}`. -/
noncomputable def rootRatioV (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) : ℝ :=
  rootPartitionFunction β J J₁ h n 2 / rootPartitionFunction β J J₁ h n 0

theorem rootRatioV_def (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) :
    rootRatioV β J J₁ h n =
      rootPartitionFunction β J J₁ h n 2 / rootPartitionFunction β J J₁ h n 0 := by
  rw [rootRatioV]

/-- Exact recurrence `(u_{n+1}, v_{n+1}) = F(u_n, v_n)` (eq. `\eqref{eq61}`). -/
theorem rootRatio_succ_eq_treeRecursionMap (β J J₁ : ℝ) {h : SOSState → ℝ}
    (hh : ∀ i, 0 < h i) (n : ℕ) :
    (rootRatioU β J J₁ h (n + 1), rootRatioV β J J₁ h (n + 1)) =
      treeRecursionMap (Real.exp (β * J)) (Real.exp (β * J₁))
        (rootRatioU β J J₁ h n, rootRatioV β J J₁ h n) := by
  have hz0 : rootPartitionFunction β J J₁ h n 0 ≠ 0 :=
    (rootPartitionFunction_pos β J J₁ hh n 0).ne'
  ext
  · simp only [rootRatioU, rootRatioV, treeRecursionMap_def, rootPartitionFunction_succ_zero,
      rootPartitionFunction_succ_one]
    field_simp [hz0]
  · simp only [rootRatioU, rootRatioV, treeRecursionMap_def, rootPartitionFunction_succ_zero,
      rootPartitionFunction_succ_two]
    field_simp [hz0]

/-- Remark 1: when `θ₁ = 1` (`J₁ = 0`), the tree recursion simplifies to the
classical three-state nearest-neighbor SOS recursion on the binary tree. -/
theorem treeRecursionMap_thetaOne_eq_one (θ u v : ℝ) :
    treeRecursionMap θ 1 (u, v) =
      (((u + θ * v + θ) / (θ ^ 2 * v + θ * u + 1)) ^ 2,
       ((θ * u + v + θ ^ 2) / (θ ^ 2 * v + θ * u + 1)) ^ 2) := by
  simp only [treeRecursionMap_def, Prod.mk.injEq]
  constructor <;> · rw [div_pow]; congr 1 <;> ring

end

end RecursionEquations

end Papers.arxiv_2307_02235
