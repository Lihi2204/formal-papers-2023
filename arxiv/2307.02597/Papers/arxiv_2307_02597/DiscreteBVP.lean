module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Serry, Sean D. Peterson, Jun
   Liu, "Euler-Bernoulli beams with contact forces: existence, uniqueness, and numerical
   solutions", arXiv:2307.02597, https://arxiv.org/abs/2307.02597v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2307_02597.ContinuousBVP
public import Papers.arxiv_2307_02597.DiscreteSpectrum

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Finite-Difference Discretization, Schauder Existence-Uniqueness, and AVE Fixed-Point Iterations

This module formalizes the fourth-order finite-difference discretization of the nonlinear
Euler-Bernoulli beam boundary value problem on $[a, b]$, proves existence and uniqueness of the
discrete solution via Schauder's fixed-point theorem on an order-interval box together with inverse
positive definiteness and monotonicity, and establishes the absolute-value-equation (AVE)
reformulation and globally convergent Banach fixed-point iterations for the piecewise linear
unilateral contact force under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_02597.beamBoundaryVec`,
  `Papers.arxiv_2307_02597.beamBoundaryVec_apply_of_four_le`,
  `Papers.arxiv_2307_02597.toEuclideanLin_beamMatrix_apply_of_two_le`,
  `Papers.arxiv_2307_02597.beamMatrix_nodalVec_sub_beamBoundaryVec_zero`,
  `Papers.arxiv_2307_02597.beamMatrix_nodalVec_sub_beamBoundaryVec_interior`,
  `Papers.arxiv_2307_02597.beamMatrix_nodalVec_sub_beamBoundaryVec_last`: boundary load vector
  $\bar{\mathcal{B}} \in \mathbb{R}^N$, its five-branch piecewise characterization for $N \ge 4$,
  and exact boundary and interior five-point finite-difference stencil expansions for $N \ge 2$.
* `Papers.arxiv_2307_02597.constBoundVec`, `Papers.arxiv_2307_02597.shiftedForceVec`,
  `Papers.arxiv_2307_02597.nodalForceVec`, `Papers.arxiv_2307_02597.IsDiscreteBVPSol`,
  `Papers.arxiv_2307_02597.discreteFixedPointOp`,
  `Papers.arxiv_2307_02597.discreteSchauderBox`,
  `Papers.arxiv_2307_02597.existsUnique_isDiscreteBVPSol`,
  `Papers.arxiv_2307_02597.existsUnique_isFixedPt_discreteFixedPointOp`: discrete beam equation
  $\mathcal{A}\mathcal{W} = \bar{\mathcal{B}} + h^4(\mathcal{M} + \mathcal{F}_M(\mathcal{W}))$,
  equivalent fixed-point operator $\mathcal{R}$, invariant compact convex order interval
  $\mathcal{D}$, and existence and uniqueness of the discrete solution.
* `Papers.arxiv_2307_02597.contactNodalVec`, `Papers.arxiv_2307_02597.IsAVESol`,
  `Papers.arxiv_2307_02597.IsSubstitutedAVESol`,
  `Papers.arxiv_2307_02597.isAVESol_iff_isDiscreteBVPSol`,
  `Papers.arxiv_2307_02597.isSubstitutedAVESol_sub_iff_isAVESol`,
  `Papers.arxiv_2307_02597.aveIterOp`, `Papers.arxiv_2307_02597.contractingWith_aveIterOp`,
  `Papers.arxiv_2307_02597.aveUniqueSol`, `Papers.arxiv_2307_02597.existsUnique_isAVESol`,
  `Papers.arxiv_2307_02597.tendsto_aveIter_and_norm_sub_le`: piecewise linear contact absolute
  value equation, contraction property of $\mathcal{T}$ with mesh-independent factor
  $\mathcal{C} = (b - a)^4 K / ((b - a)^4 K + 32) < 1$, and global convergence with a priori
  geometric error bound for the fixed-point iterates.

## Source correspondence

`Main.tex` (`arXiv:2307.02597v1`):
* Section 5: boundary vector $\bar{\mathcal{B}}$ and finite
  difference stencils, discrete matrix-vector equation `\label{eq:DiscreteEquation}`, inverse
  formulation `\label{eq:DiscreteEquationGeneral}`, fixed-point operator `\label{eq:R}`, and
  existence-uniqueness theorem `\label{thm:ExistenceUniquenessDiscrete}`.
* Section 6: initial absolute value equation `\label{eq:AVEInitial}`,
  substituted absolute value equation `\label{eq:AVE}`, fixed-point operator
  `\label{eq:ContractionMapping}`, contractivity lemma `\label{lem:Contractive}`, and global
  iterative convergence theorem `\label{thm:FixedPointIterations}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2307_02597

/-! ### 1. Boundary Vector and Finite-Difference Stencil Row Expansions -/

/-- Boundary load vector $\bar{\mathcal{B}} \in \mathbb{R}^N$ incorporating the displacement and
second-derivative boundary conditions $w(a) = \alpha_1$, $w(b) = \alpha_2$, $w''(a) = \beta_1$,
$w''(b) = \beta_2$ into the fourth-order finite-difference scheme. -/
noncomputable def beamBoundaryVec (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    (if i.1 = 0 then 2 * α₁ - β₁ * meshStep a b N ^ 2 -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ else 0) +
    (if i.1 = 1 then -α₁ else 0) +
    (if i.1 + 2 = N then -α₂ else 0) +
    (if i.1 + 1 = N then 2 * α₂ - β₂ * meshStep a b N ^ 2 -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ else 0)

/-- Definitional formula for `beamBoundaryVec`. -/
theorem beamBoundaryVec_def (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    beamBoundaryVec a b α₁ α₂ β₁ β₂ f N =
      WithLp.toLp 2 fun i : Fin N ↦
        (if i.1 = 0 then 2 * α₁ - β₁ * meshStep a b N ^ 2 -
            (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ else 0) +
        (if i.1 = 1 then -α₁ else 0) +
        (if i.1 + 2 = N then -α₂ else 0) +
        (if i.1 + 1 = N then 2 * α₂ - β₂ * meshStep a b N ^ 2 -
            (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ else 0) :=
  rfl

/-- Coordinate evaluation of `beamBoundaryVec`. -/
@[simp, grind =]
theorem beamBoundaryVec_apply (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) (i : Fin N) :
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      (if i.1 = 0 then 2 * α₁ - β₁ * meshStep a b N ^ 2 -
          (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ else 0) +
      (if i.1 = 1 then -α₁ else 0) +
      (if i.1 + 2 = N then -α₂ else 0) +
      (if i.1 + 1 = N then 2 * α₂ - β₂ * meshStep a b N ^ 2 -
          (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ else 0) :=
  rfl

/-- First coordinate ($i = 0$) of `beamBoundaryVec` when $4 \le N$. -/
theorem beamBoundaryVec_apply_zero (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 4 ≤ N)
    {i : Fin N} (hi : i.1 = 0) :
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      2 * α₁ - β₁ * meshStep a b N ^ 2 -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ := by
  rw [beamBoundaryVec_apply]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Second coordinate ($i = 1$) of `beamBoundaryVec` when $4 \le N$. -/
theorem beamBoundaryVec_apply_one (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 4 ≤ N)
    {i : Fin N} (hi : i.1 = 1) :
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i = -α₁ := by
  rw [beamBoundaryVec_apply]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Strict interior coordinates ($2 \le i$ and $i + 2 < N$) of `beamBoundaryVec` vanish. -/
theorem beamBoundaryVec_apply_interior (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) {N : ℕ}
    {i : Fin N} (hi_low : 2 ≤ i.1) (hi_high : i.1 + 2 < N) :
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i = 0 := by
  rw [beamBoundaryVec_apply]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Penultimate coordinate ($i + 2 = N$) of `beamBoundaryVec` when $4 \le N$. -/
theorem beamBoundaryVec_apply_pred_last (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) {N : ℕ}
    (hN : 4 ≤ N) {i : Fin N} (hi : i.1 + 2 = N) :
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i = -α₂ := by
  rw [beamBoundaryVec_apply]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Last coordinate ($i + 1 = N$) of `beamBoundaryVec` when $4 \le N$. -/
theorem beamBoundaryVec_apply_last (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) {N : ℕ} (hN : 4 ≤ N)
    {i : Fin N} (hi : i.1 + 1 = N) :
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      2 * α₂ - β₂ * meshStep a b N ^ 2 -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ := by
  rw [beamBoundaryVec_apply]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- Five-branch piecewise characterization of `beamBoundaryVec` when $4 \le N$. -/
theorem beamBoundaryVec_apply_of_four_le (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) {N : ℕ}
    (hN : 4 ≤ N) (i : Fin N) :
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      if i.1 = 0 then
        -β₁ * meshStep a b N ^ 2 + 2 * α₁ -
          (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁
      else if i.1 = 1 then -α₁
      else if i.1 + 2 < N then 0
      else if i.1 + 2 = N then -α₂
      else -β₂ * meshStep a b N ^ 2 + 2 * α₂ -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ := by
  have hi_lt : i.1 < N := i.isLt
  split_ifs with h0 h1 hmid hpred
  · rw [beamBoundaryVec_apply_zero a b α₁ α₂ β₁ β₂ f hN h0]; ring
  · exact beamBoundaryVec_apply_one a b α₁ α₂ β₁ β₂ f hN h1
  · exact beamBoundaryVec_apply_interior a b α₁ α₂ β₁ β₂ f (by omega) hmid
  · exact beamBoundaryVec_apply_pred_last a b α₁ α₂ β₁ β₂ f hN hpred
  · rw [beamBoundaryVec_apply_last a b α₁ α₂ β₁ β₂ f hN (by omega)]; ring

/-- Exact pentadiagonal coordinate expansion of `Matrix.toEuclideanLin (beamMatrix N) W` for any
vector $W \in \mathbb{R}^N$ when $2 \le N$. -/
theorem toEuclideanLin_beamMatrix_apply_of_two_le {N : ℕ} (hN : 2 ≤ N)
    (W : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (Matrix.toEuclideanLin (beamMatrix N) W).ofLp i =
      (if hi2 : 2 ≤ i.1 then W.ofLp ⟨i.1 - 2, by omega⟩ else 0) -
        4 * (if hi1 : 1 ≤ i.1 then W.ofLp ⟨i.1 - 1, by omega⟩ else 0) +
        (if i.1 = 0 ∨ i.1 + 1 = N then 5 else 6) * W.ofLp i -
        4 * (if hiN1 : i.1 + 1 < N then W.ofLp ⟨i.1 + 1, hiN1⟩ else 0) +
        (if hiN2 : i.1 + 2 < N then W.ofLp ⟨i.1 + 2, hiN2⟩ else 0) := by
  change (∑ j : Fin N, beamMatrix N i j * W.ofLp j) = _
  have hi_lt : i.1 < N := i.isLt
  have hterm : ∀ j : Fin N, beamMatrix N i j * W.ofLp j =
      (if j.1 + 2 = i.1 then W.ofLp j else 0) +
      (if j.1 + 1 = i.1 then -4 * W.ofLp j else 0) +
      (if j = i then (if i.1 = 0 ∨ i.1 + 1 = N then 5 else 6) * W.ofLp j else 0) +
      (if i.1 + 1 = j.1 then -4 * W.ofLp j else 0) +
      (if i.1 + 2 = j.1 then W.ofLp j else 0) := fun j ↦ by
    have hj_lt : j.1 < N := j.isLt
    by_cases h1 : j.1 + 2 = i.1
    · rw [beamMatrix_apply_offDiag_two (Or.inr h1)]
      simp only [Fin.ext_iff]; split_ifs <;> first | (exfalso; omega) | ring1
    · by_cases h2 : j.1 + 1 = i.1
      · rw [beamMatrix_apply_offDiag_one (Or.inr h2)]
        simp only [Fin.ext_iff]; split_ifs <;> first | (exfalso; omega) | ring1
      · by_cases h3 : j.1 = i.1
        · have hji : i = j := Fin.ext h3.symm
          subst hji
          by_cases hb : i.1 = 0 ∨ i.1 + 1 = N
          · rcases hb with h0 | hN1
            · rw [beamMatrix_apply_diag_zero hN h0]
              split_ifs <;> first | (exfalso; omega) | ring1
            · rw [beamMatrix_apply_diag_last hN hN1]
              split_ifs <;> first | (exfalso; omega) | ring1
          · push Not at hb
            rw [beamMatrix_apply_diag_interior hb.1 hb.2]
            split_ifs <;> first | (exfalso; omega) | ring1
        · by_cases h4 : i.1 + 1 = j.1
          · rw [beamMatrix_apply_offDiag_one (Or.inl h4)]
            simp only [Fin.ext_iff]; split_ifs <;> first | (exfalso; omega) | ring1
          · by_cases h5 : i.1 + 2 = j.1
            · rw [beamMatrix_apply_offDiag_two (Or.inl h5)]
              simp [Fin.ext_iff, h1, h2, h3, h4, h5]
            · rw [beamMatrix_apply_eq_zero_of_dist_gt_two (by omega)]
              simp [Fin.ext_iff, h1, h2, h3, h4, h5]
  have hs1 : (∑ j : Fin N, if j.1 + 2 = i.1 then W.ofLp j else 0) =
      if hi2 : 2 ≤ i.1 then W.ofLp ⟨i.1 - 2, by omega⟩ else 0 := by
    split_ifs with hi2
    · let j0 : Fin N := ⟨i.1 - 2, by omega⟩
      have hp : ∀ j : Fin N, (if j.1 + 2 = i.1 then W.ofLp j else 0) =
          if j = j0 then W.ofLp j0 else 0 := fun j ↦ by
        by_cases hj : j = j0
        · subst hj; simp [show j0.1 + 2 = i.1 by dsimp [j0]; omega]
        · simp [hj, show j.1 + 2 ≠ i.1 by intro h; apply hj; ext; dsimp [j0]; omega]
      simp_rw [hp]; simp [j0]
    · simp [show ∀ j : Fin N, j.1 + 2 ≠ i.1 from fun j ↦ by omega]
  have hs2 : (∑ j : Fin N, if j.1 + 1 = i.1 then -4 * W.ofLp j else 0) =
      -4 * (if hi1 : 1 ≤ i.1 then W.ofLp ⟨i.1 - 1, by omega⟩ else 0) := by
    split_ifs with hi1
    · let j1 : Fin N := ⟨i.1 - 1, by omega⟩
      have hp : ∀ j : Fin N, (if j.1 + 1 = i.1 then -4 * W.ofLp j else 0) =
          if j = j1 then -4 * W.ofLp j1 else 0 := fun j ↦ by
        by_cases hj : j = j1
        · subst hj; simp [show j1.1 + 1 = i.1 by dsimp [j1]; omega]
        · simp [hj, show j.1 + 1 ≠ i.1 by intro h; apply hj; ext; dsimp [j1]; omega]
      simp_rw [hp]; simp [j1]
    · simp [show ∀ j : Fin N, j.1 + 1 ≠ i.1 from fun j ↦ by omega]
  have hs3 : (∑ j : Fin N,
        if j = i then (if i.1 = 0 ∨ i.1 + 1 = N then (5 : ℝ) else 6) * W.ofLp j else 0) =
      (if i.1 = 0 ∨ i.1 + 1 = N then 5 else 6) * W.ofLp i := by simp
  have hs4 : (∑ j : Fin N, if i.1 + 1 = j.1 then -4 * W.ofLp j else 0) =
      -4 * (if hiN1 : i.1 + 1 < N then W.ofLp ⟨i.1 + 1, hiN1⟩ else 0) := by
    split_ifs with hiN1
    · let j3 : Fin N := ⟨i.1 + 1, hiN1⟩
      have hp : ∀ j : Fin N, (if i.1 + 1 = j.1 then -4 * W.ofLp j else 0) =
          if j = j3 then -4 * W.ofLp j3 else 0 := fun j ↦ by
        by_cases hj : j = j3
        · subst hj; simp [j3]
        · simp [hj, show i.1 + 1 ≠ j.1 by intro h; apply hj; ext; dsimp [j3]; omega]
      simp_rw [hp]; simp [j3]
    · simp [show ∀ j : Fin N, i.1 + 1 ≠ j.1 from fun j ↦ by have := j.isLt; omega]
  have hs5 : (∑ j : Fin N, if i.1 + 2 = j.1 then W.ofLp j else 0) =
      if hiN2 : i.1 + 2 < N then W.ofLp ⟨i.1 + 2, hiN2⟩ else 0 := by
    split_ifs with hiN2
    · let j4 : Fin N := ⟨i.1 + 2, hiN2⟩
      have hp : ∀ j : Fin N, (if i.1 + 2 = j.1 then W.ofLp j else 0) =
          if j = j4 then W.ofLp j4 else 0 := fun j ↦ by
        by_cases hj : j = j4
        · subst hj; simp [j4]
        · simp [hj, show i.1 + 2 ≠ j.1 by intro h; apply hj; ext; dsimp [j4]; omega]
      simp_rw [hp]; simp [j4]
    · simp [show ∀ j : Fin N, i.1 + 2 ≠ j.1 from fun j ↦ by have := j.isLt; omega]
  simp_rw [hterm, Finset.sum_add_distrib, hs1, hs2, hs3, hs4, hs5]
  ring

/-- Left-boundary finite-difference stencil expansion ($i = 0$, $2 \le N$) for a function $w$
satisfying $w(a) = \alpha_1$ and $w(b) = \alpha_2$, valid uniformly for all $N \ge 2$ (including
$N = 2$ and $N = 3$). -/
theorem beamMatrix_nodalVec_sub_beamBoundaryVec_zero {a b α₁ α₂ β₁ β₂ : ℝ} (f : ℝ → ℝ → ℝ)
    {w : ℝ → ℝ} (hwa : w a = α₁) (hwb : w b = α₂) {N : ℕ} (hN : 2 ≤ N) {i : Fin N}
    (hi : i.1 = 0) :
    (Matrix.toEuclideanLin (beamMatrix N) (nodalVec a b N w)).ofLp i -
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      -2 * w (gridNode a b N 0) + 5 * w (gridNode a b N 1) - 4 * w (gridNode a b N 2) +
        w (gridNode a b N 3) + β₁ * meshStep a b N ^ 2 +
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ := by
  have d1 : (if hi2 : 2 ≤ i.1 then (nodalVec a b N w).ofLp ⟨i.1 - 2, by omega⟩ else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have d2 : (if hi1 : 1 ≤ i.1 then (nodalVec a b N w).ofLp ⟨i.1 - 1, by omega⟩ else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have d3 : (if i.1 = 0 ∨ i.1 + 1 = N then (5 : ℝ) else 6) = 5 := by
    split_ifs with h; · rfl
    · exact (h (Or.inl hi)).elim
  have d4 : (if hiN1 : i.1 + 1 < N then (nodalVec a b N w).ofLp ⟨i.1 + 1, hiN1⟩ else 0) =
      w (gridNode a b N 2) := by
    split_ifs with hlt1
    · rw [nodalVec_apply, interiorNode_def]; simp [hi]
    · omega
  have hw1 : (nodalVec a b N w).ofLp i = w (gridNode a b N 1) := by
    rw [nodalVec_apply, interiorNode_def, hi]
  have b0 : (if i.1 = 0 then 2 * α₁ - β₁ * meshStep a b N ^ 2 -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ else 0) =
      2 * w (gridNode a b N 0) - β₁ * meshStep a b N ^ 2 -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ := by
    simp only [hi, ↓reduceIte, gridNode_zero, hwa]
  have b1 : (if i.1 = 1 then -α₁ else (0 : ℝ)) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have bN : (if i.1 + 1 = N then 2 * α₂ - β₂ * meshStep a b N ^ 2 -
      (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have htail : (if hiN2 : i.1 + 2 < N then (nodalVec a b N w).ofLp ⟨i.1 + 2, hiN2⟩ else 0) -
      (if i.1 + 2 = N then -α₂ else 0) = w (gridNode a b N 3) := by
    split_ifs with hlt2 h2N h2N
    · omega
    · rw [sub_zero, nodalVec_apply, interiorNode_def]; simp [hi]
    · have hN3 : N + 1 = 3 := by omega
      have hb_eq : w (gridNode a b N 3) = α₂ := by
        rw [← hN3, gridNode_succ_last, hwb]
      rw [zero_sub, neg_neg, ← hb_eq]
    · omega
  rw [toEuclideanLin_beamMatrix_apply_of_two_le hN, beamBoundaryVec_apply, d1, d2, d3, d4, hw1,
    b0, b1, bN]
  linarith [htail]

/-- Interior five-point central-difference stencil expansion ($0 < i$ and $i + 1 < N$) for a
function $w$ satisfying $w(a) = \alpha_1$ and $w(b) = \alpha_2$, valid uniformly for all $N \ge 3$
(including $N = 3$). -/
theorem beamMatrix_nodalVec_sub_beamBoundaryVec_interior {a b α₁ α₂ β₁ β₂ : ℝ} (f : ℝ → ℝ → ℝ)
    {w : ℝ → ℝ} (hwa : w a = α₁) (hwb : w b = α₂) {N : ℕ} {i : Fin N}
    (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) :
    (Matrix.toEuclideanLin (beamMatrix N) (nodalVec a b N w)).ofLp i -
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      w (gridNode a b N (i.1 - 1)) - 4 * w (gridNode a b N i.1) +
        6 * w (gridNode a b N (i.1 + 1)) - 4 * w (gridNode a b N (i.1 + 2)) +
        w (gridNode a b N (i.1 + 3)) := by
  have hN : 2 ≤ N := by omega
  have d2 : (if hi1 : 1 ≤ i.1 then (nodalVec a b N w).ofLp ⟨i.1 - 1, by omega⟩ else 0) =
      w (gridNode a b N i.1) := by
    split_ifs with h1
    · rw [nodalVec_apply, interiorNode_def, show i.1 - 1 + 1 = i.1 by omega]
    · omega
  have d3 : (if i.1 = 0 ∨ i.1 + 1 = N then (5 : ℝ) else 6) = 6 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have d4 : (if hiN1 : i.1 + 1 < N then (nodalVec a b N w).ofLp ⟨i.1 + 1, hiN1⟩ else 0) =
      w (gridNode a b N (i.1 + 2)) := by
    simp only [hiN, ↓reduceDIte, nodalVec_apply, interiorNode_def]
  have hmid2 : (nodalVec a b N w).ofLp i = w (gridNode a b N (i.1 + 1)) := by
    rw [nodalVec_apply, interiorNode_def]
  have b0 : (if i.1 = 0 then 2 * α₁ - β₁ * meshStep a b N ^ 2 -
      (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have bN : (if i.1 + 1 = N then 2 * α₂ - β₂ * meshStep a b N ^ 2 -
      (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have hleft : (if hi2 : 2 ≤ i.1 then (nodalVec a b N w).ofLp ⟨i.1 - 2, by omega⟩ else 0) -
      (if i.1 = 1 then -α₁ else 0) = w (gridNode a b N (i.1 - 1)) := by
    split_ifs with h2 h1 h1
    · omega
    · rw [sub_zero, nodalVec_apply, interiorNode_def, show i.1 - 2 + 1 = i.1 - 1 by omega]
    · rw [zero_sub, neg_neg, h1, Nat.sub_self, gridNode_zero, hwa]
    · omega
  have hright : (if hiN2 : i.1 + 2 < N then (nodalVec a b N w).ofLp ⟨i.1 + 2, hiN2⟩ else 0) -
      (if i.1 + 2 = N then -α₂ else 0) = w (gridNode a b N (i.1 + 3)) := by
    split_ifs with hlt2 h2N h2N
    · omega
    · rw [sub_zero, nodalVec_apply, interiorNode_def]
    · rw [zero_sub, neg_neg, show i.1 + 3 = N + 1 by omega, gridNode_succ_last, hwb]
    · omega
  rw [toEuclideanLin_beamMatrix_apply_of_two_le hN, beamBoundaryVec_apply, d2, d3, d4, hmid2,
    b0, bN]
  linarith [hleft, hright]

/-- Right-boundary finite-difference stencil expansion ($i + 1 = N$, $2 \le N$) for a function $w$
satisfying $w(a) = \alpha_1$ and $w(b) = \alpha_2$, valid uniformly for all $N \ge 2$ (including
$N = 2$ and $N = 3$). -/
theorem beamMatrix_nodalVec_sub_beamBoundaryVec_last {a b α₁ α₂ β₁ β₂ : ℝ} (f : ℝ → ℝ → ℝ)
    {w : ℝ → ℝ} (hwa : w a = α₁) (hwb : w b = α₂) {N : ℕ} (hN : 2 ≤ N) {i : Fin N}
    (hi : i.1 + 1 = N) :
    (Matrix.toEuclideanLin (beamMatrix N) (nodalVec a b N w)).ofLp i -
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      w (gridNode a b N (N - 2)) - 4 * w (gridNode a b N (N - 1)) +
        5 * w (gridNode a b N N) - 2 * w (gridNode a b N (N + 1)) + β₂ * meshStep a b N ^ 2 +
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ := by
  have d2 : (if hi1 : 1 ≤ i.1 then (nodalVec a b N w).ofLp ⟨i.1 - 1, by omega⟩ else 0) =
      w (gridNode a b N (N - 1)) := by
    split_ifs with h1
    · rw [nodalVec_apply, interiorNode_def, show i.1 - 1 + 1 = N - 1 by omega]
    · omega
  have d3 : (if i.1 = 0 ∨ i.1 + 1 = N then (5 : ℝ) else 6) = 5 := by
    split_ifs with h; · rfl
    · exact (h (Or.inr hi)).elim
  have d4 : (if hiN1 : i.1 + 1 < N then (nodalVec a b N w).ofLp ⟨i.1 + 1, hiN1⟩ else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have d5 : (if hiN2 : i.1 + 2 < N then (nodalVec a b N w).ofLp ⟨i.1 + 2, hiN2⟩ else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have hmid2 : (nodalVec a b N w).ofLp i = w (gridNode a b N N) := by
    rw [nodalVec_apply, interiorNode_def, hi]
  have b0 : (if i.1 = 0 then 2 * α₁ - β₁ * meshStep a b N ^ 2 -
      (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N 0) α₁ else 0) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have b2 : (if i.1 + 2 = N then -α₂ else (0 : ℝ)) = 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have bN : (if i.1 + 1 = N then 2 * α₂ - β₂ * meshStep a b N ^ 2 -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ else 0) =
      2 * w (gridNode a b N (N + 1)) - β₂ * meshStep a b N ^ 2 -
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f (gridNode a b N (N + 1)) α₂ := by
    simp only [hi, ↓reduceIte, gridNode_succ_last, hwb]
  have hleft : (if hi2 : 2 ≤ i.1 then (nodalVec a b N w).ofLp ⟨i.1 - 2, by omega⟩ else 0) -
      (if i.1 = 1 then -α₁ else 0) = w (gridNode a b N (N - 2)) := by
    split_ifs with h2 h1 h1
    · omega
    · rw [sub_zero, nodalVec_apply, interiorNode_def, show i.1 - 2 + 1 = N - 2 by omega]
    · have hN2 : N = 2 := by omega
      rw [zero_sub, neg_neg, hN2, Nat.sub_self, gridNode_zero, hwa]
    · omega
  rw [toEuclideanLin_beamMatrix_apply_of_two_le hN, beamBoundaryVec_apply, d2, d3, d4, d5, hmid2,
    b0, b2, bN]
  linarith [hleft]

/-- Step-offset form of the left-boundary stencil expansion ($i = 0$, $2 \le N$) centered at the
left endpoint $a$. -/
theorem beamMatrix_nodalVec_sub_beamBoundaryVec_zero_eq_step {a b α₁ α₂ β₁ β₂ : ℝ} (f : ℝ → ℝ → ℝ)
    {w : ℝ → ℝ} (hwa : w a = α₁) (hwb : w b = α₂) {N : ℕ} (hN : 2 ≤ N) {i : Fin N}
    (hi : i.1 = 0) :
    (Matrix.toEuclideanLin (beamMatrix N) (nodalVec a b N w)).ofLp i -
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      -2 * w a + 5 * w (a + meshStep a b N) - 4 * w (a + 2 * meshStep a b N) +
        w (a + 3 * meshStep a b N) + β₁ * meshStep a b N ^ 2 +
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f a α₁ := by
  rw [beamMatrix_nodalVec_sub_beamBoundaryVec_zero f hwa hwb hN hi, gridNode_zero]
  have h1 : gridNode a b N 1 = a + meshStep a b N := by rw [gridNode_def]; norm_num
  have h2 : gridNode a b N 2 = a + 2 * meshStep a b N := by rw [gridNode_def]; norm_num
  have h3 : gridNode a b N 3 = a + 3 * meshStep a b N := by rw [gridNode_def]; norm_num
  rw [h1, h2, h3]

/-- Step-offset form of the interior five-point stencil expansion ($0 < i$ and $i + 1 < N$)
centered at $x = \mathrm{interiorNode}\ a\ b\ N\ i$. -/
theorem beamMatrix_nodalVec_sub_beamBoundaryVec_interior_eq_step {a b α₁ α₂ β₁ β₂ : ℝ}
    (f : ℝ → ℝ → ℝ) {w : ℝ → ℝ} (hwa : w a = α₁) (hwb : w b = α₂) {N : ℕ} {i : Fin N}
    (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) :
    (Matrix.toEuclideanLin (beamMatrix N) (nodalVec a b N w)).ofLp i -
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      w (interiorNode a b N i - 2 * meshStep a b N) -
        4 * w (interiorNode a b N i - meshStep a b N) +
        6 * w (interiorNode a b N i) -
        4 * w (interiorNode a b N i + meshStep a b N) +
        w (interiorNode a b N i + 2 * meshStep a b N) := by
  rw [beamMatrix_nodalVec_sub_beamBoundaryVec_interior f hwa hwb hi0 hiN]
  have hm2 : gridNode a b N (i.1 - 1) = interiorNode a b N i - 2 * meshStep a b N := by
    rw [interiorNode_def, gridNode_def, gridNode_def, Nat.cast_sub hi0]; push_cast; ring
  have hm1 : gridNode a b N i.1 = interiorNode a b N i - meshStep a b N := by
    rw [interiorNode_def, gridNode_succ]; ring
  have hp1 : gridNode a b N (i.1 + 2) = interiorNode a b N i + meshStep a b N := by
    rw [interiorNode_def, show i.1 + 2 = (i.1 + 1) + 1 by omega, gridNode_succ]
  have hp2 : gridNode a b N (i.1 + 3) = interiorNode a b N i + 2 * meshStep a b N := by
    rw [interiorNode_def, show i.1 + 3 = (i.1 + 1) + 2 by omega, gridNode_add]; push_cast; rfl
  rw [hm2, hm1, ← interiorNode_def, hp1, hp2]

/-- Step-offset form of the right-boundary stencil expansion ($i + 1 = N$, $2 \le N$) centered at
the right endpoint $b$. -/
theorem beamMatrix_nodalVec_sub_beamBoundaryVec_last_eq_step {a b α₁ α₂ β₁ β₂ : ℝ} (f : ℝ → ℝ → ℝ)
    {w : ℝ → ℝ} (hwa : w a = α₁) (hwb : w b = α₂) {N : ℕ} (hN : 2 ≤ N) {i : Fin N}
    (hi : i.1 + 1 = N) :
    (Matrix.toEuclideanLin (beamMatrix N) (nodalVec a b N w)).ofLp i -
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N).ofLp i =
      w (b - 3 * meshStep a b N) - 4 * w (b - 2 * meshStep a b N) +
        5 * w (b - meshStep a b N) - 2 * w b + β₂ * meshStep a b N ^ 2 +
        (1 / 12 : ℝ) * meshStep a b N ^ 4 * f b α₂ := by
  rw [beamMatrix_nodalVec_sub_beamBoundaryVec_last f hwa hwb hN hi, gridNode_succ_last]
  have hba := mul_meshStep_eq_sub a b N
  have hN0 : gridNode a b N N = b - meshStep a b N := by rw [gridNode_def]; linarith
  have hN1 : gridNode a b N (N - 1) = b - 2 * meshStep a b N := by
    rw [gridNode_def, Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; linarith
  have hN2 : gridNode a b N (N - 2) = b - 3 * meshStep a b N := by
    rw [gridNode_def, Nat.cast_sub hN]; push_cast; linarith
  rw [hN2, hN1, hN0]

/-! ### 2. Discrete Beam BVP, Order-Interval Box, and Existence-Uniqueness -/

private lemma toEuclideanLin_beamMatrix_inv_cancel {N : ℕ} (X : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (beamMatrix N) (Matrix.toEuclideanLin (beamMatrix N)⁻¹ X) = X := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, beamMatrix_mul_inv, Matrix.toLpLin_one,
    LinearMap.id_apply]

private lemma toEuclideanLin_inv_beamMatrix_cancel {N : ℕ} (X : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (beamMatrix N)⁻¹ (Matrix.toEuclideanLin (beamMatrix N) X) = X := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, beamMatrix_inv_mul, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Constant vector $\mathcal{M} = (M, \dots, M)^{\mathsf{T}} \in \mathbb{R}^N$ associated with an
upper bound $M$ on the nonlinearity $f$. -/
def constBoundVec (M : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun _ ↦ M

/-- Definitional formula for `constBoundVec`. -/
theorem constBoundVec_def (M : ℝ) (N : ℕ) :
    constBoundVec M N = WithLp.toLp 2 fun _ ↦ M :=
  rfl

/-- Coordinate evaluation of `constBoundVec`. -/
@[simp, grind =]
theorem constBoundVec_apply (M : ℝ) (N : ℕ) (i : Fin N) :
    (constBoundVec M N).ofLp i = M :=
  rfl

/-- Shifted nodal force vector $\mathcal{F}_M(Y) \in \mathbb{R}^N$ with entries
$[\mathcal{F}_M(Y)]_i = f(x_i, Y_i) - M$. -/
noncomputable def shiftedForceVec (a b M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (Y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ shiftedForce M f (interiorNode a b N i) (Y.ofLp i)

/-- Definitional formula for `shiftedForceVec`. -/
theorem shiftedForceVec_def (a b M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (Y : EuclideanSpace ℝ (Fin N)) :
    shiftedForceVec a b M f N Y =
      WithLp.toLp 2 fun i ↦ shiftedForce M f (interiorNode a b N i) (Y.ofLp i) :=
  rfl

/-- Coordinate evaluation of `shiftedForceVec`. -/
@[simp, grind =]
theorem shiftedForceVec_apply (a b M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (Y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (shiftedForceVec a b M f N Y).ofLp i = shiftedForce M f (interiorNode a b N i) (Y.ofLp i) :=
  rfl

/-- Nodal force vector $(f(x_1, Y_1), \dots, f(x_N, Y_N))^{\mathsf{T}} \in \mathbb{R}^N$. -/
noncomputable def nodalForceVec (a b : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (Y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ f (interiorNode a b N i) (Y.ofLp i)

/-- Definitional formula for `nodalForceVec`. -/
theorem nodalForceVec_def (a b : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) (Y : EuclideanSpace ℝ (Fin N)) :
    nodalForceVec a b f N Y = WithLp.toLp 2 fun i ↦ f (interiorNode a b N i) (Y.ofLp i) :=
  rfl

/-- Coordinate evaluation of `nodalForceVec`. -/
@[simp, grind =]
theorem nodalForceVec_apply (a b : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (Y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (nodalForceVec a b f N Y).ofLp i = f (interiorNode a b N i) (Y.ofLp i) :=
  rfl

/-- Additive cancellation $\mathcal{M} + \mathcal{F}_M(Y) = \mathcal{F}(Y)$ for every $M \in
\mathbb{R}$. -/
@[simp]
theorem constBoundVec_add_shiftedForceVec (a b M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (Y : EuclideanSpace ℝ (Fin N)) :
    constBoundVec M N + shiftedForceVec a b M f N Y = nodalForceVec a b f N Y := by
  ext i; simp

/-- Solution predicate for the finite-difference Euler-Bernoulli beam system
$\mathcal{A}\mathcal{W} = \bar{\mathcal{B}} + h^4 \mathcal{F}(\mathcal{W})$. -/
def IsDiscreteBVPSol (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) : Prop :=
  Matrix.toEuclideanLin (beamMatrix N) W =
    beamBoundaryVec a b α₁ α₂ β₁ β₂ f N + meshStep a b N ^ 4 • nodalForceVec a b f N W

/-- Definitional formula for `IsDiscreteBVPSol`. -/
theorem isDiscreteBVPSol_def (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) :
    IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ f N W =
      (Matrix.toEuclideanLin (beamMatrix N) W =
        beamBoundaryVec a b α₁ α₂ β₁ β₂ f N + meshStep a b N ^ 4 • nodalForceVec a b f N W) :=
  rfl

/-- Unfolding equivalence for `IsDiscreteBVPSol`. -/
@[simp, grind =]
theorem isDiscreteBVPSol_iff (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) :
    IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ f N W ↔
      Matrix.toEuclideanLin (beamMatrix N) W =
        beamBoundaryVec a b α₁ α₂ β₁ β₂ f N + meshStep a b N ^ 4 • nodalForceVec a b f N W :=
  Iff.rfl

/-- Discrete fixed-point operator
$\mathcal{R}(\mathcal{V}) = \mathcal{A}^{-1}\bar{\mathcal{B}} +
\mathcal{A}^{-1} h^4 (\mathcal{M} + \mathcal{F}_M(\mathcal{V}))$ on $\mathbb{R}^N$. -/
noncomputable def discreteFixedPointOp (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (V : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (beamMatrix N)⁻¹ (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N) +
    Matrix.toEuclideanLin (beamMatrix N)⁻¹
      (meshStep a b N ^ 4 • (constBoundVec M N + shiftedForceVec a b M f N V))

/-- Definitional formula for `discreteFixedPointOp`. -/
theorem discreteFixedPointOp_def (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N = fun V ↦
      Matrix.toEuclideanLin (beamMatrix N)⁻¹ (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N) +
        Matrix.toEuclideanLin (beamMatrix N)⁻¹
          (meshStep a b N ^ 4 • (constBoundVec M N + shiftedForceVec a b M f N V)) :=
  rfl

/-- Pointwise evaluation formula for `discreteFixedPointOp`. -/
theorem discreteFixedPointOp_apply (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (V : EuclideanSpace ℝ (Fin N)) :
    discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N V =
      Matrix.toEuclideanLin (beamMatrix N)⁻¹ (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N) +
        Matrix.toEuclideanLin (beamMatrix N)⁻¹
          (meshStep a b N ^ 4 • (constBoundVec M N + shiftedForceVec a b M f N V)) :=
  rfl

/-- Unshifted representation of `discreteFixedPointOp` showing independence of the shift $M$. -/
theorem discreteFixedPointOp_eq_nodalForceVec (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (V : EuclideanSpace ℝ (Fin N)) :
    discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N V =
      Matrix.toEuclideanLin (beamMatrix N)⁻¹
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N + meshStep a b N ^ 4 • nodalForceVec a b f N V) := by
  rw [discreteFixedPointOp_apply, constBoundVec_add_shiftedForceVec, ← map_add]

/-- Equivalence between `IsDiscreteBVPSol` and the shifted matrix-vector equation
$\mathcal{A}\mathcal{W} = \bar{\mathcal{B}} + h^4(\mathcal{M} + \mathcal{F}_M(\mathcal{W}))$ for
any $M \in \mathbb{R}$. -/
theorem isDiscreteBVPSol_iff_shifted (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) :
    IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ f N W ↔
      Matrix.toEuclideanLin (beamMatrix N) W =
        beamBoundaryVec a b α₁ α₂ β₁ β₂ f N +
          meshStep a b N ^ 4 • (constBoundVec M N + shiftedForceVec a b M f N W) := by
  rw [isDiscreteBVPSol_iff, constBoundVec_add_shiftedForceVec]

/-- Equivalence between `IsDiscreteBVPSol` and the fixed-point condition
$\mathcal{R}(\mathcal{W}) = \mathcal{W}$ for any $M \in \mathbb{R}$. -/
theorem isDiscreteBVPSol_iff_isFixedPt_discreteFixedPointOp (a b α₁ α₂ β₁ β₂ M : ℝ)
    (f : ℝ → ℝ → ℝ) (N : ℕ) (W : EuclideanSpace ℝ (Fin N)) :
    IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ f N W ↔
      Function.IsFixedPt (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N) W := by
  rw [isDiscreteBVPSol_iff, Function.IsFixedPt, discreteFixedPointOp_eq_nodalForceVec]
  constructor
  · intro h
    rw [← h, toEuclideanLin_inv_beamMatrix_cancel]
  · intro h
    simpa only [toEuclideanLin_beamMatrix_inv_cancel] using
      (congrArg (Matrix.toEuclideanLin (beamMatrix N)) h).symm

/-- Continuity of `shiftedForceVec` on $\mathbb{R}^N$ when $a \le b$ and $f$ is continuous on
$[a, b] \times \mathbb{R}$. -/
theorem continuous_shiftedForceVec {a b : ℝ} (M : ℝ) {f : ℝ → ℝ → ℝ} (N : ℕ) (hab : a ≤ b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    Continuous (shiftedForceVec a b M f N) := by
  have hsf := continuousOn_uncurry_shiftedForce M hf_cont
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuousOn_univ.mp ?_)
  have hc : Continuous fun Y : EuclideanSpace ℝ (Fin N) ↦ (interiorNode a b N i, Y.ofLp i) :=
    continuous_const.prodMk ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  exact hsf.comp hc.continuousOn fun _ _ ↦ ⟨interiorNode_mem_Icc hab i, mem_univ _⟩

/-- Continuity of `discreteFixedPointOp` on $\mathbb{R}^N$ when $a \le b$ and $f$ is continuous on
$[a, b] \times \mathbb{R}$. -/
theorem continuous_discreteFixedPointOp {a b : ℝ} (α₁ α₂ β₁ β₂ M : ℝ) {f : ℝ → ℝ → ℝ} (N : ℕ)
    (hab : a ≤ b) (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    Continuous (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N) := by
  rw [discreteFixedPointOp_def]
  have hlin : Continuous (Matrix.toEuclideanLin (beamMatrix N)⁻¹) :=
    (Matrix.toEuclideanLin (beamMatrix N)⁻¹).continuous_of_finiteDimensional
  have harg : Continuous fun V : EuclideanSpace ℝ (Fin N) ↦
      meshStep a b N ^ 4 • (constBoundVec M N + shiftedForceVec a b M f N V) :=
    ((continuous_const.add (continuous_shiftedForceVec M N hab hf_cont)).const_smul
      (meshStep a b N ^ 4))
  exact continuous_const.add (hlin.comp harg)

/-- Upper vertex $\mathcal{U}_M = \mathcal{A}^{-1}(\bar{\mathcal{B}} + h^4 \mathcal{M})$ of the
discrete Schauder order interval. -/
noncomputable def discreteUpperBound (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (beamMatrix N)⁻¹
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N + meshStep a b N ^ 4 • constBoundVec M N)

/-- Definitional formula for `discreteUpperBound`. -/
theorem discreteUpperBound_def (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    discreteUpperBound a b α₁ α₂ β₁ β₂ M f N =
      Matrix.toEuclideanLin (beamMatrix N)⁻¹
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N + meshStep a b N ^ 4 • constBoundVec M N) :=
  rfl

/-- Compact convex order-interval box
$\mathcal{D} = \{X \in \mathbb{R}^N : \mathcal{R}(\mathcal{U}_M) \le X \le \mathcal{U}_M\}$
used in the Schauder existence proof for the discrete beam BVP. -/
def discreteSchauderBox (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {X | (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N
          (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N)).ofLp ≤ X.ofLp ∧
        X.ofLp ≤ (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N).ofLp}

/-- Definitional formula for `discreteSchauderBox`. -/
theorem discreteSchauderBox_def (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N =
      {X | (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N
              (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N)).ofLp ≤ X.ofLp ∧
            X.ofLp ≤ (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N).ofLp} :=
  rfl

/-- Membership characterization for `discreteSchauderBox`. -/
@[simp, grind =]
theorem mem_discreteSchauderBox (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) :
    X ∈ discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N ↔
      (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N
          (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N)).ofLp ≤ X.ofLp ∧
        X.ofLp ≤ (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N).ofLp :=
  Iff.rfl

private lemma discreteSchauderBox_eq_image_Icc (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N =
      WithLp.toLp 2 '' Icc
        (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N
          (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N)).ofLp
        (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N).ofLp := by
  ext X
  constructor
  · exact fun hX ↦ ⟨X.ofLp, hX, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact hv

/-- Compactness of `discreteSchauderBox`. -/
theorem isCompact_discreteSchauderBox (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    IsCompact (discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N) := by
  rw [discreteSchauderBox_eq_image_Icc]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

/-- Convexity of `discreteSchauderBox`. -/
theorem convex_discreteSchauderBox (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (N : ℕ) :
    Convex ℝ (discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N) :=
  fun _ hX _ hY _ _ hp hq hpq ↦ convex_Icc _ _ hX hY hp hq hpq

private lemma discreteFixedPointOp_le_discreteUpperBound {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ}
    {N : ℕ} (hab : a ≤ b) (hf_bdd : ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (V : EuclideanSpace ℝ (Fin N)) :
    (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N V).ofLp ≤
      (discreteUpperBound a b α₁ α₂ β₁ β₂ M f N).ofLp := by
  have hh4 : 0 ≤ meshStep a b N ^ 4 := pow_nonneg (meshStep_nonneg hab N) 4
  have hle : (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N +
      meshStep a b N ^ 4 • (constBoundVec M N + shiftedForceVec a b M f N V)).ofLp ≤
      (beamBoundaryVec a b α₁ α₂ β₁ β₂ f N + meshStep a b N ^ 4 • constBoundVec M N).ofLp := by
    intro i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      constBoundVec_apply, shiftedForceVec_apply]
    have hsf : shiftedForce M f (interiorNode a b N i) (V.ofLp i) ≤ 0 :=
      shiftedForce_nonpos hf_bdd (interiorNode_mem_Icc hab i) (V.ofLp i)
    linarith [mul_nonpos_of_nonneg_of_nonpos hh4 hsf]
  rw [discreteFixedPointOp_apply, ← map_add, discreteUpperBound_def]
  exact mulVec_beamMatrix_inv_mono hle

/-- Nonemptiness of `discreteSchauderBox` when $a \le b$ and $f \le M$ on
$[a, b] \times \mathbb{R}$. -/
theorem discreteSchauderBox_nonempty {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ} {N : ℕ}
    (hab : a ≤ b) (hf_bdd : ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M) :
    (discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N).Nonempty :=
  ⟨discreteUpperBound a b α₁ α₂ β₁ β₂ M f N,
    discreteFixedPointOp_le_discreteUpperBound hab hf_bdd _, le_rfl⟩

/-- Self-map invariance $\mathcal{R}(\mathcal{D}) \subseteq \mathcal{D}$ when $a \le b$, $f \le M$
on $[a, b] \times \mathbb{R}$, and $f(x, \cdot)$ is antitone for every $x \in [a, b]$. -/
theorem mapsTo_discreteFixedPointOp_discreteSchauderBox {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ}
    {N : ℕ} (hab : a ≤ b) (hf_bdd : ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) :
    MapsTo (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N)
      (discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N)
      (discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N) := by
  intro X hX
  refine ⟨?_, discreteFixedPointOp_le_discreteUpperBound hab hf_bdd X⟩
  let U := discreteUpperBound a b α₁ α₂ β₁ β₂ M f N
  have hh4 : 0 ≤ meshStep a b N ^ 4 := pow_nonneg (meshStep_nonneg hab N) 4
  have hle : (meshStep a b N ^ 4 • (constBoundVec M N + shiftedForceVec a b M f N U)).ofLp ≤
      (meshStep a b N ^ 4 • (constBoundVec M N + shiftedForceVec a b M f N X)).ofLp := fun i ↦ by
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      constBoundVec_apply, shiftedForceVec_apply]
    have hanti := antitone_shiftedForce M (hf_anti _ (interiorNode_mem_Icc hab i)) (hX.2 i)
    exact mul_le_mul_of_nonneg_left (add_le_add_right hanti M) hh4
  have hmono := mulVec_beamMatrix_inv_mono hle
  intro i
  exact add_le_add_right (hmono i) _

/-- Existence of a solution to the discrete Euler-Bernoulli beam BVP via Schauder's fixed-point
theorem on `discreteSchauderBox`. -/
theorem exists_isDiscreteBVPSol {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} (N : ℕ)
    (hab : a ≤ b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) :
    ∃ W : EuclideanSpace ℝ (Fin N), IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ f N W := by
  obtain ⟨M, hM⟩ := hf_bdd
  let D := discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N
  let R := discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N
  have hmaps : MapsTo R D D := mapsTo_discreteFixedPointOp_discreteSchauderBox hab hM hf_anti
  let RD : C(D, D) :=
    ⟨hmaps.restrict R D D,
      (continuous_discreteFixedPointOp α₁ α₂ β₁ β₂ M N hab hf_cont).restrict hmaps⟩
  obtain ⟨⟨W, _⟩, hfix⟩ := TauCeti.schauderFixedPoint_compactConvex
    (isCompact_discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N)
    (convex_discreteSchauderBox a b α₁ α₂ β₁ β₂ M f N)
    (discreteSchauderBox_nonempty hab hM) RD
  exact ⟨W, (isDiscreteBVPSol_iff_isFixedPt_discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N W).mpr
    (congrArg Subtype.val hfix)⟩

/-- Uniqueness of solutions to the discrete Euler-Bernoulli beam BVP when $a < b$ and $f(x, \cdot)$
is antitone for every $x \in [a, b]$. -/
theorem eq_of_isDiscreteBVPSol {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} {N : ℕ}
    {V W : EuclideanSpace ℝ (Fin N)} (hab : a < b)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x))
    (hV : IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ f N V)
    (hW : IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ f N W) :
    V = W := by
  let ΔF : EuclideanSpace ℝ (Fin N) := nodalForceVec a b f N V - nodalForceVec a b f N W
  have hA_diff : Matrix.toEuclideanLin (beamMatrix N) (V - W) = meshStep a b N ^ 4 • ΔF := by
    rw [map_sub, hV, hW, add_sub_add_left_eq_sub, ← smul_sub]
  have hVW : V - W = meshStep a b N ^ 4 • Matrix.toEuclideanLin (beamMatrix N)⁻¹ ΔF := by
    simpa only [toEuclideanLin_inv_beamMatrix_cancel, map_smul] using
      congrArg (Matrix.toEuclideanLin (beamMatrix N)⁻¹) hA_diff
  have hdot_nonpos : ΔF.ofLp ⬝ᵥ (V - W).ofLp ≤ 0 := by
    rw [dotProduct]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [ΔF, WithLp.ofLp_sub, Pi.sub_apply, nodalForceVec_apply]
    have hx := interiorNode_mem_Icc hab.le i
    rcases le_total (V.ofLp i) (W.ofLp i) with hle | hge
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf_anti _ hx hle))
        (sub_nonpos.mpr hle)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf_anti _ hx hge))
        (sub_nonneg.mpr hge)
  have hΔF_zero : ΔF.ofLp = 0 := by
    by_contra hne
    have hpos_quad : 0 < ΔF.ofLp ⬝ᵥ ((beamMatrix N)⁻¹ *ᵥ ΔF.ofLp) := by
      simpa only [star_trivial] using (posDef_beamMatrix_inv N).dotProduct_mulVec_pos hne
    have hh4_pos : 0 < meshStep a b N ^ 4 := pow_pos (meshStep_pos hab N) 4
    have hdot_eq : ΔF.ofLp ⬝ᵥ (V - W).ofLp =
        meshStep a b N ^ 4 * (ΔF.ofLp ⬝ᵥ ((beamMatrix N)⁻¹ *ᵥ ΔF.ofLp)) := by
      rw [hVW]
      change ΔF.ofLp ⬝ᵥ (meshStep a b N ^ 4 • ((beamMatrix N)⁻¹ *ᵥ ΔF.ofLp)) = _
      rw [dotProduct_smul, smul_eq_mul]
    linarith [mul_pos hh4_pos hpos_quad]
  have hΔF : ΔF = 0 := WithLp.ofLp_injective 2 hΔF_zero
  exact sub_eq_zero.mp (by rw [hVW, hΔF, map_zero, smul_zero])

/-- Existence and uniqueness of the solution to the discrete Euler-Bernoulli beam BVP when
$a < b$ and $f$ is continuous on $[a, b] \times \mathbb{R}$, bounded above, and antitone in its
second argument. -/
theorem existsUnique_isDiscreteBVPSol {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} (N : ℕ)
    (hab : a < b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) :
    ∃! W : EuclideanSpace ℝ (Fin N), IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ f N W := by
  obtain ⟨W, hW⟩ := exists_isDiscreteBVPSol N hab.le hf_cont hf_bdd hf_anti
  exact ⟨W, hW, fun V hV ↦ eq_of_isDiscreteBVPSol hab hf_anti hV hW⟩

/-- Existence and uniqueness of a fixed point of `discreteFixedPointOp` for any shift $M \in
\mathbb{R}$ when $a < b$ and $f$ satisfies the continuous, bounded-above, and antitone contact
hypotheses. -/
theorem existsUnique_isFixedPt_discreteFixedPointOp {a b α₁ α₂ β₁ β₂ : ℝ} (M : ℝ) {f : ℝ → ℝ → ℝ}
    (N : ℕ) (hab : a < b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∃ M₀ : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M₀)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) :
    ∃! W : EuclideanSpace ℝ (Fin N),
      Function.IsFixedPt (discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N) W := by
  simpa only [← isDiscreteBVPSol_iff_isFixedPt_discreteFixedPointOp a b α₁ α₂ β₁ β₂ M f N] using
    existsUnique_isDiscreteBVPSol N hab hf_cont hf_bdd hf_anti

/-! ### 3. Piecewise Linear Contact Absolute Value Equation and Contractive Iterations -/

private lemma toEuclideanLin_aveShiftedMatrix_inv_cancel (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (aveShiftedMatrix a b K N)
      (Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹ X) = X := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, aveShiftedMatrix_mul_inv a b hK N,
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_inv_aveShiftedMatrix_cancel (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹
      (Matrix.toEuclideanLin (aveShiftedMatrix a b K N) X) = X := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, aveShiftedMatrix_inv_mul a b hK N,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Contact-surface nodal vector $\mathcal{G} = (g(x_1), \dots, g(x_N))^{\mathsf{T}} \in
\mathbb{R}^N$. -/
noncomputable def contactNodalVec (a b : ℝ) (g : ℝ → ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  nodalVec a b N g

/-- Definitional formula for `contactNodalVec`. -/
theorem contactNodalVec_def (a b : ℝ) (g : ℝ → ℝ) (N : ℕ) :
    contactNodalVec a b g N = nodalVec a b N g :=
  rfl

/-- Coordinate evaluation of `contactNodalVec`. -/
@[simp, grind =]
theorem contactNodalVec_apply (a b : ℝ) (g : ℝ → ℝ) (N : ℕ) (i : Fin N) :
    (contactNodalVec a b g N).ofLp i = g (interiorNode a b N i) :=
  rfl

/-- Solution predicate for the piecewise linear contact absolute value equation
$(\mathcal{A} + \frac{h^4 K}{2} I)\mathcal{W} = \bar{\mathcal{B}} + \frac{h^4 K}{2}\mathcal{G} -
\frac{h^4 K}{2}|\mathcal{W} - \mathcal{G}|$. -/
def IsAVESol (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ) (W : EuclideanSpace ℝ (Fin N)) : Prop :=
  Matrix.toEuclideanLin (aveShiftedMatrix a b K N) W =
    beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
      (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N -
      (meshStep a b N ^ 4 * K / 2) • vecAbs (W - contactNodalVec a b g N)

/-- Definitional formula for `IsAVESol`. -/
theorem isAVESol_def (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) :
    IsAVESol a b α₁ α₂ β₁ β₂ K g N W =
      (Matrix.toEuclideanLin (aveShiftedMatrix a b K N) W =
        beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
          (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N -
          (meshStep a b N ^ 4 * K / 2) • vecAbs (W - contactNodalVec a b g N)) :=
  rfl

/-- Unfolding equivalence for `IsAVESol`. -/
@[simp, grind =]
theorem isAVESol_iff (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) :
    IsAVESol a b α₁ α₂ β₁ β₂ K g N W ↔
      Matrix.toEuclideanLin (aveShiftedMatrix a b K N) W =
        beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
          (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N -
          (meshStep a b N ^ 4 * K / 2) • vecAbs (W - contactNodalVec a b g N) :=
  Iff.rfl

/-- Solution predicate for the substituted absolute value equation
$(\mathcal{A} + \frac{h^4 K}{2} I)\mathcal{Z} = \bar{\mathcal{B}} - \mathcal{A}\mathcal{G} -
\frac{h^4 K}{2}|\mathcal{Z}|$ under $\mathcal{Z} = \mathcal{W} - \mathcal{G}$. -/
def IsSubstitutedAVESol (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (Z : EuclideanSpace ℝ (Fin N)) : Prop :=
  Matrix.toEuclideanLin (aveShiftedMatrix a b K N) Z =
    beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N -
      Matrix.toEuclideanLin (beamMatrix N) (contactNodalVec a b g N) -
      (meshStep a b N ^ 4 * K / 2) • vecAbs Z

/-- Definitional formula for `IsSubstitutedAVESol`. -/
theorem isSubstitutedAVESol_def (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (Z : EuclideanSpace ℝ (Fin N)) :
    IsSubstitutedAVESol a b α₁ α₂ β₁ β₂ K g N Z =
      (Matrix.toEuclideanLin (aveShiftedMatrix a b K N) Z =
        beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N -
          Matrix.toEuclideanLin (beamMatrix N) (contactNodalVec a b g N) -
          (meshStep a b N ^ 4 * K / 2) • vecAbs Z) :=
  rfl

/-- Unfolding equivalence for `IsSubstitutedAVESol`. -/
@[simp, grind =]
theorem isSubstitutedAVESol_iff (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (Z : EuclideanSpace ℝ (Fin N)) :
    IsSubstitutedAVESol a b α₁ α₂ β₁ β₂ K g N Z ↔
      Matrix.toEuclideanLin (aveShiftedMatrix a b K N) Z =
        beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N -
          Matrix.toEuclideanLin (beamMatrix N) (contactNodalVec a b g N) -
          (meshStep a b N ^ 4 * K / 2) • vecAbs Z :=
  Iff.rfl

private lemma toEuclideanLin_aveShiftedMatrix_apply (a b K : ℝ) (N : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (aveShiftedMatrix a b K N) X =
      Matrix.toEuclideanLin (beamMatrix N) X + (meshStep a b N ^ 4 * K / 2) • X := by
  rw [aveShiftedMatrix_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Exact vector residual identity identifying the absolute-value-equation residual of any vector
$W \in \mathbb{R}^N$ with its discrete beam BVP residual for `pwlContactForce K g`. -/
theorem aveShiftedMatrix_residual_eq (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (aveShiftedMatrix a b K N) W -
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
          (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N -
          (meshStep a b N ^ 4 * K / 2) • vecAbs (W - contactNodalVec a b g N)) =
      Matrix.toEuclideanLin (beamMatrix N) W -
        (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
          meshStep a b N ^ 4 • nodalForceVec a b (pwlContactForce K g) N W) := by
  rw [toEuclideanLin_aveShiftedMatrix_apply]
  ext i
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, contactNodalVec_apply, vecAbs_apply, nodalForceVec_apply]
  rw [pwlContactForce_eq_ave]
  ring

/-- Equivalence between `IsAVESol` and `IsDiscreteBVPSol` for the piecewise linear contact force
`pwlContactForce K g`. -/
theorem isAVESol_iff_isDiscreteBVPSol (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) :
    IsAVESol a b α₁ α₂ β₁ β₂ K g N W ↔
      IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N W := by
  rw [isAVESol_iff, isDiscreteBVPSol_iff, ← sub_eq_zero,
    aveShiftedMatrix_residual_eq a b α₁ α₂ β₁ β₂ K g N W, sub_eq_zero]

/-- Equivalence between `IsSubstitutedAVESol` at $\mathcal{Z} = \mathcal{W} - \mathcal{G}$ and
`IsAVESol` at $\mathcal{W}$. -/
theorem isSubstitutedAVESol_sub_iff_isAVESol (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (W : EuclideanSpace ℝ (Fin N)) :
    IsSubstitutedAVESol a b α₁ α₂ β₁ β₂ K g N (W - contactNodalVec a b g N) ↔
      IsAVESol a b α₁ α₂ β₁ β₂ K g N W := by
  rw [isSubstitutedAVESol_iff, isAVESol_iff, map_sub,
    toEuclideanLin_aveShiftedMatrix_apply a b K N (contactNodalVec a b g N)]
  constructor <;> intro h
  · calc Matrix.toEuclideanLin (aveShiftedMatrix a b K N) W
        = Matrix.toEuclideanLin (aveShiftedMatrix a b K N) W -
            (Matrix.toEuclideanLin (beamMatrix N) (contactNodalVec a b g N) +
              (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N) +
            (Matrix.toEuclideanLin (beamMatrix N) (contactNodalVec a b g N) +
              (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N) := by abel
      _ = (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N -
            Matrix.toEuclideanLin (beamMatrix N) (contactNodalVec a b g N) -
            (meshStep a b N ^ 4 * K / 2) • vecAbs (W - contactNodalVec a b g N)) +
            (Matrix.toEuclideanLin (beamMatrix N) (contactNodalVec a b g N) +
              (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N) := by rw [h]
      _ = _ := by abel
  · rw [h]; abel

/-- Equivalence between `IsAVESol` at $\mathcal{Z} + \mathcal{G}$ and `IsSubstitutedAVESol` at
$\mathcal{Z}$. -/
theorem isAVESol_add_iff_isSubstitutedAVESol (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (Z : EuclideanSpace ℝ (Fin N)) :
    IsAVESol a b α₁ α₂ β₁ β₂ K g N (Z + contactNodalVec a b g N) ↔
      IsSubstitutedAVESol a b α₁ α₂ β₁ β₂ K g N Z := by
  rw [← isSubstitutedAVESol_sub_iff_isAVESol, add_sub_cancel_right]

/-- Fixed-point iteration operator
$\mathcal{T}(X) = (\mathcal{A} + \frac{h^4 K}{2} I)^{-1}(\bar{\mathcal{B}} +
\frac{h^4 K}{2}\mathcal{G}) - \frac{h^4 K}{2}(\mathcal{A} + \frac{h^4 K}{2} I)^{-1}
|X - \mathcal{G}|$ for solving the piecewise linear contact absolute value equation. -/
noncomputable def aveIterOp (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹
      (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
        (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N) -
    (meshStep a b N ^ 4 * K / 2) •
      Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹
        (vecAbs (X - contactNodalVec a b g N))

/-- Definitional formula for `aveIterOp`. -/
theorem aveIterOp_def (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ) :
    aveIterOp a b α₁ α₂ β₁ β₂ K g N = fun X ↦
      Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹
          (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
            (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N) -
        (meshStep a b N ^ 4 * K / 2) •
          Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹
            (vecAbs (X - contactNodalVec a b g N)) :=
  rfl

/-- Pointwise evaluation formula for `aveIterOp`. -/
theorem aveIterOp_apply (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (X : EuclideanSpace ℝ (Fin N)) :
    aveIterOp a b α₁ α₂ β₁ β₂ K g N X =
      Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹
          (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
            (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N) -
        (meshStep a b N ^ 4 * K / 2) •
          Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹
            (vecAbs (X - contactNodalVec a b g N)) :=
  rfl

/-- Difference identity for `aveIterOp` canceling the constant boundary-contact term. -/
theorem aveIterOp_sub_aveIterOp (a b α₁ α₂ β₁ β₂ K : ℝ) (g : ℝ → ℝ) (N : ℕ)
    (X Y : EuclideanSpace ℝ (Fin N)) :
    aveIterOp a b α₁ α₂ β₁ β₂ K g N X - aveIterOp a b α₁ α₂ β₁ β₂ K g N Y =
      -Matrix.toEuclideanLin ((meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹)
        (vecAbs (X - contactNodalVec a b g N) - vecAbs (Y - contactNodalVec a b g N)) := by
  rw [aveIterOp_apply, aveIterOp_apply, map_smul, LinearMap.smul_apply, map_sub, smul_sub]
  abel

/-- Equivalence between fixed points of `aveIterOp` and solutions of `IsAVESol` when $0 \le K$. -/
theorem isFixedPt_aveIterOp_iff_isAVESol (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) (W : EuclideanSpace ℝ (Fin N)) :
    Function.IsFixedPt (aveIterOp a b α₁ α₂ β₁ β₂ K g N) W ↔
      IsAVESol a b α₁ α₂ β₁ β₂ K g N W := by
  rw [Function.IsFixedPt, isAVESol_iff, aveIterOp_apply]
  constructor
  · intro h
    have hA := congrArg (Matrix.toEuclideanLin (aveShiftedMatrix a b K N)) h
    rw [map_sub, map_smul, toEuclideanLin_aveShiftedMatrix_inv_cancel a b hK N,
      toEuclideanLin_aveShiftedMatrix_inv_cancel a b hK N] at hA
    exact hA.symm
  · intro h
    have hA := congrArg (Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹) h
    rw [toEuclideanLin_inv_aveShiftedMatrix_cancel a b hK N, map_sub, map_smul] at hA
    exact hA.symm

/-- Nonnegative real contraction factor $\mathcal{C} = (b - a)^4 K / ((b - a)^4 K + 32)$ bundled
in `ℝ≥0` for $0 \le K$. -/
noncomputable def aveContractionNNReal (a b K : ℝ) (hK : 0 ≤ K) : ℝ≥0 :=
  ⟨aveContractionFactor a b K, aveContractionFactor_nonneg a b hK⟩

/-- Definitional formula for `aveContractionNNReal`. -/
theorem aveContractionNNReal_def (a b K : ℝ) (hK : 0 ≤ K) :
    aveContractionNNReal a b K hK =
      ⟨aveContractionFactor a b K, aveContractionFactor_nonneg a b hK⟩ :=
  rfl

/-- Coercion of `aveContractionNNReal` to `ℝ`. -/
@[simp, grind =]
theorem coe_aveContractionNNReal (a b K : ℝ) (hK : 0 ≤ K) :
    (aveContractionNNReal a b K hK : ℝ) = aveContractionFactor a b K :=
  rfl

/-- Strict inequality `aveContractionNNReal a b K hK < 1` for $0 \le K$. -/
theorem aveContractionNNReal_lt_one (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    aveContractionNNReal a b K hK < 1 :=
  aveContractionFactor_lt_one a b hK

/-- Euclidean norm contraction estimate
$\|\mathcal{T}(X) - \mathcal{T}(Y)\|_2 \le \mathcal{C} \|X - Y\|_2$ for $0 \le K$. -/
theorem norm_aveIterOp_sub_le (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) (X Y : EuclideanSpace ℝ (Fin N)) :
    ‖aveIterOp a b α₁ α₂ β₁ β₂ K g N X - aveIterOp a b α₁ α₂ β₁ β₂ K g N Y‖ ≤
      aveContractionFactor a b K * ‖X - Y‖ := by
  rw [aveIterOp_sub_aveIterOp, norm_neg]
  exact (norm_smul_aveShiftedMatrix_inv_toEuclideanLin_apply_le a b hK N _).trans
    (mul_le_mul_of_nonneg_left
      (norm_vecAbs_sub_sub_vecAbs_sub_le X Y (contactNodalVec a b g N))
      (aveContractionFactor_nonneg a b hK))

/-- Lipschitz property of `aveIterOp` with constant `aveContractionNNReal a b K hK` for
$0 \le K$. -/
theorem lipschitzWith_aveIterOp (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) :
    LipschitzWith (aveContractionNNReal a b K hK) (aveIterOp a b α₁ α₂ β₁ β₂ K g N) :=
  LipschitzWith.of_dist_le_mul fun X Y ↦ by
    simpa only [dist_eq_norm, coe_aveContractionNNReal] using
      norm_aveIterOp_sub_le a b α₁ α₂ β₁ β₂ hK g N X Y

/-- Contractivity of the fixed-point mapping `aveIterOp` on $\mathbb{R}^N$ with mesh-independent
contraction factor $\mathcal{C} = (b - a)^4 K / ((b - a)^4 K + 32) < 1$ for every $0 \le K$. -/
theorem contractingWith_aveIterOp (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) :
    ContractingWith (aveContractionNNReal a b K hK) (aveIterOp a b α₁ α₂ β₁ β₂ K g N) :=
  ⟨aveContractionNNReal_lt_one a b hK, lipschitzWith_aveIterOp a b α₁ α₂ β₁ β₂ hK g N⟩

/-- Unique solution $W^\ast \in \mathbb{R}^N$ of the piecewise linear contact absolute value
equation for $0 \le K$, defined as the Banach fixed point of `aveIterOp`. -/
noncomputable def aveUniqueSol (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  ContractingWith.fixedPoint (aveIterOp a b α₁ α₂ β₁ β₂ K g N)
    (contractingWith_aveIterOp a b α₁ α₂ β₁ β₂ hK g N)

/-- Definitional formula for `aveUniqueSol`. -/
theorem aveUniqueSol_def (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K) (g : ℝ → ℝ) (N : ℕ) :
    aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N =
      ContractingWith.fixedPoint (aveIterOp a b α₁ α₂ β₁ β₂ K g N)
        (contractingWith_aveIterOp a b α₁ α₂ β₁ β₂ hK g N) :=
  rfl

/-- Fixed-point identity $\mathcal{T}(W^\ast) = W^\ast$ for `aveUniqueSol`. -/
theorem isFixedPt_aveUniqueSol (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) :
    Function.IsFixedPt (aveIterOp a b α₁ α₂ β₁ β₂ K g N)
      (aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N) :=
  (contractingWith_aveIterOp a b α₁ α₂ β₁ β₂ hK g N).fixedPoint_isFixedPt

/-- `aveUniqueSol` satisfies `IsAVESol` for every $0 \le K$. -/
theorem isAVESol_aveUniqueSol (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) :
    IsAVESol a b α₁ α₂ β₁ β₂ K g N (aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N) :=
  (isFixedPt_aveIterOp_iff_isAVESol a b α₁ α₂ β₁ β₂ hK g N _).mp
    (isFixedPt_aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N)

/-- `aveUniqueSol` satisfies `IsDiscreteBVPSol` for `pwlContactForce K g` whenever $0 \le K$. -/
theorem isDiscreteBVPSol_aveUniqueSol (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) :
    IsDiscreteBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N
      (aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N) :=
  (isAVESol_iff_isDiscreteBVPSol a b α₁ α₂ β₁ β₂ K g N _).mp
    (isAVESol_aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N)

/-- Any solution of `IsAVESol` for $0 \le K$ coincides with `aveUniqueSol`. -/
theorem eq_aveUniqueSol_of_isAVESol {a b α₁ α₂ β₁ β₂ K : ℝ} (hK : 0 ≤ K)
    {g : ℝ → ℝ} {N : ℕ} {W : EuclideanSpace ℝ (Fin N)}
    (hW : IsAVESol a b α₁ α₂ β₁ β₂ K g N W) :
    W = aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N :=
  (contractingWith_aveIterOp a b α₁ α₂ β₁ β₂ hK g N).fixedPoint_unique
    ((isFixedPt_aveIterOp_iff_isAVESol a b α₁ α₂ β₁ β₂ hK g N W).mpr hW)

/-- Existence and uniqueness of the solution to `IsAVESol` for all $0 \le K$. -/
theorem existsUnique_isAVESol (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) :
    ∃! W : EuclideanSpace ℝ (Fin N), IsAVESol a b α₁ α₂ β₁ β₂ K g N W :=
  ⟨aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N,
    isAVESol_aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N,
    fun _ hW ↦ eq_aveUniqueSol_of_isAVESol hK hW⟩

/-- Global convergence of the fixed-point iterates $\mathcal{T}^{[j]}(W_0)$ to `aveUniqueSol`
for any initial guess $W_0 \in \mathbb{R}^N$ when $0 \le K$. -/
theorem tendsto_aveIter_aveUniqueSol (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) (W₀ : EuclideanSpace ℝ (Fin N)) :
    Filter.Tendsto (fun j : ℕ ↦ (aveIterOp a b α₁ α₂ β₁ β₂ K g N)^[j] W₀)
      Filter.atTop (nhds (aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N)) :=
  (contractingWith_aveIterOp a b α₁ α₂ β₁ β₂ hK g N).tendsto_iterate_fixedPoint W₀

/-- A priori Euclidean norm error bound
$\|W^j - W^\ast\|_2 \le \mathcal{C}^j \frac{1}{1 - \mathcal{C}} \|W^1 - W^0\|_2$ for the fixed-point
iterates $W^j = \mathcal{T}^{[j]}(W_0)$ when $0 \le K$. -/
theorem norm_aveIter_sub_aveUniqueSol_le (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) (W₀ : EuclideanSpace ℝ (Fin N)) (j : ℕ) :
    ‖(aveIterOp a b α₁ α₂ β₁ β₂ K g N)^[j] W₀ - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N‖ ≤
      aveContractionFactor a b K ^ j * (1 / (1 - aveContractionFactor a b K)) *
        ‖aveIterOp a b α₁ α₂ β₁ β₂ K g N W₀ - W₀‖ := by
  have hap := (contractingWith_aveIterOp a b α₁ α₂ β₁ β₂ hK g N).apriori_dist_iterate_fixedPoint_le
    W₀ j
  rw [dist_eq_norm, dist_comm W₀, dist_eq_norm, coe_aveContractionNNReal] at hap
  exact hap.trans_eq (by ring)

/-- Global convergence and explicit geometric error rate for the fixed-point iterations
$W^j = \mathcal{T}^{[j]}(W_0)$ converging to the unique solution $W^\ast$ of `IsAVESol` for any
$0 \le K$ and any initial guess $W_0 \in \mathbb{R}^N$. -/
theorem tendsto_aveIter_and_norm_sub_le (a b α₁ α₂ β₁ β₂ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (g : ℝ → ℝ) (N : ℕ) (W₀ : EuclideanSpace ℝ (Fin N)) :
    Filter.Tendsto (fun j : ℕ ↦ (aveIterOp a b α₁ α₂ β₁ β₂ K g N)^[j] W₀)
      Filter.atTop (nhds (aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N)) ∧
    ∀ j : ℕ,
      ‖(aveIterOp a b α₁ α₂ β₁ β₂ K g N)^[j] W₀ - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N‖ ≤
        aveContractionFactor a b K ^ j * (1 / (1 - aveContractionFactor a b K)) *
          ‖aveIterOp a b α₁ α₂ β₁ β₂ K g N W₀ - W₀‖ :=
  ⟨tendsto_aveIter_aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N W₀,
    norm_aveIter_sub_aveUniqueSol_le a b α₁ α₂ β₁ β₂ hK g N W₀⟩

/-- Resolvent error representation for any vector $V \in \mathbb{R}^N$ relative to a solution $W$ of
`IsAVESol` when $0 \le K$, expressing $V - W$ in terms of the discrete BVP residual of $V$. -/
theorem sub_eq_aveShiftedMatrix_inv_of_isAVESol {a b α₁ α₂ β₁ β₂ K : ℝ} (hK : 0 ≤ K)
    {g : ℝ → ℝ} {N : ℕ} (V : EuclideanSpace ℝ (Fin N)) {W : EuclideanSpace ℝ (Fin N)}
    (hW : IsAVESol a b α₁ α₂ β₁ β₂ K g N W) :
    V - W =
      -Matrix.toEuclideanLin ((meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹)
          (vecAbs (V - contactNodalVec a b g N) - vecAbs (W - contactNodalVec a b g N)) +
        Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹
          (Matrix.toEuclideanLin (beamMatrix N) V -
            (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
              meshStep a b N ^ 4 • nodalForceVec a b (pwlContactForce K g) N V)) := by
  let E := Matrix.toEuclideanLin (beamMatrix N) V -
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
      meshStep a b N ^ 4 • nodalForceVec a b (pwlContactForce K g) N V)
  have hE : E = Matrix.toEuclideanLin (aveShiftedMatrix a b K N) V -
      (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
        (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N -
        (meshStep a b N ^ 4 * K / 2) • vecAbs (V - contactNodalVec a b g N)) :=
    (aveShiftedMatrix_residual_eq a b α₁ α₂ β₁ β₂ K g N V).symm
  have hdiff : Matrix.toEuclideanLin (aveShiftedMatrix a b K N) (V - W) =
      -((meshStep a b N ^ 4 * K / 2) •
          (vecAbs (V - contactNodalVec a b g N) - vecAbs (W - contactNodalVec a b g N))) + E := by
    rw [map_sub, hW, hE, smul_sub]
    abel
  have hinv := congrArg (Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹) hdiff
  rw [toEuclideanLin_inv_aveShiftedMatrix_cancel a b hK N, map_add, map_neg, map_smul] at hinv
  simpa only [map_smul, LinearMap.smul_apply] using hinv

/-- Stability bound $\|V - W\|_2 \le \frac{(b - a)^4}{16 h^4} \|\mathcal{E}\|_2$ bounding the
Euclidean distance from any vector $V \in \mathbb{R}^N$ to a solution $W$ of `IsAVESol` in terms of
its discrete BVP residual $\mathcal{E}$ when $a < b$ and $0 \le K$. -/
theorem norm_sub_le_of_isAVESol {a b α₁ α₂ β₁ β₂ K : ℝ} (hab : a < b) (hK : 0 ≤ K)
    {g : ℝ → ℝ} {N : ℕ} (V : EuclideanSpace ℝ (Fin N)) {W : EuclideanSpace ℝ (Fin N)}
    (hW : IsAVESol a b α₁ α₂ β₁ β₂ K g N W) :
    ‖V - W‖ ≤
      ((b - a) ^ 4 / (16 * meshStep a b N ^ 4)) *
        ‖Matrix.toEuclideanLin (beamMatrix N) V -
          (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
            meshStep a b N ^ 4 • nodalForceVec a b (pwlContactForce K g) N V)‖ := by
  let E := Matrix.toEuclideanLin (beamMatrix N) V -
    (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
      meshStep a b N ^ 4 • nodalForceVec a b (pwlContactForce K g) N V)
  have hstep : ‖V - W‖ ≤ aveContractionFactor a b K * ‖V - W‖ +
      2 * (b - a) ^ 4 / (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) * ‖E‖ := by
    have hrep := sub_eq_aveShiftedMatrix_inv_of_isAVESol hK V hW
    have htri : ‖V - W‖ ≤
        ‖Matrix.toEuclideanLin ((meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹)
            (vecAbs (V - contactNodalVec a b g N) - vecAbs (W - contactNodalVec a b g N))‖ +
          ‖Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹ E‖ := by
      rw [hrep]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    have h1 : ‖Matrix.toEuclideanLin ((meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹)
          (vecAbs (V - contactNodalVec a b g N) - vecAbs (W - contactNodalVec a b g N))‖ ≤
        aveContractionFactor a b K * ‖V - W‖ :=
      (norm_smul_aveShiftedMatrix_inv_toEuclideanLin_apply_le a b hK N _).trans
        (mul_le_mul_of_nonneg_left
          (norm_vecAbs_sub_sub_vecAbs_sub_le V W (contactNodalVec a b g N))
          (aveContractionFactor_nonneg a b hK))
    have h2 := norm_aveShiftedMatrix_inv_toEuclideanLin_apply_le hab hK N E
    linarith
  have h1sub : (1 - aveContractionFactor a b K) * ‖V - W‖ ≤
      2 * (b - a) ^ 4 / (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) * ‖E‖ := by linarith
  rw [one_sub_aveContractionFactor_eq a b hK] at h1sub
  have hba4_nonneg : 0 ≤ (b - a) ^ 4 := pow_nonneg (sub_pos.mpr hab).le 4
  have hden_pos : 0 < (b - a) ^ 4 * K + 32 := by nlinarith
  have hh_ne : meshStep a b N ≠ 0 := (meshStep_pos hab N).ne'
  have hscale := mul_le_mul_of_nonneg_left h1sub
    (div_nonneg hden_pos.le (by norm_num : (0 : ℝ) ≤ 32))
  have hlhs : ((b - a) ^ 4 * K + 32) / 32 * (32 / ((b - a) ^ 4 * K + 32) * ‖V - W‖) =
      ‖V - W‖ := by
    have : (b - a) ^ 4 * K + 32 ≠ 0 := hden_pos.ne'
    field_simp
  have hrhs : ((b - a) ^ 4 * K + 32) / 32 *
      (2 * (b - a) ^ 4 / (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) * ‖E‖) =
      ((b - a) ^ 4 / (16 * meshStep a b N ^ 4)) * ‖E‖ := by
    have : (b - a) ^ 4 * K + 32 ≠ 0 := hden_pos.ne'
    field_simp; ring
  linarith

end Papers.arxiv_2307_02597
