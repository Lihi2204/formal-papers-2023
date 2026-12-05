module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Zagorowska, Paola Falugi, Edward
   O'Dwyer, Eric C. Kerrigan, "Automatic scenario generation for efficient solution of robust
   optimal control problems", arXiv:2303.08540 (v1), https://arxiv.org/abs/2303.08540, DOI:
   https://doi.org/10.1002/rnc.7038. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2303_08540.ProblemFormulation

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Analytical Examples: Interior Worst-Case Scenario and Saturated Unstable System

This module formalizes Sections 4.1 and 4.2 of Zagorowska, Falugi, O'Dwyer, and Kerrigan,
*Automatic scenario generation for efficient solution of robust optimal control problems*
(`arXiv:2303.08540v1`, DOI `10.1002/rnc.7038`), under standard Lean axioms, together with shared
`scalarVec`, coordinate smoothness, compact-box, and `smoothSat` helpers:

1. **Interior worst-case scenario (Section 4.1)**: exact polynomial state rollout for
   $x_{k+1} = (A + d) x_k + B u_k$, strict concavity and unique interior maximizer
   $d^* \in (0.15, 0.2) \subset (-0.5, 0.5)$ of $\sum_{j=0}^4 u_{4-j}(-0.5 + d)^j$, and the
   five-stage `interiorWorstCaseProblem` whose every worst-case scenario lies in $(-0.5, 0.5)$.
2. **Smooth saturation and unstable system (Section 4.2)**: $C^1$ regularity and strict
   open-interval bounds for `smoothSat`, `unstableSystemProblem` ($x_{k+1} = 2.1 d x_k + u_k$,
   $d \in [0.9, 1.1]$) with uniform finite-horizon and BIBO boundedness for all $N \in \mathbb{N}$,
   contrasted with open-loop divergence $x_k = 0.5 (2.1 d)^k \to +\infty$.

## Source correspondence

Anchored to `mainArxiv.tex` (`arXiv:2303.08540v1`):
- Section 4.1 (`\label{prop:NotBoundary}`, `\eqref{eq:UncertainDynamics}`–`\eqref{eq:SpecialPoly}`):
  `linearParametricProblem`, `linearParametric_rollout_x`, `specialPoly`,
  `specialPoly_strictConcaveOn`, `exists_unique_max_specialPoly_interior`,
  `interiorWorstCaseProblem`, `interiorWorstCaseProblem_isC1Problem`,
  `interiorWorstCaseProblem_isCompactUncertainty`, `interiorWorstCaseProblem_exists_worstCase`,
  `interiorWorstCaseProblem_worstCase_in_interior`.
- Section 4.2 (`\eqref{eq:Unstable}`, smooth saturation): `smoothSat`, `contDiff_smoothSat`,
  `smoothSat_mem_Ioo_of_neg`, `smoothSat_mem_Ioo_of_pos`, `unstableSystemProblem`,
  `unstableSystemProblem_isC1Problem`, `unstableSystemProblem_isCompactUncertainty`,
  `unstableSystemProblem_bounded_trajectories`, `unstable_openLoop_eq`,
  `unstableSystemProblem_rollout_zero_x`, `unstable_openLoop_tendsto_atTop`.

## Indexing notes

In `arXiv:2303.08540v1`, two indexing conventions are aligned to 0-based `Fin N` stages:
(1) in Section 4.1 (`mainArxiv.tex`, lines 859, 872), $x_{k+1} = (A + d) x_k + B u_k$ with
$x_0 = 0$ and inputs $u_0, \dots, u_4$ gives $\sum_{j=0}^4 u_{4-j}(-0.5 + d)^j$ at $x_5$ rather
than $x_4$, so `interiorWorstCaseProblem` uses $N = 5$ and $g_4 = f_4$ (Section 2.3.1, line 187);
(2) in Section 4.2 (`mainArxiv.tex`, lines 886, 896), $x_1 = 0.5$ is written alongside a sum over
$k = 0, \dots, N - 1$, so `unstableSystemProblem` aligns both to 0-based indexing ($x_0 = 0.5$).
-/

public section

namespace Papers.arxiv_2303_08540

open Filter PaperLib Set
open scoped BigOperators Topology

/-! ### Shared Euclidean Smoothness and Compact-Box Helpers -/

section Helpers

/-- Embed a real scalar `a` into the 1-dimensional Euclidean carrier `Vec 1`. -/
def scalarVec (a : ℝ) : Vec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ a
/-- Definitional unfolding of `scalarVec`. -/
theorem scalarVec_def (a : ℝ) : scalarVec a = WithLp.toLp 2 fun _ : Fin 1 ↦ a := by
  unfold scalarVec; rfl
/-- Coordinate evaluation of `scalarVec`. -/
@[simp, grind =] theorem scalarVec_apply (a : ℝ) (i : Fin 1) : scalarVec a i = a := by
  unfold scalarVec; rfl

/-- Extracting the `i`-th state coordinate from `StageInput` is $C^1$. -/
theorem contDiff_stageX_coord {n_x n_u n_w n_d : ℕ} (i : Fin n_x) :
    ContDiff ℝ 1 (fun v : StageInput n_x n_u n_w n_d ↦ v.x i) :=
  (contDiff_piLp_apply 2 (i := i)).comp (contDiff_withLp_fst.comp contDiff_withLp_fst)
/-- Extracting the `i`-th control coordinate from `StageInput` is $C^1$. -/
theorem contDiff_stageU_coord {n_x n_u n_w n_d : ℕ} (i : Fin n_u) :
    ContDiff ℝ 1 (fun v : StageInput n_x n_u n_w n_d ↦ v.u i) :=
  (contDiff_piLp_apply 2 (i := i)).comp (contDiff_withLp_snd.comp contDiff_withLp_fst)
/-- Extracting the `i`-th disturbance coordinate from `StageInput` is $C^1$. -/
theorem contDiff_stageW_coord {n_x n_u n_w n_d : ℕ} (i : Fin n_w) :
    ContDiff ℝ 1 (fun v : StageInput n_x n_u n_w n_d ↦ v.w i) :=
  (contDiff_piLp_apply 2 (i := i)).comp (contDiff_withLp_fst.comp contDiff_withLp_snd)
/-- Extracting the `i`-th constant-uncertainty coordinate from `StageInput` is $C^1$. -/
theorem contDiff_stageD_coord {n_x n_u n_w n_d : ℕ} (i : Fin n_d) :
    ContDiff ℝ 1 (fun v : StageInput n_x n_u n_w n_d ↦ v.d i) :=
  (contDiff_piLp_apply 2 (i := i)).comp (contDiff_withLp_snd.comp contDiff_withLp_snd)
/-- Extracting the current state coordinate from `PolicyInput` is $C^1$. -/
theorem contDiff_policyX_last {k n_x n_q n_r : ℕ} (i : Fin n_x) :
    ContDiff ℝ 1 (fun v : PolicyInput k n_x n_q n_r ↦ v.ofLp.1 (Fin.last k) i) :=
  (contDiff_piLp_apply 2 (i := i)).comp
    ((contDiff_piLp_apply 2 (i := Fin.last k)).comp contDiff_withLp_fst)
/-- Extracting the current policy-sequence coordinate from `PolicyInput` is $C^1$. -/
theorem contDiff_policyQ_last {k n_x n_q n_r : ℕ} (i : Fin n_q) :
    ContDiff ℝ 1 (fun v : PolicyInput k n_x n_q n_r ↦ v.ofLp.2.ofLp.1 (Fin.last k) i) :=
  (contDiff_piLp_apply 2 (i := i)).comp
    ((contDiff_piLp_apply 2 (i := Fin.last k)).comp (contDiff_withLp_fst.comp contDiff_withLp_snd))
/-- Extracting the `i`-th time-invariant policy parameter coordinate from `PolicyInput` is $C^1$.
-/
theorem contDiff_policyR_coord {k n_x n_q n_r : ℕ} (i : Fin n_r) :
    ContDiff ℝ 1 (fun v : PolicyInput k n_x n_q n_r ↦ v.ofLp.2.ofLp.2 i) :=
  (contDiff_piLp_apply 2 (i := i)).comp (contDiff_withLp_snd.comp contDiff_withLp_snd)

/-- Any coordinate-wise closed interval box in `Vec n` is compact. -/
theorem isCompact_vecBox {n : ℕ} (lo hi : Fin n → ℝ) :
    IsCompact {v : Vec n | ∀ i : Fin n, v i ∈ Set.Icc (lo i) (hi i)} := by
  have himg : (@WithLp.toLp 2 (Fin n → ℝ)) ''
      (Set.univ.pi fun i : Fin n ↦ Set.Icc (lo i) (hi i)) =
      {v : Vec n | ∀ i : Fin n, v i ∈ Set.Icc (lo i) (hi i)} := by
    ext v; exact ⟨by rintro ⟨f, hf, rfl⟩ i; exact hf i (mem_univ i),
      fun hv ↦ ⟨v.ofLp, fun i _ ↦ hv i, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

/-- A coordinate-wise closed interval box in `Vec n` is nonempty when `lo ≤ hi` everywhere. -/
theorem nonempty_vecBox {n : ℕ} {lo hi : Fin n → ℝ} (h : ∀ i : Fin n, lo i ≤ hi i) :
    ({v : Vec n | ∀ i : Fin n, v i ∈ Set.Icc (lo i) (hi i)}).Nonempty :=
  ⟨WithLp.toLp 2 lo, fun i ↦ ⟨le_rfl, h i⟩⟩

private lemma isCompact_vec1_Icc (a b : ℝ) : IsCompact {v : Vec 1 | v 0 ∈ Set.Icc a b} := by
  have heq : {v : Vec 1 | v 0 ∈ Set.Icc a b} =
      {v : Vec 1 | ∀ i : Fin 1, v i ∈ Set.Icc a b} := by
    ext v; exact ⟨fun hv i ↦ by rw [Fin.eq_zero i]; exact hv, fun hv ↦ hv 0⟩
  rw [heq]; exact isCompact_vecBox (fun _ ↦ a) (fun _ ↦ b)

end Helpers

/-! ### 1. Scenarios Not on the Boundary -/

section NotOnBoundary

/-- Scalar linear parametric robust control problem $x_{k+1} = (A + d) x_k + B u_k$ with open-loop
control $u_k = q_k$, initial state $x_0$, zero cost, $w_k \in \{0\}$, and
$d \in [d_{\mathrm{lo}}, d_{\mathrm{hi}}]$. -/
def linearParametricProblem (N : ℕ) (A B x₀ : ℝ)
    (stageConstraint : Fin N → Vec 1 → Vec 1 → Vec 1 → Vec 1 → Vec 1)
    (dLo dHi : ℝ) : RobustControlProblem N 1 1 1 1 1 1 1 where
  initState := scalarVec x₀
  dynamics _ x u _ d := scalarVec ((A + d 0) * x 0 + B * u 0)
  policy k _ qh _ := qh (Fin.last k.1)
  terminalCost _ _ _ := 0
  stageCost _ _ _ _ _ := 0
  stageConstraint := stageConstraint
  distSet := {0}
  constDistSet := {d | d 0 ∈ Set.Icc dLo dHi}

/-- Definitional unfolding of `linearParametricProblem`. -/
theorem linearParametricProblem_def (N : ℕ) (A B x₀ : ℝ)
    (g : Fin N → Vec 1 → Vec 1 → Vec 1 → Vec 1 → Vec 1) (dLo dHi : ℝ) :
    linearParametricProblem N A B x₀ g dLo dHi =
      { initState := scalarVec x₀, dynamics := fun _ x u _ d ↦ scalarVec ((A + d 0) * x 0 +
          B * u 0), policy := fun k _ qh _ ↦ qh (Fin.last k.1), terminalCost := fun _ _ _ ↦ 0,
        stageCost := fun _ _ _ _ _ ↦ 0, stageConstraint := g, distSet := {0},
        constDistSet := {d | d 0 ∈ Set.Icc dLo dHi} } := by
  unfold linearParametricProblem; rfl

/-- Closed-form polynomial rollout for `linearParametricProblem` with general initial state $x_0$.
-/
theorem linearParametric_rollout_x_general (N : ℕ) (A B x₀ : ℝ)
    (g : Fin N → Vec 1 → Vec 1 → Vec 1 → Vec 1 → Vec 1) (dLo dHi : ℝ)
    (qr : PolicyParam N 1 1) (sc : Scenario N 1 1) {k : ℕ} (hk : k ≤ N) :
    ((linearParametricProblem N A B x₀ g dLo dHi).rollout qr sc).x ⟨k, Nat.lt_succ_of_le hk⟩ 0 =
      (A + sc.d 0) ^ k * x₀ +
        ∑ j : Fin k, (B * qr.q ⟨k - 1 - j.1, by omega⟩ 0) * (A + sc.d 0) ^ j.1 := by
  let P := linearParametricProblem N A B x₀ g dLo dHi
  induction k with
  | zero => simp [linearParametricProblem]
  | succ k ih =>
    let kf : Fin N := ⟨k, hk⟩
    have hstep := congrArg (fun v : Vec 1 ↦ v 0) (P.rollout_x_succ qr sc kf)
    have hu : (P.rollout qr sc).u kf = qr.q kf := by simp [P, linearParametricProblem, kf]
    have hprev := ih (Nat.le_of_succ_le hk)
    change (P.rollout qr sc).x kf.succ 0 = _; rw [hstep]
    change (A + sc.d 0) * (P.rollout qr sc).x kf.castSucc 0 + B * (P.rollout qr sc).u kf 0 = _
    rw [hu, show (P.rollout qr sc).x kf.castSucc 0 =
      (P.rollout qr sc).x ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ 0 from rfl, hprev,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, Fin.val_succ]
    rw [mul_add, Finset.mul_sum]
    have hsum : ∑ i : Fin k, (A + sc.d 0) *
          ((B * qr.q ⟨k - 1 - i.1, by omega⟩ 0) * (A + sc.d 0) ^ i.1) =
        ∑ i : Fin k, (B * qr.q ⟨k - (i.1 + 1), by omega⟩ 0) * (A + sc.d 0) ^ (i.1 + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show (⟨k - 1 - i.1, by omega⟩ : Fin N) = ⟨k - (i.1 + 1), by omega⟩ from
          Fin.ext (by dsimp only; omega), pow_succ]; ring
    rw [hsum, pow_succ, show kf = ⟨k, hk⟩ from rfl]; ring

/-- Exact closed-form polynomial state rollout $x_k = \sum_{j=0}^{k-1} B u_{k-1-j} (A + d)^j$ for
`linearParametricProblem` with $x_0 = 0$. -/
theorem linearParametric_rollout_x (N : ℕ) (A B : ℝ)
    (g : Fin N → Vec 1 → Vec 1 → Vec 1 → Vec 1 → Vec 1) (dLo dHi : ℝ)
    (qr : PolicyParam N 1 1) (sc : Scenario N 1 1) {k : ℕ} (hk : k ≤ N) :
    ((linearParametricProblem N A B 0 g dLo dHi).rollout qr sc).x ⟨k, Nat.lt_succ_of_le hk⟩ 0 =
      ∑ j : Fin k, (B * qr.q ⟨k - 1 - j.1, by omega⟩ 0) * (A + sc.d 0) ^ j.1 := by
  simpa using linearParametric_rollout_x_general N A B 0 g dLo dHi qr sc hk

/-- Five-stage control sequence $(u_0, u_1, u_2, u_3, u_4) = (-1, 1, -1, -1, 1)$. -/
def specialControl : Fin 5 → ℝ
  | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -1 | ⟨4, _⟩ => 1
/-- Policy parameter $(\mathbf{q}, 0)$ encoding `specialControl` for `interiorWorstCaseProblem`. -/
def specialPolicyParam : PolicyParam 5 1 1 :=
  PolicyParam.mk' (WithLp.toLp 2 fun k : Fin 5 ↦ scalarVec (specialControl k)) 0
/-- Definitional unfolding of `specialPolicyParam`. -/
theorem specialPolicyParam_def : specialPolicyParam =
    PolicyParam.mk' (WithLp.toLp 2 fun k : Fin 5 ↦ scalarVec (specialControl k)) 0 := by
  unfold specialPolicyParam; rfl
/-- Epigraph-augmented parameter $((\mathbf{q}, 0), 0)$ for `interiorWorstCaseProblem`. -/
def specialAugParam : AugmentedParam 5 1 1 := AugmentedParam.mk' specialPolicyParam 0
/-- Definitional unfolding of `specialAugParam`. -/
theorem specialAugParam_def : specialAugParam = AugmentedParam.mk' specialPolicyParam 0 := by
  unfold specialAugParam; rfl
/-- Fourth-order polynomial $\sum_{j=0}^4 u_{4-j}(-0.5 + d)^j$ evaluated along `specialControl`. -/
def specialPoly (d : ℝ) : ℝ :=
  ∑ j : Fin 5, specialControl ⟨4 - j.1, by omega⟩ * (-0.5 + d) ^ j.1
/-- Definitional unfolding of `specialPoly`. -/
theorem specialPoly_def (d : ℝ) :
    specialPoly d = ∑ j : Fin 5, specialControl ⟨4 - j.1, by omega⟩ * (-0.5 + d) ^ j.1 := by
  unfold specialPoly; rfl

/-- Expanded polynomial form `specialPoly d = 1 - s - s^2 + s^3 - s^4` with `s = d - 0.5`. -/
theorem specialPoly_eq (d : ℝ) :
    specialPoly d = 1 - (d - 0.5) - (d - 0.5) ^ 2 + (d - 0.5) ^ 3 - (d - 0.5) ^ 4 := by
  simp [specialPoly, Fin.sum_univ_five, specialControl]; ring
/-- Boundary value `specialPoly (-0.5) = -1`. -/
theorem specialPoly_neg_half : specialPoly (-0.5) = -1 := by rw [specialPoly_eq]; norm_num
/-- Boundary value `specialPoly 0.5 = 1`. -/
theorem specialPoly_pos_half : specialPoly 0.5 = 1 := by rw [specialPoly_eq]; norm_num
/-- Interior value `specialPoly 0.2 = 1.1749 > 1`. -/
theorem specialPoly_point_two : specialPoly 0.2 = 1.1749 := by rw [specialPoly_eq]; norm_num

/-- First derivative of `specialPoly`: $p'(d) = -1 - 2s + 3s^2 - 4s^3$ where $s = d - 0.5$. -/
theorem hasDerivAt_specialPoly (d : ℝ) :
    HasDerivAt specialPoly
      (-1 - 2 * (d - 0.5) + 3 * (d - 0.5) ^ 2 - 4 * (d - 0.5) ^ 3) d := by
  rw [show specialPoly = fun x : ℝ ↦
      1 - (x - 0.5) - (x - 0.5) ^ 2 + (x - 0.5) ^ 3 - (x - 0.5) ^ 4 from funext specialPoly_eq]
  have hs : HasDerivAt (fun x : ℝ ↦ x - 0.5) 1 d := (hasDerivAt_id d).sub_const 0.5
  have h := ((((hasDerivAt_const d (1 : ℝ)).sub hs).sub (hs.pow 2)).add (hs.pow 3)).sub (hs.pow 4)
  convert h using 1; ring

/-- Derivative formula `deriv specialPoly d = -1 - 2s + 3s^2 - 4s^3` with `s = d - 0.5`. -/
theorem deriv_specialPoly (d : ℝ) :
    deriv specialPoly d = -1 - 2 * (d - 0.5) + 3 * (d - 0.5) ^ 2 - 4 * (d - 0.5) ^ 3 :=
  (hasDerivAt_specialPoly d).deriv

/-- Second derivative of `specialPoly`: $p''(d) = -2 + 6s - 12s^2$ where $s = d - 0.5$. -/
theorem hasDerivAt_deriv_specialPoly (d : ℝ) :
    HasDerivAt (deriv specialPoly) (-2 + 6 * (d - 0.5) - 12 * (d - 0.5) ^ 2) d := by
  rw [show deriv specialPoly = fun x : ℝ ↦
      -1 - 2 * (x - 0.5) + 3 * (x - 0.5) ^ 2 - 4 * (x - 0.5) ^ 3 from funext deriv_specialPoly]
  have hs : HasDerivAt (fun x : ℝ ↦ x - 0.5) 1 d := (hasDerivAt_id d).sub_const 0.5
  have h := (((hasDerivAt_const d (-1 : ℝ)).sub (hs.const_mul 2)).add
    ((hs.pow 2).const_mul 3)).sub ((hs.pow 3).const_mul 4)
  convert h using 1; ring

/-- Strict negativity of the second derivative $p''(d) = -12(s - 1/4)^2 - 5/4 < 0$ everywhere. -/
theorem deriv2_specialPoly_neg (d : ℝ) : deriv^[2] specialPoly d < 0 := by
  change deriv (deriv specialPoly) d < 0
  rw [(hasDerivAt_deriv_specialPoly d).deriv]; nlinarith [sq_nonneg (d - 0.5 - 1 / 4)]

private lemma continuous_specialPoly : Continuous specialPoly := by
  rw [show specialPoly = fun x : ℝ ↦
      1 - (x - 0.5) - (x - 0.5) ^ 2 + (x - 0.5) ^ 3 - (x - 0.5) ^ 4 from funext specialPoly_eq]
  fun_prop

/-- `specialPoly` is strictly concave on all of $\mathbb{R}$. -/
theorem specialPoly_strictConcaveOn : StrictConcaveOn ℝ Set.univ specialPoly :=
  strictConcaveOn_univ_of_deriv2_neg continuous_specialPoly deriv2_specialPoly_neg

/-- `specialPoly` attains a unique global maximum $d^*$ on $[-0.5, 0.5]$, and this maximizer lies
strictly in $(0.15, 0.2)$ (in particular $d^* \notin \{-0.5, 0.5\}$), with strictly larger value
than at both endpoints. -/
theorem exists_unique_max_specialPoly_interior :
    (∃! dStar : ℝ, dStar ∈ Set.Icc (-0.5 : ℝ) 0.5 ∧
        IsMaxOn specialPoly (Set.Icc (-0.5 : ℝ) 0.5) dStar) ∧
      ∀ dStar ∈ Set.Icc (-0.5 : ℝ) 0.5,
        IsMaxOn specialPoly (Set.Icc (-0.5 : ℝ) 0.5) dStar →
          dStar ∈ Set.Ioo (0.15 : ℝ) 0.2 ∧ dStar ≠ -0.5 ∧ dStar ≠ 0.5 ∧
            specialPoly (-0.5) < specialPoly dStar ∧ specialPoly 0.5 < specialPoly dStar := by
  have huniq : ∀ {d₁ d₂ : ℝ},
      d₁ ∈ Set.Icc (-0.5 : ℝ) 0.5 → IsMaxOn specialPoly (Set.Icc (-0.5 : ℝ) 0.5) d₁ →
      d₂ ∈ Set.Icc (-0.5 : ℝ) 0.5 → IsMaxOn specialPoly (Set.Icc (-0.5 : ℝ) 0.5) d₂ →
      d₁ = d₂ := by
    intro d₁ d₂ hd₁ hm₁ hd₂ hm₂; by_contra hne
    have hmid : (0.5 : ℝ) * d₁ + (0.5 : ℝ) * d₂ ∈ Set.Icc (-0.5 : ℝ) 0.5 :=
      ⟨by linarith [hd₁.1, hd₂.1], by linarith [hd₁.2, hd₂.2]⟩
    have hstrict := specialPoly_strictConcaveOn.2 (mem_univ d₁) (mem_univ d₂) hne
      (by norm_num : (0 : ℝ) < 0.5) (by norm_num : (0 : ℝ) < 0.5) (by norm_num)
    have hle1 : specialPoly ((0.5 : ℝ) * d₁ + (0.5 : ℝ) * d₂) ≤ specialPoly d₁ :=
      isMaxOn_iff.1 hm₁ _ hmid
    have heq : specialPoly d₁ = specialPoly d₂ :=
      le_antisymm (isMaxOn_iff.1 hm₂ d₁ hd₁) (isMaxOn_iff.1 hm₁ d₂ hd₂)
    simp only [smul_eq_mul] at hstrict; linarith
  have hchar : ∀ dStar ∈ Set.Icc (-0.5 : ℝ) 0.5,
      IsMaxOn specialPoly (Set.Icc (-0.5 : ℝ) 0.5) dStar →
        dStar ∈ Set.Ioo (0.15 : ℝ) 0.2 ∧ dStar ≠ -0.5 ∧ dStar ≠ 0.5 ∧
          specialPoly (-0.5) < specialPoly dStar ∧ specialPoly 0.5 < specialPoly dStar := by
    intro dStar hdStar hmax
    have hge02 : (1.1749 : ℝ) ≤ specialPoly dStar := by
      rw [← specialPoly_point_two]; exact isMaxOn_iff.1 hmax 0.2 (by norm_num)
    have hlt_lo : specialPoly (-0.5) < specialPoly dStar := by rw [specialPoly_neg_half]; linarith
    have hlt_hi : specialPoly 0.5 < specialPoly dStar := by rw [specialPoly_pos_half]; linarith
    have hne_lo : dStar ≠ -0.5 := fun h ↦ by rw [h] at hlt_lo; exact lt_irrefl _ hlt_lo
    have hne_hi : dStar ≠ 0.5 := fun h ↦ by rw [h] at hlt_hi; exact lt_irrefl _ hlt_hi
    have hmem_Ioo : dStar ∈ Set.Ioo (-0.5 : ℝ) 0.5 :=
      ⟨lt_of_le_of_ne hdStar.1 hne_lo.symm, lt_of_le_of_ne hdStar.2 hne_hi⟩
    have hd0 : deriv specialPoly dStar = 0 :=
      (hmax.isLocalMax (Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2)).deriv_eq_zero
    have hanti : StrictAnti (deriv specialPoly) := strictAnti_of_deriv_neg fun x ↦ by
      change deriv^[2] specialPoly x < 0; exact deriv2_specialPoly_neg x
    have hpos15 : 0 < deriv specialPoly 0.15 := by rw [deriv_specialPoly]; norm_num
    have hneg20 : deriv specialPoly 0.2 < 0 := by rw [deriv_specialPoly]; norm_num
    have hgt15 : (0.15 : ℝ) < dStar := by
      by_contra hle; push Not at hle; have := hanti.antitone hle; linarith
    have hlt20 : dStar < (0.2 : ℝ) := by
      by_contra hge; push Not at hge; have := hanti.antitone hge; linarith
    exact ⟨⟨hgt15, hlt20⟩, hne_lo, hne_hi, hlt_lo, hlt_hi⟩
  obtain ⟨dStar, hdStar, hmax⟩ := (isCompact_Icc (a := (-0.5 : ℝ)) (b := 0.5)).exists_isMaxOn
    ⟨0, by norm_num⟩ continuous_specialPoly.continuousOn
  exact ⟨⟨dStar, ⟨hdStar, hmax⟩, fun d' ⟨hd', hm'⟩ ↦ huniq hd' hm' hdStar hmax⟩, hchar⟩

/-- Stage constraint constraining $x_5 = f_4(x_4, u_4, w_4, d) \le 0$ at $k = 4$ and $0$ for
$k < 4$. -/
def interiorWorstCaseConstraint (k : Fin 5) (x u _w d : Vec 1) : Vec 1 :=
  if k = Fin.last 4 then scalarVec ((-0.5 + d 0) * x 0 + u 0) else 0
/-- Definitional unfolding of `interiorWorstCaseConstraint`. -/
theorem interiorWorstCaseConstraint_def (k : Fin 5) (x u w d : Vec 1) :
    interiorWorstCaseConstraint k x u w d =
      if k = Fin.last 4 then scalarVec ((-0.5 + d 0) * x 0 + u 0) else 0 := by
  unfold interiorWorstCaseConstraint; rfl

/-- Concrete five-stage `RobustControlProblem` with $A = -0.5$, $B = 1$, $x_0 = 0$,
$w_k \in \{0\}$, $d \in [-0.5, 0.5]$, and terminal state constraint $x_5 \le 0$ via $g_4 = f_4$. -/
def interiorWorstCaseProblem : RobustControlProblem 5 1 1 1 1 1 1 1 :=
  linearParametricProblem 5 (-0.5) 1 0 interiorWorstCaseConstraint (-0.5) 0.5
/-- Definitional unfolding of `interiorWorstCaseProblem`. -/
theorem interiorWorstCaseProblem_def : interiorWorstCaseProblem =
    linearParametricProblem 5 (-0.5) 1 0 interiorWorstCaseConstraint (-0.5) 0.5 := by
  unfold interiorWorstCaseProblem; rfl

/-- Along `specialPolicyParam`, the final state $x_5$ of `interiorWorstCaseProblem` equals
`specialPoly (sc.d 0)`. -/
theorem interiorWorstCaseProblem_rollout_last (sc : Scenario 5 1 1) :
    (interiorWorstCaseProblem.rollout specialPolicyParam sc).x (Fin.last 5) 0 =
      specialPoly (sc.d 0) := by
  have h := linearParametric_rollout_x 5 (-0.5) 1 interiorWorstCaseConstraint (-0.5) 0.5
    specialPolicyParam sc (k := 5) le_rfl
  simpa [interiorWorstCaseProblem, specialPoly, specialPolicyParam] using h

/-- Exact evaluation of the aggregated SIP constraint of `interiorWorstCaseProblem` at
`specialAugParam`: $G = \max(0, \mathrm{specialPoly}(d))$. -/
theorem interiorWorstCaseProblem_aggConstraint (sc : Scenario 5 1 1) :
    interiorWorstCaseProblem.aggConstraint
      (interiorWorstCaseProblem.rollout specialPolicyParam sc) sc 0 =
        max 0 (specialPoly (sc.d 0)) := by
  let z := interiorWorstCaseProblem.rollout specialPolicyParam sc
  have hcost : interiorWorstCaseProblem.horizonCost z sc = 0 := by
    rw [RobustControlProblem.horizonCost_def]
    simp [interiorWorstCaseProblem, linearParametricProblem]
  have hlast : interiorWorstCaseProblem.stageConstraint (Fin.last 4)
      (z.x (Fin.last 4).castSucc) (z.u (Fin.last 4)) (sc.w (Fin.last 4)) sc.d 0 =
      specialPoly (sc.d 0) := by
    have hsucc := congrArg (fun v : Vec 1 ↦ v 0)
      (interiorWorstCaseProblem.rollout_x_succ specialPolicyParam sc (Fin.last 4))
    have hpoly := interiorWorstCaseProblem_rollout_last sc
    change (-0.5 + sc.d 0) * z.x (Fin.last 4).castSucc 0 + z.u (Fin.last 4) 0 = _
    have hdyn : (-0.5 + sc.d 0) * z.x (Fin.last 4).castSucc 0 + z.u (Fin.last 4) 0 =
        z.x (Fin.last 4).succ 0 := by
      have h' : z.x (Fin.last 4).succ 0 =
          (-0.5 + sc.d 0) * z.x (Fin.last 4).castSucc 0 + 1 * z.u (Fin.last 4) 0 := hsucc
      linarith
    rw [hdyn]; simpa [z, Fin.succ_last] using hpoly
  apply le_antisymm
  · rw [RobustControlProblem.aggConstraint_le_iff]
    refine ⟨by rw [hcost]; simp, fun k h ↦ ?_⟩
    rw [Fin.eq_zero h]
    by_cases hk : k = Fin.last 4
    · subst hk; rw [hlast]; exact le_max_right _ _
    · change (interiorWorstCaseConstraint k (z.x k.castSucc) (z.u k) (sc.w k) sc.d) 0 ≤ _
      simp only [interiorWorstCaseConstraint, hk, ↓reduceIte, PiLp.zero_apply]
      exact le_max_left _ _
  · refine max_le (by simpa [hcost] using
      interiorWorstCaseProblem.horizonCost_sub_le_aggConstraint z sc 0) ?_
    rw [← hlast]
    exact interiorWorstCaseProblem.stageConstraint_le_aggConstraint z sc 0 (Fin.last 4) 0

/-- `interiorWorstCaseProblem` satisfies `IsC1Problem`. -/
theorem interiorWorstCaseProblem_isC1Problem : interiorWorstCaseProblem.IsC1Problem where
  contDiff_dynamics _ := contDiff_piLp' 2 fun _ ↦
    ((contDiff_const.add (contDiff_stageD_coord 0)).mul (contDiff_stageX_coord 0)).add
      (contDiff_const.mul (contDiff_stageU_coord 0))
  contDiff_policy k := (contDiff_piLp_apply 2 (i := Fin.last k.1)).comp
    (contDiff_withLp_fst.comp contDiff_withLp_snd)
  contDiff_terminalCost := contDiff_const
  contDiff_stageCost _ := contDiff_const
  contDiff_stageConstraint k := by
    by_cases hk : k = Fin.last 4
    · subst hk; refine contDiff_piLp' 2 fun _ ↦ ?_
      change ContDiff ℝ 1 fun v : StageInput 1 1 1 1 ↦ (-0.5 + v.d 0) * v.x 0 + v.u 0
      exact ((contDiff_const.add (contDiff_stageD_coord 0)).mul (contDiff_stageX_coord 0)).add
        (contDiff_stageU_coord 0)
    · have hfun : (fun v : StageInput 1 1 1 1 ↦
          interiorWorstCaseProblem.stageConstraint k v.x v.u v.w v.d) = fun _ ↦ 0 :=
        funext fun v ↦ by
          change interiorWorstCaseConstraint k v.x v.u v.w v.d = 0
          simp only [interiorWorstCaseConstraint, hk, ↓reduceIte]
      rw [hfun]; exact contDiff_const

/-- `interiorWorstCaseProblem` satisfies `IsCompactUncertainty`. -/
theorem interiorWorstCaseProblem_isCompactUncertainty :
    interiorWorstCaseProblem.IsCompactUncertainty :=
  ⟨⟨0, rfl⟩, isCompact_singleton,
    ⟨scalarVec 0, by norm_num [interiorWorstCaseProblem, linearParametricProblem]⟩,
    isCompact_vec1_Icc (-0.5) 0.5⟩

/-- A worst-case scenario exists for `interiorWorstCaseProblem` at `specialAugParam`. -/
theorem interiorWorstCaseProblem_exists_worstCase :
    ∃ sc, interiorWorstCaseProblem.IsWorstCaseScenario specialAugParam sc :=
  interiorWorstCaseProblem_isC1Problem.exists_isWorstCaseScenario
    interiorWorstCaseProblem_isCompactUncertainty specialAugParam

/-- Every worst-case scenario of `interiorWorstCaseProblem` at `specialAugParam` has its constant
uncertainty component $d$ strictly inside $(0.15, 0.2)$. -/
theorem interiorWorstCaseProblem_worstCase_mem_Ioo {sc : Scenario 5 1 1}
    (hw : interiorWorstCaseProblem.IsWorstCaseScenario specialAugParam sc) :
    sc.d 0 ∈ Set.Ioo (0.15 : ℝ) 0.2 := by
  rw [RobustControlProblem.isWorstCaseScenario_iff,
    RobustControlProblem.mem_uncertaintySet_iff] at hw
  rcases hw with ⟨⟨_, hd_mem⟩, hmax⟩
  have hhd : sc.d 0 ∈ Set.Icc (-0.5 : ℝ) 0.5 := hd_mem
  let sc02 : Scenario 5 1 1 := Scenario.mk' 0 (scalarVec 0.2)
  have hsc02_mem : sc02 ∈ interiorWorstCaseProblem.uncertaintySet := by
    rw [RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff]
    exact ⟨fun _ ↦ rfl, by norm_num [sc02, interiorWorstCaseProblem, linearParametricProblem]⟩
  have hge02 := isMaxOn_iff.1 hmax sc02 hsc02_mem
  simp only [specialAugParam, AugmentedParam.qr_mk', AugmentedParam.γ_mk',
    interiorWorstCaseProblem_aggConstraint] at hge02
  rw [show specialPoly (sc02.d 0) = 1.1749 by simpa [sc02] using specialPoly_point_two] at hge02
  have hpos : 0 < specialPoly (sc.d 0) := by
    by_contra hle; push Not at hle; rw [max_eq_left hle] at hge02
    linarith [le_max_right (0 : ℝ) 1.1749]
  have hmax_poly : IsMaxOn specialPoly (Set.Icc (-0.5 : ℝ) 0.5) (sc.d 0) := by
    rw [isMaxOn_iff]; intro d' hd'
    let sc' : Scenario 5 1 1 := Scenario.mk' 0 (scalarVec d')
    have hsc'_mem : sc' ∈ interiorWorstCaseProblem.uncertaintySet := by
      rw [RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff]
      exact ⟨fun _ ↦ rfl,
        by simpa [sc', interiorWorstCaseProblem, linearParametricProblem] using hd'⟩
    have hle := isMaxOn_iff.1 hmax sc' hsc'_mem
    simp only [specialAugParam, AugmentedParam.qr_mk', AugmentedParam.γ_mk',
      interiorWorstCaseProblem_aggConstraint] at hle
    rw [max_eq_right hpos.le] at hle
    exact (le_max_right 0 (specialPoly d')).trans (by simpa [sc'] using hle)
  exact (exists_unique_max_specialPoly_interior.2 (sc.d 0) hhd hmax_poly).1

/-- Every worst-case scenario of `interiorWorstCaseProblem` at `specialAugParam` lies strictly in
the interior $(-0.5, 0.5)$ of the uncertainty interval $[-0.5, 0.5]$ (not on the boundary). -/
theorem interiorWorstCaseProblem_worstCase_in_interior {sc : Scenario 5 1 1}
    (hw : interiorWorstCaseProblem.IsWorstCaseScenario specialAugParam sc) :
    sc.d 0 ∈ Set.Ioo (-0.5 : ℝ) 0.5 := by
  have h := interiorWorstCaseProblem_worstCase_mem_Ioo hw
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end NotOnBoundary

/-! ### 2. Smooth Saturation and Unstable System -/

section UnstableSystem

/-- Smooth logistic saturation function $\beta_0 / (\beta_1 + \exp(\beta_2 u)) + \beta_3$. -/
noncomputable def smoothSat (β₀ β₁ β₂ β₃ u : ℝ) : ℝ := β₀ / (β₁ + Real.exp (β₂ * u)) + β₃
/-- Definitional unfolding of `smoothSat`. -/
theorem smoothSat_def (β₀ β₁ β₂ β₃ u : ℝ) :
    smoothSat β₀ β₁ β₂ β₃ u = β₀ / (β₁ + Real.exp (β₂ * u)) + β₃ := by
  unfold smoothSat; rfl
/-- When $\beta_1 > 0$, the denominator $\beta_1 + \exp(\beta_2 u)$ is strictly positive. -/
theorem smoothSat_denom_pos {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ u : ℝ) :
    0 < β₁ + Real.exp (β₂ * u) := add_pos hβ₁ (Real.exp_pos _)

/-- `smoothSat β₀ β₁ β₂ β₃` is $C^1$ on $\mathbb{R}$ whenever $\beta_1 > 0$. -/
theorem contDiff_smoothSat (β₀ : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ β₃ : ℝ) :
    ContDiff ℝ 1 (smoothSat β₀ β₁ β₂ β₃) := by
  have hdenom : ContDiff ℝ 1 (fun u : ℝ ↦ β₁ + Real.exp (β₂ * u)) :=
    contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact (contDiff_const.div hdenom fun u ↦ (smoothSat_denom_pos hβ₁ β₂ u).ne').add contDiff_const

/-- Strict open-interval range bound for `smoothSat` when $\beta_0 < 0$ and $\beta_1 > 0$:
$\beta_0 / \beta_1 + \beta_3 < \mathrm{smoothSat}(\beta_0, \beta_1, \beta_2, \beta_3, u) < \beta_3$.
-/
theorem smoothSat_mem_Ioo_of_neg {β₀ β₁ : ℝ} (hβ₀ : β₀ < 0) (hβ₁ : 0 < β₁) (β₂ β₃ u : ℝ) :
    β₀ / β₁ + β₃ < smoothSat β₀ β₁ β₂ β₃ u ∧ smoothSat β₀ β₁ β₂ β₃ u < β₃ := by
  have hexp := Real.exp_pos (β₂ * u); rw [smoothSat_def]
  refine ⟨?_, by linarith [div_neg_of_neg_of_pos hβ₀ (add_pos hβ₁ hexp)]⟩
  have hmul : β₀ * β₁⁻¹ < β₀ * (β₁ + Real.exp (β₂ * u))⁻¹ :=
    mul_lt_mul_of_neg_left (inv_strictAnti₀ hβ₁ (lt_add_of_pos_right β₁ hexp)) hβ₀
  simpa [div_eq_mul_inv] using add_lt_add_right hmul β₃

/-- Strict open-interval range bound for `smoothSat` when $\beta_0 > 0$ and $\beta_1 > 0$:
$\beta_3 < \mathrm{smoothSat}(\beta_0, \beta_1, \beta_2, \beta_3, u) < \beta_0 / \beta_1 + \beta_3$.
-/
theorem smoothSat_mem_Ioo_of_pos {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) (β₂ β₃ u : ℝ) :
    β₃ < smoothSat β₀ β₁ β₂ β₃ u ∧ smoothSat β₀ β₁ β₂ β₃ u < β₀ / β₁ + β₃ := by
  have hexp := Real.exp_pos (β₂ * u); rw [smoothSat_def]
  refine ⟨by linarith [div_pos hβ₀ (add_pos hβ₁ hexp)], ?_⟩
  have hmul : β₀ * (β₁ + Real.exp (β₂ * u))⁻¹ < β₀ * β₁⁻¹ :=
    mul_lt_mul_of_pos_left (inv_strictAnti₀ hβ₁ (lt_add_of_pos_right β₁ hexp)) hβ₀
  simpa [div_eq_mul_inv] using add_lt_add_right hmul β₃

/-- Smooth saturation used in the unstable system example with
$(\beta_0, \beta_1, \beta_2, \beta_3) = (-2.0229, 1, 1.2963, 1.01145)$. -/
noncomputable def unstableSat (u : ℝ) : ℝ := smoothSat (-2.0229) 1 1.2963 1.01145 u
/-- Definitional unfolding of `unstableSat`. -/
theorem unstableSat_def (u : ℝ) : unstableSat u = smoothSat (-2.0229) 1 1.2963 1.01145 u := by
  unfold unstableSat; rfl
/-- At zero argument, `unstableSat 0 = 0` because $-2.0229 / 2 + 1.01145 = 0$. -/
@[simp] theorem unstableSat_zero : unstableSat 0 = 0 := by
  simp only [unstableSat, smoothSat_def, mul_zero, Real.exp_zero]; norm_num

/-- Unstable parametric robust optimal control problem $x_{k+1} = 2.1 d x_k + u_k$ over horizon
$N \in \mathbb{N}$ with $x_0 = 0.5$, saturated affine feedback
$u_k = \mathrm{unstableSat}(r x_k + q_k)$, stage cost $u_k^2$, state constraints $0 \le x_k \le 1$,
$w_k \in \{0\}$, and $d \in [0.9, 1.1]$. -/
noncomputable def unstableSystemProblem (N : ℕ) : RobustControlProblem N 1 1 1 1 1 1 2 where
  initState := scalarVec 0.5
  dynamics _ x u _ d := scalarVec (2.1 * d 0 * x 0 + u 0)
  policy k xh qh r := scalarVec (unstableSat (r 0 * xh (Fin.last k.1) 0 + qh (Fin.last k.1) 0))
  terminalCost _ _ _ := 0
  stageCost _ _ u _ _ := (u 0) ^ 2
  stageConstraint _ x _ _ _ := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -x 0 else x 0 - 1
  distSet := {0}
  constDistSet := {d | d 0 ∈ Set.Icc (0.9 : ℝ) 1.1}

/-- `unstableSystemProblem N` satisfies `IsC1Problem` for every horizon $N \in \mathbb{N}$. -/
theorem unstableSystemProblem_isC1Problem (N : ℕ) : (unstableSystemProblem N).IsC1Problem where
  contDiff_dynamics _ := contDiff_piLp' 2 fun _ ↦
    ((contDiff_const.mul (contDiff_stageD_coord 0)).mul (contDiff_stageX_coord 0)).add
      (contDiff_stageU_coord 0)
  contDiff_policy k := contDiff_piLp' 2 fun _ ↦
    (contDiff_smoothSat (-2.0229) (by norm_num : (0 : ℝ) < 1) 1.2963 1.01145).comp
      (((contDiff_policyR_coord 0).mul (contDiff_policyX_last 0)).add (contDiff_policyQ_last 0))
  contDiff_terminalCost := contDiff_const
  contDiff_stageCost _ := (contDiff_stageU_coord 0).pow 2
  contDiff_stageConstraint _ := contDiff_piLp' 2 fun i ↦ by
    fin_cases i
    · exact (contDiff_stageX_coord 0).neg
    · exact (contDiff_stageX_coord 0).sub contDiff_const

/-- `unstableSystemProblem N` satisfies `IsCompactUncertainty` for every horizon $N$. -/
theorem unstableSystemProblem_isCompactUncertainty (N : ℕ) :
    (unstableSystemProblem N).IsCompactUncertainty :=
  ⟨⟨0, rfl⟩, isCompact_singleton,
    ⟨scalarVec 1, by norm_num [unstableSystemProblem]⟩, isCompact_vec1_Icc 0.9 1.1⟩

/-- Despite open-loop exponential instability, `unstableSystemProblem N` has uniformly bounded
trajectories over $\mathbb{W}^N \times \mathbb{D}$ and satisfies finite-horizon BIBO boundedness for
every policy parameter `qr` and every finite horizon $N \in \mathbb{N}$. -/
theorem unstableSystemProblem_bounded_trajectories (N : ℕ) :
    (unstableSystemProblem N).HasUniformBoundedTrajectories ∧
      ∀ qr : PolicyParam N 1 1, (unstableSystemProblem N).IsBIBOBounded qr :=
  ⟨(unstableSystemProblem_isC1Problem N).hasUniformBoundedTrajectories
      (unstableSystemProblem_isCompactUncertainty N),
    fun qr ↦ (unstableSystemProblem_isC1Problem N).isBIBOBounded qr⟩

/-- Open-loop ($u_k = 0$) state trajectory of $x_{k+1} = 2.1 d x_k$ from $x_0 = 0.5$ via
`Dynamics.stateRollout`. -/
def unstableOpenLoop (d : ℝ) (k : ℕ) : ℝ :=
  Dynamics.stateRollout (fun _ x _ ↦ 2.1 * d * x) (0.5 : ℝ) (fun _ ↦ (0 : ℝ)) k
/-- Definitional unfolding of `unstableOpenLoop`. -/
theorem unstableOpenLoop_def (d : ℝ) (k : ℕ) : unstableOpenLoop d k =
    Dynamics.stateRollout (fun _ x _ ↦ 2.1 * d * x) (0.5 : ℝ) (fun _ ↦ (0 : ℝ)) k := by
  unfold unstableOpenLoop; rfl

/-- Closed-form exponential formula $x_k = 0.5 (2.1 d)^k$ for the open-loop trajectory. -/
theorem unstable_openLoop_eq (d : ℝ) (k : ℕ) : unstableOpenLoop d k = 0.5 * (2.1 * d) ^ k := by
  induction k with
  | zero => simp [unstableOpenLoop]
  | succ k ih =>
    rw [unstableOpenLoop, Dynamics.stateRollout_succ]
    change 2.1 * d * unstableOpenLoop d k = _; rw [ih, pow_succ]; ring

/-- At zero policy parameter `qr = 0`, the saturated feedback rollout of `unstableSystemProblem N`
coincides with the open-loop exponential trajectory $0.5 (2.1 d)^k$ at every step $k \le N$. -/
theorem unstableSystemProblem_rollout_zero_x (N : ℕ) (sc : Scenario N 1 1) {k : ℕ} (hk : k ≤ N) :
    ((unstableSystemProblem N).rollout 0 sc).x ⟨k, Nat.lt_succ_of_le hk⟩ 0 =
      unstableOpenLoop (sc.d 0) k := by
  induction k with
  | zero => simp [unstableSystemProblem, unstableOpenLoop]
  | succ k ih =>
    let kf : Fin N := ⟨k, hk⟩
    have hstep := congrArg (fun v : Vec 1 ↦ v 0) ((unstableSystemProblem N).rollout_x_succ 0 sc kf)
    have hu : ((unstableSystemProblem N).rollout 0 sc).u kf 0 = 0 := by
      rw [RobustControlProblem.rollout_u_apply]
      change unstableSat (0 * ((unstableSystemProblem N).rollout 0 sc).x kf.castSucc 0 + 0) = 0
      simp
    rw [unstableOpenLoop, Dynamics.stateRollout_succ]
    change ((unstableSystemProblem N).rollout 0 sc).x kf.succ 0 =
      2.1 * sc.d 0 * unstableOpenLoop (sc.d 0) k
    rw [hstep]
    change 2.1 * sc.d 0 * ((unstableSystemProblem N).rollout 0 sc).x kf.castSucc 0 +
        ((unstableSystemProblem N).rollout 0 sc).u kf 0 = _
    rw [hu, add_zero]; exact congrArg (fun t ↦ 2.1 * sc.d 0 * t) (ih (Nat.le_of_succ_le hk))

/-- For every $d \in [0.9, 1.1]$, the open-loop trajectory $0.5 (2.1 d)^k$ diverges to $+\infty$. -/
theorem unstable_openLoop_tendsto_atTop {d : ℝ} (hd : d ∈ Set.Icc (0.9 : ℝ) 1.1) :
    Tendsto (fun k : ℕ ↦ (0.5 : ℝ) * (2.1 * d) ^ k) atTop atTop :=
  Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 0.5)
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith [hd.1] : (1 : ℝ) < 2.1 * d))

/-- Divergence to $+\infty$ of `unstableOpenLoop d` for every $d \in [0.9, 1.1]$. -/
theorem unstableOpenLoop_tendsto_atTop {d : ℝ} (hd : d ∈ Set.Icc (0.9 : ℝ) 1.1) :
    Tendsto (unstableOpenLoop d) atTop atTop := by
  rw [show unstableOpenLoop d = fun k : ℕ ↦ (0.5 : ℝ) * (2.1 * d) ^ k from
    funext (unstable_openLoop_eq d)]
  exact unstable_openLoop_tendsto_atTop hd

end UnstableSystem

end Papers.arxiv_2303_08540
