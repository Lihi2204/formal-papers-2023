module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James K. Alcala, Yat Tin Chow, Mahesh
   Sunkula, "Moving Anchor Extragradient Methods For Smooth Structured Minimax Problems",
   arXiv:2308.12359v3, https://arxiv.org/abs/2308.12359. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_12359/README.md.
-/

public import Papers.arxiv_2308_12359.MovingAnchorFEG
public import Papers.arxiv_2308_12359.ProximalMovingAnchor

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proximal Moving-Anchor Fast ExtraGradient Method (Modified FEG)

Proximal-point preconditioned moving-anchor Fast ExtraGradient (FEG) method for smooth
comonotone (including nonconvex-nonconcave negatively comonotone) minimax and variational problems
on real inner product and Hilbert spaces (`arXiv:2308.12359v3`, Section 6.2, commented out in
`main.tex`; the proximal resolvent foundations and modified EAG-V method live in
`ProximalMovingAnchor.lean`):

- The modified (proximal) FEG moving-anchor iterates (`proxMaFegState`, `proxMaFegIter`,
  `proxMaFegAnchor`, `proxMaFegHalf`, and standard schedule `proxMaFegStdIter`,
  `proxMaFegStdAnchor`, `proxMaFegStdHalf`), unified directly with the canonical parameter sequences
  `fegGenB`, `fegGenA`, `fegStdBeta`, `fegStdAlpha`, `fegStdRho` and Lyapunov functional
  `maFegLyapunov` from `MovingAnchorFEG`, with exact specialization at `t = 0`
  (`proxMaFegIter_zero_t_eq_maFegIter`, `proxMaFegAnchor_zero_t_eq_maFegAnchor`,
  `proxMaFegStdIter_zero_t_eq_maFegStdIter`).
- Relational trajectories (`IsProxMaFegTrajectory`) for the implicit proximal anchor equation on
  arbitrary real inner product spaces requiring only `IsMonotoneOperator H`
  (`proxMaFegRel_lyapunov_antitone`, `proxMaFegRel_convergence_rate`), with trajectory-local
  Lipschitz and comonotonicity hypotheses along the fixed initial point `z₀` matching
  `antitone_maFegLyapunov` 1-to-1.
- Hilbert-space `(I + t_k H)⁻¹` corollaries (`isProxMaFegTrajectory_proxMaFeg`,
  `proxMaFegLyapunov_antitone`, `proxMaFegLyapunov_antitone_of_monotone_continuous`,
  `proxMaFeg_convergence_rate`, `proxMaFeg_convergence_rate_of_monotone_continuous`,
  `proxMaFeg_isBigO_inv_sq`, `proxMaFeg_saddle_convergence_rate`).
- Concrete non-vacuity witness (`proxMaFeg_witness_satisfies_hypotheses`) on the
  nonconvex-nonconcave negative-comonotone benchmark `negComonotoneQuad (-1 / 3) 1` with strictly
  positive proximal parameter `t_k = 1` and monotone preconditioner `H = id` separating the
  proximal anchor step from the explicit anchor step.

## Main declarations

- **Modified (proximal) FEG definitions & `t = 0` recovery**: `proxMaFegState`, `proxMaFegIter`,
  `proxMaFegAnchor`, `proxMaFegHalf`, `proxMaFegStdIter`, `proxMaFegStdAnchor`, `proxMaFegStdHalf`,
  `proxMaFegIter_zero_t_eq_maFegIter`, `proxMaFegAnchor_zero_t_eq_maFegAnchor`,
  `proxMaFegStdIter_zero_t_eq_maFegStdIter`, `IsProxMaFegTrajectory`,
  `isProxMaFegTrajectory_proxMaFeg`.
- **Lyapunov monotonicity & `O(1 / k^2)` convergence rates**: `proxMaFegRel_lyapunov_antitone`,
  `proxMaFegRel_convergence_rate`, `proxMaFegLyapunov_antitone`,
  `proxMaFegLyapunov_antitone_of_monotone_continuous`, `proxMaFeg_convergence_rate`,
  `proxMaFeg_convergence_rate_of_monotone_continuous`, `proxMaFeg_isBigO_inv_sq`,
  `proxMaFeg_saddle_convergence_rate`.
- **Concrete non-vacuity witness**: `proxMaFeg_witness_satisfies_hypotheses`.

## Source correspondence

From `main.tex` (`arXiv:2308.12359v3`, Section 6.2, lines 657–691; commented out in `main.tex` and
absent from the compiled PDF):

- Definition 6.5 (lines 659–673, implicit anchor equation at line 666 and `(6.3)` at line 671):
  `proxMaFegState`, `proxMaFegIter`, `proxMaFegAnchor`, `proxMaFegHalf`, `proxMaFegStdIter`,
  `proxMaFegIter_zero_t_eq_maFegIter`, `proxMaFegAnchor_zero_t_eq_maFegAnchor`,
  `proxMaFegStdIter_zero_t_eq_maFegStdIter`, `IsProxMaFegTrajectory`,
  `isProxMaFegTrajectory_proxMaFeg`.
- Lemma 6.6 (lines 675–687): `proxMaFegRel_lyapunov_antitone`, `proxMaFegLyapunov_antitone`,
  `proxMaFegLyapunov_antitone_of_monotone_continuous`.
- Theorem 6.7 (lines 689–691): `proxMaFegRel_convergence_rate`, `proxMaFeg_convergence_rate`,
  `proxMaFeg_convergence_rate_of_monotone_continuous`, `proxMaFeg_isBigO_inv_sq`,
  `proxMaFeg_saddle_convergence_rate`.
  (Inherits the Section 5 `- ρ_{k+1}` step-parameter convention and closed endpoint
  `α_k ≤ 1 / R_k` documented in `MovingAnchorFEG.lean` and `README.md`.)
-/

@[expose] public section

noncomputable section

open Asymptotics Filter InnerProductSpace Set Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2308_12359

section ProximalFEG

section AlgorithmDefs

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- Joint iterate-anchor state `(z^k, zBar^k)` of the modified (proximal) FEG algorithm with
moving anchor, parameterized by schedules `β α ρ : ℕ → ℝ` and canonical weight `fegGenB β`. -/
def proxMaFegState (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) : ℕ → Z × Z
  | 0 => (z₀, z₀)
  | k + 1 =>
      let z := (proxMaFegState G H β α ρ c₀ δ t z₀ k).1
      let zBar := (proxMaFegState G H β α ρ c₀ δ t z₀ k).2
      let zHalf := z + β k • (zBar - z) - ((1 - β k) * (α k + 2 * ρ k)) • G z
      let zNext := z + β k • (zBar - z) - α k • G zHalf - ((1 - β k) * (2 * ρ k)) • G z
      let γNext := anchorGamma (fegGenB β) (cSeq c₀ δ) δ (k + 1)
      let zBarNext := proxAnchorStep (t k) γNext H zBar (G zNext)
      (zNext, zBarNext)

/-- Stepwise definitional equation for `proxMaFegState`. -/
theorem proxMaFegState_def (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    ∀ k : ℕ, proxMaFegState G H β α ρ c₀ δ t z₀ k =
      match k with
      | 0 => (z₀, z₀)
      | m + 1 =>
          let z := (proxMaFegState G H β α ρ c₀ δ t z₀ m).1
          let zBar := (proxMaFegState G H β α ρ c₀ δ t z₀ m).2
          let zHalf := z + β m • (zBar - z) - ((1 - β m) * (α m + 2 * ρ m)) • G z
          let zNext := z + β m • (zBar - z) - α m • G zHalf - ((1 - β m) * (2 * ρ m)) • G z
          let γNext := anchorGamma (fegGenB β) (cSeq c₀ δ) δ (m + 1)
          (zNext, proxAnchorStep (t m) γNext H zBar (G zNext))
  | 0 => rfl
  | _ + 1 => rfl

/-- Primal iterate sequence `z^k` of the modified (proximal) FEG algorithm with moving anchor. -/
def proxMaFegIter (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  (proxMaFegState G H β α ρ c₀ δ t z₀ k).1

/-- Definitional unfolding of `proxMaFegIter`. -/
theorem proxMaFegIter_def (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    proxMaFegIter G H β α ρ c₀ δ t z₀ k = (proxMaFegState G H β α ρ c₀ δ t z₀ k).1 := rfl

/-- Moving-anchor sequence `zBar^k` of the modified (proximal) FEG algorithm with moving anchor. -/
def proxMaFegAnchor (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  (proxMaFegState G H β α ρ c₀ δ t z₀ k).2

/-- Definitional unfolding of `proxMaFegAnchor`. -/
theorem proxMaFegAnchor_def (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    proxMaFegAnchor G H β α ρ c₀ δ t z₀ k = (proxMaFegState G H β α ρ c₀ δ t z₀ k).2 := rfl

/-- Extragradient midpoint sequence `z^{k + 1/2}` of the modified (proximal) FEG algorithm with
moving anchor. -/
def proxMaFegHalf (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  proxMaFegIter G H β α ρ c₀ δ t z₀ k +
    β k • (proxMaFegAnchor G H β α ρ c₀ δ t z₀ k - proxMaFegIter G H β α ρ c₀ δ t z₀ k) -
    ((1 - β k) * (α k + 2 * ρ k)) • G (proxMaFegIter G H β α ρ c₀ δ t z₀ k)

/-- Definitional unfolding of `proxMaFegHalf`. -/
theorem proxMaFegHalf_def (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    proxMaFegHalf G H β α ρ c₀ δ t z₀ k =
      proxMaFegIter G H β α ρ c₀ δ t z₀ k +
        β k • (proxMaFegAnchor G H β α ρ c₀ δ t z₀ k - proxMaFegIter G H β α ρ c₀ δ t z₀ k) -
        ((1 - β k) * (α k + 2 * ρ k)) • G (proxMaFegIter G H β α ρ c₀ δ t z₀ k) := rfl

/-- Pointwise evaluation formula for `proxMaFegHalf`. -/
@[simp, grind =]
theorem proxMaFegHalf_apply (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    proxMaFegHalf G H β α ρ c₀ δ t z₀ k =
      proxMaFegIter G H β α ρ c₀ δ t z₀ k +
        β k • (proxMaFegAnchor G H β α ρ c₀ δ t z₀ k - proxMaFegIter G H β α ρ c₀ δ t z₀ k) -
        ((1 - β k) * (α k + 2 * ρ k)) • G (proxMaFegIter G H β α ρ c₀ δ t z₀ k) := rfl

/-- Initial iterate `proxMaFegIter ... 0 = z₀`. -/
@[simp, grind =]
theorem proxMaFegIter_zero (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    proxMaFegIter G H β α ρ c₀ δ t z₀ 0 = z₀ := rfl

/-- Initial anchor `proxMaFegAnchor ... 0 = z₀`. -/
@[simp, grind =]
theorem proxMaFegAnchor_zero (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    proxMaFegAnchor G H β α ρ c₀ δ t z₀ 0 = z₀ := rfl

/-- Stepwise primal update formula for `proxMaFegIter`. -/
@[simp, grind =]
theorem proxMaFegIter_succ (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1) =
      proxMaFegIter G H β α ρ c₀ δ t z₀ k +
        β k • (proxMaFegAnchor G H β α ρ c₀ δ t z₀ k - proxMaFegIter G H β α ρ c₀ δ t z₀ k) -
        α k • G (proxMaFegHalf G H β α ρ c₀ δ t z₀ k) -
        ((1 - β k) * (2 * ρ k)) • G (proxMaFegIter G H β α ρ c₀ δ t z₀ k) :=
  rfl

/-- Stepwise proximal moving-anchor update formula for `proxMaFegAnchor`:
`zBar^{k+1} = (I + t_k H)⁻¹(zBar^k + γ_{k+1} • G(z^{k+1}) + t_k • H(zBar^k))`. -/
@[simp, grind =]
theorem proxMaFegAnchor_succ (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    proxMaFegAnchor G H β α ρ c₀ δ t z₀ (k + 1) =
      proxAnchorStep (t k) (anchorGamma (fegGenB β) (cSeq c₀ δ) δ (k + 1)) H
        (proxMaFegAnchor G H β α ρ c₀ δ t z₀ k)
        (G (proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1))) :=
  rfl

/-- Standard constant-parameter (`β_k = 1 / (k + 1)`, `α_k = 1 / R`, `ρ_k = ρ`) primal iterate
sequence for proximal moving-anchor FEG. -/
def proxMaFegStdIter (G H : Z → Z) (R ρ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  proxMaFegIter G H fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ t z₀ k

/-- Definitional unfolding of `proxMaFegStdIter`. -/
theorem proxMaFegStdIter_def (G H : Z → Z) (R ρ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    proxMaFegStdIter G H R ρ c₀ δ t z₀ =
      proxMaFegIter G H fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ t z₀ := rfl

/-- Standard constant-parameter moving-anchor sequence for proximal FEG. -/
def proxMaFegStdAnchor (G H : Z → Z) (R ρ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  proxMaFegAnchor G H fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ t z₀ k

/-- Definitional unfolding of `proxMaFegStdAnchor`. -/
theorem proxMaFegStdAnchor_def (G H : Z → Z) (R ρ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    proxMaFegStdAnchor G H R ρ c₀ δ t z₀ =
      proxMaFegAnchor G H fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ t z₀ := rfl

/-- Standard constant-parameter midpoint sequence for proximal FEG. -/
def proxMaFegStdHalf (G H : Z → Z) (R ρ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  proxMaFegHalf G H fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ t z₀ k

/-- Definitional unfolding of `proxMaFegStdHalf`. -/
theorem proxMaFegStdHalf_def (G H : Z → Z) (R ρ c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z) :
    proxMaFegStdHalf G H R ρ c₀ δ t z₀ =
      proxMaFegHalf G H fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ t z₀ := rfl

/-- Relational specification of a coupled primal-anchor trajectory `(z, zBar)` satisfying the
modified (proximal) moving-anchor FEG equations with implicit proximal anchor relation
`zBar k - zBar (k + 1) = -(γ_{k+1} • G(z (k + 1))) - t k • (H (zBar k) - H (zBar (k + 1)))`. -/
def IsProxMaFegTrajectory (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ) (z₀ : Z)
    (z zBar : ℕ → Z) : Prop :=
  z 0 = z₀ ∧ zBar 0 = z₀ ∧
    ∀ k : ℕ,
      (let zHalf := z k + β k • (zBar k - z k) - ((1 - β k) * (α k + 2 * ρ k)) • G (z k)
       z (k + 1) = z k + β k • (zBar k - z k) - α k • G zHalf -
         ((1 - β k) * (2 * ρ k)) • G (z k)) ∧
      zBar k - zBar (k + 1) =
        -(anchorGamma (fegGenB β) (cSeq c₀ δ) δ (k + 1) • G (z (k + 1))) -
          t k • (H (zBar k) - H (zBar (k + 1)))

/-- Definitional unfolding of `IsProxMaFegTrajectory`. -/
theorem isProxMaFegTrajectory_def (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ t : ℕ → ℝ)
    (z₀ : Z) (z zBar : ℕ → Z) :
    IsProxMaFegTrajectory G H β α ρ c₀ δ t z₀ z zBar =
      (z 0 = z₀ ∧ zBar 0 = z₀ ∧
        ∀ k : ℕ,
          (let zHalf := z k + β k • (zBar k - z k) - ((1 - β k) * (α k + 2 * ρ k)) • G (z k)
           z (k + 1) = z k + β k • (zBar k - z k) - α k • G zHalf -
             ((1 - β k) * (2 * ρ k)) • G (z k)) ∧
          zBar k - zBar (k + 1) =
            -(anchorGamma (fegGenB β) (cSeq c₀ δ) δ (k + 1) • G (z (k + 1))) -
              t k • (H (zBar k) - H (zBar (k + 1)))) := rfl

/-- Equivalence characterization of `IsProxMaFegTrajectory`. -/
@[simp, grind =]
theorem isProxMaFegTrajectory_iff {G H : Z → Z} {β α ρ : ℕ → ℝ} {c₀ : ℝ} {δ t : ℕ → ℝ}
    {z₀ : Z} {z zBar : ℕ → Z} :
    IsProxMaFegTrajectory G H β α ρ c₀ δ t z₀ z zBar ↔
      z 0 = z₀ ∧ zBar 0 = z₀ ∧
        ∀ k : ℕ,
          (let zHalf := z k + β k • (zBar k - z k) - ((1 - β k) * (α k + 2 * ρ k)) • G (z k)
           z (k + 1) = z k + β k • (zBar k - z k) - α k • G zHalf -
             ((1 - β k) * (2 * ρ k)) • G (z k)) ∧
          zBar k - zBar (k + 1) =
            -(anchorGamma (fegGenB β) (cSeq c₀ δ) δ (k + 1) • G (z (k + 1))) -
              t k • (H (zBar k) - H (zBar (k + 1))) := Iff.rfl

end AlgorithmDefs

section ZeroProximalReduction

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private theorem proxMaFeg_zero_t_eq_maFeg (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ : Z) (k : ℕ) :
    let γ := anchorGamma (fegGenB β) (cSeq c₀ δ) δ
    proxMaFegIter G H β α ρ c₀ δ (fun _ ↦ 0) z₀ k = maFegIter G β α ρ γ z₀ k ∧
      proxMaFegAnchor G H β α ρ c₀ δ (fun _ ↦ 0) z₀ k = maFegAnchor G β α ρ γ z₀ k := by
  intro γ
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      have hIter : proxMaFegIter G H β α ρ c₀ δ (fun _ ↦ 0) z₀ (k + 1) =
          maFegIter G β α ρ γ z₀ (k + 1) := by
        rw [proxMaFegIter_succ, proxMaFegHalf_apply, ih.1, ih.2, maFegIter_succ, maFegHalf_eq]
      refine ⟨hIter, ?_⟩
      rw [proxMaFegAnchor_succ, proxAnchorStep_zero_left, ih.2, hIter, maFegAnchor_succ]

/-- Setting `t = fun _ ↦ 0` in `proxMaFegIter` recovers the explicit moving-anchor FEG iterate
sequence `maFegIter` identically. -/
theorem proxMaFegIter_zero_t_eq_maFegIter (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ : Z) (k : ℕ) :
    proxMaFegIter G H β α ρ c₀ δ (fun _ ↦ 0) z₀ k =
      maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k :=
  (proxMaFeg_zero_t_eq_maFeg G H β α ρ c₀ δ z₀ k).1

/-- Setting `t = fun _ ↦ 0` in `proxMaFegAnchor` recovers the explicit moving-anchor FEG anchor
sequence `maFegAnchor` identically. -/
theorem proxMaFegAnchor_zero_t_eq_maFegAnchor (G H : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ)
    (δ : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    proxMaFegAnchor G H β α ρ c₀ δ (fun _ ↦ 0) z₀ k =
      maFegAnchor G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k :=
  (proxMaFeg_zero_t_eq_maFeg G H β α ρ c₀ δ z₀ k).2

/-- Setting `t = fun _ ↦ 0` in `proxMaFegStdIter` recovers the standard moving-anchor FEG iterate
sequence `maFegStdIter` identically. -/
theorem proxMaFegStdIter_zero_t_eq_maFegStdIter (G H : Z → Z) (R ρ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ : Z) (k : ℕ) :
    proxMaFegStdIter G H R ρ c₀ δ (fun _ ↦ 0) z₀ k = maFegStdIter G R ρ c₀ δ z₀ k :=
  proxMaFegIter_zero_t_eq_maFegIter G H fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ z₀ k

end ZeroProximalReduction

section RelationalConvergence

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma proxMaFeg_step_zero_nonneg {R₀ α₀ c₀ t₀ : ℝ} {G H : Z → Z}
    (hR₀ : 0 < R₀) (hα₀_pos : 0 < α₀) {z₀ : Z}
    (hLip₀ : ‖G (z₀ - α₀ • G z₀) - G z₀‖ ≤ R₀ * ‖(z₀ - α₀ • G z₀) - z₀‖)
    {β₁ α₁ ρ₁ : ℝ} (hstep0 : (1 - β₁) / (2 * β₁) * (α₁ + 2 * ρ₁) - ρ₁ ≤ α₀ / 2)
    (hH : IsMonotoneOperator H) (ht₀ : 0 ≤ t₀) (hc₀ : 0 < c₀)
    {δ : ℕ → ℝ} (hδ_nn : ∀ i, 0 ≤ δ i) (hδ₀ : 0 < δ 0) (zStar zBar₁ : Z)
    (hrel : z₀ - zBar₁ =
      -(anchorGamma (fun _ ↦ 1) (cSeq c₀ δ) δ 1 • G (z₀ - α₀ • G z₀)) -
        t₀ • (H z₀ - H zBar₁)) :
    let z₁ := z₀ - α₀ • G z₀
    let A₀ := α₀ * (R₀ ^ 2 * α₀ ^ 2 - 1) / 2
    let A₁ := (1 - β₁) / (2 * β₁) * (α₁ + 2 * ρ₁) - ρ₁
    0 ≤ (A₀ * ‖G z₀‖ ^ 2 + c₀ * ‖zStar - z₀‖ ^ 2) -
      (A₁ * ‖G z₁‖ ^ 2 - ⟪G z₁, zBar₁ - z₁⟫_ℝ + cSeq c₀ δ 1 * ‖zStar - zBar₁‖ ^ 2) := by
  intro z₁ A₀ A₁
  have hlip_sq : ‖G z₁ - G z₀‖ ^ 2 ≤ R₀ ^ 2 * α₀ ^ 2 * ‖G z₀‖ ^ 2 := by
    have hnorm : ‖z₁ - z₀‖ = α₀ * ‖G z₀‖ := by
      rw [show z₁ - z₀ = -(α₀ • G z₀) by simp only [z₁]; abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hα₀_pos]
    rw [hnorm] at hLip₀
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR₀.le (mul_nonneg hα₀_pos.le
      (norm_nonneg _)))).2 hLip₀
    nlinarith
  have hinner_split :
      ⟪G z₁, zBar₁ - z₁⟫_ℝ = ⟪G z₁, zBar₁ - z₀⟫_ℝ + α₀ * ⟪G z₁, G z₀⟫_ℝ := by
    have h1 : zBar₁ - z₁ = (zBar₁ - z₀) + α₀ • G z₀ := by simp only [z₁]; abel
    rw [h1, inner_add_right, real_inner_smul_right]
  have hanchor := proxAnchor_rel_lyapunov_nonneg (B := fun _ ↦ 1) hH (k := 0) zero_le_one ht₀ hc₀
    hδ_nn hδ₀ zStar hrel
  have hquad_step0 :
      0 ≤ A₀ * ‖G z₀‖ ^ 2 - (α₀ / 2) * ‖G z₁‖ ^ 2 + α₀ * ⟪G z₁, G z₀⟫_ℝ := by
    have hsub_sq : ‖G z₁ - G z₀‖ ^ 2 = ‖G z₁‖ ^ 2 - 2 * ⟪G z₁, G z₀⟫_ℝ + ‖G z₀‖ ^ 2 :=
      norm_sub_sq_real (G z₁) (G z₀)
    have hexact :
        A₀ * ‖G z₀‖ ^ 2 - (α₀ / 2) * ‖G z₁‖ ^ 2 + α₀ * ⟪G z₁, G z₀⟫_ℝ =
          α₀ / 2 * (R₀ ^ 2 * α₀ ^ 2 * ‖G z₀‖ ^ 2 - ‖G z₁ - G z₀‖ ^ 2) +
            (α₀ / 2) * (‖G z₁ - G z₀‖ ^ 2 - (‖G z₁‖ ^ 2 - 2 * ⟪G z₁, G z₀⟫_ℝ + ‖G z₀‖ ^ 2)) := by
      dsimp only [A₀]
      ring
    rw [hexact, hsub_sq, sub_self, mul_zero, add_zero]
    exact mul_nonneg (by positivity) (by linarith)
  have hA1_diff : 0 ≤ (α₀ / 2 - A₁) * ‖G z₁‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have halg :
      (A₀ * ‖G z₀‖ ^ 2 + c₀ * ‖zStar - z₀‖ ^ 2) -
          (A₁ * ‖G z₁‖ ^ 2 - ⟪G z₁, zBar₁ - z₁⟫_ℝ + cSeq c₀ δ 1 * ‖zStar - zBar₁‖ ^ 2) =
        (A₀ * ‖G z₀‖ ^ 2 - (α₀ / 2) * ‖G z₁‖ ^ 2 + α₀ * ⟪G z₁, G z₀⟫_ℝ) +
          (α₀ / 2 - A₁) * ‖G z₁‖ ^ 2 +
          (1 * ⟪G z₁, zBar₁ - z₀⟫_ℝ + cSeq c₀ δ 0 * ‖zStar - z₀‖ ^ 2 -
            cSeq c₀ δ 1 * ‖zStar - zBar₁‖ ^ 2) := by
    rw [hinner_split, cSeq_zero]
    ring
  rw [halg]
  linarith [hquad_step0, hA1_diff, hanchor]

private lemma proxMaFeg_step_succ_nonneg {R α β ρ c₀ t : ℝ} {BNext BCur : ℝ} {G H : Z → Z}
    (hR : 0 < R) (hα : 0 < α ∧ α ≤ 1 / R) (hβ : β ∈ Set.Ioo 0 1)
    {k : ℕ} {Bseq : ℕ → ℝ} (hBcur_pos : 0 < BCur) (hBnext_eq : BNext = BCur / (1 - β))
    (hBseq_next : Bseq (k + 1) = BNext)
    {A_cur A_next : ℝ}
    (hA_cur_eq : A_cur = BCur * (1 - β) / (2 * β) * (α + 2 * ρ) - BCur * ρ)
    (hA_next_le : A_next ≤ BNext * (1 / (2 * β) * (α + 2 * ρ) - ρ))
    {z zBar zHalf zNext zBarNext zStar : Z}
    (hzHalf : zHalf = z + β • (zBar - z) - ((1 - β) * (α + 2 * ρ)) • G z)
    (hzNext : zNext = z + β • (zBar - z) - α • G zHalf - ((1 - β) * (2 * ρ)) • G z)
    (hLip : ‖G zNext - G zHalf‖ ≤ R * ‖zNext - zHalf‖)
    (hcomon : ρ * ‖G zNext - G z‖ ^ 2 ≤ ⟪G zNext - G z, zNext - z⟫_ℝ)
    (hH : IsMonotoneOperator H) (ht : 0 ≤ t) (hc₀ : 0 < c₀)
    {δ : ℕ → ℝ} (hδ_nn : ∀ i, 0 ≤ δ i) (hδk : 0 < δ k)
    (hrel : zBar - zBarNext =
      -(anchorGamma Bseq (cSeq c₀ δ) δ (k + 1) • G zNext) - t • (H zBar - H zBarNext)) :
    0 ≤ (A_cur * ‖G z‖ ^ 2 - BCur * ⟪G z, zBar - z⟫_ℝ + cSeq c₀ δ k * ‖zStar - zBar‖ ^ 2) -
      (A_next * ‖G zNext‖ ^ 2 - BNext * ⟪G zNext, zBarNext - zNext⟫_ℝ +
        cSeq c₀ δ (k + 1) * ‖zStar - zBarNext‖ ^ 2) := by
  have hβ_pos : 0 < β := hβ.1
  have h1mβ_pos : 0 < 1 - β := by linarith [hβ.2]
  have hBnext_nn : 0 ≤ BNext := by rw [hBnext_eq]; exact div_nonneg hBcur_pos.le h1mβ_pos.le
  have hBseq_nn : 0 ≤ Bseq (k + 1) := by rwa [hBseq_next]
  have hα_pos : 0 < α := hα.1
  have hαR_le : α * R ≤ 1 := (le_div_iff₀ hR).1 hα.2
  have hcomon_term :
      0 ≤ (BCur / β) * (⟪G zNext - G z, zNext - z⟫_ℝ - ρ * ‖G zNext - G z‖ ^ 2) :=
    mul_nonneg (div_nonneg hBcur_pos.le hβ_pos.le) (by linarith)
  have hdiff_half : zNext - zHalf = α • ((1 - β) • G z - G zHalf) := by
    rw [hzNext, hzHalf]
    module
  have hlip_sq : ‖G zNext - G zHalf‖ ^ 2 ≤ α ^ 2 * R ^ 2 * ‖(1 - β) • G z - G zHalf‖ ^ 2 := by
    have hnorm : ‖zNext - zHalf‖ = α * ‖(1 - β) • G z - G zHalf‖ := by
      rw [hdiff_half, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    rw [hnorm] at hLip
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hLip
    nlinarith
  have hlip_quad :
      0 ≤ (BCur * α / (2 * β * (1 - β))) *
        (‖(1 - β) • G z - G zHalf‖ ^ 2 - ‖G zNext - G zHalf‖ ^ 2) := by
    have h2 : ‖G zNext - G zHalf‖ ^ 2 ≤ ‖(1 - β) • G z - G zHalf‖ ^ 2 := by
      have : α ^ 2 * R ^ 2 ≤ 1 := by
        have : 0 ≤ α * R := mul_nonneg hα_pos.le hR.le
        nlinarith
      nlinarith [sq_nonneg ‖(1 - β) • G z - G zHalf‖]
    exact mul_nonneg (by positivity) (by linarith)
  have hanchor := proxAnchor_rel_lyapunov_nonneg (B := Bseq) hH hBseq_nn ht hc₀ hδ_nn hδk zStar hrel
  rw [hBseq_next] at hanchor
  have hsplit_z1 :
      zNext - z = (β / (1 - β)) • (zBar - zNext) - (α / (1 - β)) • G zHalf - (2 * ρ) • G z := by
    have hmul : (1 - β) • (zNext - z) =
        β • (zBar - zNext) - α • G zHalf - ((1 - β) * (2 * ρ)) • G z := by
      have h0 : zNext - z = β • (zBar - z) - α • G zHalf - ((1 - β) * (2 * ρ)) • G z := by
        rw [hzNext]
        abel
      calc (1 - β) • (zNext - z)
          = (zNext - z) - β • (zNext - z) := by rw [sub_smul, one_smul]
        _ = (β • (zBar - z) - α • G zHalf - ((1 - β) * (2 * ρ)) • G z) -
              β • (zNext - z) := by rw [h0]
        _ = β • (zBar - zNext) - α • G zHalf - ((1 - β) * (2 * ρ)) • G z := by
              module
    have hinv := congrArg (fun v : Z ↦ (1 - β)⁻¹ • v) hmul
    change (1 - β)⁻¹ • ((1 - β) • (zNext - z)) =
        (1 - β)⁻¹ • (β • (zBar - zNext) - α • G zHalf - ((1 - β) * (2 * ρ)) • G z) at hinv
    rw [smul_smul, inv_mul_cancel₀ h1mβ_pos.ne', one_smul, smul_sub, smul_sub, smul_smul,
      smul_smul, smul_smul] at hinv
    simpa only [div_eq_inv_mul, mul_assoc, inv_mul_cancel_left₀ h1mβ_pos.ne'] using hinv
  have hsplit_z2 :
      zNext - z = β • (zBar - z) - α • G zHalf - ((1 - β) * (2 * ρ)) • G z := by
    rw [hzNext]
    abel
  have hsplit_bar :
      zBarNext - zNext = (zBarNext - zBar) + (zBar - zNext) := by abel
  have hA_diff : 0 ≤ (BNext * (1 / (2 * β) * (α + 2 * ρ) - ρ) - A_next) * ‖G zNext‖ ^ 2 :=
    mul_nonneg (sub_nonneg.2 hA_next_le) (sq_nonneg _)
  have hexpand_inner1 :
      ⟪G zNext - G z, zNext - z⟫_ℝ =
        ⟪G zNext, zNext - z⟫_ℝ - ⟪G z, zNext - z⟫_ℝ := inner_sub_left _ _ _
  have hin1 :
      ⟪G z, zNext - z⟫_ℝ =
        β * ⟪G z, zBar - z⟫_ℝ - α * ⟪G z, G zHalf⟫_ℝ - (1 - β) * (2 * ρ) * ⟪G z, G z⟫_ℝ := by
    rw [hsplit_z2, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
  have hin2 :
      ⟪G zNext, zNext - z⟫_ℝ =
        (β / (1 - β)) * ⟪G zNext, zBar - zNext⟫_ℝ - (α / (1 - β)) * ⟪G zNext, G zHalf⟫_ℝ -
          (2 * ρ) * ⟪G zNext, G z⟫_ℝ := by
    rw [hsplit_z1, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
  have hin3 :
      ⟪G zNext, zBarNext - zNext⟫_ℝ =
        ⟪G zNext, zBarNext - zBar⟫_ℝ + ⟪G zNext, zBar - zNext⟫_ℝ := by
    rw [hsplit_bar, inner_add_right]
  have hquad_norm1 :
      ‖(1 - β) • G z - G zHalf‖ ^ 2 =
        (1 - β) ^ 2 * ‖G z‖ ^ 2 - 2 * (1 - β) * ⟪G z, G zHalf⟫_ℝ + ‖G zHalf‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos h1mβ_pos, mul_pow,
      real_inner_smul_left]
    ring
  have hquad_norm2 :
      ‖G zNext - G zHalf‖ ^ 2 = ‖G zNext‖ ^ 2 - 2 * ⟪G zNext, G zHalf⟫_ℝ + ‖G zHalf‖ ^ 2 :=
    norm_sub_sq_real (G zNext) (G zHalf)
  have hsub_gg : ‖G zNext - G z‖ ^ 2 = ‖G zNext‖ ^ 2 - 2 * ⟪G zNext, G z⟫_ℝ + ‖G z‖ ^ 2 :=
    norm_sub_sq_real (G zNext) (G z)
  have hgz_sq : ⟪G z, G z⟫_ℝ = ‖G z‖ ^ 2 := real_inner_self_eq_norm_sq (G z)
  have hgz_next_sq : ⟪G zNext, G z⟫_ℝ = ⟪G z, G zNext⟫_ℝ := real_inner_comm (G z) (G zNext)
  have halg :
      (A_cur * ‖G z‖ ^ 2 - BCur * ⟪G z, zBar - z⟫_ℝ + cSeq c₀ δ k * ‖zStar - zBar‖ ^ 2) -
          (A_next * ‖G zNext‖ ^ 2 - BNext * ⟪G zNext, zBarNext - zNext⟫_ℝ +
            cSeq c₀ δ (k + 1) * ‖zStar - zBarNext‖ ^ 2) =
        (BCur / β) * (⟪G zNext - G z, zNext - z⟫_ℝ - ρ * ‖G zNext - G z‖ ^ 2) +
          (BCur * α / (2 * β * (1 - β))) *
            (‖(1 - β) • G z - G zHalf‖ ^ 2 - ‖G zNext - G zHalf‖ ^ 2) +
          (BNext * (1 / (2 * β) * (α + 2 * ρ) - ρ) - A_next) * ‖G zNext‖ ^ 2 +
          (BNext * ⟪G zNext, zBarNext - zBar⟫_ℝ + cSeq c₀ δ k * ‖zStar - zBar‖ ^ 2 -
            cSeq c₀ δ (k + 1) * ‖zStar - zBarNext‖ ^ 2) := by
    rw [hA_cur_eq, hBnext_eq, hexpand_inner1, hin1, hin2, hin3, hquad_norm1, hquad_norm2, hsub_gg,
      hgz_sq, hgz_next_sq]
    field_simp [hβ_pos.ne', h1mβ_pos.ne']
    ring
  rw [halg]
  linarith [hcomon_term, hlip_quad, hA_diff, hanchor]

/-- Relational Lyapunov monotonicity for modified (proximal) FEG on any real inner product space
(requiring neither completeness nor maximal monotonicity): for fixed `(z₀ zStar : Z)`, any
`IsProxMaFegTrajectory G H β α ρ c₀ δ t z₀ z zBar`, trajectory-local Lipschitz and comonotonicity
hypotheses along `(z, zBar)`, `∀ k, 0 ≤ t k`, and `IsMonotoneOperator H`, the canonical FEG
Lyapunov functional `maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar` is
antitone. -/
theorem proxMaFegRel_lyapunov_antitone {G H : Z → Z} {β α ρ R : ℕ → ℝ} {c₀ : ℝ} {δ t : ℕ → ℝ}
    (z₀ zStar : Z) {z zBar : ℕ → Z}
    (htraj : IsProxMaFegTrajectory G H β α ρ c₀ δ t z₀ z zBar)
    (hR : ∀ k, 0 < R k) (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hLip₀ : ‖G (z 1) - G z₀‖ ≤ R 0 * ‖z 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      let zHalf := z k + β k • (zBar k - z k) - ((1 - β k) * (α k + 2 * ρ k)) • G (z k)
      ‖G (z (k + 1)) - G zHalf‖ ≤ R k * ‖z (k + 1) - zHalf‖)
    (hcomon : ∀ k : ℕ,
      ρ k * ‖G (z (k + 1)) - G (z k)‖ ^ 2 ≤ ⟪G (z (k + 1)) - G (z k), z (k + 1) - z k⟫_ℝ)
    (ht : ∀ k, 0 ≤ t k) (hH : IsMonotoneOperator H) :
    Antitone (maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar) := by
  have hδ_nn : ∀ i, 0 ≤ δ i := fun i ↦ (hδ i).le
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases k with _ | k
  · have hz1 : z 1 = z₀ - α 0 • G z₀ := by
      have hstep0 := (htraj.2.2 0).1
      dsimp only at hstep0
      rw [htraj.1, htraj.2.1, hβ₀] at hstep0
      simpa using hstep0
    have hrel0 : z₀ - zBar 1 =
        -(anchorGamma (fun _ ↦ 1) (cSeq c₀ δ) δ 1 • G (z₀ - α 0 • G z₀)) -
          t 0 • (H z₀ - H (zBar 1)) := by
      have hr := (htraj.2.2 0).2
      have hgam1 : anchorGamma (fegGenB β) (cSeq c₀ δ) δ 1 =
          anchorGamma (fun _ ↦ 1) (cSeq c₀ δ) δ 1 := by
        simp [anchorGamma_succ]
      rw [htraj.2.1, hz1, hgam1] at hr
      exact hr
    have hstep0_bound : (1 - β 1) / (2 * β 1) * (α 1 + 2 * ρ 1) - ρ 1 ≤ α 0 / 2 := by
      have h0 := hrec 0
      rw [hβ₀] at h0
      linarith
    have hlip0' : ‖G (z₀ - α 0 • G z₀) - G z₀‖ ≤ R 0 * ‖(z₀ - α 0 • G z₀) - z₀‖ := by
      simpa only [hz1] using hLip₀
    have h0 := proxMaFeg_step_zero_nonneg (hR 0) (hα 0).1 hlip0' hstep0_bound hH (ht 0) hc₀
      hδ_nn (hδ 0) zStar (zBar 1) hrel0
    dsimp only at h0
    rw [maFegLyapunov_apply, maFegLyapunov_apply]
    simp only [Nat.zero_add, fegGenA_zero, fegGenB_zero, htraj.1, htraj.2.1, zero_mul, sub_zero,
      cSeq_zero, fegGenA_succ, fegGenB_one, one_mul, hz1]
    linarith [h0]
  · set m := k + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
    have hβlt : ∀ i ≥ 1, β i < 1 := fun i hi ↦ (hβ i hi).2
    have hBcur_pos : 0 < fegGenB β m := fegGenB_pos hβlt hm1
    have hBnext_eq : fegGenB β (m + 1) = fegGenB β m / (1 - β m) := fegGenB_succ_of_pos β hm1
    have hA_next_le := fegGenA_succ_le_of_step_ratio (α := α) (ρ := ρ) (R 0)
      (fegGenB_nonneg hβlt (m + 1)) (hrec m)
    have hm_ineq := proxMaFeg_step_succ_nonneg (zStar := zStar) (hR m) (hα m) (hβ m hm1) hBcur_pos
      hBnext_eq rfl (fegGenA_succ β α ρ (R 0) k) hA_next_le rfl (htraj.2.2 m).1 (hLip m)
      (hcomon m) hH (ht m) hc₀ hδ_nn (hδ m) (htraj.2.2 m).2
    rw [maFegLyapunov_apply, maFegLyapunov_apply]
    linarith [hm_ineq]

/-- Relational `O(1 / k^2)` squared-operator-norm convergence rate for modified (proximal) FEG on
any real inner product space under `IsMonotoneOperator H`: for every `k ≥ 1`,
`‖G (z k)‖ ^ 2 ≤ 4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ))`. -/
theorem proxMaFegRel_convergence_rate {G H : Z → Z} {R ρ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hρ : -1 / (2 * R) < ρ) (hG_comon : IsComonotone ρ G)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hc_bound : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ))
    (ht : ∀ k, 0 ≤ t k) (hH : IsMonotoneOperator H)
    {z₀ : Z} {z zBar : ℕ → Z}
    (htraj : IsProxMaFegTrajectory G H fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ t z₀ z zBar)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖G (z k)‖ ^ 2 ≤
      4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) := by
  have hanti := proxMaFegRel_lyapunov_antitone (R := fun _ ↦ R) z₀ zStar htraj
    (fun _ ↦ hR) (fun _ ↦ ⟨one_div_pos.2 hR, le_rfl⟩) fegStdBeta_zero
    (fun m hm ↦ fegStdBeta_mem_Ioo hm) (fun m ↦ (fegStd_step_rec_eq R ρ m).le) hc₀ hδ
    (hG_lip _ _) (fun _ ↦ hG_lip _ _) (fun _ ↦ hG_comon _ _) ht hH
  have hV0 :
      maFegLyapunov G (fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R)
          (fegGenB fegStdBeta) (cSeq c₀ δ) zStar z zBar 0 =
        c₀ * ‖z₀ - zStar‖ ^ 2 := by
    simp only [maFegLyapunov_apply, fegGenA_zero_of_alpha_eq_inv hR.ne' (fegStdAlpha_apply R 0),
      fegGenB_zero, cSeq_zero, htraj.2.1, zero_mul, sub_zero, zero_add, norm_sub_rev zStar z₀]
  have hVk_le_V0 :
      maFegLyapunov G (fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R)
          (fegGenB fegStdBeta) (cSeq c₀ δ) zStar z zBar k ≤
        c₀ * ‖z₀ - zStar‖ ^ 2 :=
    (hanti (Nat.zero_le k)).trans_eq hV0
  have hlb := maFegStdLyapunov_lower_bound G z zBar hR hρ hG_comon hzStar hc₀ hδ hsum hc_bound k
  have hcomb := hlb.trans hVk_le_V0
  have hpos_sum : 0 < 1 / R + 2 * ρ := by
    have hdiv : -1 / (2 * R) = -(1 / (2 * R)) := by ring
    linarith [show 1 / R = 2 * (1 / (2 * R)) by ring]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hdenom_pos : 0 < (k : ℝ) ^ 2 * (1 / R + 2 * ρ) := by positivity
  rw [le_div_iff₀ hdenom_pos]
  linarith

end RelationalConvergence

section FegMainTheorems

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- On any real Hilbert space, when `∀ k, 0 ≤ t k` and `MonotoneOperator.ofFun H` is maximally
monotone, `(proxMaFegIter, proxMaFegAnchor)` satisfies `IsProxMaFegTrajectory`. -/
theorem isProxMaFegTrajectory_proxMaFeg {G H : Z → Z} {β α ρ : ℕ → ℝ} {c₀ : ℝ} {δ t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k)
    (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H)) (z₀ : Z) :
    IsProxMaFegTrajectory G H β α ρ c₀ δ t z₀
      (proxMaFegIter G H β α ρ c₀ δ t z₀) (proxMaFegAnchor G H β α ρ c₀ δ t z₀) := by
  refine ⟨rfl, rfl, fun k ↦ ⟨rfl, ?_⟩⟩
  rw [proxMaFegAnchor_succ]
  exact proxAnchorStep_sub_eq (ht k) (Or.inr hH) _ _

/-- Nonincreasing property (`Antitone`) of the proximal moving-anchor FEG Lyapunov functional for
fixed `(z₀ zStar : Z)` under trajectory-local Lipschitz, trajectory-local comonotonicity, and
maximal monotonicity of `ofFun H`. -/
theorem proxMaFegLyapunov_antitone {G H : Z → Z} {β α ρ R : ℕ → ℝ} {c₀ : ℝ} {δ t : ℕ → ℝ}
    (z₀ zStar : Z)
    (hR : ∀ k, 0 < R k) (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hLip₀ : ‖G (proxMaFegIter G H β α ρ c₀ δ t z₀ 1) - G z₀‖ ≤
      R 0 * ‖proxMaFegIter G H β α ρ c₀ δ t z₀ 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      ‖G (proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1)) -
          G (proxMaFegHalf G H β α ρ c₀ δ t z₀ k)‖ ≤
        R k * ‖proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1) -
          proxMaFegHalf G H β α ρ c₀ δ t z₀ k‖)
    (hcomon : ∀ k : ℕ,
      ρ k * ‖G (proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1)) -
          G (proxMaFegIter G H β α ρ c₀ δ t z₀ k)‖ ^ 2 ≤
        ⟪G (proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1)) -
            G (proxMaFegIter G H β α ρ c₀ δ t z₀ k),
          proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1) -
            proxMaFegIter G H β α ρ c₀ δ t z₀ k⟫_ℝ)
    (ht : ∀ k, 0 ≤ t k)
    (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H)) :
    Antitone (maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar
      (proxMaFegIter G H β α ρ c₀ δ t z₀) (proxMaFegAnchor G H β α ρ c₀ δ t z₀)) :=
  proxMaFegRel_lyapunov_antitone z₀ zStar (isProxMaFegTrajectory_proxMaFeg ht hH z₀)
    hR hα hβ₀ hβ hrec hc₀ hδ hLip₀ hLip hcomon ht
    (MonotoneOperator.isSetMonotone_ofFun_iff.1 hH.isSetMonotone)

/-- Convenience wrapper for `proxMaFegLyapunov_antitone` when `H` is single-valued monotone and
continuous. -/
theorem proxMaFegLyapunov_antitone_of_monotone_continuous {G H : Z → Z} {β α ρ R : ℕ → ℝ}
    {c₀ : ℝ} {δ t : ℕ → ℝ} (z₀ zStar : Z)
    (hR : ∀ k, 0 < R k) (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hLip₀ : ‖G (proxMaFegIter G H β α ρ c₀ δ t z₀ 1) - G z₀‖ ≤
      R 0 * ‖proxMaFegIter G H β α ρ c₀ δ t z₀ 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      ‖G (proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1)) -
          G (proxMaFegHalf G H β α ρ c₀ δ t z₀ k)‖ ≤
        R k * ‖proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1) -
          proxMaFegHalf G H β α ρ c₀ δ t z₀ k‖)
    (hcomon : ∀ k : ℕ,
      ρ k * ‖G (proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1)) -
          G (proxMaFegIter G H β α ρ c₀ δ t z₀ k)‖ ^ 2 ≤
        ⟪G (proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1)) -
            G (proxMaFegIter G H β α ρ c₀ δ t z₀ k),
          proxMaFegIter G H β α ρ c₀ δ t z₀ (k + 1) -
            proxMaFegIter G H β α ρ c₀ δ t z₀ k⟫_ℝ)
    (ht : ∀ k, 0 ≤ t k) (hH_mono : IsMonotoneOperator H) (hH_cont : Continuous H) :
    Antitone (maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar
      (proxMaFegIter G H β α ρ c₀ δ t z₀) (proxMaFegAnchor G H β α ρ c₀ δ t z₀)) :=
  proxMaFegLyapunov_antitone z₀ zStar hR hα hβ₀ hβ hrec hc₀ hδ hLip₀ hLip hcomon ht
    (MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hH_mono hH_cont)

/-- Explicit `O(1 / k^2)` squared-operator-norm convergence rate for the modified (proximal) FEG
algorithm with moving anchor under `R`-Lipschitz continuity and `ρ`-comonotonicity with
`-1 / (2 * R) < ρ`: for all `k ≥ 1`,
`‖G (proxMaFegStdIter G H R ρ c₀ δ t z₀ k)‖ ^ 2 ≤
4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ))`. -/
theorem proxMaFeg_convergence_rate {G H : Z → Z} {R ρ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hρ : -1 / (2 * R) < ρ) (hG_comon : IsComonotone ρ G)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hc_bound : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ))
    (ht : ∀ k, 0 ≤ t k) (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (z₀ : Z) {k : ℕ} (hk : 1 ≤ k) :
    ‖G (proxMaFegStdIter G H R ρ c₀ δ t z₀ k)‖ ^ 2 ≤
      4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) :=
  proxMaFegRel_convergence_rate hR hG_lip hρ hG_comon hzStar hc₀ hδ hsum hc_bound ht
    (MonotoneOperator.isSetMonotone_ofFun_iff.1 hH.isSetMonotone)
    (isProxMaFegTrajectory_proxMaFeg ht hH z₀) hk

/-- Convenience wrapper for `proxMaFeg_convergence_rate` when `H` is single-valued monotone and
continuous. -/
theorem proxMaFeg_convergence_rate_of_monotone_continuous {G H : Z → Z} {R ρ c₀ : ℝ}
    {δ t : ℕ → ℝ} (hR : 0 < R) (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hρ : -1 / (2 * R) < ρ) (hG_comon : IsComonotone ρ G)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hc_bound : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ))
    (ht : ∀ k, 0 ≤ t k) (hH_mono : IsMonotoneOperator H) (hH_cont : Continuous H)
    (z₀ : Z) {k : ℕ} (hk : 1 ≤ k) :
    ‖G (proxMaFegStdIter G H R ρ c₀ δ t z₀ k)‖ ^ 2 ≤
      4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) :=
  proxMaFeg_convergence_rate hR hG_lip hρ hG_comon hzStar hc₀ hδ hsum hc_bound ht
    (MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hH_mono hH_cont) z₀ hk

/-- Asymptotic `O(1 / k^2)` formulation (`Asymptotics.IsBigO`) of the modified (proximal) FEG
squared-operator-norm convergence rate. -/
theorem proxMaFeg_isBigO_inv_sq {G H : Z → Z} {R ρ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hρ : -1 / (2 * R) < ρ) (hG_comon : IsComonotone ρ G)
    {zStar : Z} (hzStar : zStar ∈ zeroSetOp G)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hc_bound : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ))
    (ht : ∀ k, 0 ≤ t k) (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (z₀ : Z) :
    (fun k : ℕ ↦ ‖G (proxMaFegStdIter G H R ρ c₀ δ t z₀ k)‖ ^ 2) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  have hpos_sum : 0 < 1 / R + 2 * ρ := by
    have hmul := mul_lt_mul_of_pos_left hρ zero_lt_two
    have heq : 2 * (-1 / (2 * R)) = -(1 / R) := by field_simp [hR.ne']
    linarith
  let C := 4 * c₀ * ‖z₀ - zStar‖ ^ 2 / (1 / R + 2 * ρ)
  have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hpos_sum.le
  refine IsBigO.of_bound C (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hrate := proxMaFeg_convergence_rate hR hG_lip hρ hG_comon hzStar hc₀ hδ hsum hc_bound ht hH
    z₀ hk
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc ‖G (proxMaFegStdIter G H R ρ c₀ δ t z₀ k)‖ ^ 2
      ≤ 4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) := hrate
    _ = C * (1 / (k : ℝ) ^ 2) := by
        dsimp only [C]
        field_simp [hk_pos.ne', hpos_sum.ne']

end FegMainTheorems

section FegSaddleSpecializations

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Smooth `ρ`-comonotone saddle-function specialization of `proxMaFeg_convergence_rate`, bounding
the squared-gradient Hamiltonian `hamiltonian L (z^k) = ‖∇ L(z^k)‖ ^ 2` for every `k ≥ 1`. -/
theorem proxMaFeg_saddle_convergence_rate {L : WithLp 2 (X × Y) → ℝ}
    {H : WithLp 2 (X × Y) → WithLp 2 (X × Y)} {R ρ c₀ : ℝ} {δ t : ℕ → ℝ}
    (hR : 0 < R) (hSmooth : IsSmoothSaddle R L) (hρ : -1 / (2 * R) < ρ)
    (hG_comon : IsComonotone ρ (saddleOp L))
    {zStar : WithLp 2 (X × Y)} (hzStar : zStar ∈ zeroSetOp (saddleOp L))
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hc_bound : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ))
    (ht : ∀ k, 0 ≤ t k) (hH : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H))
    (z₀ : WithLp 2 (X × Y)) {k : ℕ} (hk : 1 ≤ k) :
    hamiltonian L (proxMaFegStdIter (saddleOp L) H R ρ c₀ δ t z₀ k) ≤
      4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) := by
  rw [hamiltonian_eq_norm_saddleOp_sq (hSmooth.differentiable _)]
  exact proxMaFeg_convergence_rate hR hSmooth.lipschitz_saddleOp hρ hG_comon hzStar hc₀ hδ hsum
    hc_bound ht hH z₀ hk

end FegSaddleSpecializations

end ProximalFEG

/-! ### Concrete Non-Vacuity Witness with Strictly Positive Proximal Parameters -/

section NonVacuityWitness

/-- Non-vacuity witness for modified (proximal) FEG with moving anchor: on the nonconvex-nonconcave
benchmark `negComonotoneQuad (-1 / 3) 1` (`R = 1`, `ρ = -1 / 3`, `zStar = 0`) with strictly
positive monotone preconditioner `H = id` and `t k = 1` (separating the proximal anchor step from
the explicit step), `δ = geomDelta 1`, and `c₀ = 3 * Real.exp (∑' k, Real.log (1 + geomDelta 1 k))`,
every hypothesis of the convergence rate theorem holds and the explicit `O(1 / k^2)` rate holds for
every `k ≥ 1`. -/
theorem proxMaFeg_witness_satisfies_hypotheses :
    let L := negComonotoneQuad (-1 / 3) 1
    let G := saddleOp L
    let H : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := id
    let ρ : ℝ := -1 / 3
    let δ := geomDelta 1
    let c₀ : ℝ := 3 * Real.exp (∑' k : ℕ, Real.log (1 + δ k))
    let t : ℕ → ℝ := fun _ ↦ 1
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    (0 < (1 : ℝ) ∧ -1 / (2 * (1 : ℝ)) < ρ ∧ 0 < c₀ ∧ (∀ k, 0 < δ k) ∧
        Summable (fun k ↦ Real.log (1 + δ k)) ∧
        0 ≤ cInf c₀ δ - 1 / (1 / (1 : ℝ) + 2 * ρ) ∧ (∀ k, 0 < t k)) ∧
      proxMaFegStdAnchor G H 1 ρ c₀ δ t z₀ 1 ≠
        proxMaFegStdAnchor G H 1 ρ c₀ δ (fun _ ↦ 0) z₀ 1 ∧
      ∀ {k : ℕ}, 1 ≤ k →
        hamiltonian L (proxMaFegStdIter G H 1 ρ c₀ δ t z₀ k) ≤
          4 * c₀ * ‖z₀ - (0 : WithLp 2 (ℝ × ℝ))‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / (1 : ℝ) + 2 * ρ)) := by
  dsimp only
  let L := negComonotoneQuad (-1 / 3) 1
  let G := saddleOp L
  let H : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := id
  let ρ : ℝ := -1 / 3
  let δ := geomDelta 1
  let c₀ : ℝ := 3 * Real.exp (∑' k : ℕ, Real.log (1 + δ k))
  let t : ℕ → ℝ := fun _ ↦ 1
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hρ : -1 / (2 * (1 : ℝ)) < ρ := by
    dsimp only [ρ]
    norm_num
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    positivity
  have hδ_pos : ∀ k, 0 < δ k := geomDelta_pos zero_lt_one
  have hsum : Summable (fun k ↦ Real.log (1 + δ k)) := summable_log_one_add_geomDelta zero_le_one
  have hcInf_eq : cInf c₀ δ = 3 := by
    rw [cInf_def]
    dsimp only [c₀]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hc_bound : 0 ≤ cInf c₀ δ - 1 / (1 / (1 : ℝ) + 2 * ρ) := by
    rw [hcInf_eq]
    dsimp only [ρ]
    norm_num
  have hSmooth : IsSmoothSaddle 1 L := isSmoothSaddle_negComonotoneQuad_example
  have hG_comon : IsComonotone ρ G := isComonotone_saddleOp_negComonotoneQuad_example
  have hzStar : (0 : WithLp 2 (ℝ × ℝ)) ∈ zeroSetOp G := saddleOp_negComonotoneQuad_zero (-1 / 3) 1
  have hH_mono : IsMonotoneOperator H := fun x y ↦ by
    change 0 ≤ ⟪x - y, x - y⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hH_max : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun H) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hH_mono continuous_id
  have hsep : proxMaFegStdAnchor G H 1 ρ c₀ δ t z₀ 1 ≠
      proxMaFegStdAnchor G H 1 ρ c₀ δ (fun _ ↦ 0) z₀ 1 := by
    intro heq
    set z1 := proxMaFegStdIter G H 1 ρ c₀ δ t z₀ 1
    set zBar1 := proxMaFegStdAnchor G H 1 ρ c₀ δ t z₀ 1
    set γ1 := anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ 1
    have hz1_eq : proxMaFegStdIter G H 1 ρ c₀ δ (fun _ ↦ 0) z₀ 1 = z1 := rfl
    have hspec1 : zBar1 + (1 : ℝ) • H zBar1 = z₀ + γ1 • G z1 + (1 : ℝ) • H z₀ := by
      have hanc1 : zBar1 = proxAnchorStep (t 0) γ1 H z₀ (G z1) :=
        proxMaFegAnchor_succ G H fegStdBeta (fegStdAlpha 1) (fegStdRho ρ) c₀ δ t z₀ 0
      rw [proxAnchorStep_def] at hanc1
      dsimp only [t] at hanc1
      exact (proximalStepOp_spec zero_le_one (Or.inr hH_max)).1 hanc1.symm
    have hanc0 : proxMaFegStdAnchor G H 1 ρ c₀ δ (fun _ ↦ 0) z₀ 1 = z₀ + γ1 • G z1 := by
      dsimp only [proxMaFegStdAnchor]
      rw [proxMaFegAnchor_succ, proxMaFegAnchor_zero, proxAnchorStep_zero_left]
      rfl
    rw [hanc0] at heq
    have hsmul0 : γ1 • G z1 = 0 := by
      have h1 : (z₀ + γ1 • G z1) + (z₀ + γ1 • G z1) = z₀ + γ1 • G z1 + z₀ := by
        simpa only [heq, one_smul, H, id_eq] using hspec1
      calc γ1 • G z1 = ((z₀ + γ1 • G z1) + (z₀ + γ1 • G z1)) - (z₀ + γ1 • G z1 + z₀) := by abel
        _ = (z₀ + γ1 • G z1 + z₀) - (z₀ + γ1 • G z1 + z₀) := by rw [h1]
        _ = 0 := sub_self _
    have hγ1_pos : 0 < γ1 := by
      dsimp only [γ1]
      exact anchorGamma_succ_pos (by simp) (cSeq_pos hc₀_pos (fun i ↦ (hδ_pos i).le) 1) (hδ_pos 0)
    have hGz1_eq0 : G z1 = 0 := (smul_eq_zero.1 hsmul0).resolve_left hγ1_pos.ne'
    have hz1_eq0 : z1 = 0 :=
      (saddleOp_negComonotoneQuad_eq_zero_iff zero_lt_one (by norm_num) z1).1 hGz1_eq0
    have hz1_formula : z1 = z₀ - (1 : ℝ) • G z₀ := by
      dsimp only [z1, proxMaFegStdIter]
      rw [proxMaFegIter_succ, proxMaFegIter_zero, proxMaFegAnchor_zero]
      have hhalf0 :
          proxMaFegHalf G H fegStdBeta (fegStdAlpha 1) (fegStdRho ρ) c₀ δ t z₀ 0 = z₀ := by
        simp [proxMaFegHalf_apply]
      rw [hhalf0]
      simp [fegStdBeta_apply]
    have hz1_norm : ‖z1‖ = ‖z₀ - G z₀‖ := by
      rw [hz1_formula, one_smul]
    have hz1_norm_pos : ‖z₀ - G z₀‖ ≠ 0 := by
      intro hn0
      have hGz0_eq : G z₀ = z₀ := (sub_eq_zero.1 (norm_eq_zero.1 hn0)).symm
      have hfst := congrArg WithLp.fst hGz0_eq
      simp [G, L, saddleOp_negComonotoneQuad, z₀] at hfst
      norm_num at hfst
    rw [hz1_eq0, norm_zero] at hz1_norm
    exact hz1_norm_pos hz1_norm.symm
  refine ⟨⟨zero_lt_one, hρ, hc₀_pos, hδ_pos, hsum, hc_bound, fun _ ↦ zero_lt_one⟩, hsep, ?_⟩
  intro k hk
  exact proxMaFeg_saddle_convergence_rate zero_lt_one hSmooth hρ hG_comon hzStar hc₀_pos hδ_pos
    hsum hc_bound (fun _ ↦ zero_le_one) hH_max z₀ hk

end NonVacuityWitness

end Papers.arxiv_2308_12359

end
