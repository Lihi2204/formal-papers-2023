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

public import Papers.arxiv_2308_12359.Preliminaries

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.NormNum

/-!
# Moving Anchor Fast ExtraGradient (FEG) for Smooth Comonotone Minimax Problems

Complete Lean 4 formalization (under standard Lean axioms, proving the referenced Lee–Kim
quadratic step inequality directly from first principles) of Lemma 5.4 and Theorem 5.5 in
Section 5 of:

- James K. Alcala, Yat Tin Chow, Mahesh Sunkula, *"Moving Anchor Extragradient Methods For Smooth
  Structured Minimax Problems"*, `arXiv:2308.12359v3` (lines 454–595; Lemma 5.6 and the numerical
  benchmark live in `MovingAnchorFEGNeg.lean`).

## Main declarations

- **Moving Anchor FEG iterates and fixed-anchor specialization**:
  - `maFegAnchor`, `maFegHalf`, `maFegIter`: moving-anchor Fast ExtraGradient iterates parametrized
    by schedules `β α ρ γ : ℕ → ℝ`.
  - `fegFixedHalf`, `fegFixedIter` and `maFegIter_zero_gamma_eq`: setting `γ = 0` keeps the
    anchor fixed at `z₀` and recovers fixed-anchor FEG.
  - `fegGenB`, `fegGenA`, and `maFegLyapunov`: auxiliary parameter sequences `B_k, A_k` and the
    moving-anchor FEG Lyapunov functional `V_k`.
- **Lyapunov monotonicity and index-mismatch counterexample**:
  - `antitone_maFegLyapunov` and `maFegLyapunov_succ_le`: full nonincreasing Lyapunov proof at both
    `k = 0` and `k ≥ 1`, allowing the closed upper endpoint `α_k ≤ 1 / R_k`, using `R_0^2` in `A_0`,
    and using the recurrence condition with `- ρ (k + 1)` on the left-hand side.
  - `not_antitone_maFegLyapunov_literal_rho`: exact rational counterexample on
    `saddleOp (almostBilinear 0)` refuting literal monotonicity under the unshifted `- ρ k` index.
- **Standard-schedule `O(1 / k^2)` convergence theorem**:
  - `fegStdAlpha`, `fegStdBeta`, `fegStdRho`, `maFegStdIter`, `maFegStdAnchor`,
    `fegGenB_fegStdBeta`, `fegGenA_fegStd`: standard `1 / R`, `1 / (k + 1)` schedule and closed
    forms `B_k = k`, `A_k = (k^2 / 2) * (1 / R + 2 * ρ) - k * ρ`.
  - `maFeg_convergence_rate` and `maFeg_saddle_convergence_rate`: `O(1 / k^2)` squared-norm
    guarantee for `-1 / (2 * R) < ρ` and `1 / (1 / R + 2 * ρ) ≤ cInf c₀ δ`.

## Source correspondence

From `main.tex` (`arXiv:2308.12359v3`, Section 5, lines 454–595):

- Lines 463–471: `maFegHalf`, `maFegIter`, `maFegAnchor`, `cSeq`, `anchorGamma`.
- Remark 5.1 (lines 473–478): `IsComonotone` with `-1 / (2 * R) < ρ`.
- Remark 5.2 (lines 479–482): `fegFixedIter`, `maFegIter_zero_gamma_eq`.
- Lemma 5.4 (lines 484–556): `fegGenB`, `fegGenA`, `maFegLyapunov`, `maFegLyapunov_succ_le`,
  `antitone_maFegLyapunov`, and `not_antitone_maFegLyapunov_literal_rho` (using `-ρ_{k+1}` on the
  left-hand side of the step-parameter recurrence, closed endpoint `α_k ≤ 1 / R_k`, and `R_0^2`
  in `A_0`; see `README.md`).
- Theorem 5.5 (lines 558–592): `maFegStdIter`, `maFeg_convergence_rate`,
  `maFeg_saddle_convergence_rate`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2308_12359

/-! ### Moving Anchor FEG iterates, auxiliary sequences, and Lyapunov functional -/

section Definitions

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Coupled state `(z_k, zBar_k)` of the general Moving Anchor Fast ExtraGradient (FEG) algorithm
with step schedule `α`, anchor interpolation schedule `β`, comonotonicity offset schedule `ρ`, and
anchor step-size schedule `γ`. -/
def maFegState (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) : ℕ → Z × Z
  | 0 => (z₀, z₀)
  | k + 1 =>
      let st := maFegState G β α ρ γ z₀ k
      let zHalf := st.1 + β k • (st.2 - st.1) - ((1 - β k) * (α k + 2 * ρ k)) • G st.1
      let zNext := st.1 + β k • (st.2 - st.1) - α k • G zHalf - ((1 - β k) * (2 * ρ k)) • G st.1
      let zBarNext := st.2 + γ (k + 1) • G zNext
      (zNext, zBarNext)

/-- Main iterate sequence `z_k` of the general Moving Anchor FEG algorithm. -/
def maFegIter (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  (maFegState G β α ρ γ z₀ k).1

/-- Moving anchor sequence `zBar_k` of the general Moving Anchor FEG algorithm. -/
def maFegAnchor (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  (maFegState G β α ρ γ z₀ k).2

/-- Extragradient midpoint `z_{k + 1/2}` of the general Moving Anchor FEG algorithm. -/
def maFegHalf (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  let z := maFegIter G β α ρ γ z₀ k
  let zBar := maFegAnchor G β α ρ γ z₀ k
  z + β k • (zBar - z) - ((1 - β k) * (α k + 2 * ρ k)) • G z

/-- Definitional unfolding of `maFegState`. -/
theorem maFegState_def (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) :
    ∀ k : ℕ, maFegState G β α ρ γ z₀ k =
      match k with
      | 0 => (z₀, z₀)
      | m + 1 =>
          let st := maFegState G β α ρ γ z₀ m
          let zHalf := st.1 + β m • (st.2 - st.1) - ((1 - β m) * (α m + 2 * ρ m)) • G st.1
          let zNext := st.1 + β m • (st.2 - st.1) - α m • G zHalf -
            ((1 - β m) * (2 * ρ m)) • G st.1
          let zBarNext := st.2 + γ (m + 1) • G zNext
          (zNext, zBarNext)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `maFegIter G β α ρ γ z₀ 0 = z₀`. -/
@[simp, grind =]
theorem maFegIter_zero (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) :
    maFegIter G β α ρ γ z₀ 0 = z₀ :=
  rfl

/-- Initial anchor `maFegAnchor G β α ρ γ z₀ 0 = z₀`. -/
@[simp, grind =]
theorem maFegAnchor_zero (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) :
    maFegAnchor G β α ρ γ z₀ 0 = z₀ :=
  rfl

/-- Unfolding formula for the Moving Anchor FEG midpoint `z_{k + 1/2}`. -/
@[simp, grind =]
theorem maFegHalf_eq (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    maFegHalf G β α ρ γ z₀ k =
      maFegIter G β α ρ γ z₀ k +
        β k • (maFegAnchor G β α ρ γ z₀ k - maFegIter G β α ρ γ z₀ k) -
        ((1 - β k) * (α k + 2 * ρ k)) • G (maFegIter G β α ρ γ z₀ k) :=
  rfl

/-- Recursive update for the main Moving Anchor FEG iterate `z_{k + 1}`. -/
@[simp, grind =]
theorem maFegIter_succ (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    maFegIter G β α ρ γ z₀ (k + 1) =
      maFegIter G β α ρ γ z₀ k +
        β k • (maFegAnchor G β α ρ γ z₀ k - maFegIter G β α ρ γ z₀ k) -
        α k • G (maFegHalf G β α ρ γ z₀ k) -
        ((1 - β k) * (2 * ρ k)) • G (maFegIter G β α ρ γ z₀ k) :=
  rfl

/-- Recursive update for the Moving Anchor FEG anchor `zBar_{k + 1}`. -/
@[simp, grind =]
theorem maFegAnchor_succ (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    maFegAnchor G β α ρ γ z₀ (k + 1) =
      maFegAnchor G β α ρ γ z₀ k + γ (k + 1) • G (maFegIter G β α ρ γ z₀ (k + 1)) :=
  rfl

/-- Fixed-anchor Fast ExtraGradient (FEG) main iterate sequence with constant anchor `z₀`. -/
def fegFixedIter (G : Z → Z) (β α ρ : ℕ → ℝ) (z₀ : Z) : ℕ → Z
  | 0 => z₀
  | k + 1 =>
      let zk := fegFixedIter G β α ρ z₀ k
      let zHalf := zk + β k • (z₀ - zk) - ((1 - β k) * (α k + 2 * ρ k)) • G zk
      zk + β k • (z₀ - zk) - α k • G zHalf - ((1 - β k) * (2 * ρ k)) • G zk

/-- Fixed-anchor FEG extragradient midpoint `z_{k + 1/2}`. -/
def fegFixedHalf (G : Z → Z) (β α ρ : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  let zk := fegFixedIter G β α ρ z₀ k
  zk + β k • (z₀ - zk) - ((1 - β k) * (α k + 2 * ρ k)) • G zk

/-- Initial value `fegFixedIter G β α ρ z₀ 0 = z₀`. -/
@[simp, grind =]
theorem fegFixedIter_zero (G : Z → Z) (β α ρ : ℕ → ℝ) (z₀ : Z) :
    fegFixedIter G β α ρ z₀ 0 = z₀ :=
  rfl

/-- Unfolding formula for `fegFixedHalf`. -/
@[simp, grind =]
theorem fegFixedHalf_eq (G : Z → Z) (β α ρ : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    fegFixedHalf G β α ρ z₀ k =
      fegFixedIter G β α ρ z₀ k + β k • (z₀ - fegFixedIter G β α ρ z₀ k) -
        ((1 - β k) * (α k + 2 * ρ k)) • G (fegFixedIter G β α ρ z₀ k) :=
  rfl

/-- Recursive update for `fegFixedIter`. -/
@[simp, grind =]
theorem fegFixedIter_succ (G : Z → Z) (β α ρ : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    fegFixedIter G β α ρ z₀ (k + 1) =
      fegFixedIter G β α ρ z₀ k + β k • (z₀ - fegFixedIter G β α ρ z₀ k) -
        α k • G (fegFixedHalf G β α ρ z₀ k) -
        ((1 - β k) * (2 * ρ k)) • G (fegFixedIter G β α ρ z₀ k) :=
  rfl

/-- Setting `γ = 0` keeps the moving anchor fixed at `z₀` and reduces Moving Anchor FEG to
fixed-anchor FEG. -/
theorem maFegIter_zero_gamma_eq (G : Z → Z) (β α ρ : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    maFegAnchor G β α ρ 0 z₀ k = z₀ ∧
      maFegIter G β α ρ 0 z₀ k = fegFixedIter G β α ρ z₀ k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      rcases ih with ⟨ihBar, ihIter⟩
      have hIterSucc : maFegIter G β α ρ 0 z₀ (k + 1) = fegFixedIter G β α ρ z₀ (k + 1) := by
        simp [maFegIter_succ, fegFixedIter_succ, ihBar, ihIter]
      refine ⟨?_, hIterSucc⟩
      simp [maFegAnchor_succ, ihBar]

/-- Auxiliary scalar sequence `B_k` for Moving Anchor FEG: `B_0 = 0`, `B_1 = 1`, and
`B_{k+1} = B_k / (1 - β_k)` for `k ≥ 1`. -/
def fegGenB (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => fegGenB β (k + 1) / (1 - β (k + 1))

/-- Stepwise definitional equation for `fegGenB`. -/
theorem fegGenB_def (β : ℕ → ℝ) :
    ∀ k : ℕ, fegGenB β k =
      match k with
      | 0 => 0
      | 1 => 1
      | m + 2 => fegGenB β (m + 1) / (1 - β (m + 1))
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Initial value `fegGenB β 0 = 0`. -/
@[simp, grind =]
theorem fegGenB_zero (β : ℕ → ℝ) : fegGenB β 0 = 0 :=
  rfl

/-- Base step value `fegGenB β 1 = 1`. -/
@[simp, grind =]
theorem fegGenB_one (β : ℕ → ℝ) : fegGenB β 1 = 1 :=
  rfl

/-- Recursive step `fegGenB β (k + 2) = fegGenB β (k + 1) / (1 - β (k + 1))`. -/
@[simp, grind =]
theorem fegGenB_succ_succ (β : ℕ → ℝ) (k : ℕ) :
    fegGenB β (k + 2) = fegGenB β (k + 1) / (1 - β (k + 1)) :=
  rfl

/-- For `k ≥ 1`, `fegGenB β (k + 1) = fegGenB β k / (1 - β k)`. -/
theorem fegGenB_succ_of_pos (β : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    fegGenB β (k + 1) = fegGenB β k / (1 - β k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Division-free relation `(1 - β k) * fegGenB β (k + 1) = fegGenB β k`, valid for all `k ≥ 0`
(including `k = 0` when `β 0 = 1`) provided `β k < 1` for `k ≥ 1`. -/
theorem one_sub_beta_mul_fegGenB_succ {β : ℕ → ℝ} (hβ₀ : β 0 = 1)
    (hβ : ∀ k ≥ 1, β k < 1) (k : ℕ) :
    (1 - β k) * fegGenB β (k + 1) = fegGenB β k := by
  cases k with
  | zero => simp [hβ₀]
  | succ m =>
      have hne : 1 - β (m + 1) ≠ 0 :=
        sub_ne_zero.2 (hβ (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).ne'
      rw [fegGenB_succ_succ, mul_div_cancel₀ _ hne]

/-- Strict positivity `0 < fegGenB β k` for all `k ≥ 1` when `∀ k ≥ 1, β k < 1`. -/
theorem fegGenB_pos {β : ℕ → ℝ} (hβ : ∀ k ≥ 1, β k < 1) :
    ∀ {k : ℕ}, 1 ≤ k → 0 < fegGenB β k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simp
      | succ n =>
          have hpos : 0 < fegGenB β (n + 1) := ih (Nat.succ_le_succ (Nat.zero_le n))
          have hden : 0 < 1 - β (n + 1) :=
            sub_pos.2 (hβ (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
          rw [fegGenB_succ_succ]
          exact div_pos hpos hden

/-- Nonnegativity `0 ≤ fegGenB β k` for all `k` when `∀ k ≥ 1, β k < 1`. -/
theorem fegGenB_nonneg {β : ℕ → ℝ} (hβ : ∀ k ≥ 1, β k < 1) (k : ℕ) :
    0 ≤ fegGenB β k := by
  cases k with
  | zero => simp
  | succ m => exact (fegGenB_pos hβ (Nat.succ_le_succ (Nat.zero_le m))).le

/-- Auxiliary scalar sequence `A_k` for Moving Anchor FEG:
`A_0 = α_0 * (R_0^2 * α_0^2 - 1) / 2` and
`A_{k+1} = B_{k+1} * (1 - β_{k+1}) / (2 * β_{k+1}) * (α_{k+1} + 2 * ρ_{k+1}) - B_{k+1} * ρ_{k+1}`.
-/
def fegGenA (β α ρ : ℕ → ℝ) (R₀ : ℝ) : ℕ → ℝ
  | 0 => α 0 * (R₀ ^ 2 * α 0 ^ 2 - 1) / 2
  | k + 1 =>
      fegGenB β (k + 1) * (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) -
        fegGenB β (k + 1) * ρ (k + 1)

/-- Stepwise definitional equation for `fegGenA`. -/
theorem fegGenA_def (β α ρ : ℕ → ℝ) (R₀ : ℝ) :
    ∀ k : ℕ, fegGenA β α ρ R₀ k =
      match k with
      | 0 => α 0 * (R₀ ^ 2 * α 0 ^ 2 - 1) / 2
      | m + 1 =>
          fegGenB β (m + 1) * (1 - β (m + 1)) / (2 * β (m + 1)) * (α (m + 1) + 2 * ρ (m + 1)) -
            fegGenB β (m + 1) * ρ (m + 1)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `fegGenA β α ρ R₀ 0 = α 0 * (R₀ ^ 2 * α 0 ^ 2 - 1) / 2`. -/
@[simp, grind =]
theorem fegGenA_zero (β α ρ : ℕ → ℝ) (R₀ : ℝ) :
    fegGenA β α ρ R₀ 0 = α 0 * (R₀ ^ 2 * α 0 ^ 2 - 1) / 2 :=
  rfl

/-- Successor value for `fegGenA β α ρ R₀ (k + 1)`. -/
@[simp, grind =]
theorem fegGenA_succ (β α ρ : ℕ → ℝ) (R₀ : ℝ) (k : ℕ) :
    fegGenA β α ρ R₀ (k + 1) =
      fegGenB β (k + 1) * (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) -
        fegGenB β (k + 1) * ρ (k + 1) :=
  rfl

/-- At `k = 0`, when `α 0 = 1 / R₀` with `R₀ ≠ 0`, `fegGenA β α ρ R₀ 0 = 0`, matching the
`B_0 = 0` specialization of the `k ≥ 1` formula. -/
theorem fegGenA_zero_of_alpha_eq_inv {β α ρ : ℕ → ℝ} {R₀ : ℝ} (hR₀ : R₀ ≠ 0)
    (hα₀ : α 0 = 1 / R₀) :
    fegGenA β α ρ R₀ 0 = 0 := by
  rw [fegGenA_zero, hα₀]
  field_simp [hR₀]
  ring

/-- Moving-anchor FEG Lyapunov functional:
`V_k = A_k ‖G(z_k)‖^2 - B_k ⟪G(z_k), zBar_k - z_k⟫ + c_k ‖zStar - zBar_k‖^2`. -/
def maFegLyapunov (G : Z → Z) (A B c : ℕ → ℝ) (zStar : Z) (z zBar : ℕ → Z) (k : ℕ) : ℝ :=
  A k * ‖G (z k)‖ ^ 2 - B k * ⟪G (z k), zBar k - z k⟫ + c k * ‖zStar - zBar k‖ ^ 2

/-- Definitional unfolding of `maFegLyapunov`. -/
theorem maFegLyapunov_def (G : Z → Z) (A B c : ℕ → ℝ) (zStar : Z) (z zBar : ℕ → Z) :
    maFegLyapunov G A B c zStar z zBar = fun k ↦
      A k * ‖G (z k)‖ ^ 2 - B k * ⟪G (z k), zBar k - z k⟫ + c k * ‖zStar - zBar k‖ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `maFegLyapunov`. -/
@[simp, grind =]
theorem maFegLyapunov_apply (G : Z → Z) (A B c : ℕ → ℝ) (zStar : Z) (z zBar : ℕ → Z) (k : ℕ) :
    maFegLyapunov G A B c zStar z zBar k =
      A k * ‖G (z k)‖ ^ 2 - B k * ⟪G (z k), zBar k - z k⟫ + c k * ‖zStar - zBar k‖ ^ 2 :=
  rfl

end Definitions

/-! ### Lyapunov monotonicity (Lemma 5.4) and index-mismatch counterexample -/

section LyapunovMonotonicity

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Algebraic step identities relating consecutive Moving Anchor FEG iterates (`k ≥ 1`, `β_k < 1`):
1. `z_{k+1} - z_k = (β_k / (1 - β_k)) (zBar_k - z_{k+1}) - (α_k / (1 - β_k)) G(z_{k+1/2}) -`
   `2 ρ_k G(z_k)`
2. `z_{k+1} - z_{k+1/2} = α_k ((1 - β_k) G(z_k) - G(z_{k+1/2}))`. -/
private lemma maFeg_step_identities (G : Z → Z) (β α ρ γ : ℕ → ℝ) (z₀ : Z)
    {k : ℕ} (hβ_ne : 1 - β k ≠ 0) :
    let z := maFegIter G β α ρ γ z₀
    let zBar := maFegAnchor G β α ρ γ z₀
    let zHalf := maFegHalf G β α ρ γ z₀
    (z (k + 1) - z k =
      (β k / (1 - β k)) • (zBar k - z (k + 1)) -
        (α k / (1 - β k)) • G (zHalf k) - (2 * ρ k) • G (z k)) ∧
    (z (k + 1) - zHalf k = α k • ((1 - β k) • G (z k) - G (zHalf k))) := by
  intro z zBar zHalf
  have hdiff_half : z (k + 1) - zHalf k = α k • ((1 - β k) • G (z k) - G (zHalf k)) := by
    have hcoeff : ((1 - β k) * (α k + 2 * ρ k)) • G (z k) - ((1 - β k) * (2 * ρ k)) • G (z k) =
        α k • ((1 - β k) • G (z k)) := by
      rw [← sub_smul, smul_smul]
      congr 1
      ring
    have hz1 : z (k + 1) =
        (z k + β k • (zBar k - z k)) - α k • G (zHalf k) - ((1 - β k) * (2 * ρ k)) • G (z k) :=
      maFegIter_succ G β α ρ γ z₀ k
    have hz2 : zHalf k =
        (z k + β k • (zBar k - z k)) - ((1 - β k) * (α k + 2 * ρ k)) • G (z k) :=
      maFegHalf_eq G β α ρ γ z₀ k
    calc z (k + 1) - zHalf k
        = (z k + β k • (zBar k - z k) - α k • G (zHalf k) -
            ((1 - β k) * (2 * ρ k)) • G (z k)) -
            (z k + β k • (zBar k - z k) - ((1 - β k) * (α k + 2 * ρ k)) • G (z k)) := by
          rw [hz1, hz2]
      _ = (((1 - β k) * (α k + 2 * ρ k)) • G (z k) - ((1 - β k) * (2 * ρ k)) • G (z k)) -
            α k • G (zHalf k) := by
          abel
      _ = α k • ((1 - β k) • G (z k)) - α k • G (zHalf k) := by rw [hcoeff]
      _ = α k • ((1 - β k) • G (z k) - G (zHalf k)) := (smul_sub _ _ _).symm
  refine ⟨?_, hdiff_half⟩
  have hscaled : (1 - β k) • (z (k + 1) - z k) =
      β k • (zBar k - z (k + 1)) - α k • G (zHalf k) - ((1 - β k) * (2 * ρ k)) • G (z k) := by
    have hsucc : z (k + 1) - z k =
        β k • (zBar k - z k) - α k • G (zHalf k) - ((1 - β k) * (2 * ρ k)) • G (z k) := by
      simp only [z, zBar, zHalf, maFegIter_succ]
      module
    have h1 : (1 - β k) • (z (k + 1) - z k) =
        (z (k + 1) - z k) - β k • (z (k + 1) - z k) := by
      rw [sub_smul, one_smul]
    rw [h1]
    conv_lhs => enter [1]; rw [hsucc]
    module
  have hinv := congrArg (fun v : Z ↦ (1 - β k)⁻¹ • v) hscaled
  change (1 - β k)⁻¹ • ((1 - β k) • (z (k + 1) - z k)) =
      (1 - β k)⁻¹ •
        (β k • (zBar k - z (k + 1)) - α k • G (zHalf k) -
          ((1 - β k) * (2 * ρ k)) • G (z k)) at hinv
  rw [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul, smul_sub, smul_sub,
    smul_smul, smul_smul, smul_smul] at hinv
  have hc₁ : (1 - β k)⁻¹ * β k = β k / (1 - β k) := by rw [div_eq_inv_mul]
  have hc₂ : (1 - β k)⁻¹ * α k = α k / (1 - β k) := by rw [div_eq_inv_mul]
  have hc₃ : (1 - β k)⁻¹ * ((1 - β k) * (2 * ρ k)) = 2 * ρ k := by
    rw [← mul_assoc, inv_mul_cancel₀ hβ_ne, one_mul]
  rw [hc₁, hc₂, hc₃] at hinv
  exact hinv

/-- Key algebraic Lyapunov gap identity at `k ≥ 1` (generalizing Lee–Kim Lemma 7.1 to the
moving anchor): expresses `V_k - V_{k+1}` identically as the sum of the comonotonicity
dissipation term, the moving-anchor inner-product / norm-squared group, the Lipschitz gradient-norm
difference along `[z_{k+1/2}, z_{k+1}]`, and the step-recurrence slack. -/
private lemma maFegLyapunov_succ_gap_of_pos (G : Z → Z) (β α ρ γ : ℕ → ℝ) (R₀ : ℝ)
    (c : ℕ → ℝ) (zStar z₀ : Z) {k : ℕ} (hk : 1 ≤ k) (hβ_ne : β k ≠ 0) (h1mβ_ne : 1 - β k ≠ 0) :
    let z := maFegIter G β α ρ γ z₀
    let zBar := maFegAnchor G β α ρ γ z₀
    let zHalf := maFegHalf G β α ρ γ z₀
    let B := fegGenB β
    let A := fegGenA β α ρ R₀
    let V := maFegLyapunov G A B c zStar z zBar
    V k - V (k + 1) =
      (B k / β k) * (⟪G (z (k + 1)) - G (z k), z (k + 1) - z k⟫ -
        ρ k * ‖G (z (k + 1)) - G (z k)‖ ^ 2) +
      (B (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - zBar k⟫ +
        c k * ‖zStar - zBar k‖ ^ 2 - c (k + 1) * ‖zStar - zBar (k + 1)‖ ^ 2) +
      (B k * α k / (2 * β k * (1 - β k))) *
        (‖(1 - β k) • G (z k) - G (zHalf k)‖ ^ 2 - ‖G (z (k + 1)) - G (zHalf k)‖ ^ 2) +
      (B (k + 1) * (1 / (2 * β k) * (α k + 2 * ρ k) - ρ k) - A (k + 1)) *
        ‖G (z (k + 1))‖ ^ 2 := by
  intro z zBar zHalf B A V
  have hBk_succ : B (k + 1) = B k / (1 - β k) := fegGenB_succ_of_pos β hk
  have hAk : A k =
      B k * (1 - β k) / (2 * β k) * (α k + 2 * ρ k) - B k * ρ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  obtain ⟨hid1, _⟩ := maFeg_step_identities G β α ρ γ z₀ h1mβ_ne
  have hid2 : z (k + 1) - z k =
      β k • (zBar k - z k) - α k • G (zHalf k) - ((1 - β k) * (2 * ρ k)) • G (z k) := by
    simp only [z, zBar, zHalf, maFegIter_succ]
    module
  have hterm_Bk :
      -B k * ⟪G (z k), zBar k - z k⟫ + (B k / β k) * ⟪G (z k), z (k + 1) - z k⟫ =
        -((B k * α k) / β k) * ⟪G (z k), G (zHalf k)⟫ -
          (2 * B k * ρ k * (1 - β k) / β k) * ‖G (z k)‖ ^ 2 := by
    rw [hid2]
    have hlin : ⟪G (z k), β k • (zBar k - z k) - α k • G (zHalf k) -
          ((1 - β k) * (2 * ρ k)) • G (z k)⟫ =
        β k * ⟪G (z k), zBar k - z k⟫ - α k * ⟪G (z k), G (zHalf k)⟫ -
          ((1 - β k) * (2 * ρ k)) * ‖G (z k)‖ ^ 2 := by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hlin]
    field_simp [hβ_ne]
    ring
  have hterm_Bsucc :
      B (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - z (k + 1)⟫ -
        (B k / β k) * ⟪G (z (k + 1)), z (k + 1) - z k⟫ =
      B (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - zBar k⟫ +
        (B k * α k / (β k * (1 - β k))) * ⟪G (z (k + 1)), G (zHalf k)⟫ +
        (2 * B k * ρ k / β k) * ⟪G (z (k + 1)), G (z k)⟫ := by
    have hsplit : zBar (k + 1) - z (k + 1) = (zBar (k + 1) - zBar k) + (zBar k - z (k + 1)) := by
      abel
    have hlin1 : ⟪G (z (k + 1)), zBar (k + 1) - z (k + 1)⟫ =
        ⟪G (z (k + 1)), zBar (k + 1) - zBar k⟫ + ⟪G (z (k + 1)), zBar k - z (k + 1)⟫ := by
      rw [hsplit, inner_add_right]
    have hlin2 : ⟪G (z (k + 1)), z (k + 1) - z k⟫ =
        (β k / (1 - β k)) * ⟪G (z (k + 1)), zBar k - z (k + 1)⟫ -
          (α k / (1 - β k)) * ⟪G (z (k + 1)), G (zHalf k)⟫ -
          (2 * ρ k) * ⟪G (z (k + 1)), G (z k)⟫ := by
      rw [hid1, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right]
    rw [hlin1, hlin2, hBk_succ]
    field_simp [hβ_ne, h1mβ_ne]
    ring
  have hnorm_Gdiff : ‖G (z (k + 1)) - G (z k)‖ ^ 2 =
      ‖G (z (k + 1))‖ ^ 2 - 2 * ⟪G (z (k + 1)), G (z k)⟫ + ‖G (z k)‖ ^ 2 :=
    norm_sub_sq_real _ _
  have hnorm_gap1 : ‖(1 - β k) • G (z k) - G (zHalf k)‖ ^ 2 =
      (1 - β k) ^ 2 * ‖G (z k)‖ ^ 2 - 2 * (1 - β k) * ⟪G (z k), G (zHalf k)⟫ +
        ‖G (zHalf k)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    ring
  have hnorm_gap2 : ‖G (z (k + 1)) - G (zHalf k)‖ ^ 2 =
      ‖G (z (k + 1))‖ ^ 2 - 2 * ⟪G (z (k + 1)), G (zHalf k)⟫ + ‖G (zHalf k)‖ ^ 2 :=
    norm_sub_sq_real _ _
  have hV_diff : V k - V (k + 1) =
      A k * ‖G (z k)‖ ^ 2 - A (k + 1) * ‖G (z (k + 1))‖ ^ 2 +
        (-B k * ⟪G (z k), zBar k - z k⟫ + B (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - z (k + 1)⟫) +
        (c k * ‖zStar - zBar k‖ ^ 2 - c (k + 1) * ‖zStar - zBar (k + 1)‖ ^ 2) := by
    simp only [V, maFegLyapunov_apply]
    ring
  rw [hV_diff, inner_sub_left, hnorm_Gdiff, hnorm_gap1, hnorm_gap2]
  have hcancel_B :
      -B k * ⟪G (z k), zBar k - z k⟫ + B (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - z (k + 1)⟫ =
      (B k / β k) * (⟪G (z (k + 1)), z (k + 1) - z k⟫ - ⟪G (z k), z (k + 1) - z k⟫) +
        B (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - zBar k⟫ +
        (B k * α k / (β k * (1 - β k))) * ⟪G (z (k + 1)), G (zHalf k)⟫ -
        ((B k * α k) / β k) * ⟪G (z k), G (zHalf k)⟫ +
        (2 * B k * ρ k / β k) * ⟪G (z (k + 1)), G (z k)⟫ -
        (2 * B k * ρ k * (1 - β k) / β k) * ‖G (z k)‖ ^ 2 := by
    linarith [hterm_Bk, hterm_Bsucc]
  rw [hcancel_B, hAk, hBk_succ]
  field_simp [hβ_ne, h1mβ_ne]
  ring

/-- Key algebraic Lyapunov gap identity at `k = 0` (`β 0 = 1`, `B 0 = 0`, `B 1 = 1`):
expresses `V 0 - V 1` as the sum of the moving-anchor cancellation group, the initial
`R₀`-Lipschitz gradient gap, and the `k = 0` step-recurrence slack. -/
private lemma maFegLyapunov_zero_gap (G : Z → Z) (β α ρ γ : ℕ → ℝ) (R₀ : ℝ) (c : ℕ → ℝ)
    (zStar z₀ : Z) (hβ₀ : β 0 = 1) :
    let z := maFegIter G β α ρ γ z₀
    let zBar := maFegAnchor G β α ρ γ z₀
    let B := fegGenB β
    let A := fegGenA β α ρ R₀
    let V := maFegLyapunov G A B c zStar z zBar
    V 0 - V 1 =
      (B 1 * ⟪G (z 1), zBar 1 - zBar 0⟫ +
        c 0 * ‖zStar - zBar 0‖ ^ 2 - c 1 * ‖zStar - zBar 1‖ ^ 2) +
      (α 0 / 2) * (R₀ ^ 2 * α 0 ^ 2 * ‖G z₀‖ ^ 2 - ‖G (z 1) - G z₀‖ ^ 2) +
      (B 1 * (1 / (2 * β 0) * (α 0 + 2 * ρ 0) - ρ 0) - A 1) * ‖G (z 1)‖ ^ 2 := by
  intro z zBar B A V
  have hz1 : z 1 = z₀ - α 0 • G z₀ := by
    simp [z, maFegIter_succ, hβ₀]
  have hz_diff : zBar 0 - z 1 = α 0 • G z₀ := by
    rw [hz1]
    simp [zBar]
  have hsplit1 : zBar 1 - z 1 = (zBar 1 - zBar 0) + (zBar 0 - z 1) := by abel
  have hB0 : B 0 = 0 := fegGenB_zero β
  have hB1 : B 1 = 1 := fegGenB_one β
  have hA0 : A 0 = α 0 * (R₀ ^ 2 * α 0 ^ 2 - 1) / 2 := fegGenA_zero β α ρ R₀
  have hV0 : V 0 = A 0 * ‖G z₀‖ ^ 2 + c 0 * ‖zStar - zBar 0‖ ^ 2 := by
    simp [V, z, zBar, hB0]
  have hV1 : V 1 = A 1 * ‖G (z 1)‖ ^ 2 - B 1 * ⟪G (z 1), zBar 1 - z 1⟫ +
      c 1 * ‖zStar - zBar 1‖ ^ 2 := rfl
  have hinner_split : B 1 * ⟪G (z 1), zBar 1 - z 1⟫ =
      B 1 * ⟪G (z 1), zBar 1 - zBar 0⟫ + α 0 * ⟪G (z 1), G z₀⟫ := by
    rw [hsplit1, inner_add_right, hz_diff, real_inner_smul_right, mul_add, hB1, one_mul, one_mul]
  have hnorm_diff : ‖G (z 1) - G z₀‖ ^ 2 =
      ‖G (z 1)‖ ^ 2 - 2 * ⟪G (z 1), G z₀⟫ + ‖G z₀‖ ^ 2 :=
    norm_sub_sq_real _ _
  rw [hV0, hV1, hinner_split, hnorm_diff, hA0, hB1, hβ₀]
  ring

/-- Bound `V k - V (k + 1) - anchor_term ≥ 0` at every `k ≥ 0`, shared by both the positive-`γ_k`
Lyapunov monotonicity theorem and the negative-`γ_k` analysis. -/
theorem maFegLyapunov_step_non_anchor_nonneg (G : Z → Z) (β α ρ γ R : ℕ → ℝ) (z₀ : Z)
    (hR : ∀ k, 0 < R k)
    (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hstep : ∀ k : ℕ,
      fegGenA β α ρ (R 0) (k + 1) ≤
        fegGenB β (k + 1) * (1 / (2 * β k) * (α k + 2 * ρ k) - ρ k))
    (hLip₀ : ‖G (maFegIter G β α ρ γ z₀ 1) - G z₀‖ ≤ R 0 * ‖maFegIter G β α ρ γ z₀ 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      ‖G (maFegIter G β α ρ γ z₀ (k + 1)) - G (maFegHalf G β α ρ γ z₀ k)‖ ≤
        R k * ‖maFegIter G β α ρ γ z₀ (k + 1) - maFegHalf G β α ρ γ z₀ k‖)
    (hComono : ∀ k : ℕ,
      ρ k * ‖G (maFegIter G β α ρ γ z₀ (k + 1)) - G (maFegIter G β α ρ γ z₀ k)‖ ^ 2 ≤
        ⟪G (maFegIter G β α ρ γ z₀ (k + 1)) - G (maFegIter G β α ρ γ z₀ k),
          maFegIter G β α ρ γ z₀ (k + 1) - maFegIter G β α ρ γ z₀ k⟫)
    (c : ℕ → ℝ) (zStar : Z) (k : ℕ) :
    let z := maFegIter G β α ρ γ z₀
    let zBar := maFegAnchor G β α ρ γ z₀
    let B := fegGenB β
    let A := fegGenA β α ρ (R 0)
    let V := maFegLyapunov G A B c zStar z zBar
    0 ≤ (V k - V (k + 1)) -
      (B (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - zBar k⟫ +
        c k * ‖zStar - zBar k‖ ^ 2 - c (k + 1) * ‖zStar - zBar (k + 1)‖ ^ 2) := by
  intro z zBar B A V
  rcases k with _ | m
  · have hgap := maFegLyapunov_zero_gap G β α ρ γ (R 0) c zStar z₀ hβ₀
    have hz1 : z 1 - z₀ = -(α 0 • G z₀) := by
      simp [z, maFegIter_succ, hβ₀]
    have hnorm_lip : ‖G (z 1) - G z₀‖ ^ 2 ≤ (R 0 * α 0 * ‖G z₀‖) ^ 2 := by
      have hnn1 : 0 ≤ ‖G (z 1) - G z₀‖ := norm_nonneg _
      have hnn2 : 0 ≤ R 0 * ‖z 1 - z₀‖ := mul_nonneg (hR 0).le (norm_nonneg _)
      calc ‖G (z 1) - G z₀‖ ^ 2
          ≤ (R 0 * ‖z 1 - z₀‖) ^ 2 := sq_le_sq' (by linarith) hLip₀
        _ = (R 0 * α 0 * ‖G z₀‖) ^ 2 := by
            rw [hz1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hα 0).1]
            ring
    have hterm1 : 0 ≤ (α 0 / 2) * (R 0 ^ 2 * α 0 ^ 2 * ‖G z₀‖ ^ 2 - ‖G (z 1) - G z₀‖ ^ 2) := by
      refine mul_nonneg (by linarith [(hα 0).1]) ?_
      linarith [show (R 0 * α 0 * ‖G z₀‖) ^ 2 = R 0 ^ 2 * α 0 ^ 2 * ‖G z₀‖ ^ 2 by ring]
    have hterm2 : 0 ≤ (B 1 * (1 / (2 * β 0) * (α 0 + 2 * ρ 0) - ρ 0) - A 1) * ‖G (z 1)‖ ^ 2 :=
      mul_nonneg (sub_nonneg.2 (hstep 0)) (sq_nonneg _)
    change 0 ≤ (V 0 - V 1) -
      (B 1 * ⟪G (z 1), zBar 1 - zBar 0⟫ + c 0 * ‖zStar - zBar 0‖ ^ 2 -
        c 1 * ‖zStar - zBar 1‖ ^ 2)
    linarith [hgap, hterm1, hterm2]
  · have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hβm := hβ (m + 1) hk
    have h1mβ_pos : 0 < 1 - β (m + 1) := sub_pos.2 hβm.2
    have hgap := maFegLyapunov_succ_gap_of_pos G β α ρ γ (R 0) c zStar z₀ hk
      hβm.1.ne' h1mβ_pos.ne'
    have hB_pos : 0 < B (m + 1) := fegGenB_pos (fun j hj ↦ (hβ j hj).2) hk
    have hcom_coeff : 0 ≤ B (m + 1) / β (m + 1) := div_nonneg hB_pos.le hβm.1.le
    have hterm_com :
        0 ≤ (B (m + 1) / β (m + 1)) *
          (⟪G (z (m + 2)) - G (z (m + 1)), z (m + 2) - z (m + 1)⟫ -
            ρ (m + 1) * ‖G (z (m + 2)) - G (z (m + 1))‖ ^ 2) :=
      mul_nonneg hcom_coeff (sub_nonneg.2 (hComono (m + 1)))
    have hid_half := (maFeg_step_identities G β α ρ γ z₀ h1mβ_pos.ne').2
    have hRα_le : R (m + 1) * α (m + 1) ≤ 1 := by
      have h1 : R (m + 1) * α (m + 1) ≤ R (m + 1) * (1 / R (m + 1)) :=
        mul_le_mul_of_nonneg_left (hα (m + 1)).2 (hR (m + 1)).le
      rwa [mul_one_div_cancel (hR (m + 1)).ne'] at h1
    have hnorm_half :
        ‖G (z (m + 2)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ ≤
          ‖(1 - β (m + 1)) • G (z (m + 1)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ := by
      calc ‖G (z (m + 2)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖
          ≤ R (m + 1) * ‖z (m + 2) - maFegHalf G β α ρ γ z₀ (m + 1)‖ := hLip (m + 1)
        _ = (R (m + 1) * α (m + 1)) *
              ‖(1 - β (m + 1)) • G (z (m + 1)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ := by
            rw [hid_half, norm_smul, Real.norm_eq_abs, abs_of_pos (hα (m + 1)).1]
            ring
        _ ≤ 1 * ‖(1 - β (m + 1)) • G (z (m + 1)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ :=
            mul_le_mul_of_nonneg_right hRα_le (norm_nonneg _)
        _ = ‖(1 - β (m + 1)) • G (z (m + 1)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ :=
            one_mul _
    have hsq_half :
        ‖G (z (m + 2)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ ^ 2 ≤
          ‖(1 - β (m + 1)) • G (z (m + 1)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ ^ 2 := by
      have hnn1 : 0 ≤ ‖G (z (m + 2)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ := norm_nonneg _
      have hnn2 :
          0 ≤ ‖(1 - β (m + 1)) • G (z (m + 1)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ :=
        norm_nonneg _
      exact sq_le_sq' (by linarith) hnorm_half
    have hgap_coeff : 0 ≤ B (m + 1) * α (m + 1) / (2 * β (m + 1) * (1 - β (m + 1))) :=
      div_nonneg (mul_nonneg hB_pos.le (hα (m + 1)).1.le)
        (mul_nonneg (mul_nonneg zero_le_two hβm.1.le) h1mβ_pos.le)
    have hterm_lip :
        0 ≤ (B (m + 1) * α (m + 1) / (2 * β (m + 1) * (1 - β (m + 1)))) *
          (‖(1 - β (m + 1)) • G (z (m + 1)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ ^ 2 -
            ‖G (z (m + 2)) - G (maFegHalf G β α ρ γ z₀ (m + 1))‖ ^ 2) :=
      mul_nonneg hgap_coeff (sub_nonneg.2 hsq_half)
    have hterm_step :
        0 ≤ (B (m + 2) * (1 / (2 * β (m + 1)) * (α (m + 1) + 2 * ρ (m + 1)) - ρ (m + 1)) -
          A (m + 2)) * ‖G (z (m + 2))‖ ^ 2 :=
      mul_nonneg (sub_nonneg.2 (hstep (m + 1))) (sq_nonneg _)
    change 0 ≤ (V (m + 1) - V (m + 2)) -
      (B (m + 2) * ⟪G (z (m + 2)), zBar (m + 2) - zBar (m + 1)⟫ +
        c (m + 1) * ‖zStar - zBar (m + 1)‖ ^ 2 -
        c (m + 2) * ‖zStar - zBar (m + 2)‖ ^ 2)
    linarith [hgap, hterm_com, hterm_lip, hterm_step]

/-- Equivalent form of the repaired step-parameter recurrence condition: for `0 ≤ B (k + 1)`, the
ratio inequality `((1 - β_{k+1}) / (2 β_{k+1})) (α_{k+1} + 2 ρ_{k+1}) - ρ_{k+1} ≤`
`(1 / (2 β_k)) (α_k + 2 ρ_k) - ρ_k` implies
`fegGenA β α ρ R₀ (k + 1) ≤ fegGenB β (k + 1) * (1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)`. -/
theorem fegGenA_succ_le_of_step_ratio {β α ρ : ℕ → ℝ} (R₀ : ℝ) {k : ℕ}
    (hB_nn : 0 ≤ fegGenB β (k + 1))
    (hrec :
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k) :
    fegGenA β α ρ R₀ (k + 1) ≤
      fegGenB β (k + 1) * (1 / (2 * β k) * (α k + 2 * ρ k) - ρ k) := by
  have hmul := mul_le_mul_of_nonneg_left hrec hB_nn
  rw [fegGenA_succ]
  have hid :
      fegGenB β (k + 1) * (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) -
          fegGenB β (k + 1) * ρ (k + 1) =
        fegGenB β (k + 1) *
          ((1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1)) := by
    ring
  rw [hid]
  exact hmul

/-- One-step Moving Anchor FEG Lyapunov decrease `V (k + 1) ≤ V k` under the repaired
step-parameter recurrence condition (`- ρ (k + 1)` on the left-hand side) and closed upper step
endpoint `α_k ≤ 1 / R_k`. -/
theorem maFegLyapunov_succ_le (G : Z → Z) (β α ρ R : ℕ → ℝ) (c₀ : ℝ) (δ : ℕ → ℝ)
    (zStar z₀ : Z)
    (hR : ∀ k, 0 < R k)
    (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hLip₀ : ‖G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ 1) - G z₀‖ ≤
      R 0 * ‖maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      ‖G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1)) -
        G (maFegHalf G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k)‖ ≤
        R k * ‖maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1) -
          maFegHalf G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k‖)
    (hComono : ∀ k : ℕ,
      ρ k * ‖G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1)) -
        G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k)‖ ^ 2 ≤
        ⟪G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1)) -
          G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k),
          maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1) -
            maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k⟫)
    (k : ℕ) :
    let γ := anchorGamma (fegGenB β) (cSeq c₀ δ) δ
    let z := maFegIter G β α ρ γ z₀
    let zBar := maFegAnchor G β α ρ γ z₀
    maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar (k + 1) ≤
      maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar k := by
  let γ := anchorGamma (fegGenB β) (cSeq c₀ δ) δ
  have hstep : ∀ j : ℕ,
      fegGenA β α ρ (R 0) (j + 1) ≤
        fegGenB β (j + 1) * (1 / (2 * β j) * (α j + 2 * ρ j) - ρ j) := fun j ↦
    fegGenA_succ_le_of_step_ratio (R 0)
      (fegGenB_nonneg (fun i hi ↦ (hβ i hi).2) (j + 1)) (hrec j)
  have hnon := maFegLyapunov_step_non_anchor_nonneg G β α ρ γ R z₀ hR hα hβ₀ hβ hstep
    hLip₀ hLip hComono (cSeq c₀ δ) zStar k
  have hanc := anchor_update_lyapunov_nonneg (B := fegGenB β) hc₀ (fun i ↦ (hδ i).le) (hδ k)
    zStar (maFegAnchor G β α ρ γ z₀ k) (G (maFegIter G β α ρ γ z₀ (k + 1)))
  dsimp only at hnon hanc
  have hbar_eq :
      maFegAnchor G β α ρ γ z₀ (k + 1) =
        maFegAnchor G β α ρ γ z₀ k + γ (k + 1) • G (maFegIter G β α ρ γ z₀ (k + 1)) :=
    maFegAnchor_succ G β α ρ γ z₀ k
  rw [← hbar_eq] at hanc
  linarith

/-- Full nonincreasing property (`Antitone`) of the Moving Anchor FEG Lyapunov functional under
the repaired step-parameter recurrence condition. -/
theorem antitone_maFegLyapunov (G : Z → Z) (β α ρ R : ℕ → ℝ) (c₀ : ℝ) (δ : ℕ → ℝ)
    (zStar z₀ : Z)
    (hR : ∀ k, 0 < R k)
    (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hLip₀ : ‖G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ 1) - G z₀‖ ≤
      R 0 * ‖maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      ‖G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1)) -
        G (maFegHalf G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k)‖ ≤
        R k * ‖maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1) -
          maFegHalf G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k‖)
    (hComono : ∀ k : ℕ,
      ρ k * ‖G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1)) -
        G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k)‖ ^ 2 ≤
        ⟪G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1)) -
          G (maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k),
          maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ (k + 1) -
            maFegIter G β α ρ (anchorGamma (fegGenB β) (cSeq c₀ δ) δ) z₀ k⟫) :
    let γ := anchorGamma (fegGenB β) (cSeq c₀ δ) δ
    let z := maFegIter G β α ρ γ z₀
    let zBar := maFegAnchor G β α ρ γ z₀
    Antitone (maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar) :=
  antitone_nat_of_succ_le fun k ↦
    maFegLyapunov_succ_le G β α ρ R c₀ δ zStar z₀ hR hα hβ₀ hβ hrec hc₀ hδ
      hLip₀ hLip hComono k

/-- Global Lipschitz and global `ρ`-comonotone specialization of `antitone_maFegLyapunov`. -/
theorem antitone_maFegLyapunov_of_lipschitz_comonotone (G : Z → Z) (β α ρ R : ℕ → ℝ) (c₀ : ℝ)
    (δ : ℕ → ℝ) (zStar z₀ : Z)
    (hR : ∀ k, 0 < R k)
    (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hLipG : ∀ (k : ℕ) (z₁ z₂ : Z), ‖G z₁ - G z₂‖ ≤ R k * ‖z₁ - z₂‖)
    (hComonoG : ∀ k, IsComonotone (ρ k) G) :
    let γ := anchorGamma (fegGenB β) (cSeq c₀ δ) δ
    let z := maFegIter G β α ρ γ z₀
    let zBar := maFegAnchor G β α ρ γ z₀
    Antitone (maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar) :=
  antitone_maFegLyapunov G β α ρ R c₀ δ zStar z₀ hR hα hβ₀ hβ hrec hc₀ hδ
    (hLipG 0 _ _) (fun k ↦ hLipG k _ _) (fun k ↦ hComonoG k _ _)

/-! #### Explicit counterexample to the literal unshifted `-ρ_k` recurrence inequality -/

private def erratumBeta : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 5
  | 2 => 9 / 10
  | k + 3 => 1 / ((k + 3 : ℕ) + 1 : ℝ)

private def erratumAlpha : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 50
  | _ + 2 => 1 / 2

private def erratumRho : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | _ + 2 => -1 / 3

/-- Exact rational counterexample showing that replacing `- ρ (k + 1)` by `- ρ k` on the
left-hand side of the recurrence inequality invalidates monotonicity of the Moving Anchor FEG
Lyapunov functional `V_k`, even when `G = saddleOp (almostBilinear 0)` is globally `1`-Lipschitz
and `ρ_k`-comonotone with `-1 / 2 < ρ_k`, `α_k ∈ (0, 1)`, `β_0 = 1`, `β_k ∈ (0, 1)` for `k ≥ 1`,
`c₀ = 2`, `δ = geomDelta (1 / 10)`, and `zStar = 0` is the unique saddle point. Specifically,
`V 1 = 617 / 440 < 22820552356879 / 13305600000000 = V 2`. -/
theorem not_antitone_maFegLyapunov_literal_rho :
    ∃ (G : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (β α ρ R : ℕ → ℝ) (c₀ : ℝ) (δ : ℕ → ℝ) (zStar z₀ : WithLp 2 (ℝ × ℝ)),
      zStar ∈ zeroSetOp G ∧
      (∀ k, 0 < R k) ∧
      (∀ k, α k ∈ Set.Ioo 0 (1 / R k)) ∧
      β 0 = 1 ∧ (∀ k ≥ 1, β k ∈ Set.Ioo 0 1) ∧
      (∀ k, ρ k ∈ Set.Ioi (-1 / (2 * R k))) ∧
      (∀ k z₁ z₂, ‖G z₁ - G z₂‖ ≤ R k * ‖z₁ - z₂‖) ∧
      (∀ k, IsComonotone (ρ k) G) ∧
      0 < c₀ ∧ (∀ k, 0 < δ k) ∧ Summable (fun k ↦ Real.log (1 + δ k)) ∧
      (∀ k,
        (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ k ≤
          1 / (2 * β k) * (α k + 2 * ρ k) - ρ k) ∧
      let γ := anchorGamma (fegGenB β) (cSeq c₀ δ) δ
      let z := maFegIter G β α ρ γ z₀
      let zBar := maFegAnchor G β α ρ γ z₀
      let V := maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar
      ¬ Antitone V ∧ V 1 < V 2 := by
  let G := saddleOp (almostBilinear 0)
  let R : ℕ → ℝ := fun _ ↦ 1
  let c₀ : ℝ := 2
  let δ := geomDelta (1 / 10)
  let zStar : WithLp 2 (ℝ × ℝ) := 0
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hzStar : zStar ∈ zeroSetOp G := saddleOp_almostBilinear_zero 0
  have hR : ∀ k, 0 < R k := fun _ ↦ zero_lt_one
  have hα : ∀ k, erratumAlpha k ∈ Set.Ioo 0 (1 / R k) := fun k ↦ by
    rcases k with _ | _ | k <;> simp [erratumAlpha, R] <;> norm_num
  have hβ₀ : erratumBeta 0 = 1 := rfl
  have hβ : ∀ k ≥ 1, erratumBeta k ∈ Set.Ioo 0 1 := fun k hk ↦ by
    rcases k with _ | _ | _ | m
    · omega
    · simp only [erratumBeta, Set.mem_Ioo]; norm_num
    · simp only [erratumBeta, Set.mem_Ioo]; norm_num
    · have hm : (0 : ℝ) < (m + 3 : ℕ) + 1 := by positivity
      have hm1 : (1 : ℝ) < ((m + 3 : ℕ) : ℝ) + 1 := by
        push_cast
        linarith
      simp only [erratumBeta, Set.mem_Ioo]
      exact ⟨one_div_pos.2 hm, (div_lt_one hm).2 hm1⟩
  have hρ : ∀ k, erratumRho k ∈ Set.Ioi (-1 / (2 * R k)) := fun k ↦ by
    rcases k with _ | _ | k <;> simp [erratumRho, R] <;> norm_num
  have hLipG : ∀ k z₁ z₂, ‖G z₁ - G z₂‖ ≤ R k * ‖z₁ - z₂‖ := fun _ z₁ z₂ ↦ by
    simpa [R] using isSmoothSaddle_almostBilinear_zero.lipschitz_saddleOp z₁ z₂
  have hComonoG : ∀ k, IsComonotone (erratumRho k) G := fun k ↦ by
    have hρ_le : erratumRho k ≤ 0 := by
      rcases k with _ | _ | k <;> simp [erratumRho]; norm_num
    exact isComonotone_zero_saddleOp_almostBilinear_zero.mono hρ_le
  have hc₀ : (0 : ℝ) < c₀ := by norm_num
  have hδ : ∀ k, 0 < δ k := fun k ↦ geomDelta_pos (by norm_num) k
  have hsum : Summable (fun k ↦ Real.log (1 + δ k)) := summable_log_one_add_geomDelta (by norm_num)
  have hrec_lit : ∀ k,
      (1 - erratumBeta (k + 1)) / (2 * erratumBeta (k + 1)) *
          (erratumAlpha (k + 1) + 2 * erratumRho (k + 1)) - erratumRho k ≤
        1 / (2 * erratumBeta k) * (erratumAlpha k + 2 * erratumRho k) - erratumRho k := by
    intro k
    rcases k with _ | _ | _ | m
    · simp [erratumBeta, erratumAlpha, erratumRho]; norm_num
    · simp [erratumBeta, erratumAlpha, erratumRho]; norm_num
    · simp [erratumBeta, erratumAlpha, erratumRho]; norm_num
    · have hm : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) + 1 := by positivity
      have hm1 : (0 : ℝ) < ((m + 4 : ℕ) : ℝ) + 1 := by positivity
      simp only [erratumBeta, erratumAlpha, erratumRho]
      have hidL :
          (1 - 1 / (((m + 4 : ℕ) : ℝ) + 1)) / (2 * (1 / (((m + 4 : ℕ) : ℝ) + 1))) *
              (1 / 2 + 2 * (-1 / 3)) - (-1 / 3) =
            -((m : ℝ) + 4) / 12 + 1 / 3 := by
        field_simp [hm1.ne']
        push_cast
        ring
      have hidR :
          1 / (2 * (1 / (((m + 3 : ℕ) : ℝ) + 1))) * (1 / 2 + 2 * (-1 / 3)) - (-1 / 3) =
            -((m : ℝ) + 4) / 12 + 1 / 3 := by
        field_simp [hm.ne']
        push_cast
        ring
      rw [hidL, hidR]
  let γ := anchorGamma (fegGenB erratumBeta) (cSeq c₀ δ) δ
  let z := maFegIter G erratumBeta erratumAlpha erratumRho γ z₀
  let zBar := maFegAnchor G erratumBeta erratumAlpha erratumRho γ z₀
  let V := maFegLyapunov G (fegGenA erratumBeta erratumAlpha erratumRho (R 0))
    (fegGenB erratumBeta) (cSeq c₀ δ) zStar z zBar
  have hG_eval : ∀ w : WithLp 2 (ℝ × ℝ), G w = WithLp.toLp 2 (w.snd, -w.fst) := fun w ↦ by
    simp [G, saddleOp_almostBilinear]
  have hB1 : fegGenB erratumBeta 1 = 1 := rfl
  have hB2 : fegGenB erratumBeta 2 = 5 / 4 := by
    rw [fegGenB_succ_succ, hB1]
    simp [erratumBeta]
    norm_num
  have hA1 : fegGenA erratumBeta erratumAlpha erratumRho (R 0) 1 = 1 / 25 := by
    rw [fegGenA_succ, hB1]
    simp [erratumBeta, erratumAlpha, erratumRho]
    norm_num
  have hA2 : fegGenA erratumBeta erratumAlpha erratumRho (R 0) 2 = 175 / 432 := by
    rw [fegGenA_succ, hB2]
    simp [erratumBeta, erratumAlpha, erratumRho]
    norm_num
  have hc1 : cSeq c₀ δ 1 = 20 / 11 := by
    simp only [c₀, δ, cSeq_succ, cSeq_zero, geomDelta_apply]
    norm_num
  have hc2 : cSeq c₀ δ 2 = 400 / 231 := by
    rw [cSeq_succ, hc1]
    simp only [δ, geomDelta_apply]
    norm_num
  have hγ1 : γ 1 = 1 / 20 := by
    simp only [γ, anchorGamma_succ, hB1, hc1, δ, geomDelta_apply]
    norm_num
  have hγ2 : γ 2 = 11 / 320 := by
    simp only [γ, anchorGamma_succ, hB2, hc2, δ, geomDelta_apply]
    norm_num
  have hz1 : z 1 = WithLp.toLp 2 (1, 1 / 2) := by
    simp only [z, maFegIter_succ, maFegIter_zero, maFegAnchor_zero, maFegHalf_eq]
    rw [hG_eval, hG_eval]
    apply WithLp.ofLp_injective 2
    ext <;> simp [z₀, erratumBeta, erratumAlpha, erratumRho]
  have hzBar1 : zBar 1 = WithLp.toLp 2 (41 / 40, -1 / 20) := by
    simp only [zBar, maFegAnchor_succ, maFegAnchor_zero]
    change z₀ + γ 1 • G (z 1) = _
    rw [hγ1, hz1, hG_eval]
    apply WithLp.ofLp_injective 2
    ext <;> simp [z₀] <;> norm_num
  have hzHalf1 : maFegHalf G erratumBeta erratumAlpha erratumRho γ z₀ 1 =
      WithLp.toLp 2 (997 / 1000, 203 / 500) := by
    rw [maFegHalf_eq]
    change z 1 + erratumBeta 1 • (zBar 1 - z 1) -
      ((1 - erratumBeta 1) * (erratumAlpha 1 + 2 * erratumRho 1)) • G (z 1) = _
    rw [hz1, hzBar1, hG_eval]
    apply WithLp.ofLp_injective 2
    ext <;> simp [erratumBeta, erratumAlpha, erratumRho] <;> norm_num
  have hz2 : z 2 = WithLp.toLp 2 (12461 / 12500, 20497 / 50000) := by
    rw [show z 2 = maFegIter G erratumBeta erratumAlpha erratumRho γ z₀ (1 + 1) from rfl,
      maFegIter_succ]
    change z 1 + erratumBeta 1 • (zBar 1 - z 1) -
      erratumAlpha 1 • G (maFegHalf G erratumBeta erratumAlpha erratumRho γ z₀ 1) -
      ((1 - erratumBeta 1) * (2 * erratumRho 1)) • G (z 1) = _
    rw [hz1, hzBar1, hzHalf1, hG_eval, hG_eval]
    apply WithLp.ofLp_injective 2
    ext <;> simp [erratumBeta, erratumAlpha, erratumRho] <;> norm_num
  have hzBar2 : zBar 2 = WithLp.toLp 2 (16625467 / 16000000, -337071 / 4000000) := by
    rw [show zBar 2 = maFegAnchor G erratumBeta erratumAlpha erratumRho γ z₀ (1 + 1) from rfl,
      maFegAnchor_succ]
    change zBar 1 + γ 2 • G (z 2) = _
    rw [hzBar1, hγ2, hz2, hG_eval]
    apply WithLp.ofLp_injective 2
    ext <;> simp <;> norm_num
  have hV1 : V 1 = 617 / 440 := by
    simp only [V, maFegLyapunov_apply]
    change fegGenA erratumBeta erratumAlpha erratumRho (R 0) 1 * ‖G (z 1)‖ ^ 2 -
      fegGenB erratumBeta 1 * ⟪G (z 1), zBar 1 - z 1⟫ +
      cSeq c₀ δ 1 * ‖zStar - zBar 1‖ ^ 2 = _
    rw [hA1, hB1, hc1, hz1, hzBar1, hG_eval, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
    simp [zStar]
    norm_num
  have hV2 : V 2 = 22820552356879 / 13305600000000 := by
    simp only [V, maFegLyapunov_apply]
    change fegGenA erratumBeta erratumAlpha erratumRho (R 0) 2 * ‖G (z 2)‖ ^ 2 -
      fegGenB erratumBeta 2 * ⟪G (z 2), zBar 2 - z 2⟫ +
      cSeq c₀ δ 2 * ‖zStar - zBar 2‖ ^ 2 = _
    rw [hA2, hB2, hc2, hz2, hzBar2, hG_eval, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
    simp [zStar]
    norm_num
  have hV12 : V 1 < V 2 := by rw [hV1, hV2]; norm_num
  exact ⟨G, erratumBeta, erratumAlpha, erratumRho, R, c₀, δ, zStar, z₀,
    hzStar, hR, hα, hβ₀, hβ, hρ, hLipG, hComonoG, hc₀, hδ, hsum, hrec_lit,
    fun hanti ↦ not_le_of_gt hV12 (hanti (by decide : (1 : ℕ) ≤ 2)), hV12⟩

end LyapunovMonotonicity

/-! ### Standard Moving Anchor FEG `O(1 / k^2)` convergence theorem (Theorem 5.5) -/

section StandardConvergence

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Constant step-size schedule `α_k = 1 / R` for standard Moving Anchor FEG. -/
def fegStdAlpha (R : ℝ) (_ : ℕ) : ℝ :=
  1 / R

/-- Harmonic anchor-interpolation schedule `β_k = 1 / (k + 1)` for standard Moving Anchor FEG. -/
def fegStdBeta (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1)

/-- Constant comonotonicity schedule `ρ_k = ρ` for standard Moving Anchor FEG. -/
def fegStdRho (ρ : ℝ) (_ : ℕ) : ℝ :=
  ρ

/-- Definitional unfolding of `fegStdAlpha`. -/
theorem fegStdAlpha_def (R : ℝ) : fegStdAlpha R = fun _ ↦ 1 / R :=
  rfl

/-- Pointwise evaluation formula `fegStdAlpha R k = 1 / R`. -/
@[simp, grind =]
theorem fegStdAlpha_apply (R : ℝ) (k : ℕ) : fegStdAlpha R k = 1 / R :=
  rfl

/-- Definitional unfolding of `fegStdBeta`. -/
theorem fegStdBeta_def : fegStdBeta = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) :=
  rfl

/-- Pointwise evaluation formula `fegStdBeta k = 1 / (k + 1)`. -/
@[simp, grind =]
theorem fegStdBeta_apply (k : ℕ) : fegStdBeta k = 1 / ((k : ℝ) + 1) :=
  rfl

/-- Initial anchor interpolation parameter `fegStdBeta 0 = 1`. -/
@[grind =]
theorem fegStdBeta_zero : fegStdBeta 0 = 1 := by
  simp

/-- Definitional unfolding of `fegStdRho`. -/
theorem fegStdRho_def (ρ : ℝ) : fegStdRho ρ = fun _ ↦ ρ :=
  rfl

/-- Pointwise evaluation formula `fegStdRho ρ k = ρ`. -/
@[simp, grind =]
theorem fegStdRho_apply (ρ : ℝ) (k : ℕ) : fegStdRho ρ k = ρ :=
  rfl

/-- For `k ≥ 1`, `fegStdBeta k ∈ Set.Ioo 0 1`. -/
theorem fegStdBeta_mem_Ioo {k : ℕ} (hk : 1 ≤ k) : fegStdBeta k ∈ Set.Ioo 0 1 := by
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hgt : (1 : ℝ) < (k : ℝ) + 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
    linarith
  exact ⟨one_div_pos.2 hpos, (div_lt_one hpos).2 hgt⟩

/-- Closed form `fegGenB fegStdBeta k = (k : ℝ)` for all `k : ℕ`. -/
@[simp, grind =]
theorem fegGenB_fegStdBeta (k : ℕ) : fegGenB fegStdBeta k = (k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
      cases m with
      | zero => simp
      | succ n =>
          have hden : 1 - fegStdBeta (n + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
            rw [fegStdBeta_apply]
            have hne : (n + 1 : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            field_simp [hne]
            ring
          rw [fegGenB_succ_succ, ih, hden]
          push_cast
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]
          ring

/-- Closed form for `fegGenA` on the standard Moving Anchor FEG schedule:
`fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R k = k ^ 2 / 2 * (1 / R + 2 * ρ) - k * ρ`
for all `k : ℕ` when `R ≠ 0`. -/
theorem fegGenA_fegStd {R : ℝ} (hR : R ≠ 0) (ρ : ℝ) (k : ℕ) :
    fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R k =
      (k : ℝ) ^ 2 / 2 * (1 / R + 2 * ρ) - (k : ℝ) * ρ := by
  cases k with
  | zero =>
      rw [fegGenA_zero_of_alpha_eq_inv hR (fegStdAlpha_apply R 0)]
      norm_num
  | succ m =>
      rw [fegGenA_succ, fegGenB_fegStdBeta, fegStdBeta_apply, fegStdAlpha_apply, fegStdRho_apply]
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hm1, hm2]
      ring

/-- Standard Moving Anchor FEG step-parameter recurrence holds with equality for all `k : ℕ`. -/
theorem fegStd_step_rec_eq (R ρ : ℝ) (k : ℕ) :
    (1 - fegStdBeta (k + 1)) / (2 * fegStdBeta (k + 1)) *
        (fegStdAlpha R (k + 1) + 2 * fegStdRho ρ (k + 1)) - fegStdRho ρ (k + 1) =
      1 / (2 * fegStdBeta k) * (fegStdAlpha R k + 2 * fegStdRho ρ k) - fegStdRho ρ k := by
  simp only [fegStdBeta_apply, fegStdAlpha_apply, fegStdRho_apply]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hk1, hk2]
  ring

/-- Moving-anchor step-size schedule `γ_k` specialized to the standard FEG sequence `B_k = k`
and `c_k = cSeq c₀ δ k`. -/
def maFegStdGamma (c₀ : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ :=
  anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ

/-- Definitional unfolding of `maFegStdGamma`. -/
theorem maFegStdGamma_def (c₀ : ℝ) (δ : ℕ → ℝ) :
    maFegStdGamma c₀ δ = anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ :=
  rfl

/-- Main iterate sequence `z_k` of standard Moving Anchor FEG (`α_k = 1 / R`, `β_k = 1 / (k + 1)`,
`ρ_k = ρ`, `γ_k = anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ k`). -/
def maFegStdIter (G : Z → Z) (R ρ c₀ : ℝ) (δ : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  maFegIter G fegStdBeta (fegStdAlpha R) (fegStdRho ρ)
    (anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ) z₀ k

/-- Moving anchor sequence `zBar_k` of standard Moving Anchor FEG. -/
def maFegStdAnchor (G : Z → Z) (R ρ c₀ : ℝ) (δ : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  maFegAnchor G fegStdBeta (fegStdAlpha R) (fegStdRho ρ)
    (anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ) z₀ k

/-- Definitional unfolding of `maFegStdIter`. -/
theorem maFegStdIter_def (G : Z → Z) (R ρ c₀ : ℝ) (δ : ℕ → ℝ) (z₀ : Z) :
    maFegStdIter G R ρ c₀ δ z₀ =
      maFegIter G fegStdBeta (fegStdAlpha R) (fegStdRho ρ)
        (anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ) z₀ :=
  rfl

/-- Definitional unfolding of `maFegStdAnchor`. -/
theorem maFegStdAnchor_def (G : Z → Z) (R ρ c₀ : ℝ) (δ : ℕ → ℝ) (z₀ : Z) :
    maFegStdAnchor G R ρ c₀ δ z₀ =
      maFegAnchor G fegStdBeta (fegStdAlpha R) (fegStdRho ρ)
        (anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ) z₀ :=
  rfl

/-- Shared lower bound on the standard-schedule Moving Anchor FEG Lyapunov functional `V_k` for
`k ≥ 0`: whenever `G` is `ρ`-comonotone with `-1 / (2 * R) < ρ`, `zStar ∈ zeroSetOp G`, and
`0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ)`, we have
`((k : ℝ) ^ 2 / 4) * (1 / R + 2 * ρ) * ‖G (z k)‖ ^ 2 ≤ V k`. -/
theorem maFegStdLyapunov_lower_bound (G : Z → Z) {R ρ c₀ : ℝ} {δ : ℕ → ℝ}
    (z zBar : ℕ → Z) {zStar : Z}
    (hR : 0 < R) (hρ : -1 / (2 * R) < ρ) (hG_comono : IsComonotone ρ G)
    (hzStar : zStar ∈ zeroSetOp G)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcInf : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ))
    (k : ℕ) :
    ((k : ℝ) ^ 2 / 4) * (1 / R + 2 * ρ) * ‖G (z k)‖ ^ 2 ≤
      maFegLyapunov G (fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R)
        (fegGenB fegStdBeta) (cSeq c₀ δ) zStar z zBar k := by
  have hpos : 0 < 1 / R + 2 * ρ := by
    have hdiv : -1 / (2 * R) = -(1 / (2 * R)) := by ring
    linarith [show 1 / R = 2 * (1 / (2 * R)) by ring]
  have hAk : fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R k =
      (k : ℝ) ^ 2 / 2 * (1 / R + 2 * ρ) - (k : ℝ) * ρ :=
    fegGenA_fegStd hR.ne' ρ k
  have hBk : fegGenB fegStdBeta k = (k : ℝ) := fegGenB_fegStdBeta k
  have hsplit : zBar k - z k = (zBar k - zStar) - (z k - zStar) := by abel
  have hcom : (k : ℝ) * (ρ * ‖G (z k)‖ ^ 2) ≤ (k : ℝ) * ⟪G (z k), z k - zStar⟫ :=
    mul_le_mul_of_nonneg_left
      (hG_comono.mul_norm_sq_le_inner_of_mem_zeroSetOp hzStar (z k)) (Nat.cast_nonneg k)
  have hinner_split :
      (k : ℝ) * ⟪G (z k), zBar k - z k⟫ + (k : ℝ) * ρ * ‖G (z k)‖ ^ 2 ≤
        (k : ℝ) * ⟪G (z k), zBar k - zStar⟫ := by
    rw [hsplit, inner_sub_right, mul_sub]
    linarith
  have hcs : (k : ℝ) * ⟪G (z k), zBar k - zStar⟫ ≤
      (k : ℝ) * ‖G (z k)‖ * ‖zBar k - zStar‖ := by
    have hle := real_inner_le_norm (G (z k)) (zBar k - zStar)
    calc (k : ℝ) * ⟪G (z k), zBar k - zStar⟫
        ≤ (k : ℝ) * (‖G (z k)‖ * ‖zBar k - zStar‖) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
      _ = (k : ℝ) * ‖G (z k)‖ * ‖zBar k - zStar‖ := by ring
  have hyoung :
      (k : ℝ) * ‖G (z k)‖ * ‖zBar k - zStar‖ ≤
        ((k : ℝ) ^ 2 / 4) * (1 / R + 2 * ρ) * ‖G (z k)‖ ^ 2 +
          (1 / (1 / R + 2 * ρ)) * ‖zBar k - zStar‖ ^ 2 := by
    let t : ℝ := 1 / R + 2 * ρ
    have hsq : 0 ≤ (t * (k : ℝ) * ‖G (z k)‖ - 2 * ‖zBar k - zStar‖) ^ 2 := sq_nonneg _
    have hmul :
        4 * t * ((k : ℝ) * ‖G (z k)‖ * ‖zBar k - zStar‖) ≤
          4 * t * (((k : ℝ) ^ 2 / 4) * t * ‖G (z k)‖ ^ 2 + (1 / t) * ‖zBar k - zStar‖ ^ 2) := by
      have hdiv : t * (1 / t) = 1 := mul_one_div_cancel hpos.ne'
      have hexp :
          4 * t * (((k : ℝ) ^ 2 / 4) * t * ‖G (z k)‖ ^ 2 + (1 / t) * ‖zBar k - zStar‖ ^ 2) -
            4 * t * ((k : ℝ) * ‖G (z k)‖ * ‖zBar k - zStar‖) =
          (t * (k : ℝ) * ‖G (z k)‖ - 2 * ‖zBar k - zStar‖) ^ 2 +
            4 * (t * (1 / t) - 1) * ‖zBar k - zStar‖ ^ 2 := by
        ring
      rw [hdiv, sub_self, mul_zero, zero_mul, add_zero] at hexp
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hcInf_le : 1 / (1 / R + 2 * ρ) ≤ cSeq c₀ δ k :=
    le_trans (by linarith) (cInf_le_cSeq hc₀.le (fun i ↦ (hδ i).le) hsum k)
  have hnorm_sym : ‖zStar - zBar k‖ ^ 2 = ‖zBar k - zStar‖ ^ 2 := by rw [norm_sub_rev]
  have hc_term : 0 ≤ (cSeq c₀ δ k - 1 / (1 / R + 2 * ρ)) * ‖zBar k - zStar‖ ^ 2 :=
    mul_nonneg (sub_nonneg.2 hcInf_le) (sq_nonneg _)
  rw [maFegLyapunov_apply, hAk, hBk, hnorm_sym]
  linarith

/-- **$O(1 / k^2)$ convergence rate for Moving Anchor FEG**: for any `R`-Lipschitz,
`ρ`-comonotone operator `G` with `0 < R` and `-1 / (2 * R) < ρ`, any zero `zStar ∈ zeroSetOp G`,
and any positive summable anchor schedule `(c₀, δ)` with `1 / (1 / R + 2 * ρ) ≤ cInf c₀ δ`,
every iterate `k ≥ 1` of standard Moving Anchor FEG satisfies
`‖G (z_k)‖^2 ≤ 4 * c₀ * ‖z₀ - zStar‖^2 / (k^2 * (1 / R + 2 * ρ))`. -/
theorem maFeg_convergence_rate (G : Z → Z) {R ρ c₀ : ℝ} {δ : ℕ → ℝ} {zStar z₀ : Z}
    (hR : 0 < R) (hρ : -1 / (2 * R) < ρ)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hG_comono : IsComonotone ρ G) (hzStar : zStar ∈ zeroSetOp G)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcInf : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖G (maFegStdIter G R ρ c₀ δ z₀ k)‖ ^ 2 ≤
      4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) := by
  let z := maFegStdIter G R ρ c₀ δ z₀
  let zBar := maFegStdAnchor G R ρ c₀ δ z₀
  let V := maFegLyapunov G (fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R)
    (fegGenB fegStdBeta) (cSeq c₀ δ) zStar z zBar
  have hanti : Antitone V :=
    antitone_maFegLyapunov_of_lipschitz_comonotone G fegStdBeta (fegStdAlpha R) (fegStdRho ρ)
      (fun _ ↦ R) c₀ δ zStar z₀ (fun _ ↦ hR)
      (fun _ ↦ ⟨one_div_pos.2 hR, le_rfl⟩) fegStdBeta_zero (fun j hj ↦ fegStdBeta_mem_Ioo hj)
      (fun j ↦ (fegStd_step_rec_eq R ρ j).le) hc₀ hδ (fun _ ↦ hG_lip) (fun _ ↦ hG_comono)
  have hV_le_V0 : V k ≤ V 0 := hanti (Nat.zero_le k)
  have hV0 : V 0 = c₀ * ‖z₀ - zStar‖ ^ 2 := by
    simp only [V, maFegLyapunov_apply, fegGenA_zero_of_alpha_eq_inv hR.ne' (fegStdAlpha_apply R 0),
      fegGenB_zero, cSeq_zero, zBar, maFegStdAnchor_def, maFegAnchor_zero, zero_mul, sub_zero,
      zero_add, norm_sub_rev]
  have hlb := maFegStdLyapunov_lower_bound G z zBar hR hρ hG_comono hzStar hc₀ hδ hsum hcInf k
  have hcomb : ((k : ℝ) ^ 2 / 4) * (1 / R + 2 * ρ) * ‖G (z k)‖ ^ 2 ≤ c₀ * ‖z₀ - zStar‖ ^ 2 :=
    le_trans hlb (hV_le_V0.trans_eq hV0)
  have hpos : 0 < 1 / R + 2 * ρ := by
    have hdiv : -1 / (2 * R) = -(1 / (2 * R)) := by ring
    linarith [show 1 / R = 2 * (1 / (2 * R)) by ring]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hdenom_pos : 0 < (k : ℝ) ^ 2 * (1 / R + 2 * ρ) := by positivity
  rw [le_div_iff₀ hdenom_pos]
  linarith

/-- Smooth-saddle specialization of `maFeg_convergence_rate`: for an `R`-smooth function
`L : WithLp 2 (X × Y) → ℝ` whose saddle operator `saddleOp L` is `ρ`-comonotone with
`-1 / (2 * R) < ρ` and vanishes at `zStar`, Moving Anchor FEG achieves the `O(1 / k^2)` decay
bound on both `‖saddleOp L (z_k)‖^2` and `hamiltonian L (z_k)`. -/
theorem maFeg_saddle_convergence_rate {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : WithLp 2 (X × Y) → ℝ) {R ρ c₀ : ℝ} {δ : ℕ → ℝ} {zStar z₀ : WithLp 2 (X × Y)}
    (hR : 0 < R) (hρ : -1 / (2 * R) < ρ) (hSmooth : IsSmoothSaddle R L)
    (hComono : IsComonotone ρ (saddleOp L)) (hzStar : saddleOp L zStar = 0)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (hcInf : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ)) {k : ℕ} (hk : 1 ≤ k) :
    ‖saddleOp L (maFegStdIter (saddleOp L) R ρ c₀ δ z₀ k)‖ ^ 2 ≤
        4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) ∧
      hamiltonian L (maFegStdIter (saddleOp L) R ρ c₀ δ z₀ k) ≤
        4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) := by
  have hrate := maFeg_convergence_rate (saddleOp L) (z₀ := z₀) hR hρ hSmooth.lipschitz_saddleOp
    hComono hzStar hc₀ hδ hsum hcInf hk
  refine ⟨hrate, ?_⟩
  rw [hamiltonian_eq_norm_saddleOp_sq (hSmooth.differentiable _)]
  exact hrate

end StandardConvergence

end Papers.arxiv_2308_12359

end
