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

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.NormNum

/-!
# Moving Anchor FEG with `-γ_k` and Nonconvex-Nonconcave Benchmark

Complete Lean 4 formalization (under standard Lean axioms, proving all step bounds directly
from first principles) of the negative-`γ_k` Moving Anchor FEG variant (Lemma 5.6) and the
nonconvex-nonconcave quadratic benchmark (`main.tex`, lines 596–605 and 751–756; compiled as
Section 6) from:

- James K. Alcala, Yat Tin Chow, Mahesh Sunkula, *"Moving Anchor Extragradient Methods For Smooth
  Structured Minimax Problems"*, `arXiv:2308.12359v3`.

## Main declarations

- **Negative-`γ_k` Moving Anchor FEG iterates and quasi-monotonicity (Lemma 5.6)**:
  - `maFegNegState`, `maFegNegIter`, `maFegNegAnchor`, `maFegNegHalf`, `fegNegGamma`:
    adaptive negative-anchor step schedule `γ_{k+1} = min (anchorGamma B c δ (k+1))`
    `(e (k+1) / (2 * B (k+1) * ‖G z_{k+1}‖^2))`.
  - `maFegNeg_eq_maFeg`: identification with `maFegIter` / `maFegAnchor` / `maFegHalf` at
    `-fegNegGamma`.
  - `maFegNegLyapunov_succ_le`, `antitone_maFegNegLyapunov_sub_sum`,
    `maFegNegLyapunov_le_initial_add_tsum`: repaired quasi-monotonicity, shifted antitone Lyapunov
    functional, and uniform `V 0 + ∑' j, e (j + 1)` bound.
  - `maFegNeg_convergence_rate`, `maFegNeg_saddle_convergence_rate`: `O(1 / k^2)` rate.
- **Exact counterexample to literal Lyapunov monotonicity under `-γ_k`**:
  - `not_antitone_maFegLyapunov_negGamma`: exact rational counterexample on
    `saddleOp (almostBilinear 0)` showing `V 2 < V 3`.
- **Nonconvex-nonconcave benchmark**:
  - `maFeg_negComonotoneQuad_benchmark`: non-vacuous instantiation on the `1`-smooth,
    `(-1 / 3)`-comonotone, nonconvex-nonconcave, non-monotone saddle objective
    `negComonotoneQuad (-1 / 3) 1`.

## Source correspondence

From `main.tex` (`arXiv:2308.12359v3`):

- Lemma 5.6 (lines 596–603): `fegNegGamma`, `maFegNegIter`, `maFegNegLyapunov_succ_le`,
  `antitone_maFegNegLyapunov_sub_sum`, `maFegNeg_convergence_rate`, and
  `not_antitone_maFegLyapunov_negGamma` (see `README.md` for the quasi-monotonicity and
  shifted-Lyapunov notes).
- Numerical experiments section (lines 751–756, compiled as Section 6):
  `maFeg_negComonotoneQuad_benchmark`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2308_12359

/-! ### Moving Anchor FEG with `-γ_k`: quasi-monotonicity, rate, and counterexample (Lemma 5.6) -/

section NegativeGamma

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Coupled state `(z_k, zBar_k)` of Moving Anchor FEG with negated anchor step `-γ_{k+1}`, where
`γ_{k+1} = min (anchorGamma B c δ (k + 1)) (e (k + 1) / (2 * B (k + 1) * ‖G z_{k+1}‖ ^ 2))`
depends on the freshly computed `z_{k+1}` via the summable tolerance sequence `e : ℕ → ℝ`. -/
def maFegNegState (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) :
    ℕ → Z × Z
  | 0 => (z₀, z₀)
  | k + 1 =>
      let st := maFegNegState G β α ρ c₀ δ e z₀ k
      let zHalf := st.1 + β k • (st.2 - st.1) - ((1 - β k) * (α k + 2 * ρ k)) • G st.1
      let zNext := st.1 + β k • (st.2 - st.1) - α k • G zHalf - ((1 - β k) * (2 * ρ k)) • G st.1
      let γNext := min (anchorGamma (fegGenB β) (cSeq c₀ δ) δ (k + 1))
        (e (k + 1) / (2 * fegGenB β (k + 1) * ‖G zNext‖ ^ 2))
      let zBarNext := st.2 - γNext • G zNext
      (zNext, zBarNext)

/-- Main iterate sequence `z_k` of Moving Anchor FEG with `-γ_k`. -/
def maFegNegIter (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) : Z :=
  (maFegNegState G β α ρ c₀ δ e z₀ k).1

/-- Moving anchor sequence `zBar_k` of Moving Anchor FEG with `-γ_k`. -/
def maFegNegAnchor (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) : Z :=
  (maFegNegState G β α ρ c₀ δ e z₀ k).2

/-- Extragradient midpoint `z_{k + 1/2}` of Moving Anchor FEG with `-γ_k`. -/
def maFegNegHalf (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) : Z :=
  let z := maFegNegIter G β α ρ c₀ δ e z₀ k
  let zBar := maFegNegAnchor G β α ρ c₀ δ e z₀ k
  z + β k • (zBar - z) - ((1 - β k) * (α k + 2 * ρ k)) • G z

/-- Adaptive anchor step magnitude `γ_k` for Moving Anchor FEG with `-γ_k`: `γ_0 = 0` and
`γ_{k+1} = min (anchorGamma B c δ (k + 1)) (e (k + 1) / (2 * B (k + 1) * ‖G z_{k+1}‖ ^ 2))`. -/
def fegNegGamma (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let zNext := maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)
      min (anchorGamma (fegGenB β) (cSeq c₀ δ) δ (k + 1))
        (e (k + 1) / (2 * fegGenB β (k + 1) * ‖G zNext‖ ^ 2))

/-- Initial value `maFegNegIter G β α ρ c₀ δ e z₀ 0 = z₀`. -/
@[simp, grind =]
theorem maFegNegIter_zero (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) :
    maFegNegIter G β α ρ c₀ δ e z₀ 0 = z₀ :=
  rfl

/-- Initial anchor `maFegNegAnchor G β α ρ c₀ δ e z₀ 0 = z₀`. -/
@[simp, grind =]
theorem maFegNegAnchor_zero (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) :
    maFegNegAnchor G β α ρ c₀ δ e z₀ 0 = z₀ :=
  rfl

/-- Unfolding formula for `maFegNegHalf`. -/
@[simp, grind =]
theorem maFegNegHalf_eq (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    maFegNegHalf G β α ρ c₀ δ e z₀ k =
      maFegNegIter G β α ρ c₀ δ e z₀ k +
        β k • (maFegNegAnchor G β α ρ c₀ δ e z₀ k - maFegNegIter G β α ρ c₀ δ e z₀ k) -
        ((1 - β k) * (α k + 2 * ρ k)) • G (maFegNegIter G β α ρ c₀ δ e z₀ k) :=
  rfl

/-- Recursive update for `maFegNegIter`. -/
@[simp, grind =]
theorem maFegNegIter_succ (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    maFegNegIter G β α ρ c₀ δ e z₀ (k + 1) =
      maFegNegIter G β α ρ c₀ δ e z₀ k +
        β k • (maFegNegAnchor G β α ρ c₀ δ e z₀ k - maFegNegIter G β α ρ c₀ δ e z₀ k) -
        α k • G (maFegNegHalf G β α ρ c₀ δ e z₀ k) -
        ((1 - β k) * (2 * ρ k)) • G (maFegNegIter G β α ρ c₀ δ e z₀ k) :=
  rfl

/-- Recursive update for `maFegNegAnchor`. -/
@[simp, grind =]
theorem maFegNegAnchor_succ (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    maFegNegAnchor G β α ρ c₀ δ e z₀ (k + 1) =
      maFegNegAnchor G β α ρ c₀ δ e z₀ k -
        fegNegGamma G β α ρ c₀ δ e z₀ (k + 1) • G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) :=
  rfl

/-- Definitional identity identifying `maFegNegIter`, `maFegNegAnchor`, and `maFegNegHalf` with
the general Moving Anchor FEG sequences evaluated at `γ := -fegNegGamma G β α ρ c₀ δ e z₀`. -/
theorem maFegNeg_eq_maFeg (G : Z → Z) (β α ρ : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z)
    (k : ℕ) :
    maFegNegIter G β α ρ c₀ δ e z₀ k =
        maFegIter G β α ρ (-fegNegGamma G β α ρ c₀ δ e z₀) z₀ k ∧
      maFegNegAnchor G β α ρ c₀ δ e z₀ k =
        maFegAnchor G β α ρ (-fegNegGamma G β α ρ c₀ δ e z₀) z₀ k ∧
      maFegNegHalf G β α ρ c₀ δ e z₀ k =
        maFegHalf G β α ρ (-fegNegGamma G β α ρ c₀ δ e z₀) z₀ k := by
  let γ := -fegNegGamma G β α ρ c₀ δ e z₀
  have hpair : ∀ n,
      maFegNegIter G β α ρ c₀ δ e z₀ n = maFegIter G β α ρ γ z₀ n ∧
        maFegNegAnchor G β α ρ c₀ δ e z₀ n = maFegAnchor G β α ρ γ z₀ n := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
        have hIter : maFegNegIter G β α ρ c₀ δ e z₀ (m + 1) = maFegIter G β α ρ γ z₀ (m + 1) := by
          simp [maFegNegIter_succ, maFegIter_succ, ih.1, ih.2]
        refine ⟨hIter, ?_⟩
        rw [maFegNegAnchor_succ, maFegAnchor_succ, ih.2, hIter]
        change maFegAnchor G β α ρ γ z₀ m - fegNegGamma G β α ρ c₀ δ e z₀ (m + 1) • _ =
          maFegAnchor G β α ρ γ z₀ m + (-fegNegGamma G β α ρ c₀ δ e z₀ (m + 1)) • _
        rw [neg_smul, sub_eq_add_neg]
  refine ⟨(hpair k).1, (hpair k).2, ?_⟩
  simp only [maFegNegHalf_eq, maFegHalf_eq, (hpair k).1, (hpair k).2]
  rfl

/-- Anchor-step lower bound for the negated anchor step `zBar_{k+1} = zBar_k - γ_{k+1} • g`:
whenever `0 < c₀`, `∀ i, 0 ≤ δ i`, `0 < δ k`, and
`0 ≤ γ ≤ anchorGamma B (cSeq c₀ δ) δ (k + 1)`, we have
`-2 * γ * B (k + 1) * ‖g‖ ^ 2 ≤ B (k + 1) * ⟪g, (zBar - γ • g) - zBar⟫ +`
`c_k ‖zStar - zBar‖ ^ 2 - c_{k+1} ‖zStar - (zBar - γ • g)‖ ^ 2`. -/
private lemma anchor_neg_update_lyapunov_bound {c₀ : ℝ} {B δ : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hδ : ∀ i, 0 ≤ δ i) {k : ℕ} (hδk : 0 < δ k)
    {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hγ_le : γ ≤ anchorGamma B (cSeq c₀ δ) δ (k + 1)) (zStar zBar g : Z) :
    -2 * γ * B (k + 1) * ‖g‖ ^ 2 ≤
      B (k + 1) * ⟪g, (zBar - γ • g) - zBar⟫ +
        cSeq c₀ δ k * ‖zStar - zBar‖ ^ 2 -
        cSeq c₀ δ (k + 1) * ‖zStar - (zBar - γ • g)‖ ^ 2 := by
  have hdiss := anchor_step_dissipation_nonneg hc₀.le hδ hδk zStar zBar (zBar - γ • g)
  have hc_pos : 0 < cSeq c₀ δ (k + 1) := cSeq_pos hc₀ hδ (k + 1)
  have h1d_pos : 0 < 1 + 1 / δ k := by positivity
  have hγ_mul : cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * γ ≤ B (k + 1) := by
    calc cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * γ
        ≤ cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * anchorGamma B (cSeq c₀ δ) δ (k + 1) :=
          mul_le_mul_of_nonneg_left hγ_le (mul_nonneg hc_pos.le h1d_pos.le)
      _ = B (k + 1) := mul_anchorGamma_succ hc_pos.ne' hδk
  have hdiff1 : (zBar - γ • g) - zBar = -(γ • g) := by abel
  have hdiff2 : zBar - (zBar - γ • g) = γ • g := by abel
  have hin : B (k + 1) * ⟪g, (zBar - γ • g) - zBar⟫ = -γ * B (k + 1) * ‖g‖ ^ 2 := by
    rw [hdiff1, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm2 : cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * ‖zBar - (zBar - γ • g)‖ ^ 2 ≤
      γ * B (k + 1) * ‖g‖ ^ 2 := by
    rw [hdiff2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_nn, mul_pow]
    calc cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * (γ ^ 2 * ‖g‖ ^ 2)
        = γ * (cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * γ) * ‖g‖ ^ 2 := by ring
      _ ≤ γ * B (k + 1) * ‖g‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hγ_mul hγ_nn
  linarith

/-- One-step quasi-monotonicity of Moving Anchor FEG with `-γ_k`:
`V (k + 1) ≤ V k + 2 * γ_{k+1} * B_{k+1} * ‖G (z_{k+1})‖ ^ 2 ≤ V k + e (k + 1)`. -/
theorem maFegNegLyapunov_succ_le (G : Z → Z) (β α ρ R : ℕ → ℝ) (c₀ : ℝ) (δ e : ℕ → ℝ)
    (zStar z₀ : Z)
    (hR : ∀ k, 0 < R k)
    (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (he : ∀ k, 0 ≤ e k)
    (hLip₀ : ‖G (maFegNegIter G β α ρ c₀ δ e z₀ 1) - G z₀‖ ≤
      R 0 * ‖maFegNegIter G β α ρ c₀ δ e z₀ 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      ‖G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
        G (maFegNegHalf G β α ρ c₀ δ e z₀ k)‖ ≤
        R k * ‖maFegNegIter G β α ρ c₀ δ e z₀ (k + 1) -
          maFegNegHalf G β α ρ c₀ δ e z₀ k‖)
    (hComono : ∀ k : ℕ,
      ρ k * ‖G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
        G (maFegNegIter G β α ρ c₀ δ e z₀ k)‖ ^ 2 ≤
        ⟪G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
          G (maFegNegIter G β α ρ c₀ δ e z₀ k),
          maFegNegIter G β α ρ c₀ δ e z₀ (k + 1) -
            maFegNegIter G β α ρ c₀ δ e z₀ k⟫)
    (k : ℕ) :
    let γ := fegNegGamma G β α ρ c₀ δ e z₀
    let z := maFegNegIter G β α ρ c₀ δ e z₀
    let zBar := maFegNegAnchor G β α ρ c₀ δ e z₀
    let V := maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar
    V (k + 1) ≤ V k + 2 * γ (k + 1) * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2 ∧
      V (k + 1) ≤ V k + e (k + 1) := by
  let γ := fegNegGamma G β α ρ c₀ δ e z₀
  let γneg := -γ
  let z := maFegNegIter G β α ρ c₀ δ e z₀
  let zBar := maFegNegAnchor G β α ρ c₀ δ e z₀
  let V := maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar
  have hB_pos : 0 < fegGenB β (k + 1) :=
    fegGenB_pos (fun j hj ↦ (hβ j hj).2) (Nat.succ_le_succ (Nat.zero_le k))
  have hstep : ∀ j : ℕ,
      fegGenA β α ρ (R 0) (j + 1) ≤
        fegGenB β (j + 1) * (1 / (2 * β j) * (α j + 2 * ρ j) - ρ j) := fun j ↦
    fegGenA_succ_le_of_step_ratio (R 0)
      (fegGenB_nonneg (fun i hi ↦ (hβ i hi).2) (j + 1)) (hrec j)
  have hEq : ∀ j,
      maFegNegIter G β α ρ c₀ δ e z₀ j = maFegIter G β α ρ γneg z₀ j ∧
      maFegNegAnchor G β α ρ c₀ δ e z₀ j = maFegAnchor G β α ρ γneg z₀ j ∧
      maFegNegHalf G β α ρ c₀ δ e z₀ j = maFegHalf G β α ρ γneg z₀ j :=
    maFegNeg_eq_maFeg G β α ρ c₀ δ e z₀
  have hLip₀' : ‖G (maFegIter G β α ρ γneg z₀ 1) - G z₀‖ ≤
      R 0 * ‖maFegIter G β α ρ γneg z₀ 1 - z₀‖ := by
    simpa only [← (hEq 1).1] using hLip₀
  have hLip' : ∀ j : ℕ,
      ‖G (maFegIter G β α ρ γneg z₀ (j + 1)) - G (maFegHalf G β α ρ γneg z₀ j)‖ ≤
        R j * ‖maFegIter G β α ρ γneg z₀ (j + 1) - maFegHalf G β α ρ γneg z₀ j‖ := by
    intro j
    simpa only [← (hEq (j + 1)).1, ← (hEq j).2.2] using hLip j
  have hComono' : ∀ j : ℕ,
      ρ j * ‖G (maFegIter G β α ρ γneg z₀ (j + 1)) - G (maFegIter G β α ρ γneg z₀ j)‖ ^ 2 ≤
        ⟪G (maFegIter G β α ρ γneg z₀ (j + 1)) - G (maFegIter G β α ρ γneg z₀ j),
          maFegIter G β α ρ γneg z₀ (j + 1) - maFegIter G β α ρ γneg z₀ j⟫ := by
    intro j
    simpa only [← (hEq (j + 1)).1, ← (hEq j).1] using hComono j
  have hnon := maFegLyapunov_step_non_anchor_nonneg G β α ρ γneg R z₀ hR hα hβ₀ hβ hstep
    hLip₀' hLip' hComono' (cSeq c₀ δ) zStar k
  dsimp only at hnon
  have hV_eq : ∀ j,
      maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar
        (maFegIter G β α ρ γneg z₀) (maFegAnchor G β α ρ γneg z₀) j = V j := fun j ↦ by
    simp only [V, maFegLyapunov_apply]
    rw [← (hEq j).1, ← (hEq j).2.1]
  rw [hV_eq k, hV_eq (k + 1), ← (hEq (k + 1)).1, ← (hEq (k + 1)).2.1, ← (hEq k).2.1] at hnon
  have hγ_nn : 0 ≤ γ (k + 1) := by
    simp only [γ, fegNegGamma]
    have hc_nn : 0 ≤ cSeq c₀ δ (k + 1) := (cSeq_pos hc₀ (fun i ↦ (hδ i).le) (k + 1)).le
    exact le_min (anchorGamma_succ_nonneg hB_pos.le hc_nn (hδ k))
      (div_nonneg (he (k + 1)) (mul_nonneg (mul_nonneg zero_le_two hB_pos.le) (sq_nonneg _)))
  have hγ_le_anc : γ (k + 1) ≤ anchorGamma (fegGenB β) (cSeq c₀ δ) δ (k + 1) := by
    simp only [γ, fegNegGamma]
    exact min_le_left _ _
  have hγ_le_e : γ (k + 1) ≤ e (k + 1) / (2 * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2) := by
    simp only [γ, fegNegGamma]
    exact min_le_right _ _
  have hanc := anchor_neg_update_lyapunov_bound hc₀ (fun i ↦ (hδ i).le) (hδ k)
    hγ_nn hγ_le_anc zStar (zBar k) (G (z (k + 1)))
  have hbar_succ : zBar (k + 1) = zBar k - γ (k + 1) • G (z (k + 1)) :=
    maFegNegAnchor_succ G β α ρ c₀ δ e z₀ k
  rw [← hbar_succ] at hanc
  have hbound1 : V (k + 1) ≤ V k + 2 * γ (k + 1) * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2 := by
    linarith
  have hbound2 : 2 * γ (k + 1) * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2 ≤ e (k + 1) := by
    by_cases hG0 : ‖G (z (k + 1))‖ = 0
    · simp [hG0, he (k + 1)]
    · have hdenom_pos : 0 < 2 * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2 := by positivity
      calc 2 * γ (k + 1) * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2
          = γ (k + 1) * (2 * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2) := by ring
        _ ≤ (e (k + 1) / (2 * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2)) *
              (2 * fegGenB β (k + 1) * ‖G (z (k + 1))‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hγ_le_e hdenom_pos.le
        _ = e (k + 1) := div_mul_cancel₀ _ hdenom_pos.ne'
  exact ⟨hbound1, hbound1.trans (by linarith)⟩

/-- Shifted Lyapunov monotonicity for Moving Anchor FEG with `-γ_k`: the shifted functional
`k ↦ V_k - ∑ j ∈ Finset.range k, e (j + 1)` is antitone (`Antitone`) whenever `0 ≤ e k`. -/
theorem antitone_maFegNegLyapunov_sub_sum (G : Z → Z) (β α ρ R : ℕ → ℝ) (c₀ : ℝ)
    (δ e : ℕ → ℝ) (zStar z₀ : Z)
    (hR : ∀ k, 0 < R k)
    (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (he : ∀ k, 0 ≤ e k)
    (hLip₀ : ‖G (maFegNegIter G β α ρ c₀ δ e z₀ 1) - G z₀‖ ≤
      R 0 * ‖maFegNegIter G β α ρ c₀ δ e z₀ 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      ‖G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
        G (maFegNegHalf G β α ρ c₀ δ e z₀ k)‖ ≤
        R k * ‖maFegNegIter G β α ρ c₀ δ e z₀ (k + 1) -
          maFegNegHalf G β α ρ c₀ δ e z₀ k‖)
    (hComono : ∀ k : ℕ,
      ρ k * ‖G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
        G (maFegNegIter G β α ρ c₀ δ e z₀ k)‖ ^ 2 ≤
        ⟪G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
          G (maFegNegIter G β α ρ c₀ δ e z₀ k),
          maFegNegIter G β α ρ c₀ δ e z₀ (k + 1) -
            maFegNegIter G β α ρ c₀ δ e z₀ k⟫) :
    let z := maFegNegIter G β α ρ c₀ δ e z₀
    let zBar := maFegNegAnchor G β α ρ c₀ δ e z₀
    let V := maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar
    Antitone (fun k : ℕ ↦ V k - ∑ j ∈ Finset.range k, e (j + 1)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hle := (maFegNegLyapunov_succ_le G β α ρ R c₀ δ e zStar z₀ hR hα hβ₀ hβ hrec hc₀ hδ he
    hLip₀ hLip hComono k).2
  rw [Finset.sum_range_succ]
  linarith

/-- Uniform upper bound `V k ≤ V 0 + ∑' j : ℕ, e (j + 1)` for Moving Anchor FEG with `-γ_k`
when `e` is nonnegative and summable. -/
theorem maFegNegLyapunov_le_initial_add_tsum (G : Z → Z) (β α ρ R : ℕ → ℝ) (c₀ : ℝ)
    (δ e : ℕ → ℝ) (zStar z₀ : Z)
    (hR : ∀ k, 0 < R k)
    (hα : ∀ k, 0 < α k ∧ α k ≤ 1 / R k)
    (hβ₀ : β 0 = 1) (hβ : ∀ k ≥ 1, β k ∈ Set.Ioo 0 1)
    (hrec : ∀ k : ℕ,
      (1 - β (k + 1)) / (2 * β (k + 1)) * (α (k + 1) + 2 * ρ (k + 1)) - ρ (k + 1) ≤
        1 / (2 * β k) * (α k + 2 * ρ k) - ρ k)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (he : ∀ k, 0 ≤ e k) (hesum : Summable e)
    (hLip₀ : ‖G (maFegNegIter G β α ρ c₀ δ e z₀ 1) - G z₀‖ ≤
      R 0 * ‖maFegNegIter G β α ρ c₀ δ e z₀ 1 - z₀‖)
    (hLip : ∀ k : ℕ,
      ‖G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
        G (maFegNegHalf G β α ρ c₀ δ e z₀ k)‖ ≤
        R k * ‖maFegNegIter G β α ρ c₀ δ e z₀ (k + 1) -
          maFegNegHalf G β α ρ c₀ δ e z₀ k‖)
    (hComono : ∀ k : ℕ,
      ρ k * ‖G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
        G (maFegNegIter G β α ρ c₀ δ e z₀ k)‖ ^ 2 ≤
        ⟪G (maFegNegIter G β α ρ c₀ δ e z₀ (k + 1)) -
          G (maFegNegIter G β α ρ c₀ δ e z₀ k),
          maFegNegIter G β α ρ c₀ δ e z₀ (k + 1) -
            maFegNegIter G β α ρ c₀ δ e z₀ k⟫)
    (k : ℕ) :
    let z := maFegNegIter G β α ρ c₀ δ e z₀
    let zBar := maFegNegAnchor G β α ρ c₀ δ e z₀
    let V := maFegLyapunov G (fegGenA β α ρ (R 0)) (fegGenB β) (cSeq c₀ δ) zStar z zBar
    V k ≤ V 0 + ∑' j : ℕ, e (j + 1) := by
  have hanti := antitone_maFegNegLyapunov_sub_sum G β α ρ R c₀ δ e zStar z₀ hR hα hβ₀ hβ hrec
    hc₀ hδ he hLip₀ hLip hComono
  have hle0 := hanti (Nat.zero_le k)
  dsimp only at hle0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hle0
  have hesum_shift : Summable (fun j : ℕ ↦ e (j + 1)) :=
    (summable_nat_add_iff 1).2 hesum
  have hfin_le : ∑ j ∈ Finset.range k, e (j + 1) ≤ ∑' j : ℕ, e (j + 1) :=
    hesum_shift.sum_le_tsum (Finset.range k) (fun j _ ↦ he (j + 1))
  linarith

/-- Standard-schedule Moving Anchor FEG iterate sequence with `-γ_k`. -/
def maFegNegStdIter (G : Z → Z) (R ρ c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  maFegNegIter G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ k

/-- Standard-schedule Moving Anchor FEG anchor sequence with `-γ_k`. -/
def maFegNegStdAnchor (G : Z → Z) (R ρ c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  maFegNegAnchor G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ k

/-- Explicit `O(1 / k^2)` convergence rate for Moving Anchor FEG with `-γ_k`:
under the standard assumptions (`0 < R`, `-1 / (2 * R) < ρ`, `1 / (1 / R + 2 * ρ) ≤ cInf c₀ δ`) and
a nonnegative summable sequence `e`, every iterate `k ≥ 1` satisfies
`‖G (z_k)‖^2 ≤ 4 * (c₀ * ‖z₀ - zStar‖^2 + ∑' j : ℕ, e (j + 1)) / (k^2 * (1 / R + 2 * ρ))`. -/
theorem maFegNeg_convergence_rate (G : Z → Z) {R ρ c₀ : ℝ} {δ e : ℕ → ℝ} {zStar z₀ : Z}
    (hR : 0 < R) (hρ : -1 / (2 * R) < ρ)
    (hG_lip : ∀ z₁ z₂ : Z, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖)
    (hG_comono : IsComonotone ρ G) (hzStar : zStar ∈ zeroSetOp G)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (he : ∀ k, 0 ≤ e k) (hesum : Summable e)
    (hcInf : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖G (maFegNegStdIter G R ρ c₀ δ e z₀ k)‖ ^ 2 ≤
      4 * (c₀ * ‖z₀ - zStar‖ ^ 2 + ∑' j : ℕ, e (j + 1)) / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) := by
  let z := maFegNegStdIter G R ρ c₀ δ e z₀
  let zBar := maFegNegStdAnchor G R ρ c₀ δ e z₀
  let V := maFegLyapunov G (fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R)
    (fegGenB fegStdBeta) (cSeq c₀ δ) zStar z zBar
  have hV_le := maFegNegLyapunov_le_initial_add_tsum G fegStdBeta (fegStdAlpha R) (fegStdRho ρ)
    (fun _ ↦ R) c₀ δ e zStar z₀ (fun _ ↦ hR)
    (fun _ ↦ ⟨one_div_pos.2 hR, le_rfl⟩) fegStdBeta_zero (fun j hj ↦ fegStdBeta_mem_Ioo hj)
    (fun j ↦ (fegStd_step_rec_eq R ρ j).le) hc₀ hδ he hesum
    (hG_lip _ _) (fun _ ↦ hG_lip _ _) (fun j ↦ hG_comono _ _) k
  change V k ≤ V 0 + ∑' j : ℕ, e (j + 1) at hV_le
  have hV0 : V 0 = c₀ * ‖z₀ - zStar‖ ^ 2 := by
    simp only [V, maFegLyapunov_apply, fegGenA_zero_of_alpha_eq_inv hR.ne' (fegStdAlpha_apply R 0),
      fegGenB_zero, cSeq_zero, zBar, maFegNegStdAnchor, maFegNegAnchor_zero, zero_mul, sub_zero,
      zero_add, norm_sub_rev]
  have hlb := maFegStdLyapunov_lower_bound G z zBar hR hρ hG_comono hzStar hc₀ hδ hsum hcInf k
  have hcomb : ((k : ℝ) ^ 2 / 4) * (1 / R + 2 * ρ) * ‖G (z k)‖ ^ 2 ≤
      c₀ * ‖z₀ - zStar‖ ^ 2 + ∑' j : ℕ, e (j + 1) := by
    linarith [hV_le, hV0, hlb]
  have hpos : 0 < 1 / R + 2 * ρ := by
    have hdiv : -1 / (2 * R) = -(1 / (2 * R)) := by ring
    linarith [show 1 / R = 2 * (1 / (2 * R)) by ring]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hdenom_pos : 0 < (k : ℝ) ^ 2 * (1 / R + 2 * ρ) := by positivity
  rw [le_div_iff₀ hdenom_pos]
  linarith

/-- Smooth-saddle specialization of `maFegNeg_convergence_rate`. -/
theorem maFegNeg_saddle_convergence_rate {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : WithLp 2 (X × Y) → ℝ) {R ρ c₀ : ℝ} {δ e : ℕ → ℝ} {zStar z₀ : WithLp 2 (X × Y)}
    (hR : 0 < R) (hρ : -1 / (2 * R) < ρ) (hSmooth : IsSmoothSaddle R L)
    (hComono : IsComonotone ρ (saddleOp L)) (hzStar : saddleOp L zStar = 0)
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k) (hsum : Summable (fun k ↦ Real.log (1 + δ k)))
    (he : ∀ k, 0 ≤ e k) (hesum : Summable e)
    (hcInf : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ)) {k : ℕ} (hk : 1 ≤ k) :
    ‖saddleOp L (maFegNegStdIter (saddleOp L) R ρ c₀ δ e z₀ k)‖ ^ 2 ≤
        4 * (c₀ * ‖z₀ - zStar‖ ^ 2 + ∑' j : ℕ, e (j + 1)) / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) ∧
      hamiltonian L (maFegNegStdIter (saddleOp L) R ρ c₀ δ e z₀ k) ≤
        4 * (c₀ * ‖z₀ - zStar‖ ^ 2 + ∑' j : ℕ, e (j + 1)) / ((k : ℝ) ^ 2 * (1 / R + 2 * ρ)) := by
  have hrate := maFegNeg_convergence_rate (saddleOp L) (z₀ := z₀) hR hρ
    hSmooth.lipschitz_saddleOp hComono hzStar hc₀ hδ hsum he hesum hcInf hk
  refine ⟨hrate, ?_⟩
  rw [hamiltonian_eq_norm_saddleOp_sq (hSmooth.differentiable _)]
  exact hrate

/-! #### Exact counterexample to literal Lyapunov monotonicity under `-γ_k` -/

private def negGamDelta : ℕ → ℝ
  | 0 => 1 / 4
  | 1 => 1 / 4
  | 2 => 1 / 2
  | k + 3 => 1 / 100 * (1 / 2 : ℝ) ^ k

/-- Explicit counterexample showing that under `-γ_k` with the adaptive step rule
`γ_{k+1} = min (anchorGamma B c δ (k + 1)) (e (k + 1) / (2 * B (k + 1) * ‖G z_{k+1}‖ ^ 2))`,
the unshifted Moving Anchor FEG Lyapunov functional `V_k` can strictly increase (`V 2 < V 3`),
even on the standard monotone schedule (`R = 1`, `ρ = 0`, `G = saddleOp (almostBilinear 0)`,
`0 < c₀`, `1 < cInf c₀ δ`, `Summable e`). -/
theorem not_antitone_maFegLyapunov_negGamma :
    ∃ (G : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (R ρ c₀ : ℝ) (δ e : ℕ → ℝ) (zStar z₀ : WithLp 2 (ℝ × ℝ)),
      0 < R ∧ -1 / (2 * R) < ρ ∧ zStar ∈ zeroSetOp G ∧
      (∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖) ∧ IsComonotone ρ G ∧
      0 < c₀ ∧ (∀ k, 0 < δ k) ∧ Summable (fun k ↦ Real.log (1 + δ k)) ∧
      0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ) ∧ (∀ k, 0 ≤ e k) ∧ Summable e ∧
      let z := maFegNegStdIter G R ρ c₀ δ e z₀
      let zBar := maFegNegStdAnchor G R ρ c₀ δ e z₀
      let V := maFegLyapunov G (fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R)
        (fegGenB fegStdBeta) (cSeq c₀ δ) zStar z zBar
      ¬ Antitone V ∧ V 2 < V 3 := by
  let G := saddleOp (almostBilinear 0)
  let R : ℝ := 1; let ρ : ℝ := 0; let c₀ : ℝ := 45 / 16
  let δ := negGamDelta; let e := geomDelta 800
  let zStar : WithLp 2 (ℝ × ℝ) := 0; let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hR : (0 : ℝ) < R := zero_lt_one
  have hρ : -1 / (2 * R) < ρ := by norm_num [R, ρ]
  have hzStar : zStar ∈ zeroSetOp G := saddleOp_almostBilinear_zero 0
  have hLipG : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ R * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    simpa [R] using isSmoothSaddle_almostBilinear_zero.lipschitz_saddleOp z₁ z₂
  have hComonoG : IsComonotone ρ G := isComonotone_zero_saddleOp_almostBilinear_zero
  have hc₀ : (0 : ℝ) < c₀ := by norm_num [c₀]
  have hδ : ∀ k, 0 < δ k := fun k ↦ by
    rcases k with _ | _ | _ | m
    · simp [δ, negGamDelta]
    · simp [δ, negGamDelta]
    · simp [δ, negGamDelta]
    · simp only [δ, negGamDelta]; positivity
  have hδ_sum : Summable δ := by
    rw [← summable_nat_add_iff 3]
    exact (summable_geomDelta (1 / 100) : Summable (fun m : ℕ ↦ δ (m + 3)))
  have hsum : Summable (fun k ↦ Real.log (1 + δ k)) :=
    summable_log_one_add_of_summable (fun k ↦ (hδ k).le) hδ_sum
  have hc1 : cSeq c₀ δ 1 = 9 / 4 := by simp [c₀, δ, negGamDelta]; norm_num
  have hc2 : cSeq c₀ δ 2 = 9 / 5 := by rw [cSeq_succ, hc1]; simp [δ, negGamDelta]; norm_num
  have hc3 : cSeq c₀ δ 3 = 6 / 5 := by rw [cSeq_succ, hc2]; simp [δ, negGamDelta]; norm_num
  have hcInf : 0 ≤ cInf c₀ δ - 1 / (1 / R + 2 * ρ) := by
    have htail_sum : ∑' m : ℕ, Real.log (1 + δ (m + 3)) ≤ 1 / 50 := by
      have hlog_le : ∀ m : ℕ, Real.log (1 + δ (m + 3)) ≤ geomDelta (1 / 100) m := fun m ↦ by
        have hpos : 0 < 1 + δ (m + 3) := by linarith [hδ (m + 3)]
        have h := Real.log_le_sub_one_of_pos hpos
        have hm : δ (m + 3) = geomDelta (1 / 100) m := rfl
        linarith
      have htsum_geom : ∑' m : ℕ, geomDelta (1 / 100) m = 1 / 50 := by
        simp only [geomDelta_apply, tsum_mul_left, tsum_geometric_two]; norm_num
      exact ((summable_nat_add_iff 3).2 hsum |>.tsum_le_tsum hlog_le
        (summable_geomDelta (1 / 100))).trans_eq htsum_geom
    have hfull_sum : ∑' k : ℕ, Real.log (1 + δ k) =
        (∑ k ∈ Finset.range 3, Real.log (1 + δ k)) + ∑' m : ℕ, Real.log (1 + δ (m + 3)) :=
      (hsum.sum_add_tsum_nat_add 3).symm
    have hc3_exp : cSeq c₀ δ 3 = c₀ * Real.exp (-∑ k ∈ Finset.range 3, Real.log (1 + δ k)) :=
      cSeq_eq_mul_exp_neg_sum c₀ (fun k ↦ (hδ k).le) 3
    have hcInf_eq : cInf c₀ δ = cSeq c₀ δ 3 * Real.exp (-∑' m : ℕ, Real.log (1 + δ (m + 3))) := by
      rw [cInf_def, hfull_sum, neg_add, Real.exp_add, ← mul_assoc, ← hc3_exp]
    have hexp_lb : 49 / 50 ≤ Real.exp (-∑' m : ℕ, Real.log (1 + δ (m + 3))) := by
      have h1 : -((1 : ℝ) / 50) ≤ -∑' m : ℕ, Real.log (1 + δ (m + 3)) := neg_le_neg htail_sum
      linarith [Real.add_one_le_exp (-(1 / 50 : ℝ)), Real.exp_le_exp.2 h1]
    have hcInf_ge : (6 / 5 : ℝ) * (49 / 50) ≤ cInf c₀ δ := by
      rw [hcInf_eq, hc3]; exact mul_le_mul_of_nonneg_left hexp_lb (by norm_num)
    have hRHS : 1 / (1 / R + 2 * ρ) = 1 := by norm_num [R, ρ]
    linarith
  have he : ∀ k, 0 ≤ e k := geomDelta_nonneg (by norm_num)
  have hesum : Summable e := summable_geomDelta 800
  let z := maFegNegStdIter G R ρ c₀ δ e z₀
  let zBar := maFegNegStdAnchor G R ρ c₀ δ e z₀
  let V := maFegLyapunov G (fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R)
    (fegGenB fegStdBeta) (cSeq c₀ δ) zStar z zBar
  have hG_eval : ∀ w : WithLp 2 (ℝ × ℝ), G w = WithLp.toLp 2 (w.snd, -w.fst) := fun w ↦ by
    simp [G, saddleOp_almostBilinear]
  have hz1 : z 1 = WithLp.toLp 2 (1, 1) := by
    simp only [z, maFegNegStdIter, maFegNegIter_succ, maFegNegIter_zero, maFegNegAnchor_zero,
      maFegNegHalf_eq]
    rw [hG_eval, hG_eval]; apply WithLp.ofLp_injective 2; ext <;> simp [z₀, R, ρ]
  have hγ1 : fegNegGamma G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 1 = 4 / 45 := by
    simp only [fegNegGamma]
    change min (anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ 1)
      (e 1 / (2 * fegGenB fegStdBeta 1 * ‖G (z 1)‖ ^ 2)) = 4 / 45
    have hanc1 : anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ 1 = 4 / 45 := by
      simp only [anchorGamma_succ, fegGenB_fegStdBeta, hc1, δ, negGamDelta]; norm_num
    have he1 : e 1 / (2 * fegGenB fegStdBeta 1 * ‖G (z 1)‖ ^ 2) = 100 := by
      rw [hz1, hG_eval, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, e,
        geomDelta_apply, fegGenB_fegStdBeta]; norm_num
    rw [hanc1, he1]; norm_num
  have hzBar1 : zBar 1 = WithLp.toLp 2 (41 / 45, 4 / 45) := by
    simp only [zBar, maFegNegStdAnchor, maFegNegAnchor_succ, maFegNegAnchor_zero]
    change z₀ - fegNegGamma G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 1 • G (z 1) = _
    rw [hγ1, hz1, hG_eval]; apply WithLp.ofLp_injective 2; ext <;> simp [z₀]; norm_num
  have hzHalf1 : maFegNegHalf G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 1 =
      WithLp.toLp 2 (41 / 90, 47 / 45) := by
    rw [maFegNegHalf_eq]
    change z 1 + fegStdBeta 1 • (zBar 1 - z 1) -
      ((1 - fegStdBeta 1) * (fegStdAlpha R 1 + 2 * fegStdRho ρ 1)) • G (z 1) = _
    rw [hz1, hzBar1, hG_eval]; apply WithLp.ofLp_injective 2
    ext
    · simp [R, ρ]; norm_num
    · simp [R, ρ]; norm_num
  have hz2 : z 2 = WithLp.toLp 2 (-4 / 45, 1) := by
    change maFegNegIter G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ (1 + 1) = _
    rw [maFegNegIter_succ]
    change z 1 + fegStdBeta 1 • (zBar 1 - z 1) -
      fegStdAlpha R 1 • G (maFegNegHalf G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 1) -
      ((1 - fegStdBeta 1) * (2 * fegStdRho ρ 1)) • G (z 1) = _
    rw [hz1, hzBar1, hzHalf1, hG_eval, hG_eval]
    apply WithLp.ofLp_injective 2; ext <;> simp [R, ρ] <;> norm_num
  have hγ2 : fegNegGamma G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 2 = 2 / 9 := by
    change fegNegGamma G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ (1 + 1) = 2 / 9
    rw [fegNegGamma]
    change min (anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ 2)
      (e 2 / (2 * fegGenB fegStdBeta 2 * ‖G (z 2)‖ ^ 2)) = 2 / 9
    have hanc2 : anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ 2 = 2 / 9 := by
      simp only [anchorGamma_succ, fegGenB_fegStdBeta, hc2, δ, negGamDelta]; norm_num
    have he2 : e 2 / (2 * fegGenB fegStdBeta 2 * ‖G (z 2)‖ ^ 2) = 101250 / 2041 := by
      rw [hz2, hG_eval, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, e,
        geomDelta_apply, fegGenB_fegStdBeta]; norm_num
    rw [hanc2, he2]; norm_num
  have hzBar2 : zBar 2 = WithLp.toLp 2 (31 / 45, 28 / 405) := by
    change maFegNegAnchor G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ (1 + 1) = _
    rw [maFegNegAnchor_succ]
    change zBar 1 - fegNegGamma G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 2 • G (z 2) = _
    rw [hzBar1, hγ2, hz2, hG_eval]; apply WithLp.ofLp_injective 2; ext <;> simp <;> norm_num
  have hzHalf2 : maFegNegHalf G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 2 =
      WithLp.toLp 2 (-67 / 135, 766 / 1215) := by
    rw [maFegNegHalf_eq]
    change z 2 + fegStdBeta 2 • (zBar 2 - z 2) -
      ((1 - fegStdBeta 2) * (fegStdAlpha R 2 + 2 * fegStdRho ρ 2)) • G (z 2) = _
    rw [hz2, hzBar2, hG_eval]; apply WithLp.ofLp_injective 2; ext <;> simp [R, ρ] <;> norm_num
  have hz3 : z 3 = WithLp.toLp 2 (-559 / 1215, 47 / 243) := by
    change maFegNegIter G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ (2 + 1) = _
    rw [maFegNegIter_succ]
    change z 2 + fegStdBeta 2 • (zBar 2 - z 2) -
      fegStdAlpha R 2 • G (maFegNegHalf G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 2) -
      ((1 - fegStdBeta 2) * (2 * fegStdRho ρ 2)) • G (z 2) = _
    rw [hz2, hzBar2, hzHalf2, hG_eval, hG_eval]
    apply WithLp.ofLp_injective 2; ext <;> simp [R, ρ] <;> norm_num
  have hγ3 : fegNegGamma G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 3 = 5 / 6 := by
    change fegNegGamma G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ (2 + 1) = 5 / 6
    rw [fegNegGamma]
    change min (anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ 3)
      (e 3 / (2 * fegGenB fegStdBeta 3 * ‖G (z 3)‖ ^ 2)) = 5 / 6
    have hanc3 : anchorGamma (fegGenB fegStdBeta) (cSeq c₀ δ) δ 3 = 5 / 6 := by
      simp only [anchorGamma_succ, fegGenB_fegStdBeta, hc3, δ, negGamDelta]; norm_num
    have he3 : e 3 / (2 * fegGenB fegStdBeta 3 * ‖G (z 3)‖ ^ 2) = 12301875 / 183853 := by
      rw [hz3, hG_eval, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, e,
        geomDelta_apply, fegGenB_fegStdBeta]; norm_num
    rw [hanc3, he3]; norm_num
  have hzBar3 : zBar 3 = WithLp.toLp 2 (3847 / 7290, -2291 / 7290) := by
    change maFegNegAnchor G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ (2 + 1) = _
    rw [maFegNegAnchor_succ]
    change zBar 2 - fegNegGamma G fegStdBeta (fegStdAlpha R) (fegStdRho ρ) c₀ δ e z₀ 3 • G (z 3) = _
    rw [hzBar2, hγ3, hz3, hG_eval]; apply WithLp.ofLp_injective 2; ext <;> simp <;> norm_num
  have hA2 : fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R 2 = 2 := by
    rw [fegGenA_fegStd hR.ne' ρ 2]; norm_num [R, ρ]
  have hA3 : fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R 3 = 9 / 2 := by
    rw [fegGenA_fegStd hR.ne' ρ 3]; norm_num [R, ρ]
  have hV2 : V 2 = 9043 / 6075 := by
    simp only [V, maFegLyapunov_apply]
    change fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R 2 * ‖G (z 2)‖ ^ 2 -
      fegGenB fegStdBeta 2 * ⟪G (z 2), zBar 2 - z 2⟫ + cSeq c₀ δ 2 * ‖zStar - zBar 2‖ ^ 2 = _
    rw [hA2, fegGenB_fegStdBeta, hc2, hz2, hzBar2, hG_eval, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]; simp [zStar]; norm_num
  have hV3 : V 3 = 7533776 / 4428675 := by
    simp only [V, maFegLyapunov_apply]
    change fegGenA fegStdBeta (fegStdAlpha R) (fegStdRho ρ) R 3 * ‖G (z 3)‖ ^ 2 -
      fegGenB fegStdBeta 3 * ⟪G (z 3), zBar 3 - z 3⟫ + cSeq c₀ δ 3 * ‖zStar - zBar 3‖ ^ 2 = _
    rw [hA3, fegGenB_fegStdBeta, hc3, hz3, hzBar3, hG_eval, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]; simp [zStar]; norm_num
  have hV23 : V 2 < V 3 := by rw [hV2, hV3]; norm_num
  exact ⟨G, R, ρ, c₀, δ, e, zStar, z₀, hR, hρ, hzStar, hLipG, hComonoG, hc₀, hδ, hsum,
    hcInf, he, hesum, fun hanti ↦ not_le_of_gt hV23 (hanti (by decide : (2 : ℕ) ≤ 3)), hV23⟩

end NegativeGamma

/-! ### Nonconvex-nonconcave negative-comonotone benchmark -/

section NonconvexBenchmark

/-- Concrete instantiation on the paper's nonconvex-nonconcave
negative-comonotone quadratic objective `L = negComonotoneQuad (-1 / 3) 1`:
1. `L` is `1`-smooth, not convex-concave, and `saddleOp L` is `(-1 / 3)`-comonotone (with
   `-1 / 2 < -1 / 3`) and not monotone.
2. There exists a concrete positive summable anchor schedule `(c₀, δ)` (`δ = geomDelta (1 / 2)`)
   satisfying `3 = 1 / (1 / 1 + 2 * (-1 / 3)) ≤ cInf c₀ δ`.
3. Both `‖saddleOp L (z_k)‖ ^ 2` and `hamiltonian L (z_k)` satisfy the exact `O(1 / k^2)` decay
   bound `12 * c₀ / k^2` for all `k ≥ 1` starting from `z₀ = (1, 0)` toward `zStar = 0`. -/
theorem maFeg_negComonotoneQuad_benchmark :
    let L := negComonotoneQuad (-1 / 3) 1
    let zStar : WithLp 2 (ℝ × ℝ) := 0
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    let δ := geomDelta (1 / 2)
    IsSmoothSaddle 1 L ∧
      IsComonotone (-1 / 3) (saddleOp L) ∧
      ¬ IsConvexConcave L ∧
      ¬ IsMonotoneOperator (saddleOp L) ∧
      saddleOp L zStar = 0 ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ (∀ k, 0 < δ k) ∧ Summable (fun k ↦ Real.log (1 + δ k)) ∧
        0 ≤ cInf c₀ δ - 1 / (1 / (1 : ℝ) + 2 * (-1 / 3)) ∧
        ∀ k ≥ 1,
          ‖saddleOp L (maFegStdIter (saddleOp L) 1 (-1 / 3) c₀ δ z₀ k)‖ ^ 2 ≤
            12 * c₀ / (k : ℝ) ^ 2 ∧
          hamiltonian L (maFegStdIter (saddleOp L) 1 (-1 / 3) c₀ δ z₀ k) ≤
            12 * c₀ / (k : ℝ) ^ 2 := by
  let L := negComonotoneQuad (-1 / 3) 1
  let zStar : WithLp 2 (ℝ × ℝ) := 0
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  let δ := geomDelta (1 / 2)
  have hSmooth : IsSmoothSaddle 1 L := isSmoothSaddle_negComonotoneQuad_example
  have hComono : IsComonotone (-1 / 3) (saddleOp L) :=
    isComonotone_saddleOp_negComonotoneQuad_example
  have hNCC : ¬ IsConvexConcave L := not_isConvexConcave_negComonotoneQuad_example
  have hNMono : ¬ IsMonotoneOperator (saddleOp L) :=
    not_isMonotoneOperator_saddleOp_negComonotoneQuad_example
  have hzStar : saddleOp L zStar = 0 := saddleOp_negComonotoneQuad_zero (-1 / 3) 1
  obtain ⟨c₀, hc₀, hcInf_le⟩ := exists_c0_pos_and_le_cInf δ (1 / (1 / (1 : ℝ) + 2 * (-1 / 3)))
  have hδ : ∀ k, 0 < δ k := fun k ↦ geomDelta_pos (by norm_num) k
  have hsum : Summable (fun k ↦ Real.log (1 + δ k)) := summable_log_one_add_geomDelta (by norm_num)
  have hcInf : 0 ≤ cInf c₀ δ - 1 / (1 / (1 : ℝ) + 2 * (-1 / 3)) := sub_nonneg.2 hcInf_le
  have hz₀_norm : ‖z₀ - zStar‖ ^ 2 = 1 := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
    simp [z₀]
  refine ⟨hSmooth, hComono, hNCC, hNMono, hzStar, c₀, hc₀, hδ, hsum, hcInf, fun k hk ↦ ?_⟩
  have hrate := maFeg_saddle_convergence_rate L (R := 1) (ρ := -1 / 3) (c₀ := c₀) (δ := δ)
    (zStar := zStar) (z₀ := z₀) zero_lt_one (by norm_num) hSmooth hComono hzStar hc₀ hδ hsum
    hcInf hk
  have hrhs : 4 * c₀ * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) ^ 2 * (1 / (1 : ℝ) + 2 * (-1 / 3))) =
      12 * c₀ / (k : ℝ) ^ 2 := by
    rw [hz₀_norm]
    ring
  rw [hrhs] at hrate
  exact hrate

end NonconvexBenchmark

end Papers.arxiv_2308_12359

end
