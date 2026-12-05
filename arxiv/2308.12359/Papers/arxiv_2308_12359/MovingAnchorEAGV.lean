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

public import Papers.arxiv_2308_12359.FixedAnchorEAG

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Moving-Anchor EAG-V Algorithm, Negative-`γ_k` Analysis, and Counterexample

Formalization of Section 4 of `main.tex` (`arXiv:2308.12359v3`):

- Moving-anchor EAG-V (`maEagvHalf`, `maEagvStep`, `maEagvState`, `maEagvIter`,
  `maEagvAnchor`), recovery of fixed-anchor EAG-V at `γ = 0`
  (`maEagvIter_zero_gamma_eq_eagvFixedIter`), the moving-anchor Lyapunov functional
  `maEagvLyapunov`, monotonicity (`maEagvLyapunov_antitone`,
  `maEagvLyapunov_antitone_of_ineq`), and the explicit `O(1 / k^2)` convergence rate
  (`maEagv_convergence_rate`, `hamiltonian_maEagvIter_le`).
- Section 4.1 negative-`γ_k` analysis (`negAnchorGamma`, `negSignedGamma`, `maEagvNegIter`,
  `maEagvNegAnchor`, `maEagvNegShiftedLyapunov`): one-step quasi-monotonicity
  (`maEagvNeg_lyapunov_step_bound`), monotonicity of the shifted functional
  (`maEagvNeg_shiftedLyapunov_antitone`), explicit `O(1 / k^2)` convergence rate
  (`maEagvNeg_convergence_rate`), and a concrete rational refutation
  (`not_antitone_maEagvLyapunov_negGamma`) of the literal unshifted nonincreasing claim.
- Concrete non-vacuity witness on `almostBilinear` (`maEagv_nonvacuity_almostBilinear`).

## Main declarations

- **Moving-anchor EAG-V**: `maEagvHalf`, `maEagvStep`, `maEagvState`, `maEagvIter`,
  `maEagvAnchor`, `maEagvIter_zero_gamma_eq_eagvFixedIter`, `maEagvLyapunov`,
  `maEagvLyapunov_succ_le_of_ineq`, `maEagvLyapunov_antitone_of_ineq`,
  `maEagvLyapunov_antitone`, `maEagv_convergence_rate`, `hamiltonian_maEagvIter_le`.
- **Negative-`γ_k` analysis & counterexample**: `negAnchorGamma`, `negSignedGamma`, `maEagvNegIter`,
  `maEagvNegAnchor`, `maEagvNegShiftedLyapunov`, `maEagvNeg_lyapunov_step_bound`,
  `maEagvNeg_shiftedLyapunov_antitone`, `maEagvNeg_convergence_rate`,
  `not_antitone_maEagvLyapunov_negGamma`.
- **Non-vacuity witness**: `maEagv_nonvacuity_almostBilinear`.

## Source correspondence

From `main.tex` (`arXiv:2308.12359v3`), Section 4 (lines 234–447):

- Section 4 (lines 234–400): `maEagvIter`, `maEagvAnchor`, `maEagvLyapunov`,
  `maEagvLyapunov_antitone` (Lemma 4.1), `maEagv_convergence_rate` and
  `hamiltonian_maEagvIter_le` (Theorem 4.2, eq. (4.23); formalizing the bound derived in the
  proof without the stray `2 V_0` and `/ 4` display factors; see `README.md`).
- Section 4.1 (lines 401–447): Lemma 4.3 (`negAnchorGamma`, `maEagvNeg_lyapunov_step_bound`,
  `maEagvNeg_shiftedLyapunov_antitone`, `maEagvNeg_convergence_rate`, and
  `not_antitone_maEagvLyapunov_negGamma`; see `README.md` for the quasi-monotonicity and
  shifted-Lyapunov notes).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2308_12359

/-! ### Section 4: Moving Anchor EAG-V Algorithm, Lemma 4.1, and Theorem 4.2 -/

section MovingAnchorEAGV

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Half-step vector in moving-anchor EAG:
`z^{k+1/2} = z^k + β_k • (zBar^k - z^k) - α_k • G(z^k)`. -/
def maEagvHalf (G : Z → Z) (β α : ℕ → ℝ) (z zBar : Z) (k : ℕ) : Z :=
  z + β k • (zBar - z) - α k • G z

/-- Definitional unfolding of `maEagvHalf`. -/
theorem maEagvHalf_def (G : Z → Z) (β α : ℕ → ℝ) (z zBar : Z) (k : ℕ) :
    maEagvHalf G β α z zBar k = z + β k • (zBar - z) - α k • G z := rfl

/-- Pointwise evaluation formula for `maEagvHalf`. -/
@[simp, grind =]
theorem maEagvHalf_apply (G : Z → Z) (β α : ℕ → ℝ) (z zBar : Z) (k : ℕ) :
    maEagvHalf G β α z zBar k = z + β k • (zBar - z) - α k • G z := rfl

/-- One coupled step `(z^{k+1}, zBar^{k+1})` of moving-anchor EAG parameterized by step-size
schedule `α`, anchor-interpolation schedule `β`, and adaptive anchor-gain schedule `γ`. -/
def maEagvStep (G : Z → Z) (β α : ℕ → ℝ) (γ : ℕ → Z → ℝ) (k : ℕ) (state : Z × Z) : Z × Z :=
  let zHalf := maEagvHalf G β α state.1 state.2 k
  let zNext := state.1 + β k • (state.2 - state.1) - α k • G zHalf
  let zBarNext := state.2 + γ (k + 1) zNext • G zNext
  (zNext, zBarNext)

/-- Definitional unfolding of `maEagvStep`. -/
theorem maEagvStep_def (G : Z → Z) (β α : ℕ → ℝ) (γ : ℕ → Z → ℝ) (k : ℕ) (state : Z × Z) :
    maEagvStep G β α γ k state =
      let zHalf := maEagvHalf G β α state.1 state.2 k
      let zNext := state.1 + β k • (state.2 - state.1) - α k • G zHalf
      (zNext, state.2 + γ (k + 1) zNext • G zNext) := rfl

/-- Coupled iterate-anchor trajectory `(z^k, zBar^k)` of moving-anchor EAG starting from
`(z₀, z₀)`. -/
def maEagvState (G : Z → Z) (β α : ℕ → ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) : ℕ → Z × Z
  | 0 => (z₀, z₀)
  | k + 1 => maEagvStep G β α γ k (maEagvState G β α γ z₀ k)

/-- Stepwise definitional equation for `maEagvState`. -/
theorem maEagvState_def (G : Z → Z) (β α : ℕ → ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) :
    ∀ k : ℕ, maEagvState G β α γ z₀ k = match k with
      | 0 => (z₀, z₀)
      | m + 1 => maEagvStep G β α γ m (maEagvState G β α γ z₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state `maEagvState G β α γ z₀ 0 = (z₀, z₀)`. -/
@[simp, grind =]
theorem maEagvState_zero (G : Z → Z) (β α : ℕ → ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) :
    maEagvState G β α γ z₀ 0 = (z₀, z₀) := rfl

/-- Primary iterate sequence `z^k` of moving-anchor EAG-V (`β_k = 1 / (k + 2)`,
`α_k = eagvAlpha R α₀`). -/
def maEagvIter (G : Z → Z) (R α₀ : ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  (maEagvState G eagvBeta (eagvAlpha R α₀) γ z₀ k).1

/-- Anchor sequence `zBar^k` of moving-anchor EAG-V (`β_k = 1 / (k + 2)`,
`α_k = eagvAlpha R α₀`). -/
def maEagvAnchor (G : Z → Z) (R α₀ : ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  (maEagvState G eagvBeta (eagvAlpha R α₀) γ z₀ k).2

/-- Definitional unfolding of `maEagvIter`. -/
theorem maEagvIter_def (G : Z → Z) (R α₀ : ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) (k : ℕ) :
    maEagvIter G R α₀ γ z₀ k = (maEagvState G eagvBeta (eagvAlpha R α₀) γ z₀ k).1 := rfl

/-- Definitional unfolding of `maEagvAnchor`. -/
theorem maEagvAnchor_def (G : Z → Z) (R α₀ : ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) (k : ℕ) :
    maEagvAnchor G R α₀ γ z₀ k = (maEagvState G eagvBeta (eagvAlpha R α₀) γ z₀ k).2 := rfl

/-- Initial iterate `maEagvIter G R α₀ γ z₀ 0 = z₀`. -/
@[simp, grind =]
theorem maEagvIter_zero (G : Z → Z) (R α₀ : ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) :
    maEagvIter G R α₀ γ z₀ 0 = z₀ := rfl

/-- Initial anchor `maEagvAnchor G R α₀ γ z₀ 0 = z₀`. -/
@[simp, grind =]
theorem maEagvAnchor_zero (G : Z → Z) (R α₀ : ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) :
    maEagvAnchor G R α₀ γ z₀ 0 = z₀ := rfl

/-- Recursive iterate update for `maEagvIter`. -/
@[simp, grind =]
theorem maEagvIter_succ (G : Z → Z) (R α₀ : ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) (k : ℕ) :
    maEagvIter G R α₀ γ z₀ (k + 1) =
      maEagvIter G R α₀ γ z₀ k +
        (1 / (k + 2 : ℝ)) • (maEagvAnchor G R α₀ γ z₀ k - maEagvIter G R α₀ γ z₀ k) -
        eagvAlpha R α₀ k •
          G (maEagvHalf G eagvBeta (eagvAlpha R α₀)
            (maEagvIter G R α₀ γ z₀ k) (maEagvAnchor G R α₀ γ z₀ k) k) := rfl

/-- Recursive anchor update for `maEagvAnchor`. -/
@[simp, grind =]
theorem maEagvAnchor_succ (G : Z → Z) (R α₀ : ℝ) (γ : ℕ → Z → ℝ) (z₀ : Z) (k : ℕ) :
    maEagvAnchor G R α₀ γ z₀ (k + 1) =
      maEagvAnchor G R α₀ γ z₀ k +
        γ (k + 1) (maEagvIter G R α₀ γ z₀ (k + 1)) •
          G (maEagvIter G R α₀ γ z₀ (k + 1)) := rfl

/-- Recovering fixed-anchor EAG-V from moving-anchor EAG-V by setting `γ = 0`. -/
theorem maEagvIter_zero_gamma_eq_eagvFixedIter (G : Z → Z) (R α₀ : ℝ) (z₀ : Z) (k : ℕ) :
    maEagvIter G R α₀ (fun _ _ ↦ 0) z₀ k = eagvFixedIter G R α₀ z₀ k ∧
      maEagvAnchor G R α₀ (fun _ _ ↦ 0) z₀ k = z₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [maEagvIter_succ, ih.1, ih.2]
      rfl
    · rw [maEagvAnchor_succ, ih.2, zero_smul, add_zero]

/-- Moving-anchor EAG Lyapunov functional
`V_k = A_k ‖G(z^k)‖² + B_k ⟪G(z^k), z^k - zBar^k⟫ + c_k ‖zStar - zBar^k‖²`. -/
def maEagvLyapunov (G : Z → Z) (A B c : ℕ → ℝ) (zStar : Z) (z zBar : ℕ → Z) (k : ℕ) : ℝ :=
  A k * ‖G (z k)‖ ^ 2 + B k * ⟪G (z k), z k - zBar k⟫ + c k * ‖zStar - zBar k‖ ^ 2

/-- Definitional unfolding of `maEagvLyapunov`. -/
theorem maEagvLyapunov_def (G : Z → Z) (A B c : ℕ → ℝ) (zStar : Z) (z zBar : ℕ → Z)
    (k : ℕ) :
    maEagvLyapunov G A B c zStar z zBar k =
      A k * ‖G (z k)‖ ^ 2 + B k * ⟪G (z k), z k - zBar k⟫ + c k * ‖zStar - zBar k‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `maEagvLyapunov`. -/
@[simp, grind =]
theorem maEagvLyapunov_apply (G : Z → Z) (A B c : ℕ → ℝ) (zStar : Z) (z zBar : ℕ → Z)
    (k : ℕ) :
    maEagvLyapunov G A B c zStar z zBar k =
      A k * ‖G (z k)‖ ^ 2 + B k * ⟪G (z k), z k - zBar k⟫ + c k * ‖zStar - zBar k‖ ^ 2 := rfl

/-- Initial value of `maEagvLyapunov` when `z 0 = z₀` and `zBar 0 = z₀`. -/
theorem maEagvLyapunov_zero_of_eq (G : Z → Z) (A B c : ℕ → ℝ) {zStar z₀ : Z}
    {z zBar : ℕ → Z} (hz : z 0 = z₀) (hzBar : zBar 0 = z₀) :
    maEagvLyapunov G A B c zStar z zBar 0 = A 0 * ‖G z₀‖ ^ 2 + c 0 * ‖zStar - z₀‖ ^ 2 := by
  simp [hz, hzBar]

/-- Shared one-step decomposition for moving-anchor EAG:
`B_{k+1} ⟪G z^{k+1}, zBar^{k+1} - zBar^k⟫ + c_k ‖zStar - zBar^k‖²`
`- c_{k+1} ‖zStar - zBar^{k+1}‖² ≤ V_k - V_{k+1}`. -/
private theorem maEagv_step_core_identity {G : Z → Z} {β : ℕ → ℝ} {R α₀ : ℝ}
    {γ : ℕ → Z → ℝ} (c : ℕ → ℝ) (zStar z₀ : Z) (hR : 0 ≤ R)
    (hG_mono : IsMonotoneOperator G) (hG_lip : ∀ u v : Z, ‖G u - G v‖ ≤ R * ‖u - v‖)
    (hβ : ∀ k : ℕ, β k ∈ Set.Ioo 0 1)
    (hα : ∀ k : ℕ, eagGenAlpha β R α₀ k ∈ Set.Ioo 0 (1 / R)) (k : ℕ) :
    let α := eagGenAlpha β R α₀
    let B := eagGenB β
    let A := eagGenA β α
    let z := fun j ↦ (maEagvState G β α γ z₀ j).1
    let zBar := fun j ↦ (maEagvState G β α γ z₀ j).2
    B (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - zBar k⟫ +
      c k * ‖zStar - zBar k‖ ^ 2 - c (k + 1) * ‖zStar - zBar (k + 1)‖ ^ 2 ≤
      maEagvLyapunov G A B c zStar z zBar k -
        maEagvLyapunov G A B c zStar z zBar (k + 1) := by
  intro α B A z zBar
  set zk := z k
  set zBark := zBar k
  set zHalf := maEagvHalf G β α zk zBark k
  set zk1 := z (k + 1)
  set zBark1 := zBar (k + 1)
  have hβk0 : 0 < β k := (hβ k).1
  have hβk1 : β k < 1 := (hβ k).2
  have hβk1_0 : 0 < β (k + 1) := (hβ (k + 1)).1
  have h1β_pos : 0 < 1 - β k := sub_pos.2 hβk1
  have hBk_nn : 0 ≤ B k := eagGenB_nonneg (fun j ↦ (hβ j).2) k
  have hαk_pos : 0 < α k := (hα k).1
  have hαR_lt : α k * R < 1 := by
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · simp
    · exact (lt_div_iff₀ hR_pos).1 (hα k).2
  have hr_ne : 1 - α k ^ 2 * R ^ 2 ≠ 0 := by
    have hsq : α k ^ 2 * R ^ 2 = (α k * R) ^ 2 := by ring
    nlinarith [mul_nonneg hαk_pos.le hR]
  have hzk1_eq : zk1 = zk + β k • (zBark - zk) - α k • G zHalf := rfl
  have hdiff_half : zHalf - zk1 = α k • (G zHalf - G zk) := by
    rw [hzk1_eq]
    dsimp only [zHalf]
    rw [maEagvHalf_apply]
    module
  have hdiff_z : zk - zk1 = β k • (zk - zBark) + α k • G zHalf := by
    rw [hzk1_eq]
    module
  have hdiff_zBar : zBark - zk1 = (1 - β k) • (zBark - zk) + α k • G zHalf := by
    rw [hzk1_eq]
    module
  have hlip_step : ‖G zk1 - G zHalf‖ ≤ α k * R * ‖G zk - G zHalf‖ := by
    calc ‖G zk1 - G zHalf‖
        ≤ R * ‖zk1 - zHalf‖ := hG_lip zk1 zHalf
      _ = R * ‖zHalf - zk1‖ := by rw [norm_sub_rev]
      _ = R * (α k * ‖G zHalf - G zk‖) := by
        rw [hdiff_half, norm_smul, Real.norm_of_nonneg hαk_pos.le]
      _ = α k * R * ‖G zk - G zHalf‖ := by
        rw [norm_sub_rev]
        ring
  have hsos := yoonRyu_sos_step_nonneg (G zk) (G zHalf) (G zk1)
    hαk_pos hR hαR_lt hβk0 hβk1 hBk_nn hlip_step
  have hAk1 :
      A (k + 1) =
        A k * (1 - α k ^ 2 * R ^ 2 - β k ^ 2) / ((1 - β k) ^ 2 * (1 - α k ^ 2 * R ^ 2)) :=
    eagGenA_succ_eq hβk0.ne' hβk1_0.ne' h1β_pos.ne' hr_ne
  have hBk1 : B (k + 1) = B k / (1 - β k) := eagGenB_succ β k
  have hmono_term : 0 ≤ (B k / β k) * ⟪G zk - G zk1, zk - zk1⟫ :=
    mul_nonneg (div_nonneg hBk_nn hβk0.le) (hG_mono zk zk1)
  have hin1 :
      ⟪G zk1, zk1 - zBark1⟫ =
        (1 - β k) * ⟪G zk1, zk - zBark⟫ - α k * ⟪G zHalf, G zk1⟫ -
          ⟪G zk1, zBark1 - zBark⟫ := by
    rw [show zk1 - zBark1 = (zk1 - zBark) - (zBark1 - zBark) by abel, inner_sub_right,
      show zk1 - zBark = -((1 - β k) • (zBark - zk) + α k • G zHalf) by
        rw [← hdiff_zBar]; abel,
      inner_neg_right, inner_add_right, inner_smul_right, inner_smul_right,
      show zBark - zk = -(zk - zBark) by abel, inner_neg_right,
      real_inner_comm (G zk1) (G zHalf)]
    ring
  have hin2 :
      ⟪G zk - G zk1, zk - zk1⟫ =
        β k * ⟪G zk, zk - zBark⟫ - β k * ⟪G zk1, zk - zBark⟫ +
          α k * ⟪G zHalf, G zk - G zk1⟫ := by
    rw [hdiff_z, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_left,
      real_inner_comm (G zk - G zk1) (G zHalf)]
    ring
  have hB_cancel : B (k + 1) * (1 - β k) = B k := by
    rw [hBk1]
    exact div_mul_cancel₀ _ h1β_pos.ne'
  have hB_eq :
      B k / β k * (β k * ⟪G zk, zk - zBark⟫ - β k * ⟪G zk1, zk - zBark⟫ +
          α k * ⟪G zHalf, G zk - G zk1⟫) =
        B k * ⟪G zk, zk - zBark⟫ - B (k + 1) * (1 - β k) * ⟪G zk1, zk - zBark⟫ +
          (α k * B k / β k) * ⟪G zHalf, G zk - G zk1⟫ := by
    rw [hB_cancel]
    field_simp [hβk0.ne']
  have hB_eq2 : B (k + 1) * (α k * ⟪G zHalf, G zk1⟫) = α k * B (k + 1) * ⟪G zHalf, G zk1⟫ := by
    ring
  have hlin_id :
      maEagvLyapunov G A B c zStar z zBar k - maEagvLyapunov G A B c zStar z zBar (k + 1) -
          (B k / β k) * ⟪G zk - G zk1, zk - zk1⟫ =
        (A k * ‖G zk‖ ^ 2 - A (k + 1) * ‖G zk1‖ ^ 2 + α k * B (k + 1) * ⟪G zHalf, G zk1⟫ -
          (α k * B k / β k) * ⟪G zHalf, G zk - G zk1⟫) +
        (B (k + 1) * ⟪G zk1, zBark1 - zBark⟫ + c k * ‖zStar - zBark‖ ^ 2 -
          c (k + 1) * ‖zStar - zBark1‖ ^ 2) := by
    rw [maEagvLyapunov_apply, maEagvLyapunov_apply]
    change A k * ‖G zk‖ ^ 2 + B k * ⟪G zk, zk - zBark⟫ + c k * ‖zStar - zBark‖ ^ 2 -
        (A (k + 1) * ‖G zk1‖ ^ 2 + B (k + 1) * ⟪G zk1, zk1 - zBark1⟫ +
          c (k + 1) * ‖zStar - zBark1‖ ^ 2) -
        B k / β k * ⟪G zk - G zk1, zk - zk1⟫ = _
    rw [hin1, hin2, hB_eq, mul_sub (B (k + 1)), mul_sub (B (k + 1)), hB_eq2]
    ring
  have hsos' :
      0 ≤ A k * ‖G zk‖ ^ 2 - A (k + 1) * ‖G zk1‖ ^ 2 + α k * B (k + 1) * ⟪G zHalf, G zk1⟫ -
        (α k * B k / β k) * ⟪G zHalf, G zk - G zk1⟫ := by
    dsimp only at hsos
    rw [hAk1, hBk1]
    dsimp only [A]
    rw [eagGenA_apply]
    exact hsos
  linarith [hsos', hmono_term, hlin_id]

/-- General one-step inequality for moving-anchor EAG under inequality parameter constraints
`c_{k+1} ≤ c_k / (1 + δ_k)` and `0 ≤ γ_{k+1} ≤ B_{k+1} / (c_{k+1} * (1 + 1 / δ_k))`. -/
theorem maEagvLyapunov_succ_le_of_ineq {G : Z → Z} {β : ℕ → ℝ} {R α₀ : ℝ}
    {γ : ℕ → Z → ℝ} {c δ : ℕ → ℝ} (zStar z₀ : Z) (hR : 0 ≤ R)
    (hG_mono : IsMonotoneOperator G) (hG_lip : ∀ u v : Z, ‖G u - G v‖ ≤ R * ‖u - v‖)
    (hβ : ∀ k : ℕ, β k ∈ Set.Ioo 0 1)
    (hα : ∀ k : ℕ, eagGenAlpha β R α₀ k ∈ Set.Ioo 0 (1 / R))
    (hc_pos : ∀ k : ℕ, 0 < c k) (hδ_pos : ∀ k : ℕ, 0 < δ k)
    (hc_step : ∀ k : ℕ, c (k + 1) ≤ c k / (1 + δ k))
    (hγ_nn : ∀ k : ℕ, ∀ w : Z, 0 ≤ γ (k + 1) w)
    (hγ_ub : ∀ k : ℕ, ∀ w : Z,
      γ (k + 1) w ≤ eagGenB β (k + 1) / (c (k + 1) * (1 + 1 / δ k))) (k : ℕ) :
    let α := eagGenAlpha β R α₀
    let B := eagGenB β
    let A := eagGenA β α
    let z := fun j ↦ (maEagvState G β α γ z₀ j).1
    let zBar := fun j ↦ (maEagvState G β α γ z₀ j).2
    maEagvLyapunov G A B c zStar z zBar (k + 1) ≤
      maEagvLyapunov G A B c zStar z zBar k := by
  intro α B A z zBar
  have hcore := maEagv_step_core_identity (G := G) (β := β) (R := R) (α₀ := α₀) (γ := γ)
    c zStar z₀ hR hG_mono hG_lip hβ hα k
  dsimp only at hcore
  set zk1 := z (k + 1)
  set zBark := zBar k
  set zBark1 := zBar (k + 1)
  set γk1 := γ (k + 1) zk1
  have hzBar_eq : zBark1 = zBark + γk1 • G zk1 := rfl
  have hδk : 0 < δ k := hδ_pos k
  have hck1_pos : 0 < c (k + 1) := hc_pos (k + 1)
  have hnorm_ineq := mul_le_mul_of_nonneg_left
    (norm_sub_sq_le_one_add_mul zStar zBark zBark1 hδk) hck1_pos.le
  have hck_mul : c (k + 1) * (1 + δ k) ≤ c k :=
    (le_div_iff₀ (by positivity)).1 (hc_step k)
  have hterm_c :
      c (k + 1) * ((1 + δ k) * ‖zStar - zBark‖ ^ 2) ≤ c k * ‖zStar - zBark‖ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hck_mul (sq_nonneg _)
  have hterm_γ :
      c (k + 1) * (1 + 1 / δ k) * ‖zBark - zBark1‖ ^ 2 ≤
        B (k + 1) * ⟪G zk1, zBark1 - zBark⟫ := by
    have hdiff1 : zBark1 - zBark = γk1 • G zk1 := by rw [hzBar_eq, add_sub_cancel_left]
    have hdiff2 : zBark - zBark1 = -(γk1 • G zk1) := by rw [hzBar_eq]; abel
    have hγ_nonneg : 0 ≤ γk1 := hγ_nn k zk1
    rw [hdiff1, hdiff2, norm_neg, norm_smul, Real.norm_of_nonneg hγ_nonneg, mul_pow,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos_den : 0 < c (k + 1) * (1 + 1 / δ k) := by positivity
    have hub2 : c (k + 1) * (1 + 1 / δ k) * γk1 ≤ B (k + 1) :=
      (le_div_iff₀' hpos_den).1 (hγ_ub k zk1)
    have hmul_γ : c (k + 1) * (1 + 1 / δ k) * γk1 ^ 2 ≤ B (k + 1) * γk1 := by
      nlinarith [mul_le_mul_of_nonneg_right hub2 hγ_nonneg]
    have hmul_g := mul_le_mul_of_nonneg_right hmul_γ (sq_nonneg ‖G zk1‖)
    linarith
  rw [mul_add] at hnorm_ineq
  linarith [hcore, hnorm_ineq, hterm_c, hterm_γ]

/-- **Moving-anchor EAG-V Lyapunov monotonicity (general inequality-schedule form)**. -/
theorem maEagvLyapunov_antitone_of_ineq {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L : WithLp 2 (X × Y) → ℝ} {R α₀ : ℝ}
    {γ : ℕ → WithLp 2 (X × Y) → ℝ} {c δ : ℕ → ℝ} (zStar z₀ : WithLp 2 (X × Y))
    (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L) (hL_cc : IsConvexConcave L)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc_pos : ∀ k : ℕ, 0 < c k)
    (hδ_pos : ∀ k : ℕ, 0 < δ k) (hc_step : ∀ k : ℕ, c (k + 1) ≤ c k / (1 + δ k))
    (hγ_nn : ∀ k : ℕ, ∀ w : WithLp 2 (X × Y), 0 ≤ γ (k + 1) w)
    (hγ_ub : ∀ k : ℕ, ∀ w : WithLp 2 (X × Y),
      γ (k + 1) w ≤ eagvB (k + 1) / (c (k + 1) * (1 + 1 / δ k))) :
    Antitone (maEagvLyapunov (saddleOp L) (eagvA R α₀) eagvB c zStar
      (maEagvIter (saddleOp L) R α₀ γ z₀) (maEagvAnchor (saddleOp L) R α₀ γ z₀)) := by
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := maEagvLyapunov_succ_le_of_ineq (G := saddleOp L) (β := eagvBeta) (R := R)
    (α₀ := α₀) (γ := γ) (c := c) (δ := δ) zStar z₀ hR.le
    (isMonotoneOperator_saddleOp hL_smooth.differentiable hL_cc) hL_smooth.lipschitz_saddleOp
    eagvBeta_mem_Ioo
    (fun j ↦ by rw [eagGenAlpha_eagvBeta hR.le hα₀.1 hαR]; exact eagvAlpha_mem_Ioo hR hα₀ j)
    hc_pos hδ_pos hc_step hγ_nn
    (fun j w ↦ by rw [eagGenB_eagvBeta]; exact hγ_ub j w) k
  have hαeq : eagGenAlpha eagvBeta R α₀ = eagvAlpha R α₀ :=
    funext (eagGenAlpha_eagvBeta hR.le hα₀.1 hαR)
  have hid : ∀ j : ℕ,
      maEagvLyapunov (saddleOp L) (eagGenA eagvBeta (eagGenAlpha eagvBeta R α₀))
        (eagGenB eagvBeta) c zStar
        (fun i ↦ (maEagvState (saddleOp L) eagvBeta (eagGenAlpha eagvBeta R α₀) γ z₀ i).1)
        (fun i ↦ (maEagvState (saddleOp L) eagvBeta (eagGenAlpha eagvBeta R α₀) γ z₀ i).2) j =
      maEagvLyapunov (saddleOp L) (eagvA R α₀) eagvB c zStar
        (maEagvIter (saddleOp L) R α₀ γ z₀) (maEagvAnchor (saddleOp L) R α₀ γ z₀) j := fun j ↦ by
    simp only [maEagvLyapunov_apply]
    rw [hαeq, eagGenA_eagvBeta, eagGenB_eagvBeta]
    rfl
  simpa only [hid] using hstep

/-- **Moving-anchor EAG-V Lyapunov monotonicity (canonical `cSeq` / `anchorGamma` schedule)**. -/
theorem maEagvLyapunov_antitone {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : WithLp 2 (X × Y) → ℝ} {R α₀ c₀ : ℝ} {δ : ℕ → ℝ} (zStar z₀ : WithLp 2 (X × Y))
    (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L) (hL_cc : IsConvexConcave L)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (hc₀ : 0 < c₀) (hδ_pos : ∀ k : ℕ, 0 < δ k) :
    let γ : ℕ → WithLp 2 (X × Y) → ℝ := fun k _ ↦ anchorGamma eagvB (cSeq c₀ δ) δ k
    Antitone (maEagvLyapunov (saddleOp L) (eagvA R α₀) eagvB (cSeq c₀ δ) zStar
      (maEagvIter (saddleOp L) R α₀ γ z₀) (maEagvAnchor (saddleOp L) R α₀ γ z₀)) := by
  intro γ
  have hδ_nn : ∀ k : ℕ, 0 ≤ δ k := fun k ↦ (hδ_pos k).le
  exact maEagvLyapunov_antitone_of_ineq zStar z₀ hR hL_smooth hL_cc hα₀
    (fun k ↦ cSeq_pos hc₀ hδ_nn k) hδ_pos (fun _ ↦ le_rfl)
    (fun k _ ↦ anchorGamma_succ_nonneg (eagvB_pos (k + 1)).le
      (cSeq_pos hc₀ hδ_nn (k + 1)).le (hδ_pos k))
    (fun k _ ↦ le_of_eq (anchorGamma_succ _ _ _ k))

private theorem quarter_mul_norm_sq_le_maEagvLyapunov {G : Z → Z} {R α₀ αInf : ℝ}
    {c : ℕ → ℝ} (zStar : Z) (z zBar : ℕ → Z)
    (hG_mono : IsMonotoneOperator G) (hzStar : G zStar = 0)
    (hα_pos : 0 < αInf) (hc_lb : ∀ k : ℕ, 1 / αInf ≤ c k)
    (hα_lb : ∀ k : ℕ, αInf ≤ eagvAlpha R α₀ k) (k : ℕ) :
    αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) * ‖G (z k)‖ ^ 2 ≤
      maEagvLyapunov G (eagvA R α₀) eagvB c zStar z zBar k := by
  rw [maEagvLyapunov_apply, eagvA_apply, eagvB_apply]
  have hmono_k : 0 ≤ ⟪G (z k), z k - zStar⟫ := by
    simpa only [hzStar, sub_zero] using hG_mono (z k) zStar
  have hsplit : ⟪G (z k), z k - zBar k⟫ = ⟪G (z k), z k - zStar⟫ + ⟪G (z k), zStar - zBar k⟫ := by
    rw [show z k - zBar k = (z k - zStar) + (zStar - zBar k) by abel, inner_add_right]
  have hcs : -⟪G (z k), zStar - zBar k⟫ ≤ ‖G (z k)‖ * ‖zStar - zBar k‖ := by
    rw [← inner_neg_right]
    exact (real_inner_le_norm (G (z k)) (-(zStar - zBar k))).trans (by rw [norm_neg])
  have hyoung := young_eagv_inner_bound k hα_pos ‖G (z k)‖ ‖zStar - zBar k‖
  have hk_ratio : (k + 1 : ℝ) / (αInf * (k + 2 : ℝ)) ≤ 1 / αInf := by
    rw [div_le_div_iff₀ (mul_pos hα_pos (by positivity)) hα_pos]
    nlinarith [hα_pos]
  have hc_ge : (k + 1 : ℝ) / (αInf * (k + 2 : ℝ)) ≤ c k := hk_ratio.trans (hc_lb k)
  have hA_ge : αInf / 2 * (k + 1 : ℝ) * (k + 2 : ℝ) ≤
      eagvAlpha R α₀ k * (k + 2 : ℝ) * (k + 1 : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (hα_lb k)
      (by positivity : 0 ≤ (k + 2 : ℝ) * (k + 1 : ℝ) / 2)
    linarith
  have hA_term := mul_le_mul_of_nonneg_right hA_ge (sq_nonneg ‖G (z k)‖)
  have hB_in : 0 ≤ (k + 1 : ℝ) * ⟪G (z k), z k - zStar⟫ := mul_nonneg (by positivity) hmono_k
  have hc_term := mul_le_mul_of_nonneg_right hc_ge (sq_nonneg ‖zStar - zBar k‖)
  have hcs_mul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (k + 1 : ℝ))
  rw [hsplit]
  nlinarith

private theorem maEagv_v0_le_bound {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : WithLp 2 (X × Y) → ℝ} {R α₀ c₀ : ℝ} {z₀ zStar : WithLp 2 (X × Y)}
    {c : ℕ → ℝ} {z zBar : ℕ → WithLp 2 (X × Y)}
    (hα₀ : 0 < α₀) (hL_smooth : IsSmoothSaddle R L) (hzStar : IsSaddlePoint L zStar)
    (hc0 : c 0 = c₀) (hz0 : z 0 = z₀) (hzBar0 : zBar 0 = z₀) :
    maEagvLyapunov (saddleOp L) (eagvA R α₀) eagvB c zStar z zBar 0 ≤
      (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 := by
  rw [maEagvLyapunov_zero_of_eq _ _ _ _ hz0 hzBar0, eagvA_zero, hc0]
  have hGzStar : saddleOp L zStar = 0 :=
    saddleOp_eq_zero_of_isSaddlePoint (hL_smooth.differentiable zStar) hzStar
  have hG0 : ‖saddleOp L z₀‖ ≤ R * ‖z₀ - zStar‖ := by
    simpa only [hGzStar, sub_zero] using hL_smooth.lipschitz_saddleOp z₀ zStar
  have hG0_sq : ‖saddleOp L z₀‖ ^ 2 ≤ (R * ‖z₀ - zStar‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (saddleOp L z₀), hG0]) hG0
  have hmul := mul_le_mul_of_nonneg_left hG0_sq hα₀.le
  rw [norm_sub_rev zStar z₀]
  linarith [show α₀ * (R * ‖z₀ - zStar‖) ^ 2 = α₀ * R ^ 2 * ‖z₀ - zStar‖ ^ 2 by ring]

private theorem maEagv_rate_from_upper {αInf rhs : ℝ} (k : ℕ) (hα_pos : 0 < αInf) (gn : ℝ)
    (hmain : αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) * gn ^ 2 ≤ rhs) :
    gn ^ 2 ≤ 4 * rhs / (αInf * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  have hdenom_pos : 0 < αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) := by positivity
  have hdiv : gn ^ 2 ≤ rhs / (αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
    rw [le_div_iff₀' hdenom_pos]
    exact hmain
  have hrhs_eq :
      rhs / (αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ)) =
        4 * rhs / (αInf * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
    have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2_ne : (k + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hα_pos.ne', hk1_ne, hk2_ne]
  linarith [hdiv, hrhs_eq]

/-- **Moving-anchor EAG-V convergence rate**: under `R`-smooth convex-concave `L`, saddle point
`zStar`, `α₀ ∈ (0, 3 / (4 * R))`, `0 < c₀`, `∀ k, 0 < δ k`, `Summable (fun k ↦ Real.log (1 + δ k))`,
and `1 ≤ cInf c₀ δ * eagvAlphaInf R α₀`,
`‖saddleOp L (z^k)‖² ≤ 4 * (α₀ * R² + c₀) * ‖z₀ - zStar‖² / (α∞ * (k+1) * (k+2))`. -/
theorem maEagv_convergence_rate {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : WithLp 2 (X × Y) → ℝ} {R α₀ c₀ : ℝ} {δ : ℕ → ℝ} (z₀ zStar : WithLp 2 (X × Y))
    (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L) (hL_cc : IsConvexConcave L)
    (hzStar : IsSaddlePoint L zStar) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (hc₀ : 0 < c₀) (hδ_pos : ∀ k : ℕ, 0 < δ k)
    (hsum : Summable (fun k : ℕ ↦ Real.log (1 + δ k)))
    (hprod : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀) (k : ℕ) :
    let γ : ℕ → WithLp 2 (X × Y) → ℝ := fun j _ ↦ anchorGamma eagvB (cSeq c₀ δ) δ j
    ‖saddleOp L (maEagvIter (saddleOp L) R α₀ γ z₀ k)‖ ^ 2 ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  intro γ
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  have hα_pos : 0 < eagvAlphaInf R α₀ := eagvAlphaInf_pos hR.le hα₀.1 hαR
  have hδ_nn : ∀ j : ℕ, 0 ≤ δ j := fun j ↦ (hδ_pos j).le
  have hc_lb : ∀ j : ℕ, 1 / eagvAlphaInf R α₀ ≤ cSeq c₀ δ j := fun j ↦
    ((div_le_iff₀ hα_pos).2 hprod).trans (cInf_le_cSeq hc₀.le hδ_nn hsum j)
  have hV_anti := maEagvLyapunov_antitone zStar z₀ hR hL_smooth hL_cc hα₀ hc₀ hδ_pos
  have hVk_le := hV_anti (Nat.zero_le k)
  have hV0_ub := maEagv_v0_le_bound (z₀ := z₀) (zStar := zStar)
    (c := cSeq c₀ δ) (z := maEagvIter (saddleOp L) R α₀ γ z₀)
    (zBar := maEagvAnchor (saddleOp L) R α₀ γ z₀)
    hα₀.1 hL_smooth hzStar (cSeq_zero c₀ δ) (maEagvIter_zero _ _ _ _ _)
    (maEagvAnchor_zero _ _ _ _ _)
  have hlb := quarter_mul_norm_sq_le_maEagvLyapunov (G := saddleOp L) (R := R) (α₀ := α₀)
    (αInf := eagvAlphaInf R α₀) (c := cSeq c₀ δ) zStar
    (maEagvIter (saddleOp L) R α₀ γ z₀) (maEagvAnchor (saddleOp L) R α₀ γ z₀)
    (isMonotoneOperator_saddleOp hL_smooth.differentiable hL_cc)
    (saddleOp_eq_zero_of_isSaddlePoint (hL_smooth.differentiable zStar) hzStar)
    hα_pos hc_lb (eagvAlphaInf_le hR.le hα₀.1 hαR) k
  have hrate := maEagv_rate_from_upper k hα_pos
    ‖saddleOp L (maEagvIter (saddleOp L) R α₀ γ z₀ k)‖ (hlb.trans (hVk_le.trans hV0_ub))
  simpa only [mul_assoc] using hrate

/-- Hamiltonian `O(1 / k^2)` convergence bound for moving-anchor EAG-V. -/
theorem hamiltonian_maEagvIter_le {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : WithLp 2 (X × Y) → ℝ} {R α₀ c₀ : ℝ} {δ : ℕ → ℝ} (z₀ zStar : WithLp 2 (X × Y))
    (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L) (hL_cc : IsConvexConcave L)
    (hzStar : IsSaddlePoint L zStar) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (hc₀ : 0 < c₀) (hδ_pos : ∀ k : ℕ, 0 < δ k)
    (hsum : Summable (fun k : ℕ ↦ Real.log (1 + δ k)))
    (hprod : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀) (k : ℕ) :
    let γ : ℕ → WithLp 2 (X × Y) → ℝ := fun j _ ↦ anchorGamma eagvB (cSeq c₀ δ) δ j
    hamiltonian L (maEagvIter (saddleOp L) R α₀ γ z₀ k) ≤
      4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  intro γ
  rw [hamiltonian_eq_norm_saddleOp_sq (hL_smooth.differentiable _)]
  exact maEagv_convergence_rate z₀ zStar hR hL_smooth hL_cc hzStar hα₀ hc₀ hδ_pos hsum hprod k

end MovingAnchorEAGV

/-! ### Section 4.1: Negative-`γ_k` Moving Anchor EAG-V, Repaired Rate, and Counterexample -/

section NegativeGammaEAGV

/-- Adaptive step magnitude `γ_{k+1}` for negative-`γ` moving-anchor EAG-V:
`min (B_{k+1} / (c_{k+1} * (1 + 1 / δ_k))) (e_{k+1} / (2 * B_{k+1} * ‖G zNext‖^2))` for `k + 1`,
and `0` at `0`. -/
def negAnchorGamma {Z : Type*} [NormedAddCommGroup Z] (G : Z → Z) (B c δ e : ℕ → ℝ) :
    ℕ → Z → ℝ
  | 0, _ => 0
  | k + 1, zNext =>
    min (B (k + 1) / (c (k + 1) * (1 + 1 / δ k)))
      (e (k + 1) / (2 * B (k + 1) * ‖G zNext‖ ^ 2))

/-- Definitional equation for `negAnchorGamma`. -/
theorem negAnchorGamma_def {Z : Type*} [NormedAddCommGroup Z] (G : Z → Z) (B c δ e : ℕ → ℝ) :
    ∀ k : ℕ, ∀ zNext : Z, negAnchorGamma G B c δ e k zNext = match k with
      | 0 => 0
      | m + 1 =>
        min (B (m + 1) / (c (m + 1) * (1 + 1 / δ m)))
          (e (m + 1) / (2 * B (m + 1) * ‖G zNext‖ ^ 2))
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Initial value `negAnchorGamma G B c δ e 0 zNext = 0`. -/
@[simp, grind =]
theorem negAnchorGamma_zero {Z : Type*} [NormedAddCommGroup Z] (G : Z → Z) (B c δ e : ℕ → ℝ)
    (zNext : Z) : negAnchorGamma G B c δ e 0 zNext = 0 := rfl

/-- Recursive value of `negAnchorGamma` at `k + 1`. -/
@[simp, grind =]
theorem negAnchorGamma_succ {Z : Type*} [NormedAddCommGroup Z] (G : Z → Z) (B c δ e : ℕ → ℝ)
    (k : ℕ) (zNext : Z) :
    negAnchorGamma G B c δ e (k + 1) zNext =
      min (B (k + 1) / (c (k + 1) * (1 + 1 / δ k)))
        (e (k + 1) / (2 * B (k + 1) * ‖G zNext‖ ^ 2)) := rfl

/-- Nonnegativity of `negAnchorGamma G B c δ e (k + 1) zNext`. -/
theorem negAnchorGamma_succ_nonneg {Z : Type*} [NormedAddCommGroup Z] (G : Z → Z)
    {B c δ e : ℕ → ℝ} {k : ℕ} (zNext : Z)
    (hB : 0 ≤ B (k + 1)) (hc : 0 ≤ c (k + 1)) (hδ : 0 < δ k) (he : 0 ≤ e (k + 1)) :
    0 ≤ negAnchorGamma G B c δ e (k + 1) zNext := by
  rw [negAnchorGamma_succ]
  exact le_min (div_nonneg hB (mul_nonneg hc (by positivity)))
    (div_nonneg he (mul_nonneg (mul_nonneg zero_le_two hB) (sq_nonneg _)))

/-- Signed negative-`γ` anchor schedule `-negAnchorGamma`. -/
def negSignedGamma {Z : Type*} [NormedAddCommGroup Z] (G : Z → Z) (B c δ e : ℕ → ℝ)
    (k : ℕ) (zNext : Z) : ℝ :=
  -negAnchorGamma G B c δ e k zNext

/-- Definitional unfolding of `negSignedGamma`. -/
theorem negSignedGamma_def {Z : Type*} [NormedAddCommGroup Z] (G : Z → Z) (B c δ e : ℕ → ℝ)
    (k : ℕ) (zNext : Z) :
    negSignedGamma G B c δ e k zNext = -negAnchorGamma G B c δ e k zNext := rfl

/-- Pointwise evaluation formula for `negSignedGamma`. -/
@[simp, grind =]
theorem negSignedGamma_apply {Z : Type*} [NormedAddCommGroup Z] (G : Z → Z) (B c δ e : ℕ → ℝ)
    (k : ℕ) (zNext : Z) :
    negSignedGamma G B c δ e k zNext = -negAnchorGamma G B c δ e k zNext := rfl

section NegEagvSeqs

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Iterate sequence `z^k` for moving-anchor EAG-V with `-γ_k`. -/
def maEagvNegIter (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  maEagvIter G R α₀ (negSignedGamma G eagvB (cSeq c₀ δ) δ e) z₀ k

/-- Anchor sequence `zBar^k` for moving-anchor EAG-V with `-γ_k`. -/
def maEagvNegAnchor (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) (k : ℕ) : Z :=
  maEagvAnchor G R α₀ (negSignedGamma G eagvB (cSeq c₀ δ) δ e) z₀ k

/-- Definitional unfolding of `maEagvNegIter`. -/
theorem maEagvNegIter_def (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    maEagvNegIter G R α₀ c₀ δ e z₀ k =
      maEagvIter G R α₀ (negSignedGamma G eagvB (cSeq c₀ δ) δ e) z₀ k := rfl

/-- Definitional unfolding of `maEagvNegAnchor`. -/
theorem maEagvNegAnchor_def (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    maEagvNegAnchor G R α₀ c₀ δ e z₀ k =
      maEagvAnchor G R α₀ (negSignedGamma G eagvB (cSeq c₀ δ) δ e) z₀ k := rfl

/-- Initial iterate `maEagvNegIter G R α₀ c₀ δ e z₀ 0 = z₀`. -/
@[simp, grind =]
theorem maEagvNegIter_zero (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) :
    maEagvNegIter G R α₀ c₀ δ e z₀ 0 = z₀ := rfl

/-- Initial anchor `maEagvNegAnchor G R α₀ c₀ δ e z₀ 0 = z₀`. -/
@[simp, grind =]
theorem maEagvNegAnchor_zero (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ) (z₀ : Z) :
    maEagvNegAnchor G R α₀ c₀ δ e z₀ 0 = z₀ := rfl

/-- Shifted Lyapunov functional `W_k := V_k - ∑ j ∈ Finset.range k, e (j + 1)` for
negative-`γ` moving-anchor EAG-V. -/
def maEagvNegShiftedLyapunov (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ) (zStar z₀ : Z)
    (k : ℕ) : ℝ :=
  maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar
    (maEagvNegIter G R α₀ c₀ δ e z₀) (maEagvNegAnchor G R α₀ c₀ δ e z₀) k -
    ∑ j ∈ Finset.range k, e (j + 1)

/-- Definitional unfolding of `maEagvNegShiftedLyapunov`. -/
theorem maEagvNegShiftedLyapunov_def (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ)
    (zStar z₀ : Z) (k : ℕ) :
    maEagvNegShiftedLyapunov G R α₀ c₀ δ e zStar z₀ k =
      maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar
        (maEagvNegIter G R α₀ c₀ δ e z₀) (maEagvNegAnchor G R α₀ c₀ δ e z₀) k -
        ∑ j ∈ Finset.range k, e (j + 1) := rfl

/-- Pointwise evaluation formula for `maEagvNegShiftedLyapunov`. -/
@[simp, grind =]
theorem maEagvNegShiftedLyapunov_apply (G : Z → Z) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ)
    (zStar z₀ : Z) (k : ℕ) :
    maEagvNegShiftedLyapunov G R α₀ c₀ δ e zStar z₀ k =
      maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar
        (maEagvNegIter G R α₀ c₀ δ e z₀) (maEagvNegAnchor G R α₀ c₀ δ e z₀) k -
        ∑ j ∈ Finset.range k, e (j + 1) := rfl

end NegEagvSeqs

/-- **One-step quasi-monotonicity under `-γ_k`**: for `R`-smooth convex-concave `L` with `0 < R`,
`α₀ ∈ (0, 3 / (4 * R))`, `0 < c₀`, `∀ k, 0 < δ k`, and `∀ k, 0 ≤ e (k + 1)`,
`V_{k+1} ≤ V_k + 2 * γ_{k+1} * B_{k+1} * ‖G(z^{k+1})‖² ≤ V_k + e_{k+1}`. -/
theorem maEagvNeg_lyapunov_step_bound {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L : WithLp 2 (X × Y) → ℝ} {R α₀ c₀ : ℝ} {δ e : ℕ → ℝ}
    (zStar z₀ : WithLp 2 (X × Y)) (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L)
    (hL_cc : IsConvexConcave L) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (hc₀ : 0 < c₀) (hδ_pos : ∀ k : ℕ, 0 < δ k) (he_nn : ∀ k : ℕ, 0 ≤ e (k + 1)) (k : ℕ) :
    let G := saddleOp L
    let z := maEagvNegIter G R α₀ c₀ δ e z₀
    let zBar := maEagvNegAnchor G R α₀ c₀ δ e z₀
    let V := maEagvLyapunov G (eagvA R α₀) eagvB (cSeq c₀ δ) zStar z zBar
    let γk1 := negAnchorGamma G eagvB (cSeq c₀ δ) δ e (k + 1) (z (k + 1))
    V (k + 1) ≤ V k + 2 * γk1 * eagvB (k + 1) * ‖G (z (k + 1))‖ ^ 2 ∧
      V (k + 1) ≤ V k + e (k + 1) := by
  intro G z zBar V γk1
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  set γs := negSignedGamma G eagvB (cSeq c₀ δ) δ e
  have hcore := maEagv_step_core_identity (G := G) (β := eagvBeta) (R := R) (α₀ := α₀)
    (γ := γs) (cSeq c₀ δ) zStar z₀ hR.le
    (isMonotoneOperator_saddleOp hL_smooth.differentiable hL_cc) hL_smooth.lipschitz_saddleOp
    eagvBeta_mem_Ioo
    (fun j ↦ by rw [eagGenAlpha_eagvBeta hR.le hα₀.1 hαR]; exact eagvAlpha_mem_Ioo hR hα₀ j) k
  have hαeq : eagGenAlpha eagvBeta R α₀ = eagvAlpha R α₀ :=
    funext (eagGenAlpha_eagvBeta hR.le hα₀.1 hαR)
  have hid : ∀ j : ℕ,
      maEagvLyapunov G (eagGenA eagvBeta (eagGenAlpha eagvBeta R α₀)) (eagGenB eagvBeta)
        (cSeq c₀ δ) zStar
        (fun i ↦ (maEagvState G eagvBeta (eagGenAlpha eagvBeta R α₀) γs z₀ i).1)
        (fun i ↦ (maEagvState G eagvBeta (eagGenAlpha eagvBeta R α₀) γs z₀ i).2) j = V j :=
      fun j ↦ by
    simp only [V, maEagvLyapunov_apply]
    rw [hαeq, eagGenA_eagvBeta, eagGenB_eagvBeta]
    rfl
  have hz_eq : ∀ j : ℕ,
      (maEagvState G eagvBeta (eagGenAlpha eagvBeta R α₀) γs z₀ j).1 = z j := fun j ↦ by
    simp [z, maEagvNegIter_def, maEagvIter_def, hαeq, γs]
  have hzBar_eq : ∀ j : ℕ,
      (maEagvState G eagvBeta (eagGenAlpha eagvBeta R α₀) γs z₀ j).2 = zBar j := fun j ↦ by
    simp [zBar, maEagvNegAnchor_def, maEagvAnchor_def, hαeq, γs]
  dsimp only at hcore
  rw [hid k, hid (k + 1), hz_eq (k + 1), hzBar_eq k, hzBar_eq (k + 1), eagGenB_eagvBeta] at hcore
  have hzBar_step : zBar (k + 1) - zBar k = (-γk1) • G (z (k + 1)) := by
    have hstep : zBar (k + 1) = zBar k + (-γk1) • G (z (k + 1)) :=
      maEagvAnchor_succ G R α₀ γs z₀ k
    rw [hstep, add_sub_cancel_left]
  have hδ_nn : ∀ j : ℕ, 0 ≤ δ j := fun j ↦ (hδ_pos j).le
  have hck1_pos : 0 < cSeq c₀ δ (k + 1) := cSeq_pos hc₀ hδ_nn (k + 1)
  have hBk1_pos : 0 < eagvB (k + 1) := eagvB_pos (k + 1)
  have hγ_nn : 0 ≤ γk1 :=
    negAnchorGamma_succ_nonneg G (z (k + 1)) hBk1_pos.le hck1_pos.le (hδ_pos k) (he_nn k)
  have hnorm_ineq := mul_le_mul_of_nonneg_left
    (norm_sub_sq_le_one_add_mul zStar (zBar k) (zBar (k + 1)) (hδ_pos k)) hck1_pos.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, cSeq_succ_mul_one_add c₀ (hδ_nn k)] at hnorm_ineq
  have hdiff_bar : zBar k - zBar (k + 1) = γk1 • G (z (k + 1)) := by
    rw [← neg_sub (zBar (k + 1)) (zBar k), hzBar_step, neg_smul, neg_neg]
  have hanchor_quad :
      cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * ‖zBar k - zBar (k + 1)‖ ^ 2 ≤
        eagvB (k + 1) * γk1 * ‖G (z (k + 1))‖ ^ 2 := by
    rw [hdiff_bar, norm_smul, Real.norm_of_nonneg hγ_nn, mul_pow]
    have hpos_den : 0 < cSeq c₀ δ (k + 1) * (1 + 1 / δ k) :=
      mul_pos hck1_pos (by positivity [hδ_pos k])
    have hub : cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * γk1 ≤ eagvB (k + 1) :=
      (le_div_iff₀' hpos_den).1 (min_le_left _ _)
    have hmul : cSeq c₀ δ (k + 1) * (1 + 1 / δ k) * γk1 ^ 2 ≤ eagvB (k + 1) * γk1 := by
      nlinarith [mul_le_mul_of_nonneg_right hub hγ_nn]
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖G (z (k + 1))‖)
    linarith
  have hinner_bar :
      eagvB (k + 1) * ⟪G (z (k + 1)), zBar (k + 1) - zBar k⟫ =
        -(eagvB (k + 1) * γk1 * ‖G (z (k + 1))‖ ^ 2) := by
    rw [hzBar_step, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hfirst : V (k + 1) ≤ V k + 2 * γk1 * eagvB (k + 1) * ‖G (z (k + 1))‖ ^ 2 := by
    linarith [hcore, hnorm_ineq, hanchor_quad, hinner_bar]
  have herr_bound : 2 * γk1 * eagvB (k + 1) * ‖G (z (k + 1))‖ ^ 2 ≤ e (k + 1) := by
    by_cases hg0 : ‖G (z (k + 1))‖ = 0
    · simp [hg0, he_nn k]
    · have hden_pos : 0 < 2 * eagvB (k + 1) * ‖G (z (k + 1))‖ ^ 2 := by
        have hsq_pos : 0 < ‖G (z (k + 1))‖ ^ 2 := sq_pos_of_ne_zero hg0
        positivity
      have hγ_le : γk1 ≤ e (k + 1) / (2 * eagvB (k + 1) * ‖G (z (k + 1))‖ ^ 2) :=
        min_le_right _ _
      have hmul := (le_div_iff₀' hden_pos).1 hγ_le
      linarith
  exact ⟨hfirst, hfirst.trans (by linarith)⟩

/-- **Shifted Lyapunov monotonicity under `-γ_k`**: the shifted functional
`W_k = V_k - ∑ j < k, e_{j+1}` is antitone whenever `0 ≤ e_{k+1}` for all `k`. -/
theorem maEagvNeg_shiftedLyapunov_antitone {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L : WithLp 2 (X × Y) → ℝ} {R α₀ c₀ : ℝ} {δ e : ℕ → ℝ}
    (zStar z₀ : WithLp 2 (X × Y)) (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L)
    (hL_cc : IsConvexConcave L) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (hc₀ : 0 < c₀) (hδ_pos : ∀ k : ℕ, 0 < δ k) (he_nn : ∀ k : ℕ, 0 ≤ e (k + 1)) :
    Antitone (maEagvNegShiftedLyapunov (saddleOp L) R α₀ c₀ δ e zStar z₀) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := (maEagvNeg_lyapunov_step_bound zStar z₀ hR hL_smooth hL_cc hα₀ hc₀ hδ_pos
    he_nn k).2
  simp only [maEagvNegShiftedLyapunov_apply, Finset.sum_range_succ]
  linarith

/-- **Repaired `O(1 / k^2)` convergence rate under `-γ_k`**:
under `0 ≤ e_{k+1}`, `Summable (fun k ↦ e (k + 1))`, and `1 ≤ cInf c₀ δ * eagvAlphaInf R α₀`,
`‖saddleOp L (z^k)‖² ≤ 4 * ((α₀ * R² + c₀) * ‖z₀ - zStar‖² + ∑' j, e_{j+1})`
`/ (α∞ * (k + 1) * (k + 2))`. -/
theorem maEagvNeg_convergence_rate {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : WithLp 2 (X × Y) → ℝ} {R α₀ c₀ : ℝ} {δ e : ℕ → ℝ} (z₀ zStar : WithLp 2 (X × Y))
    (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L) (hL_cc : IsConvexConcave L)
    (hzStar : IsSaddlePoint L zStar) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (hc₀ : 0 < c₀) (hδ_pos : ∀ k : ℕ, 0 < δ k)
    (hsum_log : Summable (fun k : ℕ ↦ Real.log (1 + δ k)))
    (hprod : 1 ≤ cInf c₀ δ * eagvAlphaInf R α₀) (he_nn : ∀ k : ℕ, 0 ≤ e (k + 1))
    (he_sum : Summable (fun k : ℕ ↦ e (k + 1))) (k : ℕ) :
    ‖saddleOp L (maEagvNegIter (saddleOp L) R α₀ c₀ δ e z₀ k)‖ ^ 2 ≤
      4 * ((α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 + ∑' j : ℕ, e (j + 1)) /
        (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  have hα_pos : 0 < eagvAlphaInf R α₀ := eagvAlphaInf_pos hR.le hα₀.1 hαR
  have hδ_nn : ∀ j : ℕ, 0 ≤ δ j := fun j ↦ (hδ_pos j).le
  have hc_lb : ∀ j : ℕ, 1 / eagvAlphaInf R α₀ ≤ cSeq c₀ δ j := fun j ↦
    ((div_le_iff₀ hα_pos).2 hprod).trans (cInf_le_cSeq hc₀.le hδ_nn hsum_log j)
  have hW_anti := maEagvNeg_shiftedLyapunov_antitone zStar z₀ hR hL_smooth hL_cc hα₀ hc₀ hδ_pos
    he_nn
  have hWk_le := hW_anti (Nat.zero_le k)
  simp only [maEagvNegShiftedLyapunov_apply, Finset.range_zero, Finset.sum_empty, sub_zero]
    at hWk_le
  have hsum_le : ∑ j ∈ Finset.range k, e (j + 1) ≤ ∑' j : ℕ, e (j + 1) :=
    he_sum.sum_le_tsum (Finset.range k) (fun j _ ↦ he_nn j)
  have hV0_ub := maEagv_v0_le_bound (z₀ := z₀) (zStar := zStar)
    (c := cSeq c₀ δ) (z := maEagvNegIter (saddleOp L) R α₀ c₀ δ e z₀)
    (zBar := maEagvNegAnchor (saddleOp L) R α₀ c₀ δ e z₀)
    hα₀.1 hL_smooth hzStar (cSeq_zero c₀ δ) (maEagvNegIter_zero _ _ _ _ _ _ _)
    (maEagvNegAnchor_zero _ _ _ _ _ _ _)
  have hlb := quarter_mul_norm_sq_le_maEagvLyapunov (G := saddleOp L) (R := R) (α₀ := α₀)
    (αInf := eagvAlphaInf R α₀) (c := cSeq c₀ δ) zStar
    (maEagvNegIter (saddleOp L) R α₀ c₀ δ e z₀)
    (maEagvNegAnchor (saddleOp L) R α₀ c₀ δ e z₀)
    (isMonotoneOperator_saddleOp hL_smooth.differentiable hL_cc)
    (saddleOp_eq_zero_of_isSaddlePoint (hL_smooth.differentiable zStar) hzStar)
    hα_pos hc_lb (eagvAlphaInf_le hR.le hα₀.1 hαR) k
  have hmain :
      eagvAlphaInf R α₀ / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) *
          ‖saddleOp L (maEagvNegIter (saddleOp L) R α₀ c₀ δ e z₀ k)‖ ^ 2 ≤
        (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 + ∑' j : ℕ, e (j + 1) := by
    linarith [hlb, hWk_le, hsum_le, hV0_ub]
  exact maEagv_rate_from_upper k hα_pos
    ‖saddleOp L (maEagvNegIter (saddleOp L) R α₀ c₀ δ e z₀ k)‖ hmain

private def negCounterDelta (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 49
  else if k = 3 then 1 / 2 else (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (k - 4)

private theorem negCounterDelta_pos (k : ℕ) : 0 < negCounterDelta k := by
  dsimp only [negCounterDelta]
  split_ifs <;> positivity

private theorem negCounterDelta_summable : Summable negCounterDelta := by
  have htail : Summable (fun k : ℕ ↦ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left (1 / 100)
  rw [← summable_nat_add_iff 4]
  refine htail.congr fun n ↦ ?_
  simp [negCounterDelta]

private theorem nineteen_fiftieths_le_eagvAlphaInf : (19 / 50 : ℝ) ≤ eagvAlphaInf 1 (1 / 2) := by
  have hbound : ∀ k : ℕ, 1 ≤ k →
      (19 / 50 : ℝ) * (1 + 1 / (3 * (k : ℝ) + 3)) ≤ eagvAlpha 1 (1 / 2) k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [eagvAlpha_succ, eagvAlpha_zero]
        norm_num
      · have ihm := ih hm
        have hinv := eagvAlpha_invariant (R := 1) (α₀ := 1 / 2) zero_le_one (by norm_num)
          (by norm_num) m
        have hm_le : eagvAlpha 1 (1 / 2) m ^ 2 ≤ 1 / 4 := by nlinarith [hinv.1, hinv.2.1]
        have hfrac_le :
            eagvAlpha 1 (1 / 2) m ^ 2 * 1 ^ 2 / (1 - eagvAlpha 1 (1 / 2) m ^ 2 * 1 ^ 2) ≤
              1 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have hden_pos : (0 : ℝ) < (m + 1 : ℝ) * (m + 3 : ℝ) := by positivity
        have hstep_lb :
            1 - 1 / (3 * (m + 1 : ℝ) * (m + 3 : ℝ)) ≤
              1 - 1 / ((m + 1 : ℝ) * (m + 3 : ℝ)) *
                (eagvAlpha 1 (1 / 2) m ^ 2 * 1 ^ 2 /
                  (1 - eagvAlpha 1 (1 / 2) m ^ 2 * 1 ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hfrac_le
            (by positivity : 0 ≤ 1 / ((m + 1 : ℝ) * (m + 3 : ℝ)))
          have heq : 1 / ((m + 1 : ℝ) * (m + 3 : ℝ)) * (1 / 3 : ℝ) =
              1 / (3 * (m + 1 : ℝ) * (m + 3 : ℝ)) := by
            field_simp [hden_pos.ne']
          linarith
        have hstep_lb_nn : 0 ≤ 1 - 1 / (3 * (m + 1 : ℝ) * (m + 3 : ℝ)) := by
          have : (3 : ℝ) ≤ 3 * (m + 1 : ℝ) * (m + 3 : ℝ) := by
            have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            nlinarith
          have : 1 / (3 * (m + 1 : ℝ) * (m + 3 : ℝ)) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) this
          linarith
        have hpoly :
            (19 / 50 : ℝ) * (1 + 1 / (3 * ((m + 1 : ℕ) : ℝ) + 3)) ≤
              (19 / 50 : ℝ) * (1 + 1 / (3 * (m : ℝ) + 3)) *
                (1 - 1 / (3 * (m + 1 : ℝ) * (m + 3 : ℝ))) := by
          push_cast
          have hdiff :
              (19 / 50 : ℝ) * (1 + 1 / (3 * (m : ℝ) + 3)) *
                  (1 - 1 / (3 * (m + 1 : ℝ) * (m + 3 : ℝ))) -
                (19 / 50 : ℝ) * (1 + 1 / (3 * ((m : ℝ) + 1) + 3)) =
              (19 / 50 : ℝ) * ((2 * (m : ℝ) + 1) /
                (9 * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 3))) := by
            have d1 : (3 * (m : ℝ) + 3) ≠ 0 := by positivity
            have d2 : (3 * ((m : ℝ) + 1) + 3) ≠ 0 := by positivity
            have d3 : ((m : ℝ) + 1) ≠ 0 := by positivity
            have d4 : ((m : ℝ) + 2) ≠ 0 := by positivity
            have d5 : ((m : ℝ) + 3) ≠ 0 := by positivity
            field_simp
            ring
          have hnn : 0 ≤ (19 / 50 : ℝ) * ((2 * (m : ℝ) + 1) /
              (9 * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 3))) := by positivity
          linarith
        have hmul_step := mul_le_mul ihm hstep_lb hstep_lb_nn hinv.1.le
        rw [← eagvAlpha_succ] at hmul_step
        exact hpoly.trans hmul_step
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [eagvAlpha_zero]
    norm_num
  · have h := hbound k hk
    have hpos : (0 : ℝ) ≤ 1 / (3 * (k : ℝ) + 3) := by positivity
    linarith

private theorem toLp_sub_toLp_real (a₁ b₁ a₂ b₂ : ℝ) :
    WithLp.toLp 2 (a₁, b₁) - WithLp.toLp 2 (a₂, b₂) =
      WithLp.toLp 2 (a₁ - a₂, b₁ - b₂) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

private theorem negCounter_step_eval (e : ℕ → ℝ) (z₀ : WithLp 2 (ℝ × ℝ))
    (k : ℕ) (z1 z2 b1 b2 : ℝ)
    (hzk : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 negCounterDelta e z₀ k =
      WithLp.toLp 2 (z1, z2))
    (hbk : maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 negCounterDelta e z₀ k =
      WithLp.toLp 2 (b1, b2)) :
    maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 negCounterDelta e z₀ (k + 1) =
      WithLp.toLp 2
        (z1 + (1 / (k + 2 : ℝ)) * (b1 - z1) - eagvAlpha 1 (1 / 2) k *
            (z2 + (1 / (k + 2 : ℝ)) * (b2 - z2) + eagvAlpha 1 (1 / 2) k * z1),
         z2 + (1 / (k + 2 : ℝ)) * (b2 - z2) + eagvAlpha 1 (1 / 2) k *
            (z1 + (1 / (k + 2 : ℝ)) * (b1 - z1) - eagvAlpha 1 (1 / 2) k * z2)) ∧
    maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 negCounterDelta e z₀ (k + 1) =
      WithLp.toLp 2
        (b1 - negAnchorGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 negCounterDelta)
          negCounterDelta e (k + 1)
          (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 negCounterDelta e z₀ (k + 1)) *
          (z2 + (1 / (k + 2 : ℝ)) * (b2 - z2) + eagvAlpha 1 (1 / 2) k *
            (z1 + (1 / (k + 2 : ℝ)) * (b1 - z1) - eagvAlpha 1 (1 / 2) k * z2)),
         b2 + negAnchorGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 negCounterDelta)
          negCounterDelta e (k + 1)
          (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 negCounterDelta e z₀ (k + 1)) *
          (z1 + (1 / (k + 2 : ℝ)) * (b1 - z1) - eagvAlpha 1 (1 / 2) k *
            (z2 + (1 / (k + 2 : ℝ)) * (b2 - z2) + eagvAlpha 1 (1 / 2) k * z1))) := by
  have hG : ∀ w : WithLp 2 (ℝ × ℝ),
      saddleOp (almostBilinear 0) w = WithLp.toLp 2 (w.snd, -w.fst) := fun w ↦ by
    rw [saddleOp_almostBilinear]
    simp
  have toLp_add_real : ∀ a₁ b₁ a₂ b₂ : ℝ,
      WithLp.toLp 2 (a₁, b₁) + WithLp.toLp 2 (a₂, b₂) = WithLp.toLp 2 (a₁ + a₂, b₁ + b₂) :=
    fun _ _ _ _ ↦ rfl
  have toLp_smul_real : ∀ c a b : ℝ,
      c • WithLp.toLp 2 (a, b) = WithLp.toLp 2 (c * a, c * b) := fun _ _ _ ↦ rfl
  have hzn :
      maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 negCounterDelta e z₀ (k + 1) =
        WithLp.toLp 2
          (z1 + (1 / (k + 2 : ℝ)) * (b1 - z1) - eagvAlpha 1 (1 / 2) k *
              (z2 + (1 / (k + 2 : ℝ)) * (b2 - z2) + eagvAlpha 1 (1 / 2) k * z1),
           z2 + (1 / (k + 2 : ℝ)) * (b2 - z2) + eagvAlpha 1 (1 / 2) k *
              (z1 + (1 / (k + 2 : ℝ)) * (b1 - z1) - eagvAlpha 1 (1 / 2) k * z2)) := by
    dsimp only [maEagvNegIter_def]
    rw [maEagvIter_succ]
    change maEagvIter (saddleOp (almostBilinear 0)) 1 (1 / 2) _ z₀ k =
      WithLp.toLp 2 (z1, z2) at hzk
    change maEagvAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) _ z₀ k =
      WithLp.toLp 2 (b1, b2) at hbk
    rw [hzk, hbk, maEagvHalf_apply, hG, eagvBeta_apply, toLp_sub_toLp_real, toLp_smul_real,
      toLp_add_real, toLp_smul_real, toLp_sub_toLp_real, hG, toLp_smul_real, toLp_sub_toLp_real]
    congr 2 <;> simp only [WithLp.toLp_fst, WithLp.toLp_snd] <;> ring
  refine ⟨hzn, ?_⟩
  dsimp only [maEagvNegAnchor_def]
  rw [maEagvAnchor_succ]
  change maEagvAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) _ z₀ k =
    WithLp.toLp 2 (b1, b2) at hbk
  have hzn' :
      maEagvIter (saddleOp (almostBilinear 0)) 1 (1 / 2)
        (negSignedGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 negCounterDelta)
          negCounterDelta e) z₀ (k + 1) =
      WithLp.toLp 2
        (z1 + (1 / (k + 2 : ℝ)) * (b1 - z1) - eagvAlpha 1 (1 / 2) k *
            (z2 + (1 / (k + 2 : ℝ)) * (b2 - z2) + eagvAlpha 1 (1 / 2) k * z1),
         z2 + (1 / (k + 2 : ℝ)) * (b2 - z2) + eagvAlpha 1 (1 / 2) k *
            (z1 + (1 / (k + 2 : ℝ)) * (b1 - z1) - eagvAlpha 1 (1 / 2) k * z2)) := hzn
  set γ := negAnchorGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 negCounterDelta)
    negCounterDelta e (k + 1)
    (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 negCounterDelta e z₀ (k + 1))
  rw [hbk, negSignedGamma_apply]
  change WithLp.toLp 2 (b1, b2) +
      (-γ) • saddleOp (almostBilinear 0)
        (maEagvIter (saddleOp (almostBilinear 0)) 1 (1 / 2) _ z₀ (k + 1)) = _
  rw [hzn', hG, toLp_smul_real, toLp_add_real]
  congr 2 <;> simp only [WithLp.toLp_fst, WithLp.toLp_snd] <;> ring

/-- **Counterexample refuting the unshifted nonincreasing claim for `-γ_k`**:
on `almostBilinear 0` on `WithLp 2 (ℝ × ℝ)` with unique saddle `0`, `R = 1`,
`α₀ = 1 / 2 ∈ (0, 3 / 4)`, positive summable `δ`, `c₀ = 810` satisfying
`1 ≤ cInf c₀ δ * eagvAlphaInf 1 (1 / 2)`, and nonnegative summable `e`, the unshifted
moving-anchor Lyapunov functional `V` strictly increases from step `3` to step `4` (`V 3 < V 4`). -/
theorem not_antitone_maEagvLyapunov_negGamma :
    ∃ (L : WithLp 2 (ℝ × ℝ) → ℝ) (R α₀ c₀ : ℝ) (δ e : ℕ → ℝ)
      (z₀ zStar : WithLp 2 (ℝ × ℝ)),
      0 < R ∧ IsSmoothSaddle R L ∧ IsConvexConcave L ∧ IsSaddlePoint L zStar ∧
        α₀ ∈ Set.Ioo 0 (3 / (4 * R)) ∧ 0 < c₀ ∧ (∀ k : ℕ, 0 < δ k) ∧
        Summable (fun k : ℕ ↦ Real.log (1 + δ k)) ∧
        1 ≤ cInf c₀ δ * eagvAlphaInf R α₀ ∧
        (∀ k : ℕ, 0 ≤ e (k + 1)) ∧ Summable (fun k : ℕ ↦ e (k + 1)) ∧
        ¬ Antitone (maEagvLyapunov (saddleOp L) (eagvA R α₀) eagvB (cSeq c₀ δ) zStar
          (maEagvNegIter (saddleOp L) R α₀ c₀ δ e z₀)
          (maEagvNegAnchor (saddleOp L) R α₀ c₀ δ e z₀)) := by
  let δ := negCounterDelta
  let e : ℕ → ℝ := fun k ↦ 1000 * (1 / 2 : ℝ) ^ k
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := negCounterDelta_pos
  have hδ_nn : ∀ k : ℕ, 0 ≤ δ k := fun k ↦ (hδ_pos k).le
  have hsum_log : Summable (fun k : ℕ ↦ Real.log (1 + δ k)) :=
    summable_log_one_add_of_summable hδ_nn negCounterDelta_summable
  have hc4_val : cSeq 810 δ 4 = 27 / 10 := by
    simp only [cSeq_succ, cSeq_zero, δ, negCounterDelta]
    norm_num
  have htail_sum := (summable_nat_add_iff 4).2 hsum_log
  have htail_log_le : (∑' n : ℕ, Real.log (1 + δ (n + 4))) ≤ (1 / 50 : ℝ) := by
    have hpt : ∀ n : ℕ, Real.log (1 + δ (n + 4)) ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
      have hpos : 0 < 1 + δ (n + 4) := by linarith [hδ_pos (n + 4)]
      have hlog := Real.log_le_sub_one_of_pos hpos
      have hδn : δ (n + 4) = (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n := by simp [δ, negCounterDelta]
      linarith
    have hgeom : Summable (fun n : ℕ ↦ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n) :=
      summable_geometric_two.mul_left (1 / 100)
    have hsum_le := Summable.tsum_le_tsum hpt htail_sum hgeom
    have hgeom_val : (∑' n : ℕ, (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n) = 1 / 50 := by
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num
    linarith
  have hcInf_lb : (1323 / 500 : ℝ) ≤ cInf 810 δ := by
    have hsplit_sum :
        (∑' k : ℕ, Real.log (1 + δ k)) =
          (∑ k ∈ Finset.range 4, Real.log (1 + δ k)) +
            ∑' n : ℕ, Real.log (1 + δ (n + 4)) :=
      (Summable.sum_add_tsum_nat_add 4 hsum_log).symm
    have hexp_c4 :
        810 * Real.exp (-∑ k ∈ Finset.range 4, Real.log (1 + δ k)) = 27 / 10 := by
      rw [← cSeq_eq_mul_exp_neg_sum 810 hδ_nn 4, hc4_val]
    have hexp_tail : (49 / 50 : ℝ) ≤ Real.exp (-∑' n : ℕ, Real.log (1 + δ (n + 4))) :=
      (by linarith : (49 / 50 : ℝ) ≤ 1 - ∑' n : ℕ, Real.log (1 + δ (n + 4))).trans
        (Real.one_sub_le_exp_neg _)
    rw [cInf_def, hsplit_sum, neg_add, Real.exp_add, ← mul_assoc, hexp_c4]
    nlinarith [Real.exp_pos (-∑' n : ℕ, Real.log (1 + δ (n + 4)))]
  have hprod : 1 ≤ cInf 810 δ * eagvAlphaInf 1 (1 / 2) := by
    have hmul := mul_le_mul hcInf_lb nineteen_fiftieths_le_eagvAlphaInf
      (by norm_num) (by positivity)
    linarith [show (1 : ℝ) ≤ (1323 / 500 : ℝ) * (19 / 50 : ℝ) by norm_num]
  have he_nn : ∀ k : ℕ, 0 ≤ e (k + 1) := fun k ↦ by positivity
  have he_sum : Summable (fun k : ℕ ↦ e (k + 1)) := by
    simpa only [e, pow_succ] using (summable_geometric_two.mul_right (1 / 2)).mul_left 1000
  have hα0 : eagvAlpha 1 (1 / 2) 0 = 1 / 2 := rfl
  have hα1 : eagvAlpha 1 (1 / 2) 1 = 4 / 9 := by rw [eagvAlpha_succ, hα0]; norm_num
  have hα2 : eagvAlpha 1 (1 / 2) 2 = 28 / 65 := by rw [eagvAlpha_succ, hα1]; norm_num
  have hα3 : eagvAlpha 1 (1 / 2) 3 = 1423268 / 3354975 := by rw [eagvAlpha_succ, hα2]; norm_num
  have hα4 : (418 / 1000 : ℝ) ≤ eagvAlpha 1 (1 / 2) 4 := by rw [eagvAlpha_succ, hα3]; norm_num
  have hc1 : cSeq 810 δ 1 = 405 := by simp [cSeq_succ, cSeq_zero, δ, negCounterDelta]; norm_num
  have hc2 : cSeq 810 δ 2 = 405 / 2 := by
    rw [cSeq_succ, hc1]; simp [δ, negCounterDelta]; norm_num
  have hc3 : cSeq 810 δ 3 = 81 / 20 := by
    rw [cSeq_succ, hc2]; simp [δ, negCounterDelta]; norm_num
  have hG_fn : ∀ w : WithLp 2 (ℝ × ℝ),
      saddleOp (almostBilinear 0) w = WithLp.toLp 2 (w.snd, -w.fst) := fun w ↦ by
    rw [saddleOp_almostBilinear]; simp
  have toLp_norm_sq : ∀ a b : ℝ, ‖WithLp.toLp 2 (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have toLp_inner : ∀ a₁ b₁ a₂ b₂ : ℝ,
      ⟪WithLp.toLp 2 (a₁, b₁), WithLp.toLp 2 (a₂, b₂)⟫ = a₁ * a₂ + b₁ * b₂ := fun a₁ b₁ a₂ b₂ ↦ by
    rw [WithLp.prod_inner_apply]; simp; ring
  have hgam_eq : ∀ (k : ℕ) (zn1 zn2 : ℝ),
      eagvB (k + 1) / (cSeq 810 δ (k + 1) * (1 + 1 / δ k)) ≤
        e (k + 1) / (2 * eagvB (k + 1) * (zn2 ^ 2 + (-zn1) ^ 2)) →
      negAnchorGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 δ) δ e
        (k + 1) (WithLp.toLp 2 (zn1, zn2)) =
      eagvB (k + 1) / (cSeq 810 δ (k + 1) * (1 + 1 / δ k)) := fun k zn1 zn2 hle ↦ by
    rw [negAnchorGamma_succ, hG_fn, toLp_norm_sq]
    exact min_eq_left hle
  have hs0 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 0 =
      WithLp.toLp 2 (1, 0) ∧
      maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 0 =
      WithLp.toLp 2 (1, 0) := ⟨rfl, rfl⟩
  have hs1 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 1 =
      WithLp.toLp 2 (3 / 4, 1 / 2) ∧
      maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 1 =
      WithLp.toLp 2 (809 / 810, 1 / 540) := by
    have hr := negCounter_step_eval e z₀ 0 1 0 1 0 hs0.1 hs0.2
    have hzn1 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 1 =
        WithLp.toLp 2 (3 / 4, 1 / 2) := by
      rw [hr.1, hα0]; congr 2 <;> norm_num
    have hg0 : negAnchorGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 δ) δ e 1
        (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 1) = 1 / 405 := by
      rw [hzn1, hgam_eq 0 _ _ (by simp only [eagvB_apply, hc1, δ, negCounterDelta, e]; norm_num)]
      simp only [eagvB_apply, hc1, δ, negCounterDelta]; norm_num
    refine ⟨hzn1, ?_⟩
    rw [hr.2, hg0, hα0]; congr 2 <;> norm_num
  have hs2 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 2 =
      WithLp.toLp 2 (391 / 729, 26479 / 43740) ∧
      maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 2 =
      WithLp.toLp 2 (5871131 / 5904900, 2293 / 393660) := by
    have hr := negCounter_step_eval e z₀ 1 (3 / 4) (1 / 2) (809 / 810) (1 / 540) hs1.1 hs1.2
    have hzn2 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 2 =
        WithLp.toLp 2 (391 / 729, 26479 / 43740) := by
      rw [hr.1, hα1]; congr 2 <;> norm_num
    have hg1 : negAnchorGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 δ) δ e 2
        (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 2) = 1 / 135 := by
      rw [hzn2, hgam_eq 1 _ _ (by simp only [eagvB_apply, hc2, δ, negCounterDelta, e]; norm_num)]
      simp only [eagvB_apply, hc2, δ, negCounterDelta]; norm_num
    refine ⟨hzn2, ?_⟩
    rw [hr.2, hg1, hα1]; congr 2 <;> norm_num
  have hs3 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 3 =
      WithLp.toLp 2 (1417449023 / 3991712400, 6222187273 / 9979281000) ∧
      maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 3 =
      WithLp.toLp 2 (789699100967 / 2020804402500, 141264170029 / 404160880500) := by
    have hr := negCounter_step_eval e z₀ 2 (391 / 729) (26479 / 43740)
      (5871131 / 5904900) (2293 / 393660) hs2.1 hs2.2
    have hzn3 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 3 =
        WithLp.toLp 2 (1417449023 / 3991712400, 6222187273 / 9979281000) := by
      rw [hr.1, hα2]; congr 2 <;> norm_num
    have hg2 : negAnchorGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 δ) δ e 3
        (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 3) = 392 / 405 := by
      rw [hzn3, hgam_eq 2 _ _ (by simp only [eagvB_apply, hc3, δ, negCounterDelta, e]; norm_num)]
      simp only [eagvB_apply, hc3, δ, negCounterDelta]; norm_num
    refine ⟨hzn3, ?_⟩
    rw [hr.2, hg2, hα2]; congr 2 <;> norm_num
  have hs4 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 4 =
      WithLp.toLp 2
        (2884482861807931689779 / 50546413079943435281250,
         308419670158034468901307 / 505464130799434352812500) ∧
      maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 4 =
      WithLp.toLp 2
        (23149964986995526914901 / 1637703783790167303112500,
         126021483385391584348421 / 327540756758033460622500) := by
    have hr := negCounter_step_eval e z₀ 3 (1417449023 / 3991712400) (6222187273 / 9979281000)
      (789699100967 / 2020804402500) (141264170029 / 404160880500) hs3.1 hs3.2
    have hzn4 : maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 4 =
        WithLp.toLp 2
          (2884482861807931689779 / 50546413079943435281250,
           308419670158034468901307 / 505464130799434352812500) := by
      rw [hr.1, hα3]; congr 2 <;> norm_num
    have hg3 : negAnchorGamma (saddleOp (almostBilinear 0)) eagvB (cSeq 810 δ) δ e 4
        (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀ 4) = 50 / 81 := by
      rw [hzn4, hgam_eq 3 _ _
        (by simp only [eagvB_apply, hc4_val, δ, negCounterDelta, e]; norm_num)]
      simp only [eagvB_apply, hc4_val, δ, negCounterDelta]; norm_num
    refine ⟨hzn4, ?_⟩
    rw [hr.2, hg3, hα3]; congr 2 <;> norm_num
  have hV3_ub :
      maEagvLyapunov (saddleOp (almostBilinear 0)) (eagvA 1 (1 / 2)) eagvB (cSeq 810 δ) 0
        (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀)
        (maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀) 3 ≤
      (2820 / 1000 : ℝ) := by
    rw [maEagvLyapunov_apply, hs3.1, hs3.2, hG_fn, eagvA_apply, eagvB_apply, hα3, hc3]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_sub]
    rw [toLp_sub_toLp_real, toLp_norm_sq, toLp_inner, norm_neg, sq, ← sq, toLp_norm_sq]
    norm_num
  have hV4_lb :
      (2821 / 1000 : ℝ) ≤
        maEagvLyapunov (saddleOp (almostBilinear 0)) (eagvA 1 (1 / 2)) eagvB (cSeq 810 δ) 0
          (maEagvNegIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀)
          (maEagvNegAnchor (saddleOp (almostBilinear 0)) 1 (1 / 2) 810 δ e z₀) 4 := by
    rw [maEagvLyapunov_apply, hs4.1, hs4.2, hG_fn, eagvA_apply, eagvB_apply, hc4_val]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_sub]
    rw [toLp_sub_toLp_real, toLp_norm_sq, toLp_inner, norm_neg, sq, ← sq, toLp_norm_sq]
    have hA4_lb : (418 / 1000 : ℝ) * (4 + 2 : ℝ) * (4 + 1 : ℝ) / 2 ≤
        eagvAlpha 1 (1 / 2) 4 * (4 + 2 : ℝ) * (4 + 1 : ℝ) / 2 := by
      have hm := mul_le_mul_of_nonneg_right hα4 (by positivity : 0 ≤ (4 + 2 : ℝ) * (4 + 1 : ℝ) / 2)
      linarith
    have hG4_sq_nn : 0 ≤ (308419670158034468901307 / 505464130799434352812500 : ℝ) ^ 2 +
        (-(2884482861807931689779 / 50546413079943435281250 : ℝ)) ^ 2 := by positivity
    have hA4_term := mul_le_mul_of_nonneg_right hA4_lb hG4_sq_nn
    have hnum :
        (2821 / 1000 : ℝ) ≤
          ((418 / 1000 : ℝ) * (4 + 2 : ℝ) * (4 + 1 : ℝ) / 2) *
            ((308419670158034468901307 / 505464130799434352812500) ^ 2 +
              (-(2884482861807931689779 / 50546413079943435281250)) ^ 2) +
          (4 + 1 : ℝ) *
            ((308419670158034468901307 / 505464130799434352812500) *
              (2884482861807931689779 / 50546413079943435281250 -
                23149964986995526914901 / 1637703783790167303112500) +
             -(2884482861807931689779 / 50546413079943435281250) *
              (308419670158034468901307 / 505464130799434352812500 -
                126021483385391584348421 / 327540756758033460622500)) +
          27 / 10 *
            ((23149964986995526914901 / 1637703783790167303112500) ^ 2 +
              (126021483385391584348421 / 327540756758033460622500) ^ 2) := by
      norm_num
    linarith [hA4_term, hnum]
  refine ⟨almostBilinear 0, 1, 1 / 2, 810, δ, e, z₀, 0,
    zero_lt_one, isSmoothSaddle_almostBilinear_zero,
    isConvexConcave_almostBilinear le_rfl, isSaddlePoint_almostBilinear_zero le_rfl,
    ⟨by norm_num, by norm_num⟩, by norm_num, hδ_pos, hsum_log, hprod, he_nn, he_sum, ?_⟩
  intro hanti
  have hle := hanti (by decide : 3 ≤ 4)
  linarith [hV3_ub, hV4_lb, hle]

end NegativeGammaEAGV

/-! ### Non-vacuity witness -/

section NonVacuity

/-- **Concrete non-vacuity witness** for Moving-Anchor EAG-V (`maEagv_convergence_rate`):
on the nontrivial convex-concave `1`-smooth benchmark `almostBilinear 0` with unique saddle point
`0`, `R = 1`, `α₀ = 1 / 2`, `δ = geomDelta (1 / 2)`, `c₀ = 8`, and `z₀ = (1, 0) ≠ 0`, all
hypotheses hold simultaneously (`saddleOp (almostBilinear 0) z₀ ≠ 0`) and the moving-anchor
EAG-V iterates satisfy the explicit `O(1 / k^2)` rate. -/
theorem maEagv_nonvacuity_almostBilinear :
    ∃ (L : WithLp 2 (ℝ × ℝ) → ℝ) (R α₀ c₀ : ℝ) (δ : ℕ → ℝ) (z₀ zStar : WithLp 2 (ℝ × ℝ)),
      0 < R ∧ IsSmoothSaddle R L ∧ IsConvexConcave L ∧ IsSaddlePoint L zStar ∧
        α₀ ∈ Set.Ioo 0 (3 / (4 * R)) ∧ 0 < c₀ ∧ (∀ k : ℕ, 0 < δ k) ∧
        Summable (fun k : ℕ ↦ Real.log (1 + δ k)) ∧
        1 ≤ cInf c₀ δ * eagvAlphaInf R α₀ ∧ saddleOp L z₀ ≠ 0 ∧
        ∀ k : ℕ,
          let γ : ℕ → WithLp 2 (ℝ × ℝ) → ℝ := fun j _ ↦ anchorGamma eagvB (cSeq c₀ δ) δ j
          ‖saddleOp L (maEagvIter (saddleOp L) R α₀ γ z₀ k)‖ ^ 2 ≤
            4 * (α₀ * R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 /
              (eagvAlphaInf R α₀ * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
  let δ := geomDelta (1 / 2)
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ geomDelta_pos (by norm_num) k
  have hsum_log : Summable (fun k : ℕ ↦ Real.log (1 + δ k)) :=
    summable_log_one_add_geomDelta (by norm_num)
  have hlog_le_one : (∑' k : ℕ, Real.log (1 + δ k)) ≤ 1 := by
    have hpt : ∀ k : ℕ, Real.log (1 + δ k) ≤ δ k := fun k ↦ by
      linarith [Real.log_le_sub_one_of_pos (by linarith [hδ_pos k] : 0 < 1 + δ k)]
    have hle := Summable.tsum_le_tsum hpt hsum_log (summable_geomDelta (1 / 2))
    have hgeom : (∑' k : ℕ, δ k) = 1 := by
      simp only [δ, geomDelta_def]
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num
    linarith
  have hcInf_lb : (8 * Real.exp (-1) : ℝ) ≤ cInf 8 δ := by
    rw [cInf_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hlog_le_one)) (by norm_num)
  have hexp_neg1 : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
  have hprod : 1 ≤ cInf 8 δ * eagvAlphaInf 1 (1 / 2) := by
    have h1 : (8 / 3 : ℝ) ≤ cInf 8 δ := by linarith
    have hmul := mul_le_mul h1 nineteen_fiftieths_le_eagvAlphaInf (by norm_num) (by positivity)
    linarith [show (1 : ℝ) ≤ (8 / 3 : ℝ) * (19 / 50 : ℝ) by norm_num]
  have hnz : saddleOp (almostBilinear 0) z₀ ≠ 0 := by
    intro h0
    rw [saddleOp_almostBilinear_eq_zero_iff] at h0
    have hfst := congrArg WithLp.fst h0
    simp [z₀] at hfst
  refine ⟨almostBilinear 0, 1, 1 / 2, 8, δ, z₀, 0,
    zero_lt_one, isSmoothSaddle_almostBilinear_zero,
    isConvexConcave_almostBilinear le_rfl, isSaddlePoint_almostBilinear_zero le_rfl,
    ⟨by norm_num, by norm_num⟩, by norm_num, hδ_pos, hsum_log, hprod, hnz, ?_⟩
  intro k
  exact maEagv_convergence_rate z₀ 0 zero_lt_one isSmoothSaddle_almostBilinear_zero
    (isConvexConcave_almostBilinear le_rfl) (isSaddlePoint_almostBilinear_zero le_rfl)
    ⟨by norm_num, by norm_num⟩ (by norm_num) hδ_pos hsum_log hprod k

end NonVacuity

end Papers.arxiv_2308_12359

end
