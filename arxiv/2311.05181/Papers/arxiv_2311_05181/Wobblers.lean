module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05181.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Wobblers: Rigidity and Nonlinear Non-Existence

Formalizes Section 4.1 and Appendix A
from Dykhovychnyi and Panchenko (`arXiv:2311.05181`) under standard Lean axioms. Concrete examples,
dimension-4 sharpness, and linear periodic wobblers (Section 4.2) live in `WobblersExamples.lean`.

## Main declarations

- **Wobbler definition, rigidity, and exterior injectivity**: `IsWobbler`, `wobblerShift`,
  `wobbler_rigidity`, `wobblerShift_eq_sub`,
  `posAlignmentForce_eq_wobblerShift_add`,
  `posAlignmentForce_injOn_exterior`.
- **Dense zero-set lemma and Proposition 1**: `eq_zero_on_of_dense_zeroSet`,
  `exists_open_interval_outside_ball_of_isWobbler`.
- **Nonlinear elimination, Lemma 2, and Theorem 2**: `HasWobblerEliminationCond`,
  `deriv_pos_of_hasWobblerEliminationCond`, `card_le_two_of_wobbler_eq`, `not_exists_isWobbler`.

## Formalization notes

Theorem 2 holds under Section 2's standing physical dimension
`d ∈ {2, 3}` (`02_model.tex:21`): `not_exists_isWobbler` proves non-existence for all `d ≤ 3`
and `N > 2` via exact time differentiation, bypassing the invalid single-point vector mean-value
step in `sections/04_wobblers.tex:237`. In `WobblersExamples.lean`, `exists_isWobbler_dim_four`
provides a sharpness witness showing that the dimension hypothesis `d ≤ 3` cannot be omitted.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology

public section

/-! ### 1. Wobbler definition, rigidity, and exterior injectivity -/

/-- A wobbler (`\label{wob:eq:wobbler}`–`\label{wob:eq:dnvi}`, Section 4): a bounded,
non-equilibrium rigid-translation trajectory `x_i^*(t) = X₀ i + xStar t` with common bounded
velocity `wStar t` (`‖wStar t‖ ≤ P.v0`) for distinct initial agent positions `X₀` on `[t₀, ∞)`
whose velocity does not vanish identically on any nonempty open subinterval. -/
def IsWobbler {N d : ℕ} (P : FlockingParams) (t₀ : ℝ) (X₀ : AgentConfig N d)
    (xStar wStar : ℝ → AgentVec d) : Prop :=
  0 ≤ t₀ ∧ xStar t₀ = 0 ∧ (∀ t ≥ t₀, HasDerivAt xStar (wStar t) t) ∧
  (∀ t ≥ t₀, ∀ i : Fin N, HasDerivAt wStar
    (P.M⁻¹ • (conservativeForce P (fun j ↦ X₀ j + xStar t) i +
      posAlignmentForce P (X₀ i + xStar t))) t) ∧
  (∀ t ≥ t₀, ‖wStar t‖ ≤ P.v0) ∧ Function.Injective X₀ ∧
  (∃ R > 0, ∀ t ≥ t₀, ∀ i : Fin N, ‖X₀ i + xStar t‖ ≤ R) ∧
  (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ < t₂ → ∃ t ∈ Set.Ioo t₁ t₂, wStar t ≠ 0)

@[simp]
lemma isWobbler_iff {N d : ℕ} (P : FlockingParams) (t₀ : ℝ) (X₀ : AgentConfig N d)
    (xStar wStar : ℝ → AgentVec d) :
    IsWobbler P t₀ X₀ xStar wStar ↔
      0 ≤ t₀ ∧ xStar t₀ = 0 ∧ (∀ t ≥ t₀, HasDerivAt xStar (wStar t) t) ∧
      (∀ t ≥ t₀, ∀ i : Fin N, HasDerivAt wStar
        (P.M⁻¹ • (conservativeForce P (fun j ↦ X₀ j + xStar t) i +
          posAlignmentForce P (X₀ i + xStar t))) t) ∧
      (∀ t ≥ t₀, ‖wStar t‖ ≤ P.v0) ∧ Function.Injective X₀ ∧
      (∃ R > 0, ∀ t ≥ t₀, ∀ i : Fin N, ‖X₀ i + xStar t‖ ≤ R) ∧
      (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ < t₂ → ∃ t ∈ Set.Ioo t₁ t₂, wStar t ≠ 0) := by rfl

/-- Uniform force-shift vector `d(t) = u^P(X₀ 0 + xStar t) - u^P(X₀ 0)`,
equal to `u^P(X₀ i + xStar t) - u^P(X₀ i)` for every agent `i` along a wobbler. -/
noncomputable def wobblerShift {N d : ℕ} (P : FlockingParams) (X₀ : AgentConfig N d)
    (xStar : ℝ → AgentVec d) (t : ℝ) : AgentVec d :=
  if h : 0 < N then posAlignmentForce P (X₀ ⟨0, h⟩ + xStar t) - posAlignmentForce P (X₀ ⟨0, h⟩)
  else 0

lemma wobblerShift_def {N d : ℕ} (P : FlockingParams) (X₀ : AgentConfig N d)
    (xStar : ℝ → AgentVec d) (t : ℝ) :
    wobblerShift P X₀ xStar t =
      if h : 0 < N then posAlignmentForce P (X₀ ⟨0, h⟩ + xStar t) - posAlignmentForce P (X₀ ⟨0, h⟩)
      else 0 := by rfl

/-- Force-difference rigidity: along any wobbler, pairwise differences
of position alignment forces are independent of time for `t ≥ t₀`. -/
theorem wobbler_rigidity {N d : ℕ} {P : FlockingParams} {t₀ : ℝ} {X₀ : AgentConfig N d}
    {xStar wStar : ℝ → AgentVec d} (hw : IsWobbler P t₀ X₀ xStar wStar) {t : ℝ} (ht : t₀ ≤ t)
    (i j : Fin N) :
    posAlignmentForce P (X₀ i + xStar t) - posAlignmentForce P (X₀ j + xStar t) =
      posAlignmentForce P (X₀ i) - posAlignmentForce P (X₀ j) := by
  have ⟨_, hx0, _, hw_deriv, _, _, _, _⟩ := hw
  have hbal : ∀ τ ≥ t₀, conservativeForce P X₀ i + posAlignmentForce P (X₀ i + xStar τ) =
      conservativeForce P X₀ j + posAlignmentForce P (X₀ j + xStar τ) := fun τ hτ ↦ by
    have hsmul := smul_right_injective (AgentVec d) (inv_ne_zero P.hM.ne')
      ((hw_deriv τ hτ i).unique (hw_deriv τ hτ j))
    rwa [conservativeForce_shift P X₀ (xStar τ) i,
      conservativeForce_shift P X₀ (xStar τ) j] at hsmul
  have ht0_eq := hbal t₀ le_rfl; rw [hx0, add_zero, add_zero] at ht0_eq
  have hsub := congrArg₂ (· - ·) (hbal t ht) ht0_eq
  exact sub_eq_sub_iff_sub_eq_sub.mp (by
    calc posAlignmentForce P (X₀ i + xStar t) - posAlignmentForce P (X₀ i)
        = (conservativeForce P X₀ i + posAlignmentForce P (X₀ i + xStar t)) -
            (conservativeForce P X₀ i + posAlignmentForce P (X₀ i)) := by abel
      _ = (conservativeForce P X₀ j + posAlignmentForce P (X₀ j + xStar t)) -
            (conservativeForce P X₀ j + posAlignmentForce P (X₀ j)) := hsub
      _ = posAlignmentForce P (X₀ j + xStar t) - posAlignmentForce P (X₀ j) := by abel)

/-- Agent-independent characterization of `wobblerShift`. -/
theorem wobblerShift_eq_sub {N d : ℕ} {P : FlockingParams} {t₀ : ℝ} {X₀ : AgentConfig N d}
    {xStar wStar : ℝ → AgentVec d} (hw : IsWobbler P t₀ X₀ xStar wStar) {t : ℝ} (ht : t₀ ≤ t)
    (i : Fin N) :
    wobblerShift P X₀ xStar t =
      posAlignmentForce P (X₀ i + xStar t) - posAlignmentForce P (X₀ i) := by
  rw [wobblerShift_def, dite_eq_left_of_eq_true (eq_true i.pos)]
  exact sub_eq_sub_iff_sub_eq_sub.mp (wobbler_rigidity hw ht ⟨0, i.pos⟩ i)

/-- Shift decomposition `u^P(X₀ i + xStar t) = d(t) + u^P(X₀ i)`. -/
theorem posAlignmentForce_eq_wobblerShift_add {N d : ℕ} {P : FlockingParams} {t₀ : ℝ}
    {X₀ : AgentConfig N d} {xStar wStar : ℝ → AgentVec d} (hw : IsWobbler P t₀ X₀ xStar wStar)
    {t : ℝ} (ht : t₀ ≤ t) (i : Fin N) :
    posAlignmentForce P (X₀ i + xStar t) =
      wobblerShift P X₀ xStar t + posAlignmentForce P (X₀ i) := by
  rw [wobblerShift_eq_sub hw ht i, sub_add_cancel]

/-- Injectivity of `posAlignmentForce P` outside the closed ball `B(0, r₀)` when `α > 0`. -/
theorem posAlignmentForce_injOn_exterior {d : ℕ} (P : FlockingParams) (hα : 0 < P.α) :
    Set.InjOn (posAlignmentForce P) {y : AgentVec d | P.r0 < ‖y‖} := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hnorm_u : ∀ {y : AgentVec d}, P.r0 < ‖y‖ → ‖posAlignmentForce P y‖ = P.α * P.k ‖y‖ :=
    fun hy ↦ by
      rw [posAlignmentForce_def, neg_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg (hGen_nonneg P ‖_‖), hGen_of_gt P hy, mul_assoc,
        div_mul_cancel₀ _ (lt_of_le_of_lt P.hr0 hy).ne']
  have hnorm_eq : ‖y₁‖ = ‖y₂‖ := P.hk_mono.injOn hy₁ hy₂
    (mul_left_cancel₀ hα.ne' ((hnorm_u hy₁).symm.trans ((congrArg norm heq).trans (hnorm_u hy₂))))
  rw [posAlignmentForce_def, posAlignmentForce_def, hnorm_eq] at heq
  exact smul_right_injective (AgentVec d) (neg_ne_zero.mpr (hGen_pos P hα hy₂).ne') heq

/-! ### 2. Dense zero-set lemma and Proposition 1 -/

/-- Lemma 1 (`\label{wob:lemma:dense}`, Appendix A `\label{appendix:dense_lemma_proof}`): if a
continuous nonnegative function `f : ℝ → ℝ` vanishes on a dense subset of an open set `I`, then `f`
vanishes identically on `I`. -/
theorem eq_zero_on_of_dense_zeroSet {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {I : Set ℝ} (hI_open : IsOpen I) (hdense : I ⊆ closure (I ∩ {x | f x = 0})) :
    ∀ x ∈ I, f x = 0 := fun x₀ hx₀ ↦ by
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nonneg x₀) (Ne.symm hne)
  obtain ⟨y, ⟨_, hy_pos⟩, _, hy_zero⟩ := mem_closure_iff.mp (hdense hx₀) (I ∩ {x | 0 < f x})
    (hI_open.inter (isOpen_lt continuous_const hf_cont)) ⟨hx₀, hpos⟩
  exact hy_pos.ne' hy_zero

private lemma eq_on_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs_conv : Convex ℝ s) (hs_open : IsOpen s) {f : ℝ → E}
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  refine hs_conv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_) hx hy
  rw [fderivWithin_eq_fderiv (hs_open.uniqueDiffWithinAt ht) (hf t ht).differentiableAt,
    (hf t ht).hasFDerivAt.fderiv]; ext; simp

private lemma continuous_wobblerExt {d : ℕ} {t₀ : ℝ} {xStar wStar : ℝ → AgentVec d}
    (hx_deriv : ∀ t ≥ t₀, HasDerivAt xStar (wStar t) t) :
    Continuous (fun t : ℝ ↦ xStar (max t t₀)) :=
  ContinuousOn.comp_continuous (s := Set.Ici t₀)
    (fun t ht ↦ (hx_deriv t ht).continuousAt.continuousWithinAt)
    (continuous_id.max continuous_const) fun t ↦ le_max_right t t₀

private lemma not_const_xStar_on_Ioo {N d : ℕ} {P : FlockingParams} {t₀ : ℝ}
    {X₀ : AgentConfig N d} {xStar wStar : ℝ → AgentVec d} (hw : IsWobbler P t₀ X₀ xStar wStar)
    {c d' : ℝ} (hc : t₀ ≤ c) (hcd' : c < d') {v : AgentVec d}
    (hconst : ∀ t ∈ Set.Ioo c d', xStar t = v) : False := by
  obtain ⟨t_nz, ht_nz, hnz⟩ := hw.2.2.2.2.2.2.2 c d' hc hcd'
  exact hnz ((hw.2.2.1 t_nz (le_trans hc ht_nz.1.le)).unique ((hasDerivAt_const t_nz v)
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds ht_nz.1 ht_nz.2) hconst)))

private lemma shrink_Ioo_ball {a b x δ : ℝ} (hx : x ∈ Set.Ioo a b) (hδ : 0 < δ) :
    a ≤ max a (x - δ / 2) ∧ max a (x - δ / 2) < min b (x + δ / 2) ∧ min b (x + δ / 2) ≤ b ∧
    ∀ t ∈ Set.Ioo (max a (x - δ / 2)) (min b (x + δ / 2)), t ∈ Metric.ball x δ := by
  refine ⟨le_max_left _ _, ?_, min_le_left _ _, fun t ht ↦ ?_⟩
  · simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨lt_trans hx.1 hx.2, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) ht.1],
      by linarith [lt_of_lt_of_le ht.2 (min_le_right _ _)]⟩

private lemma isOpen_Ioo_ne_zero {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Set.Ioo a b)) : IsOpen {t ∈ Set.Ioo a b | f t ≠ 0} := by
  rw [Metric.isOpen_iff]; intro t ⟨ht_ab, ht_nz⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhds_iff.mp
    ((hf.continuousAt (isOpen_Ioo.mem_nhds ht_ab)) (isOpen_ne.mem_nhds ht_nz))
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht_ab)
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦
    ⟨hb₂ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hs).trans_le (min_le_right _ _))),
     hb₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _)))⟩⟩

/-- Proposition 1: for any wobbler with `N > 0` and `α > 0`, there
exists a nonempty open interval `(a, b) ⊆ (t₀, ∞)` on which every agent lies strictly outside
`B(0, r₀)` and `wobblerShift` is not constant on any nonempty open subinterval. -/
theorem exists_open_interval_outside_ball_of_isWobbler {N d : ℕ} (P : FlockingParams) (hN : 0 < N)
    (hα : 0 < P.α) {t₀ : ℝ} {X₀ : AgentConfig N d} {xStar wStar : ℝ → AgentVec d}
    (hw : IsWobbler P t₀ X₀ xStar wStar) :
    ∃ a b : ℝ, t₀ < a ∧ a < b ∧ (∀ t ∈ Set.Ioo a b, ∀ i : Fin N, P.r0 < ‖X₀ i + xStar t‖) ∧
      (∀ c d' : ℝ, a ≤ c → c < d' → d' ≤ b →
        ¬ ∃ d₀ : AgentVec d, ∀ t ∈ Set.Ioo c d', wobblerShift P X₀ xStar t = d₀) := by
  have ⟨_, _, hx_deriv, hw_deriv, _, _, ⟨R, _, hx_bound⟩, hdnvi⟩ := hw
  have hcont_ext : Continuous (fun t : ℝ ↦ xStar (max t t₀)) := continuous_wobblerExt hx_deriv
  have hex_i : ∃ a b : ℝ, t₀ < a ∧ a < b ∧
      ∀ t ∈ Set.Ioo a b, ∀ i : Fin N, P.r0 < ‖X₀ i + xStar t‖ := by
    by_contra hno_i; push Not at hno_i
    have hall_le : ∀ τ > t₀, ∀ j : Fin N, ‖X₀ j + xStar τ‖ ≤ P.r0 := fun τ hτ j₀ ↦ by
      by_contra hj₀_gt; push Not at hj₀_gt
      have hopen_j₀ : IsOpen (Set.Ioi t₀ ∩ {t : ℝ | P.r0 < ‖X₀ j₀ + xStar (max t t₀)‖}) :=
        isOpen_Ioi.inter (isOpen_lt continuous_const
          (continuous_norm.comp (continuous_const.add hcont_ext)))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_j₀ τ
        ⟨hτ, by simpa [max_eq_left hτ.le] using hj₀_gt⟩
      have ha₀_gt : t₀ < τ - δ / 2 := (hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)).1
      set a₀ := τ - δ / 2; set b₀ := τ + δ / 2
      have hj₀_on_raw : ∀ t ∈ Set.Ioo a₀ b₀, P.r0 < ‖X₀ j₀ + xStar t‖ := fun t ⟨ht1, ht2⟩ ↦ by
        have hb : t ∈ Metric.ball τ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          dsimp [a₀, b₀] at ht1 ht2; exact ⟨by linarith, by linarith⟩
        simpa [max_eq_left (lt_trans ha₀_gt ht1).le] using (hδ_sub hb).2
      have hno_sub_le : ∀ (i : Fin N) (c d' : ℝ), a₀ ≤ c → c < d' → d' ≤ b₀ →
          ¬ ∀ t ∈ Set.Ioo c d', ‖X₀ i + xStar t‖ ≤ P.r0 := fun i c d' hc hcd' hd' hle_sub ↦ by
        have hu_const : ∀ t ∈ Set.Ioo c d', posAlignmentForce P (X₀ j₀ + xStar t) =
            posAlignmentForce P (X₀ j₀) - posAlignmentForce P (X₀ i) := fun t ht ↦ by
          have hrig := wobbler_rigidity hw (lt_trans ha₀_gt (lt_of_le_of_lt hc ht.1)).le j₀ i
          rwa [posAlignmentForce_of_norm_le P (hle_sub t ht), sub_zero] at hrig
        have htm_mem : (c + d') / 2 ∈ Set.Ioo c d' := ⟨by linarith, by linarith⟩
        refine not_const_xStar_on_Ioo hw (lt_of_lt_of_le ha₀_gt hc).le hcd'
          (v := xStar ((c + d') / 2)) fun t ht ↦ add_left_cancel
          (posAlignmentForce_injOn_exterior P hα
            (hj₀_on_raw t ⟨lt_of_le_of_lt hc ht.1, lt_of_lt_of_le ht.2 hd'⟩)
            (hj₀_on_raw _ ⟨lt_of_le_of_lt hc htm_mem.1, lt_of_lt_of_le htm_mem.2 hd'⟩)
            ((hu_const t ht).trans (hu_const _ htm_mem).symm))
      have hshrink_one : ∀ (i : Fin N) (c d' : ℝ), a₀ ≤ c → c < d' → d' ≤ b₀ →
          ∃ c' d'' : ℝ, c ≤ c' ∧ c' < d'' ∧ d'' ≤ d' ∧
            ∀ t ∈ Set.Ioo c' d'', P.r0 < ‖X₀ i + xStar t‖ := fun i c d' hc hcd' hd' ↦ by
        let fi : ℝ → ℝ := fun t ↦ |‖X₀ i + xStar (max t t₀)‖ - P.r0|
        have hfi_cont : Continuous fi := continuous_abs.comp
          ((continuous_norm.comp (continuous_const.add hcont_ext)).sub continuous_const)
        have hnot_dense :
            ¬ Set.Ioo c d' ⊆ closure (Set.Ioo c d' ∩ {t | fi t = 0}) := fun hdense ↦ by
          have hzero :=
            eq_zero_on_of_dense_zeroSet hfi_cont (fun _ ↦ abs_nonneg _) isOpen_Ioo hdense
          refine hno_sub_le i c d' hc hcd' hd' fun t ht ↦ ?_
          have hsub := sub_eq_zero.mp (abs_eq_zero.mp (hzero t ht))
          rw [max_eq_left (lt_trans ha₀_gt (lt_of_le_of_lt hc ht.1)).le] at hsub; exact hsub.le
        obtain ⟨t₁, ht₁_mem, ht₁_ncl⟩ := Set.not_subset.mp hnot_dense
        obtain ⟨ε, hε_pos, _⟩ := Metric.isOpen_iff.mp
          (isOpen_Ioo.inter isClosed_closure.isOpen_compl) t₁ ⟨ht₁_mem, ht₁_ncl⟩
        obtain ⟨hc_le_c₁, hc₁_lt_d₁, hd₁_le_d', _⟩ := shrink_Ioo_ball ht₁_mem hε_pos
        set c₁ := max c (t₁ - ε / 2); set d₁ := min d' (t₁ + ε / 2)
        have hex_gt : ∃ t₂ ∈ Set.Ioo c₁ d₁, P.r0 < ‖X₀ i + xStar t₂‖ := by
          by_contra hall_le'; push Not at hall_le'
          exact hno_sub_le i c₁ d₁ (le_trans hc hc_le_c₁) hc₁_lt_d₁
            (le_trans hd₁_le_d' hd') hall_le'
        obtain ⟨t₂, ht₂_mem, ht₂_gt⟩ := hex_gt
        have ht₂_ge : t₀ ≤ t₂ :=
          (lt_trans ha₀_gt (lt_of_le_of_lt (le_trans hc hc_le_c₁) ht₂_mem.1)).le
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp
          (isOpen_Ioo.inter (isOpen_lt continuous_const
            (continuous_norm.comp (continuous_const.add hcont_ext)))) t₂
          ⟨ht₂_mem, by simpa [max_eq_left ht₂_ge] using ht₂_gt⟩
        obtain ⟨hc₁_le_c₂, hc₂_lt_d₂, hd₂_le_d₁, hball₂⟩ := shrink_Ioo_ball ht₂_mem hη_pos
        refine ⟨max c₁ (t₂ - η / 2), min d₁ (t₂ + η / 2), le_trans hc_le_c₁ hc₁_le_c₂,
          hc₂_lt_d₂, le_trans hd₂_le_d₁ hd₁_le_d', fun t ht ↦ ?_⟩
        have ht_in := hη_sub (hball₂ t ht)
        simpa [max_eq_left (lt_trans ha₀_gt (lt_of_le_of_lt (le_trans hc hc_le_c₁) ht_in.1.1)).le]
          using ht_in.2
      have hind : ∀ S : Finset (Fin N), ∃ c d' : ℝ, a₀ ≤ c ∧ c < d' ∧ d' ≤ b₀ ∧
          ∀ i ∈ S, ∀ t ∈ Set.Ioo c d', P.r0 < ‖X₀ i + xStar t‖ := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => exact ⟨a₀, b₀, le_rfl, by dsimp [a₀, b₀]; linarith, le_rfl, by simp⟩
        | @insert i S _ ih =>
          obtain ⟨c, d', hc, hcd', hd', hS⟩ := ih
          obtain ⟨c', d'', hcc', hc'd'', hd''d', hi'⟩ := hshrink_one i c d' hc hcd' hd'
          refine ⟨c', d'', le_trans hc hcc', hc'd'', le_trans hd''d' hd', fun k hk t ht ↦ ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hkS
          · exact hi' t ht
          · exact hS k hkS t ⟨lt_of_le_of_lt hcc' ht.1, lt_of_lt_of_le ht.2 hd''d'⟩
      obtain ⟨c, d', hc, hcd', _, huniv⟩ := hind Finset.univ
      obtain ⟨t_bad, ht_bad, i_bad, hi_bad⟩ := hno_i c d' (lt_of_lt_of_le ha₀_gt hc) hcd'
      exact not_lt_of_ge hi_bad (huniv i_bad (Finset.mem_univ _) t_bad ht_bad)
    let i₀ : Fin N := ⟨0, hN⟩
    have hw_deriv_zero : ∀ t ∈ Set.Ioi t₀, HasDerivAt wStar 0 t := fun t ht ↦ by
      have hu0 : ∀ i : Fin N, posAlignmentForce P (X₀ i + xStar t) = 0 := fun i ↦
        posAlignmentForce_of_norm_le P (hall_le t ht i)
      set v := P.M⁻¹ • conservativeForce P (fun j ↦ X₀ j + xStar t) i₀
      have hv0 : HasDerivAt wStar v t := by simpa [v, hu0 i₀] using hw_deriv t ht.le i₀
      have hv_all : ∀ i : Fin N, v = P.M⁻¹ • conservativeForce P (fun j ↦ X₀ j + xStar t) i :=
        fun i ↦ hv0.unique (by simpa [hu0 i] using hw_deriv t ht.le i)
      have hsum : (N : ℝ) • v = 0 := by
        rw [Nat.cast_smul_eq_nsmul, ← Finset.card_fin N, ← Finset.sum_const,
          Finset.sum_congr rfl fun i _ ↦ hv_all i, ← Finset.smul_sum,
          sum_conservativeForce_eq_zero, smul_zero]
      rwa [(smul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hN.ne')] at hv0
    obtain ⟨t_c, ht_c, hw_ne⟩ := hdnvi t₀ (t₀ + 1) le_rfl (by linarith)
    set C := wStar t_c
    have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hw_ne
    have hw_const : ∀ t ∈ Set.Ioi t₀, wStar t = C := fun t ht ↦
      eq_on_of_hasDerivAt_zero (convex_Ioi t₀) isOpen_Ioi hw_deriv_zero ht ht_c.1
    set t₁ := t₀ + 1
    have ht₁_mem : t₁ ∈ Set.Ioi t₀ := by simp [t₁]
    have hg_deriv : ∀ t ∈ Set.Ioi t₀, HasDerivAt (fun τ ↦ xStar τ - (τ - t₁) • C) 0 t :=
      fun t ht ↦
        ((hx_deriv t ht.le).fun_sub (((hasDerivAt_id' t).sub_const t₁).smul_const C)).congr_deriv
          (by rw [← hw_const t ht, one_smul, sub_self])
    set t_far := t₁ + (2 * R + 1) / ‖C‖
    have ht_far_gt : t₁ < t_far := by simp only [t_far, lt_add_iff_pos_right]; positivity
    have ht_far_mem : t_far ∈ Set.Ioi t₀ := lt_trans ht₁_mem ht_far_gt
    have hg_eq := eq_on_of_hasDerivAt_zero (convex_Ioi t₀) isOpen_Ioi hg_deriv ht_far_mem ht₁_mem
    have hx_diff : xStar t_far - xStar t₁ = (t_far - t₁) • C :=
      sub_eq_of_eq_add' (eq_add_of_sub_eq (by simpa using hg_eq))
    have hnorm_diff_le : ‖xStar t_far - xStar t₁‖ ≤ 2 * R := by
      calc ‖xStar t_far - xStar t₁‖
          = ‖(X₀ i₀ + xStar t_far) - (X₀ i₀ + xStar t₁)‖ := by congr 1; abel
        _ ≤ ‖X₀ i₀ + xStar t_far‖ + ‖X₀ i₀ + xStar t₁‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hx_bound t_far ht_far_mem.le i₀) (hx_bound t₁ ht₁_mem.le i₀)
        _ = 2 * R := by ring
    have hnorm_diff_eq : ‖xStar t_far - xStar t₁‖ = 2 * R + 1 := by
      rw [hx_diff, norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht_far_gt).le,
        show t_far - t₁ = (2 * R + 1) / ‖C‖ by simp [t_far], div_mul_cancel₀ _ hC_pos.ne']
    linarith
  obtain ⟨a, b, ha, hab, hout⟩ := hex_i
  refine ⟨a, b, ha, hab, hout, fun c d' hac hcd' hd'b ⟨d₀, hd₀⟩ ↦ ?_⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have htm_mem : (c + d') / 2 ∈ Set.Ioo c d' := ⟨by linarith, by linarith⟩
  refine not_const_xStar_on_Ioo hw (lt_of_lt_of_le ha hac).le hcd'
    (v := xStar ((c + d') / 2)) fun t ht ↦ ?_
  have ht_ab : t ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hd'b⟩
  have htm_ab : (c + d') / 2 ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt hac htm_mem.1, lt_of_lt_of_le htm_mem.2 hd'b⟩
  exact add_left_cancel (posAlignmentForce_injOn_exterior P hα (hout t ht_ab i₀) (hout _ htm_ab i₀)
    (by rw [posAlignmentForce_eq_wobblerShift_add hw (lt_trans ha ht_ab.1).le i₀,
      posAlignmentForce_eq_wobblerShift_add hw (lt_trans ha htm_ab.1).le i₀,
      hd₀ t ht, hd₀ _ htm_mem]))

/-! ### 3. Nonlinear wobbler-elimination condition and Lemma 2 -/

/-- Hypotheses of Lemma 2 and Theorem 2: `h` is twice differentiable on `(r₀, ∞)` (`r₀ ≥ 0`),
and `h(s)`,
`s h'(s)`, and `s (h'(s))^2 / (2 h'(s) + (s h'(s))')` are strictly increasing on `(r₀, ∞)`. -/
def HasWobblerEliminationCond (h : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  0 ≤ r₀ ∧ DifferentiableOn ℝ h (Set.Ioi r₀) ∧ DifferentiableOn ℝ (deriv h) (Set.Ioi r₀) ∧
  StrictMonoOn h (Set.Ioi r₀) ∧ StrictMonoOn (fun s ↦ s * deriv h s) (Set.Ioi r₀) ∧
  StrictMonoOn
    (fun s ↦ s * (deriv h s) ^ 2 / (2 * deriv h s + deriv (fun u ↦ u * deriv h u) s))
    (Set.Ioi r₀)

@[simp]
lemma hasWobblerEliminationCond_iff (h : ℝ → ℝ) (r₀ : ℝ) :
    HasWobblerEliminationCond h r₀ ↔
      0 ≤ r₀ ∧ DifferentiableOn ℝ h (Set.Ioi r₀) ∧ DifferentiableOn ℝ (deriv h) (Set.Ioi r₀) ∧
      StrictMonoOn h (Set.Ioi r₀) ∧ StrictMonoOn (fun s ↦ s * deriv h s) (Set.Ioi r₀) ∧
      StrictMonoOn
        (fun s ↦ s * (deriv h s) ^ 2 / (2 * deriv h s + deriv (fun u ↦ u * deriv h u) s))
        (Set.Ioi r₀) := by rfl

private lemma deriv_nonneg_of_strictMonoOn_Ioi {φ : ℝ → ℝ} {r₀ s : ℝ}
    (hmono : StrictMonoOn φ (Set.Ioi r₀)) (hs : r₀ < s) (hdiff : DifferentiableAt ℝ φ s) :
    0 ≤ deriv φ s := by
  have hsl : Tendsto (slope φ s) (𝓝[>] s) (𝓝 (deriv φ s)) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
      (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi s))
    rwa [show Set.Ioi s \ {s} = Set.Ioi s by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_gt] at h1
  refine ge_of_tendsto hsl ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
  rw [slope_def_field]
  exact div_nonneg (sub_pos.mpr (hmono hs (lt_trans hs ht) ht)).le (sub_pos.mpr ht).le

/-- Positivity of `h'(s)` and `2 h'(s) + (s h'(s))'` on `(r₀, ∞)` under
`HasWobblerEliminationCond`. -/
theorem deriv_pos_of_hasWobblerEliminationCond {h : ℝ → ℝ} {r₀ : ℝ}
    (hh : HasWobblerEliminationCond h r₀) {s : ℝ} (hs : r₀ < s) :
    0 < deriv h s ∧ 0 < 2 * deriv h s + deriv (fun u ↦ u * deriv h u) s := by
  have ⟨hr₀, hh_diff, hh'_diff, hh_mono, hsh'_mono, _⟩ := hh
  set s₁ := (r₀ + s) / 2
  have hs₁_gt : r₀ < s₁ := by dsimp [s₁]; linarith
  have hs₁_lt : s₁ < s := by dsimp [s₁]; linarith
  have hh'_s₁_nonneg : 0 ≤ deriv h s₁ := deriv_nonneg_of_strictMonoOn_Ioi hh_mono hs₁_gt
    (hh_diff.differentiableAt (isOpen_Ioi.mem_nhds hs₁_gt))
  have hsh'_pos : 0 < s * deriv h s := lt_of_le_of_lt
    (mul_nonneg (lt_of_le_of_lt hr₀ hs₁_gt).le hh'_s₁_nonneg) (hsh'_mono hs₁_gt hs hs₁_lt)
  have hh'_pos : 0 < deriv h s := (mul_pos_iff_of_pos_left (lt_of_le_of_lt hr₀ hs)).mp hsh'_pos
  have hsh''_nonneg : 0 ≤ deriv (fun u ↦ u * deriv h u) s :=
    deriv_nonneg_of_strictMonoOn_Ioi hsh'_mono hs
      (differentiableAt_id.mul (hh'_diff.differentiableAt (isOpen_Ioi.mem_nhds hs)))
  exact ⟨hh'_pos, by linarith⟩

/-- Lemma 2: under `HasWobblerEliminationCond h r₀`, for any
`a, b ∈ ℝ`, the equation `(h(s) - a)(h(s) - a + s h'(s)) = -b^2` has at most two solutions in
`(r₀, ∞)`. -/
theorem card_le_two_of_wobbler_eq {h : ℝ → ℝ} {r₀ : ℝ} (hh : HasWobblerEliminationCond h r₀)
    (a b : ℝ) {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ∈ {s ∈ Set.Ioi r₀ | (h s - a) * (h s - a + s * deriv h s) = -(b ^ 2)})
    (hs₂ : s₂ ∈ {s ∈ Set.Ioi r₀ | (h s - a) * (h s - a + s * deriv h s) = -(b ^ 2)})
    (hs₃ : s₃ ∈ {s ∈ Set.Ioi r₀ | (h s - a) * (h s - a + s * deriv h s) = -(b ^ 2)})
    (h12 : s₁ < s₂) (h23 : s₂ < s₃) : False := by
  have ⟨_, hh_diff, hh'_diff, hh_mono, _, hQ_mono⟩ := hh
  let F : ℝ → ℝ := fun s ↦ (h s - a) * (h s - a + s * deriv h s)
  let D : ℝ → ℝ := fun s ↦ 2 * deriv h s + deriv (fun u ↦ u * deriv h u) s
  let F' : ℝ → ℝ := fun s ↦ D s * (h s - a) + s * (deriv h s) ^ 2
  have hF_deriv : ∀ s > r₀, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hd1 := (hh_diff.differentiableAt (isOpen_Ioi.mem_nhds hs)).hasDerivAt.sub_const a
    have hd_sh' : HasDerivAt (fun u ↦ u * deriv h u) (deriv (fun u ↦ u * deriv h u) s) s :=
      (differentiableAt_fun_id.mul
        (hh'_diff.differentiableAt (isOpen_Ioi.mem_nhds hs))).hasDerivAt
    have hmul := hd1.fun_mul (hd1.fun_add hd_sh')
    exact hmul.congr_deriv (by simp only [F', D]; ring)
  obtain ⟨c₁, hc₁_mem, hc₁_zero⟩ := exists_hasDerivAt_eq_zero h12
    (fun s hs ↦ (hF_deriv s (lt_of_lt_of_le hs₁.1 hs.1)).continuousAt.continuousWithinAt)
    (hs₁.2.trans hs₂.2.symm) (fun s hs ↦ hF_deriv s (lt_trans hs₁.1 hs.1))
  obtain ⟨c₂, hc₂_mem, hc₂_zero⟩ := exists_hasDerivAt_eq_zero h23
    (fun s hs ↦ (hF_deriv s (lt_of_lt_of_le hs₂.1 hs.1)).continuousAt.continuousWithinAt)
    (hs₂.2.trans hs₃.2.symm) (fun s hs ↦ hF_deriv s (lt_trans hs₂.1 hs.1))
  have hc₁_gt : r₀ < c₁ := lt_trans hs₁.1 hc₁_mem.1
  have hc₂_gt : r₀ < c₂ := lt_trans hs₂.1 hc₂_mem.1
  have hc_lt : c₁ < c₂ := lt_trans hc₁_mem.2 hc₂_mem.1
  have hcrit_eq : ∀ c > r₀, F' c = 0 → h c + c * (deriv h c) ^ 2 / D c = a := fun c hc hzero ↦ by
    have hD_pos : 0 < D c := (deriv_pos_of_hasWobblerEliminationCond hh hc).2
    have hmul : D c * (h c + c * (deriv h c) ^ 2 / D c - a) = 0 := by
      rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, mul_add, mul_div_cancel₀ _ hD_pos.ne']
      exact hzero
    linarith [(mul_eq_zero.mp hmul).resolve_left hD_pos.ne']
  linarith [hcrit_eq c₁ hc₁_gt hc₁_zero, hcrit_eq c₂ hc₂_gt hc₂_zero,
    add_lt_add (hh_mono hc₁_gt hc₂_gt hc_lt) (hQ_mono hc₁_gt hc₂_gt hc_lt)]

private lemma exists_ne_eq_of_maps_to_wobbler_sols {N : ℕ} (hN : 2 < N) {h : ℝ → ℝ} {r₀ : ℝ}
    (hh : HasWobblerEliminationCond h r₀) (a b : ℝ) (f : Fin N → ℝ)
    (hf : ∀ i : Fin N,
      f i ∈ {s ∈ Set.Ioi r₀ | (h s - a) * (h s - a + s * deriv h s) = -(b ^ 2)}) :
    ∃ i j : Fin N, i ≠ j ∧ f i = f j := by
  let j₀ : Fin N := ⟨0, by omega⟩
  let j₁ : Fin N := ⟨1, by omega⟩
  let j₂ : Fin N := ⟨2, by omega⟩
  have h01 : j₀ ≠ j₁ := Fin.ne_of_val_ne (by norm_num)
  have h02 : j₀ ≠ j₂ := Fin.ne_of_val_ne (by norm_num)
  have h12 : j₁ ≠ j₂ := Fin.ne_of_val_ne (by norm_num)
  rcases lt_trichotomy (f j₀) (f j₁) with hlt01 | heq01 | hgt01
  · rcases lt_trichotomy (f j₁) (f j₂) with hlt12 | heq12 | hgt12
    · exact False.elim (card_le_two_of_wobbler_eq hh a b (hf j₀) (hf j₁) (hf j₂) hlt01 hlt12)
    · exact ⟨j₁, j₂, h12, heq12⟩
    · rcases lt_trichotomy (f j₀) (f j₂) with hlt02 | heq02 | hgt02
      · exact False.elim (card_le_two_of_wobbler_eq hh a b (hf j₀) (hf j₂) (hf j₁) hlt02 hgt12)
      · exact ⟨j₀, j₂, h02, heq02⟩
      · exact False.elim (card_le_two_of_wobbler_eq hh a b (hf j₂) (hf j₀) (hf j₁) hgt02 hlt01)
  · exact ⟨j₀, j₁, h01, heq01⟩
  · rcases lt_trichotomy (f j₀) (f j₂) with hlt02 | heq02 | hgt02
    · exact False.elim (card_le_two_of_wobbler_eq hh a b (hf j₁) (hf j₀) (hf j₂) hgt01 hlt02)
    · exact ⟨j₀, j₂, h02, heq02⟩
    · rcases lt_trichotomy (f j₁) (f j₂) with hlt12 | heq12 | hgt12
      · exact False.elim (card_le_two_of_wobbler_eq hh a b (hf j₁) (hf j₂) (hf j₀) hlt12 hgt02)
      · exact ⟨j₁, j₂, h12, heq12⟩
      · exact False.elim (card_le_two_of_wobbler_eq hh a b (hf j₂) (hf j₁) (hf j₀) hgt12 hgt01)

/-! ### 4. Theorem 2: Non-existence of wobblers -/

private lemma hasDerivAt_inner_self {d : ℕ} {y : ℝ → AgentVec d} {v : AgentVec d} {t : ℝ}
    (hy : HasDerivAt y v t) : HasDerivAt (fun τ ↦ inner ℝ (y τ) (y τ)) (2 * inner ℝ (y t) v) t := by
  have h1 := hy.inner ℝ hy
  rwa [show inner ℝ (y t) v + inner ℝ v (y t) = 2 * inner ℝ (y t) v by
    rw [real_inner_comm (y t) v]; ring] at h1

private lemma hasDerivAt_posAlignmentForce_comp {d : ℕ} (P : FlockingParams)
    (hh_diff : DifferentiableOn ℝ (hGen P) (Set.Ioi P.r0)) {y : ℝ → AgentVec d} {v : AgentVec d}
    {t : ℝ} (hy : HasDerivAt y v t) (hy_gt : P.r0 < ‖y t‖) :
    HasDerivAt (fun τ ↦ posAlignmentForce P (y τ))
      (-((deriv (hGen P) ‖y t‖ / ‖y t‖) * inner ℝ (y t) v) • y t - hGen P ‖y t‖ • v) t := by
  have hy_pos : 0 < ‖y t‖ := lt_of_le_of_lt P.hr0 hy_gt
  have hsq_ne : inner ℝ (y t) (y t) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hy_pos.ne'
  have hnorm_d : HasDerivAt (fun τ ↦ ‖y τ‖) (inner ℝ (y t) v / ‖y t‖) t := by
    have hsqrt := (Real.hasDerivAt_sqrt hsq_ne).comp t (hasDerivAt_inner_self hy)
    rw [Function.comp_def, show (fun τ ↦ Real.sqrt (inner ℝ (y τ) (y τ))) = fun τ ↦ ‖y τ‖ by
      ext τ; exact (norm_eq_sqrt_real_inner (y τ)).symm,
      show 1 / (2 * Real.sqrt (inner ℝ (y t) (y t))) * (2 * inner ℝ (y t) v) =
        inner ℝ (y t) v / ‖y t‖ by
        rw [← norm_eq_sqrt_real_inner (y t)]; field_simp [hy_pos.ne']] at hsqrt
    exact hsqrt
  have hsmul :=
    (((hh_diff.differentiableAt (isOpen_Ioi.mem_nhds hy_gt)).hasDerivAt.comp
      t hnorm_d).neg).fun_smul hy
  rw [show (fun i ↦ (-hGen P ∘ fun τ ↦ ‖y τ‖) i • y i) = fun τ ↦ posAlignmentForce P (y τ) by
    ext τ; simp [posAlignmentForce_def]] at hsmul
  exact hsmul.congr_deriv (by
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [show -(deriv (hGen P) ‖y t‖ * (inner ℝ (y t) v / ‖y t‖)) =
      -((deriv (hGen P) ‖y t‖ / ‖y t‖) * inner ℝ (y t) v) by ring,
      neg_smul, neg_smul, sub_eq_add_neg, add_comm])

private lemma exists_Ioo_subset_of_finite_closed_cover {ι : Type*} (F : Finset ι) (C : ι → Set ℝ)
    (hclosed : ∀ k ∈ F, IsClosed (C k)) {a b : ℝ} (hab : a < b)
    (hcov : Set.Ioo a b ⊆ ⋃ k ∈ F, C k) :
    ∃ k ∈ F, ∃ c d' : ℝ, a ≤ c ∧ c < d' ∧ d' ≤ b ∧ Set.Ioo c d' ⊆ C k := by
  classical
  induction F using Finset.induction_on generalizing a b with
  | empty =>
    have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    exact False.elim (by simpa using hcov hm)
  | @insert k₀ F' _ ih =>
    by_cases hsub : Set.Ioo a b ⊆ C k₀
    · exact ⟨k₀, Finset.mem_insert_self _ _, a, b, le_rfl, hab, le_rfl, hsub⟩
    · obtain ⟨x, hx_mem, hx_out⟩ := Set.not_subset.mp hsub
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
        (isOpen_Ioo.inter (hclosed k₀ (Finset.mem_insert_self _ _)).isOpen_compl) x ⟨hx_mem, hx_out⟩
      obtain ⟨haa', ha'b', hb'b, hball⟩ := shrink_Ioo_ball hx_mem hδ_pos
      obtain ⟨k, hk_mem, c, d', ha'c, hcd', hd'b', hck⟩ :=
        ih (fun k hk ↦ hclosed k (Finset.mem_insert_of_mem hk)) ha'b' fun t ht ↦ by
          obtain ⟨ht_ab, ht_nk₀⟩ := hδ_sub (hball t ht)
          have hun := hcov ht_ab; rw [Finset.set_biUnion_insert] at hun
          exact hun.resolve_left ht_nk₀
      exact ⟨k, Finset.mem_insert_of_mem hk_mem, c, d',
        le_trans haa' ha'c, hcd', le_trans hd'b' hb'b, hck⟩

private lemma eq_zero_or_eq_val_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hc : c ≠ 0)
    (hf_cont : ContinuousOn f (Set.Ioo a b)) (hvals : ∀ t ∈ Set.Ioo a b, f t = 0 ∨ f t = c) :
    (∀ t ∈ Set.Ioo a b, f t = 0) ∨ (∀ t ∈ Set.Ioo a b, f t = c) := by
  by_contra hboth; push Not at hboth
  obtain ⟨⟨t₁, ht₁, hne1⟩, ⟨t₂, ht₂, hne2⟩⟩ := hboth
  have hv1 : f t₁ = c := (hvals t₁ ht₁).resolve_left hne1
  have hv2 : f t₂ = 0 := (hvals t₂ ht₂).resolve_right hne2
  have hmid_ne0 : c / 2 ≠ 0 := div_ne_zero hc two_ne_zero
  have hmid_nec : c / 2 ≠ c := fun h ↦ hc (by linarith)
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · obtain ⟨t₃, ht₃, hft₃⟩ := isPreconnected_Ioo.intermediate_value ht₁ ht₂ hf_cont
      (by rw [hv1, hv2]; constructor <;> linarith : c / 2 ∈ Set.Icc (f t₁) (f t₂))
    exact (hvals t₃ ht₃).elim (fun h0 ↦ hmid_ne0 (hft₃.symm.trans h0))
      (fun hc' ↦ hmid_nec (hft₃.symm.trans hc'))
  · obtain ⟨t₃, ht₃, hft₃⟩ := isPreconnected_Ioo.intermediate_value ht₂ ht₁ hf_cont
      (by rw [hv2, hv1]; constructor <;> linarith : c / 2 ∈ Set.Icc (f t₂) (f t₁))
    exact (hvals t₃ ht₃).elim (fun h0 ↦ hmid_ne0 (hft₃.symm.trans h0))
      (fun hc' ↦ hmid_nec (hft₃.symm.trans hc'))

/-- Theorem 2: in dimension `d ≤ 3` with `N > 2` agents, if the
generating function `hGen P` satisfies the nonlinear wobbler-elimination hypotheses of Lemma 2 on
`(r₀, ∞)`, then wobblers do not exist. -/
theorem not_exists_isWobbler {N d : ℕ} (hd : d ≤ 3) (hN : 2 < N) (P : FlockingParams)
    (hh : HasWobblerEliminationCond (hGen P) P.r0) {t₀ : ℝ} {X₀ : AgentConfig N d}
    {xStar wStar : ℝ → AgentVec d} : ¬ IsWobbler P t₀ X₀ xStar wStar := by
  intro hw
  have hα : 0 < P.α := by
    rcases eq_or_lt_of_le P.hα with hα0 | hα_pos
    · exfalso
      have hs1 : P.r0 < P.r0 + 1 := by linarith
      have hs2 : P.r0 < P.r0 + 2 := by linarith
      have hlt := hh.2.2.2.1 hs1 hs2 (by linarith)
      rw [hGen_of_gt P hs1, hGen_of_gt P hs2, ← hα0, zero_mul, zero_mul] at hlt
      exact lt_irrefl 0 hlt
    · exact hα_pos
  obtain ⟨a, b, ha, hab, hout, hnonconst⟩ :=
    exists_open_interval_outside_ball_of_isWobbler P (by omega) hα hw
  have ⟨_, _, hx_deriv, hw_deriv, _, hX_inj, _, _⟩ := hw
  have ⟨_, hh_diff, hh'_diff, hh_mono, hsh'_mono, _⟩ := hh
  let i₀ : Fin N := ⟨0, by omega⟩
  let D_i : Fin N → ℝ → AgentVec d := fun i t ↦
    -((deriv (hGen P) ‖X₀ i + xStar t‖ / ‖X₀ i + xStar t‖) *
        inner ℝ (X₀ i + xStar t) (wStar t)) • (X₀ i + xStar t) -
      hGen P ‖X₀ i + xStar t‖ • wStar t
  have hd_deriv_i : ∀ t ∈ Set.Ioo a b, ∀ i : Fin N,
      HasDerivAt (wobblerShift P X₀ xStar) (D_i i t) t := fun t ht i ↦ by
    have hu_d := hasDerivAt_posAlignmentForce_comp P hh_diff
      ((hx_deriv t (lt_trans ha ht.1).le).const_add (X₀ i)) (hout t ht i)
    refine (hu_d.sub_const (posAlignmentForce P (X₀ i))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact wobblerShift_eq_sub hw (lt_trans ha hτ.1).le i
  let dDeriv : ℝ → AgentVec d := D_i i₀
  have hdDeriv_eq : ∀ t ∈ Set.Ioo a b, ∀ i : Fin N, dDeriv t = D_i i t := fun t ht i ↦
    (hd_deriv_i t ht i₀).unique (hd_deriv_i t ht i)
  have hx_cont_ab : ContinuousOn xStar (Set.Ioo a b) := fun t ht ↦
    (hx_deriv t (lt_trans ha ht.1).le).continuousAt.continuousWithinAt
  have hw_cont_ab : ContinuousOn wStar (Set.Ioo a b) := fun t ht ↦
    (hw_deriv t (lt_trans ha ht.1).le i₀).continuousAt.continuousWithinAt
  have hdDeriv_cont : ContinuousOn dDeriv (Set.Ioo a b) := fun t ht ↦ by
    have hy_cont : ContinuousAt (fun τ ↦ X₀ i₀ + xStar τ) t :=
      continuousAt_const.add (hx_deriv t (lt_trans ha ht.1).le).continuousAt
    have hw_cont : ContinuousAt wStar t := (hw_deriv t (lt_trans ha ht.1).le i₀).continuousAt
    have hnorm_cont : ContinuousAt (fun τ ↦ ‖X₀ i₀ + xStar τ‖) t :=
      ContinuousAt.comp (g := norm) continuous_norm.continuousAt hy_cont
    have hy_gt : P.r0 < ‖X₀ i₀ + xStar t‖ := hout t ht i₀
    have hh_cont : ContinuousAt (fun τ ↦ hGen P ‖X₀ i₀ + xStar τ‖) t :=
      ContinuousAt.comp (g := hGen P)
        (hh_diff.differentiableAt (isOpen_Ioi.mem_nhds hy_gt)).continuousAt hnorm_cont
    have hh'_cont : ContinuousAt (fun τ ↦ deriv (hGen P) ‖X₀ i₀ + xStar τ‖) t :=
      ContinuousAt.comp (g := deriv (hGen P))
        (hh'_diff.differentiableAt (isOpen_Ioi.mem_nhds hy_gt)).continuousAt hnorm_cont
    have hdiv_cont := (hh'_cont.div hnorm_cont (lt_of_le_of_lt P.hr0 hy_gt).ne').mul
      (hy_cont.inner hw_cont)
    have htot := ((hdiv_cont.smul hy_cont).neg).sub (hh_cont.smul hw_cont)
    exact (htot.congr (Filter.Eventually.of_forall fun τ ↦ by
      simp [dDeriv, D_i, neg_smul]; abel)).continuousWithinAt
  have hex_nz : ∃ t₁ ∈ Set.Ioo a b, dDeriv t₁ ≠ 0 := by
    by_contra hall_zero; push Not at hall_zero
    have htm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    exact hnonconst a b le_rfl hab le_rfl ⟨wobblerShift P X₀ xStar ((a + b) / 2), fun t ht ↦
      eq_on_of_hasDerivAt_zero (convex_Ioo a b) isOpen_Ioo
        (fun τ hτ ↦ by rw [← hall_zero τ hτ]; exact hd_deriv_i τ hτ i₀) ht htm⟩
  obtain ⟨t₁, ht₁_ab, ht₁_nz⟩ := hex_nz
  obtain ⟨δJ, hδJ_pos, hδJ_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_Ioo_ne_zero hdDeriv_cont) t₁ ⟨ht₁_ab, ht₁_nz⟩
  obtain ⟨haa₁, ha₁b₁, hb₁b, hballJ⟩ := shrink_Ioo_ball ht₁_ab hδJ_pos
  set a₁ := max a (t₁ - δJ / 2)
  set b₁ := min b (t₁ + δJ / 2)
  have hJ_sub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a b := fun t ht ↦
    ⟨lt_of_le_of_lt haa₁ ht.1, lt_of_lt_of_le ht.2 hb₁b⟩
  have hdDeriv_nz : ∀ t ∈ Set.Ioo a₁ b₁, dDeriv t ≠ 0 := fun t ht ↦ (hδJ_sub (hballJ t ht)).2
  have hw_nz : ∀ t ∈ Set.Ioo a₁ b₁, wStar t ≠ 0 := fun t ht hw0 ↦
    hdDeriv_nz t ht (by simp [dDeriv, D_i, hw0])
  let αCoeff : ℝ → ℝ := fun t ↦ inner ℝ (-dDeriv t) (wStar t) / ‖wStar t‖ ^ 2
  let uPerp : ℝ → AgentVec d := fun t ↦ -dDeriv t - αCoeff t • wStar t
  have huPerp_orth : ∀ t ∈ Set.Ioo a₁ b₁, inner ℝ (uPerp t) (wStar t) = 0 := fun t ht ↦ by
    have hwnz : ‖wStar t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw_nz t ht))
    simp only [uPerp, αCoeff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hwnz, sub_self]
  have hα_cont : ContinuousOn αCoeff (Set.Ioo a₁ b₁) :=
    (((hdDeriv_cont.mono hJ_sub).neg).inner (hw_cont_ab.mono hJ_sub)).div
      ((continuous_norm.comp_continuousOn (hw_cont_ab.mono hJ_sub)).pow 2)
      fun t ht ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw_nz t ht))
  have huPerp_cont : ContinuousOn uPerp (Set.Ioo a₁ b₁) :=
    (hdDeriv_cont.mono hJ_sub).neg.sub (hα_cont.smul (hw_cont_ab.mono hJ_sub))
  have hp_eq : ∀ t ∈ Set.Ioo a₁ b₁, ∀ i : Fin N,
      ((deriv (hGen P) ‖X₀ i + xStar t‖ / ‖X₀ i + xStar t‖) *
        inner ℝ (X₀ i + xStar t) (wStar t)) • (X₀ i + xStar t) =
        -dDeriv t - hGen P ‖X₀ i + xStar t‖ • wStar t := fun t ht i ↦ by
    rw [hdDeriv_eq t (hJ_sub ht) i]; simp only [D_i, neg_smul]; abel
  have hquad_eq : ∀ t ∈ Set.Ioo a₁ b₁, ∀ i : Fin N,
      (hGen P ‖X₀ i + xStar t‖ - αCoeff t) *
        (hGen P ‖X₀ i + xStar t‖ - αCoeff t +
          ‖X₀ i + xStar t‖ * deriv (hGen P) ‖X₀ i + xStar t‖) =
        -((‖uPerp t‖ / ‖wStar t‖) ^ 2) := fun t ht i ↦ by
    set s := ‖X₀ i + xStar t‖; set y := X₀ i + xStar t; set v := wStar t
    set p := -dDeriv t - hGen P s • v
    have hs_pos : 0 < s := lt_of_le_of_lt P.hr0 (hout t (hJ_sub ht) i)
    have hv2_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw_nz t ht))
    have hp_decomp : p = (αCoeff t - hGen P s) • v + uPerp t := by
      simp only [p, uPerp]; rw [sub_smul]; abel
    have hc_eq : ((deriv (hGen P) s / s) * inner ℝ y v) • y = p := hp_eq t ht i
    have hp_norm_sq : ‖p‖ ^ 2 = (deriv (hGen P) s) ^ 2 * (inner ℝ y v) ^ 2 := by
      rw [← hc_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      change ((deriv (hGen P) s / s) * inner ℝ y v) ^ 2 * s ^ 2 = _; field_simp [hs_pos.ne']
    have hp_inner_v : s * deriv (hGen P) s * inner ℝ p v =
        (deriv (hGen P) s) ^ 2 * (inner ℝ y v) ^ 2 := by
      rw [← hc_eq, inner_smul_left, RCLike.conj_to_real]; field_simp [hs_pos.ne']
    have horth : inner ℝ ((αCoeff t - hGen P s) • v) (uPerp t) = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (uPerp t) v,
        huPerp_orth t ht, mul_zero]
    have hpyth : ‖p‖ ^ 2 = (hGen P s - αCoeff t) ^ 2 * ‖v‖ ^ 2 + ‖uPerp t‖ ^ 2 := by
      rw [hp_decomp, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring
    have hipv : inner ℝ p v = -(hGen P s - αCoeff t) * ‖v‖ ^ 2 := by
      rw [hp_decomp, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, huPerp_orth t ht, add_zero]; ring
    have hcomb : (hGen P s - αCoeff t) ^ 2 * ‖v‖ ^ 2 + ‖uPerp t‖ ^ 2 =
        s * deriv (hGen P) s * (-(hGen P s - αCoeff t) * ‖v‖ ^ 2) := by
      rw [← hpyth, ← hipv, hp_norm_sq, hp_inner_v]
    have hdiv : ((hGen P s - αCoeff t) * (hGen P s - αCoeff t + s * deriv (hGen P) s) +
        (‖uPerp t‖ / ‖v‖) ^ 2) * ‖v‖ ^ 2 = 0 := by
      rw [div_pow, add_mul, div_mul_cancel₀ _ hv2_ne]; linarith
    linarith [(mul_eq_zero.mp hdiv).resolve_right hv2_ne]
  have hcollinear : ∀ t ∈ Set.Ioo a₁ b₁, ∀ i : Fin N,
      -dDeriv t - hGen P ‖X₀ i + xStar t‖ • wStar t ≠ 0 →
      X₀ i + xStar t =
          (‖X₀ i + xStar t‖ / ‖-dDeriv t - hGen P ‖X₀ i + xStar t‖ • wStar t‖) •
            (-dDeriv t - hGen P ‖X₀ i + xStar t‖ • wStar t) ∨
        X₀ i + xStar t =
          -((‖X₀ i + xStar t‖ / ‖-dDeriv t - hGen P ‖X₀ i + xStar t‖ • wStar t‖) •
            (-dDeriv t - hGen P ‖X₀ i + xStar t‖ • wStar t)) := by
    intro t ht i hp_nz
    set s := ‖X₀ i + xStar t‖
    set p := -dDeriv t - hGen P s • wStar t
    have hs_ne : s ≠ 0 := (lt_of_le_of_lt P.hr0 (hout t (hJ_sub ht) i)).ne'
    set c := (deriv (hGen P) s / s) * inner ℝ (X₀ i + xStar t) (wStar t)
    have hc_eq : c • (X₀ i + xStar t) = p := hp_eq t ht i
    have hc_nz : c ≠ 0 := fun hc0 ↦ hp_nz (by rw [← hc_eq, hc0, zero_smul])
    have hp_norm : ‖p‖ = |c| * s := by rw [← hc_eq, norm_smul, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hc_nz with hc_neg | hc_pos
    · right; rw [hp_norm, abs_of_neg hc_neg, ← hc_eq, smul_smul, ← neg_smul,
        show -(s / (-c * s) * c) = 1 by field_simp [hc_nz, hs_ne], one_smul]
    · left; rw [hp_norm, abs_of_pos hc_pos, ← hc_eq, smul_smul,
        show s / (c * s) * c = 1 by field_simp [hc_nz, hs_ne], one_smul]
  by_cases hex_perp : ∃ t₂ ∈ Set.Ioo a₁ b₁, uPerp t₂ ≠ 0
  · obtain ⟨t₂, ht₂_J, ht₂_nz⟩ := hex_perp
    obtain ⟨δP, hδP_pos, hδP_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_Ioo_ne_zero huPerp_cont) t₂ ⟨ht₂_J, ht₂_nz⟩
    obtain ⟨ha₁a₂, ha₂b₂, hb₂b₁, hballP⟩ := shrink_Ioo_ball ht₂_J hδP_pos
    set a₂ := max a₁ (t₂ - δP / 2); set b₂ := min b₁ (t₂ + δP / 2)
    have hJ'_sub : Set.Ioo a₂ b₂ ⊆ Set.Ioo a₁ b₁ := fun t ht ↦
      ⟨lt_of_le_of_lt ha₁a₂ ht.1, lt_of_lt_of_le ht.2 hb₂b₁⟩
    have huPerp_nz : ∀ t ∈ Set.Ioo a₂ b₂, uPerp t ≠ 0 := fun t ht ↦ (hδP_sub (hballP t ht)).2
    let hcont_ext := continuous_wobblerExt hx_deriv
    classical
    let pairs : Finset (Fin N × Fin N) :=
      (Finset.univ ×ˢ Finset.univ).filter fun q ↦ q.1 ≠ q.2
    let Cpair : Fin N × Fin N → Set ℝ := fun q ↦
      {t : ℝ | (X₀ q.1 + xStar (max t t₀)) + (X₀ q.2 + xStar (max t t₀)) = 0}
    have hC_closed : ∀ q ∈ pairs, IsClosed (Cpair q) := fun q _ ↦
      isClosed_eq ((continuous_const.add hcont_ext).add (continuous_const.add hcont_ext))
        continuous_const
    have hcov : Set.Ioo a₂ b₂ ⊆ ⋃ q ∈ pairs, Cpair q := fun t ht ↦ by
      have ht_J : t ∈ Set.Ioo a₁ b₁ := hJ'_sub ht
      have ht_ab : t ∈ Set.Ioo a b := hJ_sub ht_J
      obtain ⟨i, j, hij_ne, hs_eq⟩ := exists_ne_eq_of_maps_to_wobbler_sols hN hh (αCoeff t)
        (‖uPerp t‖ / ‖wStar t‖) (fun k ↦ ‖X₀ k + xStar t‖)
        (fun k ↦ ⟨hout t ht_ab k, hquad_eq t ht_J k⟩)
      set s := ‖X₀ i + xStar t‖; set p := -dDeriv t - hGen P s • wStar t
      have hp_nz : p ≠ 0 := fun hp0 ↦ by
        have hp_decomp : p = (αCoeff t - hGen P s) • wStar t + uPerp t := by
          simp only [p, uPerp]; rw [sub_smul]; abel
        have hiu : inner ℝ p (uPerp t) = ‖uPerp t‖ ^ 2 := by
          rw [hp_decomp, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_comm (uPerp t) (wStar t), huPerp_orth t ht_J, mul_zero, zero_add,
            real_inner_self_eq_norm_sq]
        rw [hp0, inner_zero_left] at hiu
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (huPerp_nz t ht)) hiu.symm
      have hyi := hcollinear t ht_J i hp_nz
      have hyj : X₀ j + xStar t = (s / ‖p‖) • p ∨ X₀ j + xStar t = -((s / ‖p‖) • p) := by
        have hcol_j := hcollinear t ht_J j; rw [← hs_eq] at hcol_j
        exact hcol_j hp_nz
      have hy_ne : X₀ i + xStar t ≠ X₀ j + xStar t := fun heq ↦
        hij_ne (hX_inj (add_right_cancel heq))
      have hsum0 : (X₀ i + xStar t) + (X₀ j + xStar t) = 0 := by
        rcases hyi with hi | hi <;> rcases hyj with hj | hj
        · exact False.elim (hy_ne (hi.trans hj.symm))
        · rw [hi, hj, add_neg_cancel]
        · rw [hi, hj, neg_add_cancel]
        · exact False.elim (hy_ne (hi.trans hj.symm))
      exact Set.mem_biUnion (x := (i, j)) (by simp [pairs, hij_ne])
        (by simpa [Cpair, max_eq_left (lt_trans ha ht_ab.1).le] using hsum0)
    obtain ⟨q, _, c, d', ha₂c, hcd', _, hsub_q⟩ :=
      exists_Ioo_subset_of_finite_closed_cover pairs Cpair hC_closed ha₂b₂ hcov
    have hc_gt_t₀ : t₀ < c := lt_of_lt_of_le ha (le_trans haa₁ (le_trans ha₁a₂ ha₂c))
    refine not_const_xStar_on_Ioo hw hc_gt_t₀.le hcd'
      (v := -(1 / 2 : ℝ) • (X₀ q.1 + X₀ q.2)) fun t ht ↦ ?_
    have hq0 : (X₀ q.1 + xStar t) + (X₀ q.2 + xStar t) = 0 := by
      simpa [Cpair, max_eq_left (lt_trans hc_gt_t₀ ht.1).le] using hsub_q ht
    have htwo : (2 : ℝ) • xStar t = -(X₀ q.1 + X₀ q.2) := by
      rw [two_smul, show xStar t + xStar t =
        ((X₀ q.1 + xStar t) + (X₀ q.2 + xStar t)) - (X₀ q.1 + X₀ q.2) by abel, hq0, zero_sub]
    calc xStar t = (1 / 2 : ℝ) • ((2 : ℝ) • xStar t) := by rw [smul_smul]; norm_num
      _ = -(1 / 2 : ℝ) • (X₀ q.1 + X₀ q.2) := by rw [htwo, smul_neg, neg_smul]
  · push Not at hex_perp
    let s_fn : Fin N → ℝ → ℝ := fun i t ↦ ‖X₀ i + xStar t‖
    have hs_cont : ∀ i : Fin N, ContinuousOn (s_fn i) (Set.Ioo a₁ b₁) := fun i ↦
      continuous_norm.comp_continuousOn (continuousOn_const.add (hx_cont_ab.mono hJ_sub))
    have hbranch : ∀ i : Fin N,
        (∀ t ∈ Set.Ioo a₁ b₁, hGen P (s_fn i t) = αCoeff t) ∨
        (∀ t ∈ Set.Ioo a₁ b₁,
          hGen P (s_fn i t) + s_fn i t * deriv (hGen P) (s_fn i t) = αCoeff t) := fun i ↦ by
      let ψ : ℝ → ℝ := fun t ↦
        (hGen P (s_fn i t) - αCoeff t) / (s_fn i t * deriv (hGen P) (s_fn i t))
      have hsh'_pos : ∀ t ∈ Set.Ioo a₁ b₁, 0 < s_fn i t * deriv (hGen P) (s_fn i t) := fun t ht ↦
        mul_pos (lt_of_le_of_lt P.hr0 (hout t (hJ_sub ht) i))
          (deriv_pos_of_hasWobblerEliminationCond hh (hout t (hJ_sub ht) i)).1
      have hψ_cont : ContinuousOn ψ (Set.Ioo a₁ b₁) := fun t ht ↦ by
        have hs_gt : P.r0 < s_fn i t := hout t (hJ_sub ht) i
        have hsc := hs_cont i t ht
        exact (((hh_diff.differentiableAt (isOpen_Ioi.mem_nhds hs_gt)).continuousAt
          |>.comp_continuousWithinAt hsc).sub (hα_cont t ht)).div
          (hsc.mul ((hh'_diff.differentiableAt (isOpen_Ioi.mem_nhds hs_gt)).continuousAt
            |>.comp_continuousWithinAt hsc)) (hsh'_pos t ht).ne'
      have hψ_vals : ∀ t ∈ Set.Ioo a₁ b₁, ψ t = 0 ∨ ψ t = -1 := fun t ht ↦ by
        have hq : (hGen P (s_fn i t) - αCoeff t) *
            (hGen P (s_fn i t) - αCoeff t + s_fn i t * deriv (hGen P) (s_fn i t)) = 0 := by
          have hq0 := hquad_eq t ht i
          change (hGen P (s_fn i t) - αCoeff t) *
            (hGen P (s_fn i t) - αCoeff t + s_fn i t * deriv (hGen P) (s_fn i t)) =
            -((‖uPerp t‖ / ‖wStar t‖) ^ 2) at hq0
          simpa only [hex_perp t ht, norm_zero, zero_div, sq, mul_zero, neg_zero] using hq0
        rcases mul_eq_zero.mp hq with h1 | h2
        · left; dsimp only [ψ]; rw [h1, zero_div]
        · right; dsimp only [ψ]
          rw [show hGen P (s_fn i t) - αCoeff t = -(s_fn i t * deriv (hGen P) (s_fn i t)) by
            linarith, neg_div, div_self (hsh'_pos t ht).ne']
      rcases eq_zero_or_eq_val_on_Ioo (by norm_num : (-1 : ℝ) ≠ 0) hψ_cont hψ_vals with h0 | hm1
      · exact Or.inl fun t ht ↦
          by linarith [(div_eq_zero_iff.mp (h0 t ht)).resolve_right (hsh'_pos t ht).ne']
      · exact Or.inr fun t ht ↦ by linarith [(div_eq_iff (hsh'_pos t ht).ne').mp (hm1 t ht)]
    have hh_plus_mono : StrictMonoOn (fun u ↦ hGen P u + u * deriv (hGen P) u) (Set.Ioi P.r0) :=
      fun u₁ hu₁ u₂ hu₂ hlt ↦ add_lt_add (hh_mono hu₁ hu₂ hlt) (hsh'_mono hu₁ hu₂ hlt)
    have htm : (a₁ + b₁) / 2 ∈ Set.Ioo a₁ b₁ := ⟨by linarith, by linarith⟩
    set tm := (a₁ + b₁) / 2
    by_cases hex_B : ∃ k : Fin N, ∀ t ∈ Set.Ioo a₁ b₁, hGen P (s_fn k t) = αCoeff t
    · obtain ⟨k₀, hk₀_B⟩ := hex_B
      have hconst_of_B : ∀ k : Fin N, (∀ t ∈ Set.Ioo a₁ b₁, hGen P (s_fn k t) = αCoeff t) →
          ∀ t ∈ Set.Ioo a₁ b₁, s_fn k t = s_fn k tm := fun k hk_B t ht ↦ by
        have hinner_zero : ∀ τ ∈ Set.Ioo a₁ b₁, inner ℝ (X₀ k + xStar τ) (wStar τ) = 0 :=
          fun τ hτ ↦ by
            have hs_gt : P.r0 < s_fn k τ := hout τ (hJ_sub hτ) k
            have hs_pos : 0 < s_fn k τ := lt_of_le_of_lt P.hr0 hs_gt
            have hp0 : -dDeriv τ - hGen P (s_fn k τ) • wStar τ = 0 := by
              rw [sub_eq_zero.mp (hex_perp τ hτ), hk_B τ hτ, sub_self]
            have hc0 := hp_eq τ hτ k
            change ((deriv (hGen P) (s_fn k τ) / s_fn k τ) *
              inner ℝ (X₀ k + xStar τ) (wStar τ)) • (X₀ k + xStar τ) = _ at hc0
            rw [hp0] at hc0
            exact (mul_eq_zero.mp ((smul_eq_zero.mp hc0).resolve_right
              (norm_pos_iff.mp hs_pos))).resolve_left
              (div_pos (deriv_pos_of_hasWobblerEliminationCond hh hs_gt).1 hs_pos).ne'
        have hsq_deriv : ∀ τ ∈ Set.Ioo a₁ b₁,
            HasDerivAt (fun r ↦ inner ℝ (X₀ k + xStar r) (X₀ k + xStar r)) 0 τ := fun τ hτ ↦ by
          have h1 := hasDerivAt_inner_self
            ((hx_deriv τ (lt_trans ha (hJ_sub hτ).1).le).const_add (X₀ k))
          rwa [hinner_zero τ hτ, mul_zero] at h1
        have hsq_eq := eq_on_of_hasDerivAt_zero (convex_Ioo a₁ b₁) isOpen_Ioo hsq_deriv ht htm
        simp only [real_inner_self_eq_norm_sq] at hsq_eq
        change (s_fn k t) ^ 2 = (s_fn k tm) ^ 2 at hsq_eq
        nlinarith [norm_nonneg (X₀ k + xStar t), norm_nonneg (X₀ k + xStar tm)]
      set R₀ := s_fn k₀ tm
      have hR₀_gt : P.r0 < R₀ := hout tm (hJ_sub htm) k₀
      have hα_const : ∀ t ∈ Set.Ioo a₁ b₁, αCoeff t = hGen P R₀ := fun t ht ↦ by
        rw [← hk₀_B t ht, hconst_of_B k₀ hk₀_B t ht]
      have hall_B : ∀ j : Fin N, ∀ t ∈ Set.Ioo a₁ b₁, s_fn j t = R₀ := fun j ↦ by
        rcases hbranch j with hj_B | hj_C
        · exact fun t ht ↦ hh_mono.injOn (hout t (hJ_sub ht) j) hR₀_gt
            ((hj_B t ht).trans (hα_const t ht))
        · exfalso
          have hsj_const : ∀ t ∈ Set.Ioo a₁ b₁, s_fn j t = s_fn j tm := fun t ht ↦
            hh_plus_mono.injOn (hout t (hJ_sub ht) j) (hout tm (hJ_sub htm) j)
              ((hj_C t ht).trans ((hα_const t ht).trans
                ((hα_const tm htm).symm.trans (hj_C tm htm).symm)))
          have hsq_const : ∀ t ∈ Set.Ioo a₁ b₁,
              inner ℝ (X₀ j + xStar t) (X₀ j + xStar t) = (s_fn j tm) ^ 2 := fun t ht ↦ by
            rw [real_inner_self_eq_norm_sq]; exact congrArg (· ^ 2) (hsj_const t ht)
          have hd1 := hasDerivAt_inner_self
            ((hx_deriv tm (lt_trans ha (hJ_sub htm).1).le).const_add (X₀ j))
          have hd0 : HasDerivAt (fun r ↦ inner ℝ (X₀ j + xStar r) (X₀ j + xStar r)) 0 tm :=
            (hasDerivAt_const tm ((s_fn j tm) ^ 2)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioo_mem_nhds htm.1 htm.2) hsq_const)
          have hinner0 : inner ℝ (X₀ j + xStar tm) (wStar tm) = 0 := by linarith [hd1.unique hd0]
          have hsj_gt : P.r0 < s_fn j tm := hout tm (hJ_sub htm) j
          have hsh'_pos : 0 < s_fn j tm * deriv (hGen P) (s_fn j tm) :=
            mul_pos (lt_of_le_of_lt P.hr0 hsj_gt)
              (deriv_pos_of_hasWobblerEliminationCond hh hsj_gt).1
          have hp_tm : -dDeriv tm - hGen P (s_fn j tm) • wStar tm =
              (s_fn j tm * deriv (hGen P) (s_fn j tm)) • wStar tm := by
            rw [sub_eq_zero.mp (hex_perp tm htm), ← hj_C tm htm, add_smul, add_sub_cancel_left]
          have hc_eq := hp_eq tm htm j
          change ((deriv (hGen P) (s_fn j tm) / s_fn j tm) *
            inner ℝ (X₀ j + xStar tm) (wStar tm)) • (X₀ j + xStar tm) = _ at hc_eq
          rw [hinner0, mul_zero, zero_smul, hp_tm] at hc_eq
          exact hw_nz tm htm ((smul_eq_zero.mp hc_eq.symm).resolve_left hsh'_pos.ne')
      let z : Fin N → AgentVec d := fun j ↦ X₀ j + xStar tm
      let Δ : ℝ → AgentVec d := fun t ↦ xStar t - xStar tm
      have hz_inj : Function.Injective z := fun i j hij ↦ hX_inj (add_right_cancel hij)
      have hz_norm : ∀ j : Fin N, ‖z j‖ = R₀ := fun j ↦ hall_B j tm htm
      have hinner_Δ : ∀ j : Fin N, ∀ t ∈ Set.Ioo a₁ b₁, 2 * inner ℝ (z j) (Δ t) = -‖Δ t‖ ^ 2 :=
        fun j t ht ↦ by
          have hn1 : ‖z j + Δ t‖ ^ 2 = R₀ ^ 2 := by
            rw [show z j + Δ t = X₀ j + xStar t by simp only [z, Δ]; abel]
            exact congrArg (· ^ 2) (hall_B j t ht)
          rw [norm_add_sq_real, hz_norm j] at hn1; linarith
      have horth_z : ∀ j₁ j₂ : Fin N, ∀ t ∈ Set.Ioo a₁ b₁, inner ℝ (z j₁ - z j₂) (Δ t) = 0 :=
        fun j₁ j₂ t ht ↦ by rw [inner_sub_left]; linarith [hinner_Δ j₁ t ht, hinner_Δ j₂ t ht]
      have hex_t₁ : ∃ τ₁ ∈ Set.Ioo a₁ b₁, Δ τ₁ ≠ 0 := by
        by_contra hall_Δ0; push Not at hall_Δ0
        exact not_const_xStar_on_Ioo hw (lt_of_lt_of_le ha haa₁).le ha₁b₁
          (v := xStar tm) fun t ht ↦ sub_eq_zero.mp (hall_Δ0 t ht)
      obtain ⟨τ₁, hτ₁_J, hv₁_nz⟩ := hex_t₁
      set v₁ := Δ τ₁
      have hex_t₂ : ∃ τ₂ ∈ Set.Ioo a₁ b₁, ∀ c : ℝ, Δ τ₂ ≠ c • v₁ := by
        by_contra hall_col; push Not at hall_col
        let μ : ℝ → ℝ := fun t ↦ inner ℝ (Δ t) v₁ / ‖v₁‖ ^ 2
        have hv₁_sq_nz : ‖v₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₁_nz)
        have hΔ_μ : ∀ t ∈ Set.Ioo a₁ b₁, Δ t = μ t • v₁ := fun t ht ↦ by
          obtain ⟨c, hc⟩ := hall_col t ht
          rw [show μ t = c by dsimp only [μ]; rw [hc, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hv₁_sq_nz], hc]
        have hμ_cont : ContinuousOn μ (Set.Ioo a₁ b₁) :=
          (((hx_cont_ab.mono hJ_sub).sub continuousOn_const).inner continuousOn_const).div_const _
        have hμ_vals : ∀ t ∈ Set.Ioo a₁ b₁, μ t = 0 ∨ μ t = 1 := fun t ht ↦ by
          have h1 := hinner_Δ i₀ t ht
          rw [hΔ_μ t ht, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
          have h2 : μ t * (2 * inner ℝ (z i₀) v₁) = -((μ t) ^ 2 * ‖v₁‖ ^ 2) := by linarith
          rw [hinner_Δ i₀ τ₁ hτ₁_J] at h2
          have h3 : (μ t * (μ t - 1)) * ‖v₁‖ ^ 2 = 0 := by ring_nf at h2 ⊢; linarith
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hv₁_sq_nz)).imp id sub_eq_zero.mp
        have hμ_tm : μ tm = 0 := by simp [μ, Δ]
        have hμ_τ₁ : μ τ₁ = 1 := by
          dsimp only [μ, v₁]; rw [real_inner_self_eq_norm_sq, div_self hv₁_sq_nz]
        rcases eq_zero_or_eq_val_on_Ioo one_ne_zero hμ_cont hμ_vals with hall0 | hall1
        · exact one_ne_zero (hμ_τ₁.symm.trans (hall0 τ₁ hτ₁_J))
        · exact zero_ne_one (hμ_tm.symm.trans (hall1 tm htm))
      obtain ⟨τ₂, hτ₂_J, hv₂_ind⟩ := hex_t₂
      set v₂ := Δ τ₂
      let e₁ := v₁; let e₂ := v₂ - (inner ℝ v₂ v₁ / ‖v₁‖ ^ 2) • v₁
      have he₁_nz : e₁ ≠ 0 := hv₁_nz
      have he₂_nz : e₂ ≠ 0 := sub_ne_zero.mpr (hv₂_ind _)
      have he₁₂_orth : inner ℝ e₁ e₂ = 0 := by
        have hv₁_sq_nz : ‖v₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₁_nz)
        simp only [e₁, e₂, inner_sub_right, inner_smul_right, real_inner_comm v₂ v₁,
          real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv₁_sq_nz, sub_self]
      let j₀ : Fin N := ⟨0, by omega⟩
      let j₁ : Fin N := ⟨1, by omega⟩
      let j₂ : Fin N := ⟨2, by omega⟩
      have hj10 : j₁ ≠ j₀ := Fin.ne_of_val_ne (by norm_num)
      have hj20 : j₂ ≠ j₀ := Fin.ne_of_val_ne (by norm_num)
      have hj21 : j₂ ≠ j₁ := Fin.ne_of_val_ne (by norm_num)
      let u₁ := z j₁ - z j₀; let u₂ := z j₂ - z j₀
      have hu₁_nz : u₁ ≠ 0 := sub_ne_zero.mpr (hz_inj.ne hj10)
      by_cases hu₂_col : ∃ c : ℝ, u₂ = c • u₁
      · obtain ⟨c, hc⟩ := hu₂_col
        have hc0 : c ≠ 0 := fun h0 ↦
          hz_inj.ne hj20 (sub_eq_zero.mp (by rw [h0, zero_smul] at hc; exact hc))
        have hc1 : c ≠ 1 := fun h1 ↦
          hz_inj.ne hj21 (sub_left_injective (by rw [h1, one_smul] at hc; exact hc))
        have hn1 : ‖z j₀ + u₁‖ ^ 2 = R₀ ^ 2 := by
          rw [show z j₀ + u₁ = z j₁ by simp [u₁], hz_norm j₁]
        have hn2 : ‖z j₀ + c • u₁‖ ^ 2 = R₀ ^ 2 := by
          rw [show z j₀ + c • u₁ = z j₂ by rw [← hc]; simp [u₂], hz_norm j₂]
        rw [norm_add_sq_real, hz_norm j₀] at hn1 hn2
        rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hn2
        have hu₁_sq_nz : ‖u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₁_nz)
        have hzu₁ : 2 * inner ℝ (z j₀) u₁ = -‖u₁‖ ^ 2 := by linarith
        have hn2' : R₀ ^ 2 + c * (2 * inner ℝ (z j₀) u₁) + c ^ 2 * ‖u₁‖ ^ 2 = R₀ ^ 2 := by linarith
        rw [hzu₁] at hn2'
        have hquad_c : (c * (c - 1)) * ‖u₁‖ ^ 2 = 0 := by ring_nf at hn2' ⊢; linarith
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hquad_c).resolve_right hu₁_sq_nz)).elim hc0
          (fun h1 ↦ hc1 (sub_eq_zero.mp h1))
      · push Not at hu₂_col
        let e₃ := u₁; let e₄ := u₂ - (inner ℝ u₂ u₁ / ‖u₁‖ ^ 2) • u₁
        have he₃_nz : e₃ ≠ 0 := hu₁_nz
        have he₄_nz : e₄ ≠ 0 := sub_ne_zero.mpr (hu₂_col _)
        have he₃₄_orth : inner ℝ e₃ e₄ = 0 := by
          have hu₁_sq_nz : ‖u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₁_nz)
          simp only [e₃, e₄, inner_sub_right, inner_smul_right, real_inner_comm u₂ u₁,
            real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu₁_sq_nz, sub_self]
        have hu_orth_e : ∀ u ∈ ({u₁, u₂} : Set (AgentVec d)),
            inner ℝ u e₁ = 0 ∧ inner ℝ u e₂ = 0 := fun u hu ↦ by
          have horth_v : inner ℝ u v₁ = 0 ∧ inner ℝ u v₂ = 0 := by
            rcases hu with rfl | rfl
            · exact ⟨horth_z j₁ j₀ τ₁ hτ₁_J, horth_z j₁ j₀ τ₂ hτ₂_J⟩
            · exact ⟨horth_z j₂ j₀ τ₁ hτ₁_J, horth_z j₂ j₀ τ₂ hτ₂_J⟩
          exact ⟨horth_v.1, by simp only [e₂, inner_sub_right, inner_smul_right, horth_v.1,
            horth_v.2, mul_zero, sub_zero]⟩
        have he₃₁ : inner ℝ e₃ e₁ = 0 := (hu_orth_e u₁ (Or.inl rfl)).1
        have he₃₂ : inner ℝ e₃ e₂ = 0 := (hu_orth_e u₁ (Or.inl rfl)).2
        have he₄₁ : inner ℝ e₄ e₁ = 0 := by
          dsimp only [e₄]
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            (hu_orth_e u₂ (Or.inr rfl)).1, (hu_orth_e u₁ (Or.inl rfl)).1, mul_zero, sub_zero]
        have he₄₂ : inner ℝ e₄ e₂ = 0 := by
          dsimp only [e₄]
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            (hu_orth_e u₂ (Or.inr rfl)).2, (hu_orth_e u₁ (Or.inl rfl)).2, mul_zero, sub_zero]
        let basis4 : Fin 4 → AgentVec d | 0 => e₁ | 1 => e₂ | 2 => e₃ | 3 => e₄
        have hbnz : ∀ m : Fin 4, basis4 m ≠ 0 := by
          intro m; rcases m with ⟨m, hm⟩; interval_cases m <;> dsimp [basis4] <;> assumption
        have hborth : Pairwise fun m n : Fin 4 ↦ inner ℝ (basis4 m) (basis4 n) = 0 := by
          intro m n hmn
          rcases m with ⟨m, hm⟩; rcases n with ⟨n, hn⟩
          have hne : m ≠ n := fun h ↦ hmn (Fin.ext h)
          interval_cases m <;> interval_cases n <;> dsimp [basis4]
          all_goals first
            | contradiction
            | exact he₁₂_orth | exact he₃₁ | exact he₃₂ | exact he₄₁ | exact he₄₂ | exact he₃₄_orth
            | (rw [real_inner_comm]; first
                | exact he₁₂_orth | exact he₃₁ | exact he₃₂ | exact he₄₁ | exact he₄₂
                | exact he₃₄_orth)
        have hcard_le :=
          (linearIndependent_of_ne_zero_of_inner_eq_zero hbnz hborth).fintype_card_le_finrank
        rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard_le; omega
    · have hall_C : ∀ j : Fin N,
          hGen P (s_fn j tm) + s_fn j tm * deriv (hGen P) (s_fn j tm) = αCoeff tm := fun j ↦
        ((hbranch j).resolve_left (fun hB ↦ hex_B ⟨j, hB⟩)) tm htm
      set S₀ := s_fn i₀ tm
      have hs_all : ∀ j : Fin N, ‖X₀ j + xStar tm‖ = S₀ := fun j ↦
        hh_plus_mono.injOn (hout tm (hJ_sub htm) j) (hout tm (hJ_sub htm) i₀)
          ((hall_C j).trans (hall_C i₀).symm)
      set p₀ := -dDeriv tm - hGen P S₀ • wStar tm
      have hp₀_nz : p₀ ≠ 0 := by
        have hS₀_gt : P.r0 < S₀ := hout tm (hJ_sub htm) i₀
        have hsh'_pos : 0 < S₀ * deriv (hGen P) S₀ :=
          mul_pos (lt_of_le_of_lt P.hr0 hS₀_gt)
            (deriv_pos_of_hasWobblerEliminationCond hh hS₀_gt).1
        rw [show p₀ = (S₀ * deriv (hGen P) S₀) • wStar tm by
          dsimp only [p₀]; rw [sub_eq_zero.mp (hex_perp tm htm), ← hall_C i₀, add_smul,
            add_sub_cancel_left]]
        exact smul_ne_zero hsh'_pos.ne' (hw_nz tm htm)
      let v₀ := (S₀ / ‖p₀‖) • p₀
      have hy_two : ∀ j : Fin N, X₀ j + xStar tm = v₀ ∨ X₀ j + xStar tm = -v₀ := fun j ↦ by
        have hcol := hcollinear tm htm j
        rw [show ‖X₀ j + xStar tm‖ = S₀ from hs_all j] at hcol
        exact hcol hp₀_nz
      let j₀ : Fin N := ⟨0, by omega⟩
      let j₁ : Fin N := ⟨1, by omega⟩
      let j₂ : Fin N := ⟨2, by omega⟩
      have hne01 : X₀ j₀ + xStar tm ≠ X₀ j₁ + xStar tm := fun h ↦
        (Fin.ne_of_val_ne (by norm_num) : j₀ ≠ j₁) (hX_inj (add_right_cancel h))
      have hne02 : X₀ j₀ + xStar tm ≠ X₀ j₂ + xStar tm := fun h ↦
        (Fin.ne_of_val_ne (by norm_num) : j₀ ≠ j₂) (hX_inj (add_right_cancel h))
      have hne12 : X₀ j₁ + xStar tm ≠ X₀ j₂ + xStar tm := fun h ↦
        (Fin.ne_of_val_ne (by norm_num) : j₁ ≠ j₂) (hX_inj (add_right_cancel h))
      rcases hy_two j₀ with h0 | h0 <;> rcases hy_two j₁ with h1 | h1 <;>
        rcases hy_two j₂ with h2 | h2
      all_goals first
        | exact hne01 (h0.trans h1.symm)
        | exact hne02 (h0.trans h2.symm)
        | exact hne12 (h1.trans h2.symm)

end

end Papers.arxiv_2311_05181
