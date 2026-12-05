module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Rezaee, Ludovic Renson, "Noninvasive
   Adaptive Control of a Class of Nonlinear Systems With Unknown Parameters", arXiv:2307.09806,
   https://arxiv.org/abs/2307.09806, DOI: https://doi.org/10.1137/23m1587774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09806.Controller

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1 (Step 1): Lyapunov Bounds, State Boundedness, and Auxiliary Convergence

This module formalizes Step 1 of the proof of Theorem 1 in Rezaee–Renson (arXiv:2307.09806) in the
full generality of any `C^{d+1}` bounded reference signal `xr` with bounded mismatch
`refMismatch d F θ σ xr`:

1. **Lyapunov 1 analysis (`\eqref{V}`, `\eqref{Vdot}`)**: nonincreasing energy `lyapOne`, uniform
   bounds on `z̃`, `θ̃`, and `θhat`, plus `L²([0, ∞))` integrability of `z̃`.
2. **Sliding-output boundedness (`\eqref{ztilde3}`, `\eqref{zktilde2}`)**: coordinatewise
   one-step FTC barrier argument yielding uniform boundedness of `slidingOutput lam x xr` on
   `[0, ∞)` for arbitrary initial `φ 0 : ℝ` and bounded mismatch.
3. **Companion ISS and state boundedness**: uniform bounds on `trackingError x xr j` (`j ≤ d`),
   `stateVec d x`, `F (stateVec d x)`, and the auxiliary derivative `z̃' = -k • z̃ - F(ξ) θ̃`.
4. **Auxiliary error convergence**: `BarbalatSplit` applied to `‖z̃‖²` gives `z̃(t) → 0` as
   `t → +∞` without requiring bounded `σ` or `φ`.
5. **Bounded-excitation auxiliary derivative convergence (`\eqref{limdz}`)**: under uniform
   boundedness of `σ`, a barrier bound on `‖φ(t) y(t)‖` yields uniform continuity of `x`, `F(ξ)`,
   and `z̃'`, implying `z̃'(t) → 0` and `F(ξ(t)) θ̃(t) → 0` as `t → +∞`.

## Main declarations

* `Papers.arxiv_2307_09806.IsClosedLoop.continuousOn_all`,
  `Papers.arxiv_2307_09806.IsClosedLoop.hasDerivWithinAt_aux`,
  `Papers.arxiv_2307_09806.IsClosedLoop.hasDerivWithinAt_slidingOutput`: half-line continuity and
  differential
  identities on `[0, ∞)`.
* `Papers.arxiv_2307_09806.IsClosedLoop.lyapOne_le`: monotonicity `V(t) ≤ V(0)` of the first
  Lyapunov function.
* `Papers.arxiv_2307_09806.IsClosedLoop.aux_bounded_and_l2`: uniform bounds on `z̃`, `θ̃`, `θhat`
  and `z̃ ∈ L²([0, ∞))`.
* `Papers.arxiv_2307_09806.IsClosedLoop.slidingOutput_bounded_of_mismatch_bounded`,
  `Papers.arxiv_2307_09806.IsClosedLoop.slidingOutput_scaled_bounded`: uniform bounds on
  `slidingOutput` and
  `φ • slidingOutput` on `[0, ∞)` under bounded `stateVec d xr` and `refMismatch`.
* `Papers.arxiv_2307_09806.IsClosedLoop.trackingError_and_state_bounded`: uniform bounds on
  `trackingError`,
  `stateVec d x`, `F (stateVec d x)`, and `z̃'` on `[0, ∞)`.
* `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_aux_zero`: convergence
  `adaptiveAux ... t - xr d 0 → 0`.
* `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_auxDeriv_and_regressor_zero`: convergence
  `z̃'(t) → 0` and
  `F(ξ(t)) θ̃(t) → 0` when `σ` is uniformly bounded.

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Theorem 1, Proof Part 1 Step 1 and Part 2 boundedness: lines 318–419 and
  481–502.

## Formalization Notes

- Case 2 (`\eqref{betakyk}`–`\eqref{zktilde}`, lines 365–393 and 485–497) assumes `|y_k| > ε`
  across `[0, t]` and implicit `φ ≥ 0`; Lean replaces it with a last-exit-time FTC barrier
  around `satScalar ε (y s i)` in `I s i` valid for arbitrary initial `φ 0 : ℝ`.
- The convergence `z̃(t) → 0` (`Papers.arxiv_2307_09806.IsClosedLoop.tendsto_aux_zero`) does not
  require boundedness of
  `σ`; boundedness of `σ` is separated into
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_auxDeriv_and_regressor_zero`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

open ODE

namespace Papers.arxiv_2307_09806

/-! ### 1. Half-Line Derivatives and Closed-Loop `Ici 0` Helpers -/

section IciHelpers

private lemma ici_nhdsWithin_Icc {t : ℝ} : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t)))
    fun _ hs ↦ ⟨hs.1, hs.2.le⟩

private lemma hasDerivWithinAt_Ici_of_forall_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E}
    (h : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt f (f' t) (Ici 0) t := by
  have hmem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  exact (h (t + 1) (by linarith) t hmem).mono_of_mem_nhdsWithin ici_nhdsWithin_Icc

private lemma continuousOn_Ici_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E}
    (h : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t) :
    ContinuousOn f (Ici 0) :=
  fun t ht ↦ (h t ht).continuousWithinAt

private lemma exists_last_nonpos_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ 0) (hgb : 0 < g b) :
    ∃ tstar ∈ Ico a b, g tstar = 0 ∧ ∀ s ∈ Icc tstar b, 0 ≤ g s := by
  let S : Set ℝ := {s ∈ Icc a b | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ s ∈ Ioc tstar b, 0 ≤ g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hge : 0 ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar b) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]
      infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hpos s hs)
  refine ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hge) fun hgt ↦ hpos s ⟨hgt, hs.2⟩

private lemma monotoneOn_of_hasDerivWithinAt_nonneg {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hfd : ∀ s ≥ (0 : ℝ), HasDerivWithinAt f (f' s) (Ici 0) s)
    (hnn : ∀ s ≥ (0 : ℝ), 0 ≤ f' s) :
    MonotoneOn f (Ici 0) := by
  intro a ha b hb hab
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -f s)
    (V' := fun s ↦ -f' s) (a := a) (b := b) (lam := 0)
    (hf.neg.mono (fun _ hs ↦ ha.trans hs.1))
    (fun s hs ↦ ((hfd s (ha.trans hs.1)).neg).mono (Ici_subset_Ici.mpr (ha.trans hs.1)))
    (fun s hs ↦ by simpa using hnn s (ha.trans hs.1))
    ⟨hab, le_rfl⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, neg_le_neg_iff] at hle
  exact hle

/-- Half-line auxiliary differential identity `\eqref{zdot2}` on `[0, ∞)` under
`Papers.arxiv_2307_09806.IsClosedLoop`.
-/
theorem IsClosedLoop.hasDerivWithinAt_aux {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0)
      ((-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) -
        WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)) (Ici 0) t :=
  hasDerivWithinAt_Ici_of_forall_Icc
    (fun T hT ↦ (hcl.on T).hasDerivWithinAt_aux hF hσ hxr hT) ht

/-- Half-line sliding-output differential identity `\eqref{ztilde5}` / `\eqref{ztilde52}` on
`[0, ∞)` under `Papers.arxiv_2307_09806.IsClosedLoop`. -/
theorem IsClosedLoop.hasDerivWithinAt_slidingOutput {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hxr : IsSmoothRef d xr) (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (slidingOutput lam x xr)
      (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
        φ t • slidingOutput lam x xr t -
        adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
          satVec ε (slidingOutput lam x xr t) -
        refMismatch d F θ σ xr t +
        (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)) (Ici 0) t :=
  hasDerivWithinAt_Ici_of_forall_Icc
    (fun T _ ↦ (hcl.on T).hasDerivWithinAt_slidingOutput hxr) ht

/-- Continuity of plant states `x j` (`j ≤ d`), `θhat`, `φ`, and `slidingOutput` on `[0, ∞)`
under `Papers.arxiv_2307_09806.IsClosedLoop`. -/
theorem IsClosedLoop.continuousOn_all {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    (∀ j ≤ d, ContinuousOn (x j) (Ici 0)) ∧ ContinuousOn θhat (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧
      ContinuousOn (slidingOutput lam x xr) (Ici 0) := by
  have hx : ∀ j ≤ d, ContinuousOn (x j) (Ici 0) := fun j hj ↦ by
    rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
    · exact continuousOn_Ici_of_hasDerivWithinAt hcl.2.2.2.2.2.2.2.1
    · exact continuousOn_Ici_of_hasDerivWithinAt (hcl.2.2.2.2.2.2.1 j hjlt)
  have hth := continuousOn_Ici_of_hasDerivWithinAt hcl.2.2.2.2.2.2.2.2.1
  have hph := continuousOn_Ici_of_hasDerivWithinAt hcl.2.2.2.2.2.2.2.2.2
  have hy := continuousOn_slidingOutput lam hx fun j hj ↦
    hxr.continuousOn (hj.trans (Nat.le_succ d))
  exact ⟨hx, hth, hph, hy⟩

private lemma exists_bound_F_of_stateVec_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} (hF : Continuous F)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br) :
    ∃ BFr : ℝ, 0 ≤ BFr ∧ ∀ t ≥ (0 : ℝ), ‖F (stateVec d xr t)‖ ≤ BFr := by
  obtain ⟨Br, hBr⟩ := hxr_bd
  let Br' : ℝ := max Br 0
  obtain ⟨BFr₀, hBFr₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p))
      Br').exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max BFr₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hmem : stateVec d xr t ∈
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) Br' := by
    rw [mem_closedBall_zero_iff]
    exact (hBr t ht).trans (le_max_left _ _)
  exact (hBFr₀ (stateVec d xr t) hmem).trans (le_max_left _ _)

end IciHelpers

/-! ### 2. Lyapunov 1 Bounds and `L²` Integrability -/

section LyapunovOneBounds

/-- **Monotonicity of `Papers.arxiv_2307_09806.lyapOne` (`\eqref{V}`, `\eqref{Vdot}`)**: along any
closed-loop
trajectory on `[0, ∞)`, `V(t) ≤ V(0)` for all `t ≥ 0`. -/
theorem IsClosedLoop.lyapOne_le {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) {t : ℝ} (ht : 0 ≤ t) :
    lyapOne S (fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0)
        (fun u ↦ θhat u - θ) t ≤
      lyapOne S (fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0)
        (fun u ↦ θhat u - θ) 0 := by
  let zt : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0
  let tht : ℝ → EuclideanSpace ℝ (Fin m) := fun u ↦ θhat u - θ
  have hVd : ∀ s ≥ (0 : ℝ), HasDerivWithinAt (lyapOne S zt tht) (-k * ‖zt s‖ ^ 2) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_Ici_of_forall_Icc
      (fun T hT ↦ (hcl.on T).hasDerivWithinAt_lyapOne hF hσ hxr hT) hs
  have hV_cont : ContinuousOn (lyapOne S zt tht) (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt hVd
  have hle : ∀ s ∈ Ici (0 : ℝ), -k * ‖zt s‖ ^ 2 ≤ -(0 : ℝ) * lyapOne S zt tht s := fun s _ ↦ by
    rw [neg_zero, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcl.1.le) (sq_nonneg _)
  have hcomp := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont
    (fun s hs ↦ (hVd s hs).mono (Ici_subset_Ici.mpr hs)) hle ht
  simpa using hcomp

/-- **Lyapunov 1 uniform bounds and `L²([0, ∞))` integrability**: `z̃`, `θ̃`, and `θhat` remain
uniformly bounded on `[0, ∞)` and `t ↦ ‖z̃ t‖ ^ 2` is integrable on `[0, ∞)`. -/
theorem IsClosedLoop.aux_bounded_and_l2 {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    ∃ Bz Bθ Bθh : ℝ, 0 ≤ Bz ∧ 0 ≤ Bθ ∧ 0 ≤ Bθh ∧
      (∀ t ≥ (0 : ℝ), ‖adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0‖ ≤ Bz) ∧
      (∀ t ≥ (0 : ℝ), ‖θhat t - θ‖ ≤ Bθ) ∧
      (∀ t ≥ (0 : ℝ), ‖θhat t‖ ≤ Bθh) ∧
      IntegrableOn (fun t ↦ ‖adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0‖ ^ 2)
        (Ici 0) volume := by
  let zt : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0
  let tht : ℝ → EuclideanSpace ℝ (Fin m) := fun u ↦ θhat u - θ
  obtain ⟨c₁, c₂, hc₁, _, hquad⟩ := exists_posDef_inv_quadratic_bounds hcl.2.2.2.2.1
  let V := lyapOne S zt tht
  have hV_nonneg : ∀ t, 0 ≤ V t := fun t ↦ by
    dsimp only [V]
    rw [lyapOne_def]
    have hq := (mul_nonneg hc₁.le (sq_nonneg ‖tht t‖)).trans (hquad (tht t)).1
    positivity
  have hV0 : 0 ≤ V 0 := hV_nonneg 0
  let Bz : ℝ := Real.sqrt (2 * V 0)
  let Bθ : ℝ := Real.sqrt (2 * V 0 / c₁)
  let Bθh : ℝ := Bθ + ‖θ‖
  have hBz_bd : ∀ t ≥ (0 : ℝ), ‖zt t‖ ≤ Bz := fun t ht ↦ by
    have hVt := hcl.lyapOne_le hF hσ hxr ht
    have hsq : ‖zt t‖ ^ 2 ≤ 2 * V 0 := by
      have hq : 0 ≤ (1 / 2 : ℝ) * ⟪tht t, WithLp.toLp 2 (S⁻¹ *ᵥ (tht t).ofLp)⟫ :=
        mul_nonneg (by positivity) ((mul_nonneg hc₁.le (sq_nonneg ‖tht t‖)).trans (hquad (tht t)).1)
      have hdef : V t = (1 / 2 : ℝ) * ‖zt t‖ ^ 2 +
          (1 / 2 : ℝ) * ⟪tht t, WithLp.toLp 2 (S⁻¹ *ᵥ (tht t).ofLp)⟫ := lyapOne_def S zt tht t
      linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq rfl
  have hBθ_bd : ∀ t ≥ (0 : ℝ), ‖tht t‖ ≤ Bθ := fun t ht ↦ by
    have hVt := hcl.lyapOne_le hF hσ hxr ht
    have hq1 : c₁ * ‖tht t‖ ^ 2 ≤ 2 * V 0 := by
      have hz_nn : 0 ≤ (1 / 2 : ℝ) * ‖zt t‖ ^ 2 := by positivity
      have hdef : V t = (1 / 2 : ℝ) * ‖zt t‖ ^ 2 +
          (1 / 2 : ℝ) * ⟪tht t, WithLp.toLp 2 (S⁻¹ *ᵥ (tht t).ofLp)⟫ := lyapOne_def S zt tht t
      linarith [(hquad (tht t)).1]
    have hsq : ‖tht t‖ ^ 2 ≤ 2 * V 0 / c₁ := (le_div_iff₀' hc₁).mpr hq1
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq rfl
  have hBθh_bd : ∀ t ≥ (0 : ℝ), ‖θhat t‖ ≤ Bθh := fun t ht ↦ by
    calc ‖θhat t‖ = ‖tht t + θ‖ := by simp [tht]
      _ ≤ ‖tht t‖ + ‖θ‖ := norm_add_le _ _
      _ ≤ Bθ + ‖θ‖ := add_le_add_left (hBθ_bd t ht) _
  have hz_cont : ContinuousOn zt (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt fun s hs ↦
      IsClosedLoop.hasDerivWithinAt_aux hF hσ hxr hcl hs
  have hnorm_cont : ContinuousOn (fun s ↦ ‖zt s‖ ^ 2) (Ici 0) := hz_cont.norm.pow 2
  have hVd : ∀ s ≥ (0 : ℝ), HasDerivWithinAt V (-k * ‖zt s‖ ^ 2) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_Ici_of_forall_Icc
      (fun T hT ↦ (hcl.on T).hasDerivWithinAt_lyapOne hF hσ hxr hT) hs
  have hV_cont : ContinuousOn V (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt hVd
  have hint_bnd : ∀ᶠ T in (atTop : Filter ℝ),
      ∫ s in (0 : ℝ)..T, ‖‖zt s‖ ^ 2‖ ≤ V 0 / k := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hftc : ∫ s in (0 : ℝ)..T, (-k * ‖zt s‖ ^ 2) = V T - V 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
        (hV_cont.mono Icc_subset_Ici_self) (fun s hs ↦ ?_) ?_
      · exact (hVd s hs.1.le).mono (fun _ hu ↦ hs.1.le.trans hu.le)
      · exact ((hnorm_cont.mono Icc_subset_Ici_self).const_mul (-k)).intervalIntegrable_of_Icc hT
    have hneg_eq : ∫ s in (0 : ℝ)..T, (-k * ‖zt s‖ ^ 2) =
        (-k) * ∫ s in (0 : ℝ)..T, ‖zt s‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul (-k)]
    have hpos_int : ∫ s in (0 : ℝ)..T, ‖zt s‖ ^ 2 ≤ V 0 / k := by
      rw [le_div_iff₀' hcl.1]
      linarith [hV_nonneg T, hftc, hneg_eq]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpos_int
  have hfi : ∀ T : ℝ, IntegrableOn (fun s ↦ ‖zt s‖ ^ 2) (Ioc 0 T) volume := fun T ↦ by
    by_cases hT : 0 ≤ T
    · exact ((hnorm_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (not_lt.mpr (not_le.mp hT).le)]
      exact integrableOn_empty
  have hint_Ioi : IntegrableOn (fun t ↦ ‖zt t‖ ^ 2) (Ioi 0) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (V 0 / k) 0 hfi tendsto_id hint_bnd
  refine ⟨Bz, Bθ, Bθh, Real.sqrt_nonneg _, Real.sqrt_nonneg _, by positivity,
    hBz_bd, hBθ_bd, hBθh_bd, Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hint_Ioi⟩

end LyapunovOneBounds

/-! ### 3. Coordinatewise FTC Bound for `slidingOutput` -/

section SlidingOutputBound

private lemma coord_integral_eq_sub_of_slidingOutput {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    let H : ℝ → EuclideanSpace ℝ (Fin p) := fun τ ↦
      WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ (θhat τ - θ).ofLp) +
        WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ (θhat τ).ofLp) -
        φ τ • slidingOutput lam x xr τ -
        adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
          satVec ε (slidingOutput lam x xr τ) -
        refMismatch d F θ σ xr τ
    ContinuousOn H (Ici 0) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, H τ) (H t) (Ici 0) t) ∧
      (∀ t ≥ (0 : ℝ), slidingOutput lam x xr t =
        (∫ τ in (0 : ℝ)..t, H τ) +
          ((adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) +
            ∑ j : Fin d, lam j • trackingError x xr j.1 0)) := by
  intro H
  have hcont := hcl.continuousOn_all hxr
  have hxr_cc : ∀ j ≤ d, ContinuousOn (xr j) (Ici 0) := fun j hj ↦
    hxr.continuousOn (hj.trans (Nat.le_succ d))
  have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Ici 0) :=
    hF.continuousOn.comp (continuousOn_stateVec hcont.1) (mapsTo_univ _ _)
  have hFxr : ContinuousOn (fun τ ↦ F (stateVec d xr τ)) (Ici 0) :=
    hF.continuousOn.comp (continuousOn_stateVec hxr_cc) (mapsTo_univ _ _)
  have hg : ContinuousOn (adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ) (Ici 0) :=
    (continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) hcont.2.1).norm.add continuousOn_const
  have hsat : ContinuousOn (fun τ ↦ satVec ε (slidingOutput lam x xr τ)) (Ici 0) :=
    (continuous_satVec p ε).continuousOn.comp hcont.2.2.2 (mapsTo_univ _ _)
  have hH_cont : ContinuousOn H (Ici 0) := by
    have hth_sub : ContinuousOn (fun τ ↦ θhat τ - θ) (Ici 0) := hcont.2.1.sub continuousOn_const
    have h1 := continuousOn_toLp_matrix_mulVec hFxr hth_sub
    have h2 := continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) hcont.2.1
    have h3 := hcont.2.2.1.smul hcont.2.2.2
    have h4 := hg.smul hsat
    have h5 := continuousOn_refMismatch (θ := θ) hF hσ hxr
    exact (((h1.add h2).sub h3).sub h4).sub h5
  refine ⟨hH_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine hasDerivWithinAt_Ici_of_forall_Icc (fun T hT s hs ↦ ?_) ht
    have := Fact.mk hs
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hH_cont.mono Icc_subset_Ici_self).mono (uIcc_subset_Icc (left_mem_Icc.mpr hT) hs)
        |>.intervalIntegrable)
      ((hH_cont.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Icc s)
      ((hH_cont s hs.1).mono Icc_subset_Ici_self)
  · have hid := (hcl.on t).eq_slidingOutput_integral hF hσ hxr (right_mem_Icc.mpr ht)
    have hid' : adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0 =
        slidingOutput lam x xr t - (∑ j : Fin d, lam j • trackingError x xr j.1 0) -
          ∫ τ in (0 : ℝ)..t, H τ := hid
    calc slidingOutput lam x xr t
      _ = (∫ τ in (0 : ℝ)..t, H τ) +
          ((slidingOutput lam x xr t - (∑ j : Fin d, lam j • trackingError x xr j.1 0) -
            ∫ τ in (0 : ℝ)..t, H τ) + ∑ j : Fin d, lam j • trackingError x xr j.1 0) := by abel
      _ = _ := by rw [← hid']

private lemma coord_integral_sq_deriv_le {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ)
    {Bθ BFr BΔ' R₀ L₀ Mb Φs C_lin : ℝ}
    (hBθ_bd : ∀ t ≥ (0 : ℝ), ‖θhat t - θ‖ ≤ Bθ)
    (hBFr_bd : ∀ t ≥ (0 : ℝ), ‖F (stateVec d xr t)‖ ≤ BFr)
    (hBΔ_bd : ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ')
    (hR₀_nn : 0 ≤ R₀) (hL₀_def : L₀ = 2 * R₀ + ε + 1)
    (hMb_def : Mb = BFr * Bθ + BΔ') (hΦs_def : Φs = max 0 (2 * Mb / L₀))
    (hC_lin_def : C_lin = (8 * Mb + 4 * max |φ 0| Φs) / γ)
    (hφ_mono : MonotoneOn φ (Ici 0))
    {I : ℝ → EuclideanSpace ℝ (Fin p)} {H : ℝ → EuclideanSpace ℝ (Fin p)}
    (hH_def : ∀ τ, H τ = WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ (θhat τ - θ).ofLp) +
      WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ (θhat τ).ofLp) -
      φ τ • slidingOutput lam x xr τ -
      adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
        satVec ε (slidingOutput lam x xr τ) -
      refMismatch d F θ σ xr τ)
    (hrem : ∀ τ ≥ (0 : ℝ), ‖slidingOutput lam x xr τ - I τ‖ ≤ R₀)
    {s : ℝ} (hs : 0 ≤ s) {i : Fin p} (hL : L₀ ≤ |I s i|) :
    (Φs ≤ φ s → 2 * H s i * I s i ≤ 0) ∧
      (φ s ≤ Φs → 2 * H s i * I s i ≤ C_lin * (γ * ‖slidingOutput lam x xr s‖ ^ 2)) := by
  let y := slidingOutput lam x xr
  have hε := hcl.2.2.1
  have hκ := hcl.2.1
  have hγ := hcl.2.2.2.1
  have hL₀_pos : 0 < L₀ := by linarith
  have hL₀_ge_one : 1 ≤ L₀ := by linarith
  let r_i : ℝ := y s i - I s i
  have hr_bd : |r_i| ≤ R₀ := by
    have := PiLp.norm_apply_le (y s - I s) i
    simpa [r_i, Real.norm_eq_abs] using this.trans (hrem s hs)
  have hr_half : |r_i| ≤ |I s i| / 2 := by linarith
  have hy_eq : y s i = I s i + r_i := by simp [r_i]
  have hsub_abs : |I s i| - |r_i| ≤ |y s i| := by
    have h2 : |I s i| - |r_i| ≤ |I s i + r_i| := by
      simpa [abs_neg, sub_neg_eq_add] using abs_sub_abs_le_abs_sub (I s i) (-r_i)
    rwa [← hy_eq] at h2
  have hy_ge_half : |I s i| / 2 ≤ |y s i| := by linarith only [hsub_abs, hr_half]
  have hy_gt_eps : ε < |y s i| := by linarith only [hsub_abs, hL, hL₀_def, hr_bd, hR₀_nn]
  have hysat : satScalar ε (y s i) * I s i = |I s i| := by
    rcases le_or_gt 0 (I s i) with hIpos | hIneg
    · have hI_ge : L₀ ≤ I s i := by rwa [abs_of_nonneg hIpos] at hL
      have hr_le : -R₀ ≤ r_i := (abs_le.mp hr_bd).1
      have hy_ge : ε ≤ y s i := by linarith
      rw [satScalar_eq_one_of_le hε hy_ge, one_mul, abs_of_nonneg hIpos]
    · have hI_le : I s i ≤ -L₀ := by
        rw [abs_of_neg hIneg] at hL
        linarith
      have hr_le : r_i ≤ R₀ := (abs_le.mp hr_bd).2
      have hy_le : y s i ≤ -ε := by linarith
      rw [satScalar_eq_neg_one_of_le hε hy_le, neg_one_mul, abs_of_neg hIneg]
  have hy_prod_sq : (1 / 2 : ℝ) * I s i ^ 2 ≤ y s i * I s i := by
    have hid : y s i * I s i = I s i ^ 2 + r_i * I s i := by rw [hy_eq]; ring
    have habs : -(r_i * I s i) ≤ |r_i| * |I s i| := by
      calc -(r_i * I s i) ≤ |-(r_i * I s i)| := le_abs_self _
        _ = |r_i| * |I s i| := by rw [abs_neg, abs_mul]
    have hhalf_sq : |r_i| * |I s i| ≤ (1 / 2 : ℝ) * I s i ^ 2 := by
      calc |r_i| * |I s i|
        _ ≤ (|I s i| / 2) * |I s i| := mul_le_mul_of_nonneg_right hr_half (abs_nonneg (I s i))
        _ = (1 / 2 : ℝ) * |I s i| ^ 2 := by ring
        _ = (1 / 2 : ℝ) * I s i ^ 2 := by rw [sq_abs]
    linarith
  have hyI_norm : |y s i| ≤ ‖y s‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y s) i
  have hI_norm_sq : I s i ^ 2 ≤ 4 * ‖y s‖ ^ 2 := by
    have h1 : |I s i| ≤ 2 * ‖y s‖ := by linarith
    nlinarith [sq_abs (I s i), abs_nonneg (I s i), norm_nonneg (y s)]
  have hI_le_sq : |I s i| ≤ I s i ^ 2 := by
    have h1 : 1 ≤ |I s i| := hL₀_ge_one.trans hL
    nlinarith [sq_abs (I s i)]
  let a : ℝ := (WithLp.toLp 2 (F (stateVec d xr s) *ᵥ (θhat s - θ).ofLp) :
    EuclideanSpace ℝ (Fin p)) i
  let b : ℝ := (WithLp.toLp 2 ((F (stateVec d x s) - F (stateVec d xr s)) *ᵥ (θhat s).ofLp) :
    EuclideanSpace ℝ (Fin p)) i
  let gval : ℝ := adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ s
  let Δi : ℝ := refMismatch d F θ σ xr s i
  have ha_bd : |a - Δi| ≤ Mb := by
    have ha1 : |a| ≤ BFr * Bθ := by
      have hcoord : |a| ≤ ‖WithLp.toLp 2 (F (stateVec d xr s) *ᵥ (θhat s - θ).ofLp)‖ := by
        have h := PiLp.norm_apply_le
          (WithLp.toLp 2 (F (stateVec d xr s) *ᵥ (θhat s - θ).ofLp)) i
        simpa only [Real.norm_eq_abs] using h
      have hmv := norm_toLp_mulVec_le (F (stateVec d xr s)) (θhat s - θ)
      have hF_nn : 0 ≤ BFr := (norm_nonneg _).trans (hBFr_bd s hs)
      exact hcoord.trans (hmv.trans (mul_le_mul (hBFr_bd s hs) (hBθ_bd s hs)
        (norm_nonneg _) hF_nn))
    have hΔ1 : |Δi| ≤ BΔ' := by
      have hcoord : |Δi| ≤ ‖refMismatch d F θ σ xr s‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (refMismatch d F θ σ xr s) i
      exact hcoord.trans (hBΔ_bd s hs)
    calc |a - Δi| ≤ |a| + |Δi| := abs_sub _ _
      _ ≤ BFr * Bθ + BΔ' := add_le_add ha1 hΔ1
      _ = Mb := hMb_def.symm
  have hb_bd : |b| + κ ≤ gval := by
    have hcoord : |b| ≤
        ‖WithLp.toLp 2 ((F (stateVec d x s) - F (stateVec d xr s)) *ᵥ (θhat s).ofLp)‖ := by
      have h := PiLp.norm_apply_le
        (WithLp.toLp 2 ((F (stateVec d x s) - F (stateVec d xr s)) *ᵥ (θhat s).ofLp)) i
      simpa only [Real.norm_eq_abs] using h
    have hg_eq : gval =
        ‖WithLp.toLp 2 ((F (stateVec d x s) - F (stateVec d xr s)) *ᵥ (θhat s).ofLp)‖ + κ :=
      adaptiveGain_def _ _ _ _ _ _
    linarith only [hcoord, hg_eq]
  have hbg_nonpos : (b - gval * satScalar ε (y s i)) * I s i ≤ 0 := by
    have hb_mul : b * I s i ≤ |b| * |I s i| := by
      simpa only [← abs_mul] using le_abs_self (b * I s i)
    have hmul : (b - gval * satScalar ε (y s i)) * I s i = b * I s i - gval * |I s i| := by
      rw [sub_mul, mul_assoc, hysat]
    rw [hmul]
    nlinarith only [hb_mul, hb_bd, hκ, abs_nonneg (I s i)]
  have hH_split : H s i = (a - Δi) + (b - gval * satScalar ε (y s i)) - φ s * y s i := by
    rw [hH_def s]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, satVec_apply,
      a, b, gval, Δi, y]
    ring
  have hHI_le : H s i * I s i ≤ Mb * |I s i| - φ s * (y s i * I s i) := by
    have hmul_eq : H s i * I s i =
        (a - Δi) * I s i + (b - gval * satScalar ε (y s i)) * I s i - φ s * (y s i * I s i) := by
      rw [hH_split]; ring
    have ha_mul : (a - Δi) * I s i ≤ Mb * |I s i| := by
      calc (a - Δi) * I s i ≤ |(a - Δi) * I s i| := le_abs_self _
        _ = |a - Δi| * |I s i| := abs_mul _ _
        _ ≤ Mb * |I s i| := mul_le_mul_of_nonneg_right ha_bd (abs_nonneg _)
    linarith only [hmul_eq, ha_mul, hbg_nonpos]
  refine ⟨fun hφ_ge ↦ ?_, fun hφ_le ↦ ?_⟩
  · have hΦs_nn : 0 ≤ Φs := hΦs_def ▸ le_max_left _ _
    have hφ_nn : 0 ≤ φ s := hΦs_nn.trans hφ_ge
    have hterm1 : -φ s * (y s i * I s i) ≤ -φ s * ((1 / 2 : ℝ) * I s i ^ 2) :=
      mul_le_mul_of_nonpos_left hy_prod_sq (neg_nonpos.mpr hφ_nn)
    have h2Mb : 2 * Mb ≤ Φs * L₀ := by
      have hle : 2 * Mb / L₀ ≤ Φs := hΦs_def ▸ le_max_right _ _
      exact (div_le_iff₀ hL₀_pos).mp hle
    have hterm2 : Mb * |I s i| ≤ Φs * ((1 / 2 : ℝ) * I s i ^ 2) := by
      have hsq_ge : L₀ * |I s i| ≤ I s i ^ 2 := by
        calc L₀ * |I s i| ≤ |I s i| * |I s i| :=
            mul_le_mul_of_nonneg_right hL (abs_nonneg (I s i))
          _ = I s i ^ 2 := by rw [← sq, sq_abs]
      nlinarith only [h2Mb, hsq_ge, hΦs_nn, abs_nonneg (I s i)]
    have hterm3 : Φs * ((1 / 2 : ℝ) * I s i ^ 2) ≤ φ s * ((1 / 2 : ℝ) * I s i ^ 2) :=
      mul_le_mul_of_nonneg_right hφ_ge (by positivity)
    linarith only [hHI_le, hterm1, hterm2, hterm3]
  · have hφ0_le : φ 0 ≤ φ s := hφ_mono le_rfl hs hs
    have hφ_abs : |φ s| ≤ max |φ 0| Φs := by
      rw [abs_le]
      refine ⟨?_, hφ_le.trans (le_max_right _ _)⟩
      linarith only [neg_abs_le (φ 0), hφ0_le, le_max_left |φ 0| Φs]
    have hMb_nn : 0 ≤ Mb := by
      have h1 : 0 ≤ BFr := (norm_nonneg _).trans (hBFr_bd s hs)
      have h2 : 0 ≤ Bθ := (norm_nonneg _).trans (hBθ_bd s hs)
      have h3 : 0 ≤ BΔ' := (norm_nonneg _).trans (hBΔ_bd s hs)
      rw [hMb_def]; positivity
    have hterm1 : 2 * Mb * |I s i| ≤ 8 * Mb * ‖y s‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hI_le_sq.trans hI_norm_sq) (by linarith : 0 ≤ 2 * Mb)
      linarith only [h1]
    have hterm2 : -2 * (φ s * (y s i * I s i)) ≤ 4 * max |φ 0| Φs * ‖y s‖ ^ 2 := by
      have hyI_sq : |y s i| * |I s i| ≤ 2 * ‖y s‖ ^ 2 := by
        have hI2 : |I s i| ≤ 2 * ‖y s‖ := by linarith only [hy_ge_half, hyI_norm]
        nlinarith only [hyI_norm, hI2, abs_nonneg (y s i), abs_nonneg (I s i), norm_nonneg (y s)]
      calc -2 * (φ s * (y s i * I s i))
        _ ≤ 2 * |φ s * (y s i * I s i)| := by
            have h := neg_le_abs (2 * (φ s * (y s i * I s i)))
            rw [abs_mul, abs_of_pos zero_lt_two] at h
            linarith only [h]
        _ = 2 * |φ s| * (|y s i| * |I s i|) := by simp_rw [abs_mul]; ring
        _ ≤ 2 * max |φ 0| Φs * (2 * ‖y s‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hφ_abs zero_le_two) hyI_sq
              (by positivity) (by positivity)
        _ = 4 * max |φ 0| Φs * ‖y s‖ ^ 2 := by ring
    have hC_mul : C_lin * (γ * ‖y s‖ ^ 2) = (8 * Mb + 4 * max |φ 0| Φs) * ‖y s‖ ^ 2 := by
      rw [hC_lin_def]
      field_simp [hγ.ne']
    linarith only [hHI_le, hterm1, hterm2, hC_mul]

/-- **Step 1 sliding-output boundedness (`\eqref{ztilde3}`, `\eqref{zktilde2}`)**: for any bounded
`C^{d+1}` reference `xr` whose mismatch `refMismatch d F θ σ xr` is uniformly bounded on `[0, ∞)`,
`slidingOutput lam x xr` stays uniformly bounded on `[0, ∞)`. -/
theorem IsClosedLoop.slidingOutput_bounded_of_mismatch_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    ∃ By : ℝ, 0 ≤ By ∧ ∀ t ≥ (0 : ℝ), ‖slidingOutput lam x xr t‖ ≤ By := by
  obtain ⟨Bz, Bθ, _, hBz_nn, hBθ_nn, _, hBz_bd, hBθ_bd, _, _⟩ :=
    hcl.aux_bounded_and_l2 hF hσ hxr
  obtain ⟨BΔ, hBΔ⟩ := hΔ_bd
  let BΔ' : ℝ := max BΔ 0
  obtain ⟨BFr, hBFr_nn, hBFr_bd⟩ := exists_bound_F_of_stateVec_bounded hF hxr_bd
  have hBΔ_bd : ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ' := fun t ht ↦
    (hBΔ t ht).trans (le_max_left _ _)
  let H : ℝ → EuclideanSpace ℝ (Fin p) := fun τ ↦
    WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ (θhat τ - θ).ofLp) +
      WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ (θhat τ).ofLp) -
      φ τ • slidingOutput lam x xr τ -
      adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
        satVec ε (slidingOutput lam x xr τ) -
      refMismatch d F θ σ xr τ
  obtain ⟨hH_cont, hI_deriv, hI_eq⟩ := coord_integral_eq_sub_of_slidingOutput hF hσ hxr hcl
  let I : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ ∫ τ in (0 : ℝ)..t, H τ
  let c₀ : EuclideanSpace ℝ (Fin p) := ∑ j : Fin d, lam j • trackingError x xr j.1 0
  let R₀ : ℝ := Bz + ‖c₀‖
  let L₀ : ℝ := 2 * R₀ + ε + 1
  let Mb : ℝ := BFr * Bθ + BΔ'
  let Φs : ℝ := max 0 (2 * Mb / L₀)
  let C_lin : ℝ := (8 * Mb + 4 * max |φ 0| Φs) / γ
  have hR₀_nn : 0 ≤ R₀ := add_nonneg hBz_nn (norm_nonneg _)
  have hL₀_pos : 0 < L₀ := by linarith [hcl.2.2.1]
  have hC_lin_nn : 0 ≤ C_lin := by
    have hMb_nn : 0 ≤ Mb := add_nonneg (mul_nonneg hBFr_nn hBθ_nn) (le_max_right _ _)
    have hγ := hcl.2.2.2.1
    have hPhi_nn : 0 ≤ max |φ 0| Φs := le_trans (abs_nonneg _) (le_max_left _ _)
    positivity
  have hrem : ∀ τ ≥ (0 : ℝ), ‖slidingOutput lam x xr τ - I τ‖ ≤ R₀ := fun τ hτ ↦ by
    have heq : slidingOutput lam x xr τ - I τ =
        (adaptiveAux d F σ xr lam κ ε x θhat φ τ - xr d 0) + c₀ := by
      rw [hI_eq τ hτ]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hBz_bd τ hτ) le_rfl)
  have hcont := hcl.continuousOn_all hxr
  have hφ_mono : MonotoneOn φ (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg hcont.2.2.1
    hcl.2.2.2.2.2.2.2.2.2 fun s _ ↦ mul_nonneg hcl.2.2.2.1.le (sq_nonneg _)
  have hI_cont : ContinuousOn I (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt hI_deriv
  let C_coord : ℝ := L₀ ^ 2 + C_lin * max (Φs - φ 0) 0
  have hC_coord_nn : 0 ≤ C_coord :=
    add_nonneg (sq_nonneg _) (mul_nonneg hC_lin_nn (le_max_right _ _))
  have hI_coord_bd : ∀ t ≥ (0 : ℝ), ∀ i : Fin p, (I t i) ^ 2 ≤ C_coord := fun t ht i ↦ by
    by_cases ht_le : |I t i| ≤ L₀
    · have h1 : (I t i) ^ 2 ≤ L₀ ^ 2 := by nlinarith [sq_abs (I t i), abs_nonneg (I t i)]
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg hC_lin_nn (le_max_right _ _)))
    · have hI_lt : L₀ < |I t i| := lt_of_not_ge ht_le
      have hcoord_cont : ContinuousOn (fun s ↦ |I s i| - L₀) (Icc 0 t) :=
        (((PiLp.continuous_apply 2 _ i).continuousOn.comp (hI_cont.mono Icc_subset_Ici_self)
          (mapsTo_univ _ _)).abs).sub continuousOn_const
      have hg0 : |I 0 i| - L₀ ≤ 0 := by
        simp [I]; linarith
      obtain ⟨tstar, htstar, htstar_eq, hge_L₀⟩ :=
        exists_last_nonpos_Icc ht hcoord_cont hg0 (sub_pos.mpr hI_lt)
      have htstar_I : |I tstar i| = L₀ := by linarith
      have hI_ge_on : ∀ s ∈ Icc tstar t, L₀ ≤ |I s i| := fun s hs ↦ by linarith [hge_L₀ s hs]
      have hcoord_d : ∀ s ≥ (0 : ℝ),
          HasDerivWithinAt (fun u ↦ (I u i) ^ 2) (2 * H s i * I s i) (Ici 0) s := fun s hs ↦ by
        let pr : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin p ↦ ℝ) i
        have h1 : HasDerivWithinAt (fun u ↦ I u i) (H s i) (Ici 0) s :=
          pr.hasFDerivAt.comp_hasDerivWithinAt s (hI_deriv s hs)
        exact ((h1.pow 2).congr_deriv (by ring))
      have hstep_high : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → tstar ≤ a → Φs ≤ φ a →
          (I b i) ^ 2 ≤ (I a i) ^ 2 := fun a b ha0 hab hbt hata hφa ↦ by
        have hsub_ab : Icc a b ⊆ Ici 0 := fun _ h ↦ ha0.trans h.1
        have hc_sub : ContinuousOn (fun u ↦ (I u i) ^ 2) (Icc a b) :=
          ((PiLp.continuous_apply 2 _ i).continuousOn.comp
            (hI_cont.mono hsub_ab) (mapsTo_univ _ _)).pow 2
        have hV := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun u ↦ (I u i) ^ 2)
          (V' := fun u ↦ 2 * H u i * I u i) (lam := 0) hc_sub
          (fun s hs ↦ (hcoord_d s (ha0.trans hs.1)).mono (Ici_subset_Ici.mpr (ha0.trans hs.1)))
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := ha0.trans hs.1
            have hs_st : s ∈ Icc tstar t := ⟨hata.trans hs.1, hs.2.le.trans hbt⟩
            have hφs : Φs ≤ φ s := hφa.trans (hφ_mono ha0 hs0 hs.1)
            have hle : 2 * H s i * I s i ≤ 0 :=
              (coord_integral_sq_deriv_le (H := H) hcl hBθ_bd hBFr_bd hBΔ_bd hR₀_nn
                rfl rfl rfl rfl hφ_mono (fun _ ↦ rfl) hrem hs0 (hI_ge_on s hs_st)).1 hφs
            rw [neg_zero, zero_mul]
            exact hle)
          ⟨hab, le_rfl⟩
        simpa using hV
      have hstep_low : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → tstar ≤ a → φ b ≤ Φs →
          (I b i) ^ 2 ≤ (I a i) ^ 2 + C_lin * (φ b - φ a) := fun a b ha0 hab hbt hata hφb ↦ by
        let V := fun u ↦ (I u i) ^ 2 - C_lin * φ u
        let V' := fun u ↦ 2 * H u i * I u i - C_lin * (γ * ‖slidingOutput lam x xr u‖ ^ 2)
        have hsub_ab : Icc a b ⊆ Ici 0 := fun _ h ↦ ha0.trans h.1
        have hc_sub : ContinuousOn V (Icc a b) :=
          (((PiLp.continuous_apply 2 _ i).continuousOn.comp
            (hI_cont.mono hsub_ab) (mapsTo_univ _ _)).pow 2).sub
            (continuousOn_const.mul (hcont.2.2.1.mono hsub_ab))
        have hV := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V) (V' := V') (lam := 0)
          hc_sub
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := ha0.trans hs.1
            exact ((hcoord_d s hs0).sub
              ((hcl.2.2.2.2.2.2.2.2.2 s hs0).const_mul C_lin)).mono (Ici_subset_Ici.mpr hs0))
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := ha0.trans hs.1
            have hs_st : s ∈ Icc tstar t := ⟨hata.trans hs.1, hs.2.le.trans hbt⟩
            have hφs : φ s ≤ Φs := (hφ_mono hs0 (ha0.trans hab) hs.2.le).trans hφb
            have hle : 2 * H s i * I s i ≤ C_lin * (γ * ‖slidingOutput lam x xr s‖ ^ 2) :=
              (coord_integral_sq_deriv_le (H := H) hcl hBθ_bd hBFr_bd hBΔ_bd hR₀_nn
                rfl rfl rfl rfl hφ_mono (fun _ ↦ rfl) hrem hs0 (hI_ge_on s hs_st)).2 hφs
            rw [neg_zero, zero_mul]
            exact sub_nonpos.mpr hle)
          ⟨hab, le_rfl⟩
        simp only [V, neg_zero, zero_mul, Real.exp_zero, mul_one] at hV
        linarith
      rcases le_or_gt Φs (φ tstar) with h1 | h1
      · have hle := hstep_high tstar t htstar.1 htstar.2.le le_rfl le_rfl h1
        have hsq_star : (I tstar i) ^ 2 = L₀ ^ 2 := by rw [← sq_abs, htstar_I]
        linarith [mul_nonneg hC_lin_nn (le_max_right (Φs - φ 0) 0)]
      · rcases le_or_gt (φ t) Φs with h2 | h2
        · have hle := hstep_low tstar t htstar.1 htstar.2.le le_rfl le_rfl h2
          have hsq_star : (I tstar i) ^ 2 = L₀ ^ 2 := by rw [← sq_abs, htstar_I]
          have hφ0_le : φ 0 ≤ φ tstar := hφ_mono le_rfl htstar.1 htstar.1
          have hdiff : φ t - φ tstar ≤ max (Φs - φ 0) 0 :=
            le_trans (by linarith) (le_max_left _ _)
          nlinarith
        · have hIVT : Φs ∈ Icc (φ tstar) (φ t) := ⟨h1.le, h2.le⟩
          obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc htstar.2.le
            (hcont.2.2.1.mono (fun _ hs ↦ htstar.1.trans hs.1)) hIVT
          have hlo := hstep_low tstar t₁ htstar.1 ht₁.1 ht₁.2 le_rfl ht₁_eq.le
          have hhi := hstep_high t₁ t (htstar.1.trans ht₁.1) ht₁.2 le_rfl ht₁.1 ht₁_eq.ge
          have hsq_star : (I tstar i) ^ 2 = L₀ ^ 2 := by rw [← sq_abs, htstar_I]
          have hφ0_le : φ 0 ≤ φ tstar := hφ_mono le_rfl htstar.1 htstar.1
          have hdiff : φ t₁ - φ tstar ≤ max (Φs - φ 0) 0 :=
            le_trans (by linarith [ht₁_eq]) (le_max_left _ _)
          nlinarith
  let By : ℝ := Real.sqrt (p * C_coord) + R₀
  refine ⟨By, by positivity, fun t ht ↦ ?_⟩
  have hI_norm : ‖I t‖ ≤ Real.sqrt (p * C_coord) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin p, ‖I t i‖ ^ 2
      _ = ∑ i : Fin p, (I t i) ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin p, C_coord := Finset.sum_le_sum fun i _ ↦ hI_coord_bd t ht i
      _ = p * C_coord := by simp
  calc ‖slidingOutput lam x xr t‖
    _ = ‖I t + (slidingOutput lam x xr t - I t)‖ := by rw [add_sub_cancel]
    _ ≤ ‖I t‖ + ‖slidingOutput lam x xr t - I t‖ := norm_add_le _ _
    _ ≤ Real.sqrt (p * C_coord) + R₀ := add_le_add hI_norm (hrem t ht)

end SlidingOutputBound

/-! ### 4. Companion ISS State Bounds and Convergence `z̃(t) → 0` -/

section StateBoundsAndAuxConvergence

/-- **Step 1 state, regressor, and `z̃'` boundedness**: under bounded reference `xr` and bounded
`refMismatch`, all tracking errors `trackingError x xr j` (`j ≤ d`), plant state `stateVec d x`,
regressor `F (stateVec d x)`, and auxiliary derivative `z̃' = -k • z̃ - F(ξ) θ̃` remain uniformly
bounded on `[0, ∞)`. -/
theorem IsClosedLoop.trackingError_and_state_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    ∃ Be Bξ BF Bz' : ℝ, 0 ≤ Be ∧ 0 ≤ Bξ ∧ 0 ≤ BF ∧ 0 ≤ Bz' ∧
      (∀ j ≤ d, ∀ t ≥ (0 : ℝ), ‖trackingError x xr j t‖ ≤ Be) ∧
      (∀ t ≥ (0 : ℝ), ‖stateVec d x t‖ ≤ Bξ) ∧
      (∀ t ≥ (0 : ℝ), ‖F (stateVec d x t)‖ ≤ BF) ∧
      (∀ t ≥ (0 : ℝ), ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) -
        WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)‖ ≤ Bz') := by
  obtain ⟨Bz, Bθ, _, hBz_nn, hBθ_nn, _, hBz_bd, hBθ_bd, _, _⟩ :=
    hcl.aux_bounded_and_l2 hF hσ hxr
  obtain ⟨By, hBy_nn, hBy_bd⟩ :=
    hcl.slidingOutput_bounded_of_mismatch_bounded hF hσ hxr hxr_bd hΔ_bd
  obtain ⟨Br, hBr⟩ := hxr_bd
  let Br' : ℝ := max Br 0
  have hcont := hcl.continuousOn_all hxr
  let e : Fin (d + 1) → ℝ → EuclideanSpace ℝ (Fin p) := fun j t ↦ trackingError x xr j.1 t
  have he_deriv : ∀ j : Fin d, ∀ s ≥ (1 : ℝ), HasDerivAt (e j.castSucc) (e j.succ s) s := by
    intro j s hs
    have hs0 : 0 ≤ s := by linarith
    have hspos : 0 < s := by linarith
    have hd_within : HasDerivWithinAt (e j.castSucc) (e j.succ s) (Ici 0) s :=
      (hcl.2.2.2.2.2.2.1 j.1 j.2 s hs0).sub (hxr.1 j.1 j.2.le s hs0)
    exact hd_within.hasDerivAt (Ici_mem_nhds hspos)
  have hy_eq : companionOutput lam e = slidingOutput lam x xr := rfl
  obtain ⟨B₁, hB₁⟩ := companion_bounded_of_y_bounded hcl.2.2.2.2.2.1 he_deriv
    (hy_eq ▸ hcont.2.2.2.mono (Ici_subset_Ici.mpr zero_le_one))
    hBy_nn (fun t ht ↦ hBy_bd t (by linarith))
  have hIcc_bd : ∀ j : Fin (d + 1), ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖e j t‖ ≤ C := fun j ↦
    isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_trackingError (hcont.1 j.1 (Nat.lt_succ_iff.mp j.2))
        (hxr.continuousOn (j.2.le))).mono Icc_subset_Ici_self)
  choose C hC using hIcc_bd
  let Be : ℝ := max (max B₁ 0) (∑ j : Fin (d + 1), max (C j) 0)
  have hBe_nn : 0 ≤ Be := le_trans (le_max_right _ _) (le_max_left _ _)
  have hBe_bd : ∀ j ≤ d, ∀ t ≥ (0 : ℝ), ‖trackingError x xr j t‖ ≤ Be := fun j hj t ht ↦ by
    let idx : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rcases le_or_gt 1 t with ht1 | ht1
    · exact (hB₁ idx t ht1).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hsingle : max (C idx) 0 ≤ ∑ r : Fin (d + 1), max (C r) 0 :=
        Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ idx)
      exact ((hC idx t ⟨ht, ht1.le⟩).trans (le_max_left _ _)).trans
        (hsingle.trans (le_max_right _ _))
  let Bξ : ℝ := Real.sqrt (d + 1) * (Be + Br')
  have hBξ_nn : 0 ≤ Bξ := by positivity
  have hBξ_bd : ∀ t ≥ (0 : ℝ), ‖stateVec d x t‖ ≤ Bξ := fun t ht ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero hBξ_nn ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_stateVec]
    have hcoord : ∀ j : Fin (d + 1), ‖x j.1 t‖ ^ 2 ≤ (Be + Br') ^ 2 := fun j ↦ by
      have hj : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
      have hnorm : ‖x j.1 t‖ ≤ Be + Br' := by
        calc ‖x j.1 t‖ = ‖trackingError x xr j.1 t + xr j.1 t‖ := by simp [trackingError_def]
          _ ≤ ‖trackingError x xr j.1 t‖ + ‖xr j.1 t‖ := norm_add_le _ _
          _ ≤ Be + Br' := add_le_add (hBe_bd j.1 hj t ht)
              ((norm_le_stateVec xr t hj).trans ((hBr t ht).trans (le_max_left _ _)))
      nlinarith [norm_nonneg (x j.1 t)]
    calc ∑ j : Fin (d + 1), ‖x j.1 t‖ ^ 2
      _ ≤ ∑ _j : Fin (d + 1), (Be + Br') ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (d + 1 : ℝ) * (Be + Br') ^ 2 := by simp [add_comm]
  obtain ⟨BF₀, hBF₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p))
      Bξ).exists_bound_of_continuousOn hF.continuousOn
  let BF : ℝ := max BF₀ 0
  have hBF_nn : 0 ≤ BF := le_max_right _ _
  have hBF_bd : ∀ t ≥ (0 : ℝ), ‖F (stateVec d x t)‖ ≤ BF := fun t ht ↦ by
    have hmem : stateVec d x t ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) Bξ := by
      rw [mem_closedBall_zero_iff]
      exact hBξ_bd t ht
    exact (hBF₀ (stateVec d x t) hmem).trans (le_max_left _ _)
  let Bz' : ℝ := k * Bz + BF * Bθ
  have hBz'_nn : 0 ≤ Bz' := add_nonneg (mul_nonneg hcl.1.le hBz_nn) (mul_nonneg hBF_nn hBθ_nn)
  have hBz'_bd : ∀ t ≥ (0 : ℝ),
      ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) -
        WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)‖ ≤ Bz' := fun t ht ↦ by
    have h1 : ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)‖ ≤ k * Bz := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hcl.1.le]
      exact mul_le_mul_of_nonneg_left (hBz_bd t ht) hcl.1.le
    have h2 : ‖WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)‖ ≤ BF * Bθ :=
      (norm_toLp_mulVec_le _ _).trans
        (mul_le_mul (hBF_bd t ht) (hBθ_bd t ht) (norm_nonneg _) hBF_nn)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  exact ⟨Be, Bξ, BF, Bz', hBe_nn, hBξ_nn, hBF_nn, hBz'_nn, hBe_bd, hBξ_bd, hBF_bd, hBz'_bd⟩

/-- **Step 1 auxiliary convergence**: under bounded reference `xr` and bounded `refMismatch`,
`adaptiveAux ... t - xr d 0 → 0` as `t → +∞` (without requiring `σ` or `φ` to be bounded). -/
theorem IsClosedLoop.tendsto_aux_zero {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    Tendsto (fun t ↦ adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) atTop (𝓝 0) := by
  let zt : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0
  let zd : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦
    (-k) • zt t - WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)
  obtain ⟨Bz, _, _, hBz_nn, _, _, hBz_bd, _, _, hl2⟩ := hcl.aux_bounded_and_l2 hF hσ hxr
  obtain ⟨_, _, _, Bz', _, _, _, hBz'_nn, _, _, _, hBz'_bd⟩ :=
    hcl.trackingError_and_state_bounded hF hσ hxr hxr_bd hΔ_bd
  have hzt_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt zt (zd t) (Ici 0) t :=
    fun t ht ↦ IsClosedLoop.hasDerivWithinAt_aux hF hσ hxr hcl ht
  have hzt_cont : ContinuousOn zt (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt hzt_deriv
  let u : ℝ → ℝ := fun t ↦ ‖zt t‖ ^ 2
  let ν : ℝ → ℝ := fun t ↦ 2 * ⟪zt t, zd t⟫
  have hu_cont : ContinuousOn u (Ici 0) := hzt_cont.norm.pow 2
  have hu_deriv : ∀ t > (0 : ℝ), HasDerivWithinAt u (0 + ν t) (Ioi t) t := fun t ht ↦ by
    have hsq : HasDerivWithinAt (fun s ↦ ⟪zt s, zt s⟫)
        (⟪zt t, zd t⟫ + ⟪zd t, zt t⟫) (Ioi t) t :=
      HasDerivWithinAt.inner ℝ ((hzt_deriv t ht.le).mono (Ioi_subset_Ici ht.le))
        ((hzt_deriv t ht.le).mono (Ioi_subset_Ici ht.le))
    simpa only [u, real_inner_self_eq_norm_sq, zero_add, ν, real_inner_comm (zd t) (zt t),
      two_mul] using hsq
  have hν_cont : ContinuousOn ν (Ici 0) := by
    have hcont := hcl.continuousOn_all hxr
    have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Ici 0) :=
      hF.continuousOn.comp (continuousOn_stateVec hcont.1) (mapsTo_univ _ _)
    have hmul : ContinuousOn (fun τ ↦ WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ - θ).ofLp))
        (Ici 0) :=
      continuousOn_toLp_matrix_mulVec hFx (hcont.2.1.sub continuousOn_const)
    have hzd_cont : ContinuousOn zd (Ici 0) := (hzt_cont.const_smul (-k)).sub hmul
    exact continuousOn_const.mul (hzt_cont.inner hzd_cont)
  have hν_lp : MemLp ν ∞ (volume.restrict (Ici 0)) := by
    refine memLp_top_of_bound (hν_cont.aestronglyMeasurable measurableSet_Ici)
      (2 * Bz * Bz') ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ ?_))
    calc ‖ν t‖ = 2 * |⟪zt t, zd t⟫| := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * (‖zt t‖ * ‖zd t‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
          zero_le_two
      _ ≤ 2 * (Bz * Bz') := mul_le_mul_of_nonneg_left
          (mul_le_mul (hBz_bd t ht) (hBz'_bd t ht) (norm_nonneg _) hBz_nn) zero_le_two
      _ = 2 * Bz * Bz' := by ring
  have hlim_sq : Tendsto u atTop (𝓝 0) :=
    (tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add hl2 hu_cont hu_deriv
      (integrableOn_zero) hν_lp).2
  have hlim_norm : Tendsto (fun t ↦ ‖zt t‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
    simpa [u, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm

end StateBoundsAndAuxConvergence

/-! ### 5. Bounded-Excitation Auxiliary Derivative Convergence (`\eqref{limdz}`) -/

section AuxDerivConvergence

/-- Uniform bound on `φ t • slidingOutput lam x xr t` on `[0, ∞)` under bounded `stateVec d xr`
and `refMismatch`. -/
theorem IsClosedLoop.slidingOutput_scaled_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    ∃ Rφy : ℝ, 0 ≤ Rφy ∧ ∀ t ≥ (0 : ℝ), ‖φ t • slidingOutput lam x xr t‖ ≤ Rφy := by
  obtain ⟨Bz, _, Bθh, hBz_nn, _, hBθh_nn, hBz_bd, _, hBθh_bd, _⟩ :=
    hcl.aux_bounded_and_l2 hF hσ hxr
  obtain ⟨By, hBy_nn, hBy_bd⟩ :=
    hcl.slidingOutput_bounded_of_mismatch_bounded hF hσ hxr hxr_bd hΔ_bd
  obtain ⟨_, Bξ, BF, _, _, hBξ_nn, hBF_nn, _, _, hBξ_bd, hBF_bd, _⟩ :=
    hcl.trackingError_and_state_bounded hF hσ hxr hxr_bd hΔ_bd
  obtain ⟨BΔ, hBΔ⟩ := hΔ_bd
  let BΔ' : ℝ := max BΔ 0
  obtain ⟨BFr, hBFr_nn, hBFr_bd⟩ := exists_bound_F_of_stateVec_bounded hF hxr_bd
  let Bg : ℝ := (BF + BFr) * Bθh + κ
  have hBg_nn : 0 ≤ Bg := by
    have hκ := hcl.2.1.le
    positivity
  let Crem : ℝ := (BF + BFr) * ‖θ‖ + Bg * Real.sqrt p + BΔ' + k * Bz
  have hCrem_nn : 0 ≤ Crem := by
    have hBΔ_nn : 0 ≤ BΔ' := le_max_right _ _
    have hk := hcl.1.le
    positivity
  let y := slidingOutput lam x xr
  let rem : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦
    WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
      adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t • satVec ε (y t) -
      refMismatch d F θ σ xr t + (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)
  have hrem_bd : ∀ t ≥ (0 : ℝ), ‖rem t‖ ≤ Crem := fun t ht ↦ by
    have h1 : ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)‖ ≤
        (BF + BFr) * ‖θ‖ := by
      refine (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add (hBF_bd t ht) (hBFr_bd t ht))
    have h2 : ‖adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t • satVec ε (y t)‖ ≤
        Bg * Real.sqrt p := by
      have hg_bd : adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t ≤ Bg := by
        rw [adaptiveGain_def]
        have hmul := norm_toLp_mulVec_le (F (stateVec d x t) - F (stateVec d xr t)) (θhat t)
        have hF_bd : ‖F (stateVec d x t) - F (stateVec d xr t)‖ ≤ BF + BFr :=
          (norm_sub_le _ _).trans (add_le_add (hBF_bd t ht) (hBFr_bd t ht))
        have hg1 := hmul.trans (mul_le_mul hF_bd (hBθh_bd t ht) (norm_nonneg _) (by positivity))
        linarith
      have hg_nn : 0 ≤ adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t := by
        rw [adaptiveGain_def]
        linarith [norm_nonneg (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ
          (θhat t).ofLp)), hcl.2.1]
      rw [norm_smul, Real.norm_of_nonneg hg_nn]
      exact mul_le_mul hg_bd (norm_satVec_le_sqrt ε (y t)) (norm_nonneg _) hBg_nn
    have h3 : ‖refMismatch d F θ σ xr t‖ ≤ BΔ' := (hBΔ t ht).trans (le_max_left _ _)
    have h4 : ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)‖ ≤ k * Bz := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hcl.1.le]
      exact mul_le_mul_of_nonneg_left (hBz_bd t ht) hcl.1.le
    calc ‖rem t‖
      _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
            adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t • satVec ε (y t) -
            refMismatch d F θ σ xr t‖ +
          ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)‖ := norm_add_le _ _
      _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
            adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t • satVec ε (y t)‖ +
          ‖refMismatch d F θ σ xr t‖ +
          ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)‖ +
          ‖adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t • satVec ε (y t)‖ +
          ‖refMismatch d F θ σ xr t‖ +
          ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ Crem := by dsimp [Crem]; linarith
  let Φ₁ : ℝ := Real.sqrt (2 * γ * By ^ 2 + 1) + 1
  have hΦ₁_ge_one : 1 ≤ Φ₁ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hΦ₁_sq : 2 * γ * By ^ 2 ≤ Φ₁ ^ 2 := by
    have hsq : (Real.sqrt (2 * γ * By ^ 2 + 1)) ^ 2 = 2 * γ * By ^ 2 + 1 :=
      Real.sq_sqrt (by have := hcl.2.2.2.1.le; positivity)
    nlinarith [Real.sqrt_nonneg (2 * γ * By ^ 2 + 1)]
  let Bφy₀ : ℝ := max |φ 0| Φ₁ * By
  let Rφy : ℝ := max ‖φ 0 • y 0‖ (max (Bφy₀ + 1) (2 * Crem + 1))
  have hRφy_nn : 0 ≤ Rφy := (norm_nonneg _).trans (le_max_left _ _)
  let w : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ φ t • y t
  have hcont := hcl.continuousOn_all hxr
  have hφ_mono : MonotoneOn φ (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg hcont.2.2.1
    hcl.2.2.2.2.2.2.2.2.2 fun s _ ↦ mul_nonneg hcl.2.2.2.1.le (sq_nonneg _)
  have hw_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt w
      ((γ * ‖y t‖ ^ 2) • y t + φ t • (-φ t • y t + rem t)) (Ici 0) t := fun t ht ↦ by
    have hy_d := hcl.hasDerivWithinAt_slidingOutput hxr ht
    have hy_d' : HasDerivWithinAt y (-φ t • y t + rem t) (Ici 0) t := by
      refine hy_d.congr_deriv ?_
      dsimp [rem, y]
      simp only [sub_eq_add_neg, neg_smul]
      abel
    exact ((hcl.2.2.2.2.2.2.2.2.2 t ht).smul hy_d').congr_deriv (add_comm _ _)
  have hw_cont : ContinuousOn w (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt hw_deriv
  have hw_sq_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun u ↦ ‖w u‖ ^ 2)
      (2 * (φ t * (γ * ‖y t‖ ^ 2 - (φ t) ^ 2) * ‖y t‖ ^ 2 + φ t * ⟪w t, rem t⟫)) (Ici 0) t :=
    fun t ht ↦ by
      have hsq : HasDerivWithinAt (fun u ↦ ‖w u‖ ^ 2)
          (2 * ⟪w t, (γ * ‖y t‖ ^ 2) • y t + φ t • (-φ t • y t + rem t)⟫) (Ici 0) t := by
        have hi := HasDerivWithinAt.inner ℝ (hw_deriv t ht) (hw_deriv t ht)
        simpa only [real_inner_self_eq_norm_sq] using
          hi.congr_deriv (by rw [real_inner_comm _ (w t), two_mul])
      refine hsq.congr_deriv ?_
      have hinner : ⟪w t, (γ * ‖y t‖ ^ 2) • y t + φ t • (-φ t • y t + rem t)⟫ =
          φ t * (γ * ‖y t‖ ^ 2 - (φ t) ^ 2) * ‖y t‖ ^ 2 + φ t * ⟪w t, rem t⟫ := by
        dsimp [w]
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
          inner_smul_left, conj_trivial]
        ring
      rw [hinner]
  refine ⟨Rφy, hRφy_nn, fun t ht ↦ ?_⟩
  by_contra hnot
  have hw_gt : Rφy < ‖w t‖ := lt_of_not_ge hnot
  have hdiff_cont : ContinuousOn (fun s ↦ ‖w s‖ - Rφy) (Icc 0 t) :=
    ((hw_cont.mono Icc_subset_Ici_self).norm).sub continuousOn_const
  have hg0 : ‖w 0‖ - Rφy ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
  obtain ⟨tstar, htstar, htstar_eq, hge_Rφy⟩ :=
    exists_last_nonpos_Icc ht hdiff_cont hg0 (sub_pos.mpr hw_gt)
  have hw_tstar : ‖w tstar‖ = Rφy := by linarith
  have hsub_t : Icc tstar t ⊆ Ici 0 := fun _ hs ↦ htstar.1.trans hs.1
  have hle0 := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun u ↦ ‖w u‖ ^ 2)
    (V' := fun u ↦ 2 * (φ u * (γ * ‖y u‖ ^ 2 - (φ u) ^ 2) * ‖y u‖ ^ 2 + φ u * ⟪w u, rem u⟫))
    (a := tstar) (b := t) (lam := 0)
    ((hw_cont.mono hsub_t).norm.pow 2)
    (fun s hs ↦ (hw_sq_deriv s (htstar.1.trans hs.1)).mono
      (Ici_subset_Ici.mpr (htstar.1.trans hs.1)))
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := htstar.1.trans hs.1
      have hws_ge : Rφy ≤ ‖w s‖ := by linarith [hge_Rφy s (Ico_subset_Icc_self hs)]
      have hφs_ge : Φ₁ ≤ φ s := by
        by_contra hlt
        have hlt' : φ s < Φ₁ := lt_of_not_ge hlt
        have hφ_abs : |φ s| ≤ max |φ 0| Φ₁ := by
          rw [abs_le]
          refine ⟨?_, hlt'.le.trans (le_max_right _ _)⟩
          linarith [neg_abs_le (φ 0), hφ_mono le_rfl hs0 hs0, le_max_left |φ 0| Φ₁]
        have hw_bd : ‖w s‖ ≤ Bφy₀ := by
          dsimp [w]
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hφ_abs (hBy_bd s hs0) (norm_nonneg _)
            (le_trans (abs_nonneg _) (le_max_left _ _))
        have hBφy₀_lt : Bφy₀ < Rφy := by
          have : Bφy₀ + 1 ≤ Rφy := (le_max_left _ _).trans (le_max_right _ _)
          linarith
        linarith
      have hφs_pos : 0 < φ s := lt_of_lt_of_le zero_lt_one (hΦ₁_ge_one.trans hφs_ge)
      have hγ_le : γ * ‖y s‖ ^ 2 ≤ (1 / 2 : ℝ) * (φ s) ^ 2 := by
        have hy_sq : ‖y s‖ ^ 2 ≤ By ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (y s), hBy_nn]) (hBy_bd s hs0)
        have hΦ₁_le_sq : Φ₁ ^ 2 ≤ (φ s) ^ 2 := by nlinarith
        nlinarith [hcl.2.2.2.1]
      have hw_norm_sq : ‖w s‖ ^ 2 = (φ s) ^ 2 * ‖y s‖ ^ 2 := by
        dsimp [w]
        rw [norm_smul, Real.norm_of_nonneg hφs_pos.le, mul_pow]
      have hterm1 : φ s * (γ * ‖y s‖ ^ 2 - (φ s) ^ 2) * ‖y s‖ ^ 2 ≤
          -(1 / 2 : ℝ) * φ s * ‖w s‖ ^ 2 := by
        have hd : γ * ‖y s‖ ^ 2 - (φ s) ^ 2 ≤ -(1 / 2 : ℝ) * (φ s) ^ 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hd hφs_pos.le
        have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖y s‖)
        calc φ s * (γ * ‖y s‖ ^ 2 - (φ s) ^ 2) * ‖y s‖ ^ 2
          _ ≤ φ s * (-(1 / 2 : ℝ) * (φ s) ^ 2) * ‖y s‖ ^ 2 := hmul2
          _ = -(1 / 2 : ℝ) * φ s * ((φ s) ^ 2 * ‖y s‖ ^ 2) := by ring
          _ = -(1 / 2 : ℝ) * φ s * ‖w s‖ ^ 2 := by rw [hw_norm_sq]
      have hterm2 : φ s * ⟪w s, rem s⟫ ≤ φ s * (‖w s‖ * Crem) := by
        refine mul_le_mul_of_nonneg_left ?_ hφs_pos.le
        exact (abs_real_inner_le_norm (w s) (rem s)).trans' (le_abs_self _) |>.trans
          (mul_le_mul_of_nonneg_left (hrem_bd s hs0) (norm_nonneg _))
      have h2Crem : 2 * Crem ≤ ‖w s‖ := by
        have : 2 * Crem + 1 ≤ Rφy := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have hsum_nonpos :
          φ s * (γ * ‖y s‖ ^ 2 - (φ s) ^ 2) * ‖y s‖ ^ 2 + φ s * ⟪w s, rem s⟫ ≤ 0 := by
        have hcomb : -(1 / 2 : ℝ) * φ s * ‖w s‖ ^ 2 + φ s * (‖w s‖ * Crem) =
            (1 / 2 : ℝ) * φ s * ‖w s‖ * (2 * Crem - ‖w s‖) := by ring
        have hnonpos : (1 / 2 : ℝ) * φ s * ‖w s‖ * (2 * Crem - ‖w s‖) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg (by positivity) hφs_pos.le) (norm_nonneg _))
            (sub_nonpos.mpr h2Crem)
        linarith
      simpa only [neg_zero, zero_mul] using mul_nonpos_of_nonneg_of_nonpos zero_le_two hsum_nonpos)
    ⟨htstar.2.le, le_rfl⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle0
  nlinarith [hw_tstar, norm_nonneg (w t)]

private lemma uniformContinuousOn_stateVec_of_sigma_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0))
    (hσ_bd : ∃ Bσ : ℝ, ∀ t ≥ (0 : ℝ), ‖σ t‖ ≤ Bσ) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    UniformContinuousOn (stateVec d x) (Ici 0) := by
  obtain ⟨Bz, _, Bθh, hBz_nn, _, hBθh_nn, hBz_bd, _, hBθh_bd, _⟩ :=
    hcl.aux_bounded_and_l2 hF hσ hxr
  obtain ⟨Be, Bξ, BF, _, hBe_nn, hBξ_nn, hBF_nn, _, hBe_bd, hBξ_bd, hBF_bd, _⟩ :=
    hcl.trackingError_and_state_bounded hF hσ hxr hxr_bd hΔ_bd
  obtain ⟨Rφy, hRφy_nn, hRφy_bd⟩ := hcl.slidingOutput_scaled_bounded hF hσ hxr hxr_bd hΔ_bd
  obtain ⟨Bσ, hBσ⟩ := hσ_bd
  let Bσ' : ℝ := max Bσ 0
  obtain ⟨BFr, hBFr_nn, hBFr_bd⟩ := exists_bound_F_of_stateVec_bounded hF hxr_bd
  let Bg : ℝ := (BF + BFr) * Bθh + κ
  have hBg_nn : 0 ≤ Bg := by
    have hκ := hcl.2.1.le
    positivity
  let Bxd' : ℝ := BF * ‖θ‖ + Bσ' + k * Bz + (∑ j : Fin d, |lam j|) * Be + Rφy + Bg * Real.sqrt p
  let Mx : ℝ := max Bξ Bxd'
  have hMx_nn : 0 ≤ Mx := le_trans hBξ_nn (le_max_left _ _)
  have hxd_bd : ∀ t ≥ (0 : ℝ),
      ‖WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
        adaptiveControl d F σ xr lam k κ ε x θhat φ t‖ ≤ Bxd' := fun t ht ↦ by
    have h1 : ‖WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp)‖ ≤ BF * ‖θ‖ :=
      (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (hBF_bd t ht) (norm_nonneg _))
    have h2 : ‖σ t‖ ≤ Bσ' := (hBσ t ht).trans (le_max_left _ _)
    have h3 : ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)‖ ≤ k * Bz := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hcl.1.le]
      exact mul_le_mul_of_nonneg_left (hBz_bd t ht) hcl.1.le
    have h4 : ‖∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t‖ ≤
        (∑ j : Fin d, |lam j|) * Be := by
      calc ‖∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t‖
        _ ≤ ∑ j : Fin d, ‖lam j • trackingError x xr (j.1 + 1) t‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |lam j| * ‖trackingError x xr (j.1 + 1) t‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin d, |lam j| * Be :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (hBe_bd (j.1 + 1) j.2 t ht) (abs_nonneg _)
        _ = (∑ j : Fin d, |lam j|) * Be := (Finset.sum_mul _ _ _).symm
    have hg_bd : adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t ≤ Bg := by
      rw [adaptiveGain_def]
      have hF_bd : ‖F (stateVec d x t) - F (stateVec d xr t)‖ ≤ BF + BFr :=
        (norm_sub_le _ _).trans (add_le_add (hBF_bd t ht) (hBFr_bd t ht))
      have hmul := (norm_toLp_mulVec_le _ _).trans
        (mul_le_mul hF_bd (hBθh_bd t ht) (norm_nonneg _) (by positivity))
      linarith
    have hg_nn : 0 ≤ adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t := by
      rw [adaptiveGain_def]
      linarith [norm_nonneg (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ
        (θhat t).ofLp)), hcl.2.1]
    have h5 : ‖adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
        satVec ε (slidingOutput lam x xr t)‖ ≤ Bg * Real.sqrt p := by
      rw [norm_smul, Real.norm_of_nonneg hg_nn]
      exact mul_le_mul hg_bd (norm_satVec_le_sqrt ε _) (norm_nonneg _) hBg_nn
    have h6 : ‖adaptiveFeedback F xr lam κ ε x θhat φ t‖ ≤
        (∑ j : Fin d, |lam j|) * Be + Rφy + Bg * Real.sqrt p := by
      rw [adaptiveFeedback_def]
      have hsub1 := norm_sub_le (-∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t -
        φ t • slidingOutput lam x xr t)
        (adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
          satVec ε (slidingOutput lam x xr t))
      have hsub2 := norm_sub_le (-∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t)
        (φ t • slidingOutput lam x xr t)
      rw [norm_neg] at hsub2
      linarith [hRφy_bd t ht]
    have hu : ‖adaptiveControl d F σ xr lam k κ ε x θhat φ t‖ ≤
        k * Bz + ((∑ j : Fin d, |lam j|) * Be + Rφy + Bg * Real.sqrt p) := by
      rw [adaptiveControl_def]
      exact (norm_add_le _ _).trans (add_le_add h3 h6)
    calc ‖WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
          adaptiveControl d F σ xr lam k κ ε x θhat φ t‖
      _ ≤ ‖WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp)‖ + ‖σ t‖ +
          ‖adaptiveControl d F σ xr lam k κ ε x θhat φ t‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ Bxd' := by dsimp [Bxd']; linarith
  have hx_lip : ∀ j ≤ d, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      ‖x j s - x j t‖ ≤ Mx * |s - t| := fun j hj s hs t ht ↦ by
    rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
    · simpa only [Real.norm_eq_abs, norm_sub_rev] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          hcl.2.2.2.2.2.2.2.1 (fun r hr ↦ (hxd_bd r hr).trans (le_max_right _ _)) ht hs
    · have hbd_j : ∀ r ∈ Ici (0 : ℝ), ‖x (j + 1) r‖ ≤ Mx := fun r hr ↦
        ((norm_le_stateVec x r hjlt).trans (hBξ_bd r hr)).trans (le_max_left _ _)
      simpa only [Real.norm_eq_abs, norm_sub_rev] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (hcl.2.2.2.2.2.2.1 j hjlt) hbd_j ht hs
  refine (LipschitzOnWith.uniformContinuousOn (K := Real.toNNReal (Real.sqrt (d + 1) * Mx)) ?_)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hsub_sv : stateVec d x s - stateVec d x t =
      stateVec d (fun j _ ↦ x j s - x j t) s := by
    ext ⟨k, i⟩
    simp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hsub_sv, norm_sq_stateVec]
  calc ∑ j : Fin (d + 1), ‖x j.1 s - x j.1 t‖ ^ 2
    _ ≤ ∑ _j : Fin (d + 1), (Mx * |s - t|) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have h := hx_lip j.1 (Nat.lt_succ_iff.mp j.2) s hs t ht
        nlinarith [norm_nonneg (x j.1 s - x j.1 t)]
    _ = (d + 1 : ℝ) * (Mx ^ 2 * |s - t| ^ 2) := by simp [mul_pow]
    _ = (d + 1 : ℝ) * Mx ^ 2 * |s - t| ^ 2 := by ring

/-- **Step 1 auxiliary derivative convergence (`\eqref{limdz}`, `\eqref{zdot2}`)**: when `σ` is
additionally uniformly bounded on `[0, ∞)`, `z̃'(t) = -k z̃(t) - F(ξ(t)) θ̃(t) → 0` and
`F(ξ(t)) θ̃(t) → 0` as `t → +∞`. -/
theorem IsClosedLoop.tendsto_auxDeriv_and_regressor_zero {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0))
    (hσ_bd : ∃ Bσ : ℝ, ∀ t ≥ (0 : ℝ), ‖σ t‖ ≤ Bσ) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    Tendsto (fun t ↦ (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) -
        WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp))
        atTop (𝓝 0) := by
  have hFc : Continuous F := hF.continuous
  obtain ⟨Bz, Bθ, _, hBz_nn, hBθ_nn, _, hBz_bd, hBθ_bd, _, _⟩ :=
    hcl.aux_bounded_and_l2 hFc hσ hxr
  obtain ⟨_, Bξ, BF, Bz', _, hBξ_nn, hBF_nn, hBz'_nn, _, hBξ_bd, hBF_bd, hBz'_bd⟩ :=
    hcl.trackingError_and_state_bounded hFc hσ hxr hxr_bd hΔ_bd
  have hhz := hcl.tendsto_aux_zero hFc hσ hxr hxr_bd hΔ_bd
  have hxi_uc := uniformContinuousOn_stateVec_of_sigma_bounded hFc hσ hσ_bd hxr hxr_bd hΔ_bd hcl
  let zt : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0
  let zd : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦
    (-k) • zt t - WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)
  have hzt_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt zt (zd t) (Ici 0) t := fun t ht ↦
    IsClosedLoop.hasDerivWithinAt_aux hFc hσ hxr hcl ht
  have hzt_uc : UniformContinuousOn zt (Ici 0) := by
    refine LipschitzOnWith.uniformContinuousOn (K := Real.toNNReal Bz') ?_
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [Real.coe_toNNReal _ hBz'_nn, dist_eq_norm, Real.dist_eq]
    simpa only [Real.norm_eq_abs, norm_sub_rev] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hzt_deriv
        (fun r hr ↦ hBz'_bd r hr) ht hs
  have htht_uc : UniformContinuousOn (fun t ↦ θhat t - θ) (Ici 0) := by
    let Bt' : ℝ := ‖S‖ * (BF * Bz)
    have hBt'_nn : 0 ≤ Bt' := by positivity
    refine LipschitzOnWith.uniformContinuousOn (K := Real.toNNReal Bt') ?_
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [Real.coe_toNNReal _ hBt'_nn, dist_eq_norm, Real.dist_eq]
    have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ θhat u - θ)
        (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x r))ᵀ *ᵥ (zt r).ofLp))) (Ici 0) r :=
      fun r hr ↦ (hcl.2.2.2.2.2.2.2.2.1 r hr).sub_const θ
    have hbd : ∀ r ∈ Ici (0 : ℝ),
        ‖WithLp.toLp 2 (S *ᵥ ((F (stateVec d x r))ᵀ *ᵥ (zt r).ofLp))‖ ≤ Bt' := fun r hr ↦ by
      have h1 := norm_toLp_mulVec_le S (WithLp.toLp 2 ((F (stateVec d x r))ᵀ *ᵥ (zt r).ofLp))
      have h2 := norm_toLp_mulVec_le (F (stateVec d x r))ᵀ (zt r)
      rw [norm_l2OpNorm_transpose] at h2
      have h3 : ‖(F (stateVec d x r))‖ * ‖zt r‖ ≤ BF * Bz :=
        mul_le_mul (hBF_bd r hr) (hBz_bd r hr) (norm_nonneg _) hBF_nn
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _))
    simpa only [Real.norm_eq_abs, norm_sub_rev] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd ht hs
  have hFx_uc : UniformContinuousOn (fun t ↦ F (stateVec d x t)) (Ici 0) := by
    obtain ⟨KF, hKF⟩ :=
      (hF.locallyLipschitzOn.mono (subset_univ _)).exists_lipschitzOnWith_of_compact
        (isCompact_closedBall 0 Bξ)
    have hF_uc : UniformContinuousOn F (closedBall 0 Bξ) := hKF.uniformContinuousOn
    exact hF_uc.comp hxi_uc fun t ht ↦ mem_closedBall_zero_iff.mpr (hBξ_bd t ht)
  have hmul_uc : UniformContinuousOn
      (fun t ↦ WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)) (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro η hη
    obtain ⟨δ₁, hδ₁, hF_delta⟩ := Metric.uniformContinuousOn_iff.mp hFx_uc
      (η / (2 * (Bθ + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, ht_delta⟩ := Metric.uniformContinuousOn_iff.mp htht_uc
      (η / (2 * (BF + 1))) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs t ht hst ↦ ?_⟩
    rw [dist_eq_norm]
    have hsplit : WithLp.toLp 2 (F (stateVec d x s) *ᵥ (θhat s - θ).ofLp) -
          WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp) =
        WithLp.toLp 2 ((F (stateVec d x s) - F (stateVec d x t)) *ᵥ (θhat s - θ).ofLp) +
          WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat s - θ - (θhat t - θ)).ofLp) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h1 := norm_toLp_mulVec_le (F (stateVec d x s) - F (stateVec d x t)) (θhat s - θ)
    have h2 := norm_toLp_mulVec_le (F (stateVec d x t)) (θhat s - θ - (θhat t - θ))
    have hF_d : ‖F (stateVec d x s) - F (stateVec d x t)‖ < η / (2 * (Bθ + 1)) := by
      simpa [dist_eq_norm] using hF_delta s hs t ht (hst.trans_le (min_le_left _ _))
    have ht_d : ‖θhat s - θ - (θhat t - θ)‖ < η / (2 * (BF + 1)) := by
      simpa [dist_eq_norm] using ht_delta s hs t ht (hst.trans_le (min_le_right _ _))
    have hterm1 : ‖WithLp.toLp 2 ((F (stateVec d x s) - F (stateVec d x t)) *ᵥ
        (θhat s - θ).ofLp)‖ < η / 2 := by
      have hm := h1.trans (mul_le_mul_of_nonneg_left (hBθ_bd s hs) (norm_nonneg _))
      have hm2 : ‖F (stateVec d x s) - F (stateVec d x t)‖ * Bθ <
          (η / (2 * (Bθ + 1))) * (Bθ + 1) := by
        nlinarith [norm_nonneg (F (stateVec d x s) - F (stateVec d x t))]
      have hEq : η / (2 * (Bθ + 1)) * (Bθ + 1) = η / 2 := by
        have hpos : (0 : ℝ) < Bθ + 1 := by linarith
        field_simp [hpos.ne']
      linarith
    have hterm2 :
        ‖WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat s - θ - (θhat t - θ)).ofLp)‖ < η / 2 := by
      have hm := h2.trans (mul_le_mul_of_nonneg_right (hBF_bd t ht) (norm_nonneg _))
      have hm2 : BF * ‖θhat s - θ - (θhat t - θ)‖ < (BF + 1) * (η / (2 * (BF + 1))) := by
        nlinarith [norm_nonneg (θhat s - θ - (θhat t - θ))]
      have hEq : (BF + 1) * (η / (2 * (BF + 1))) = η / 2 := by
        have hpos : (0 : ℝ) < BF + 1 := by linarith
        field_simp [hpos.ne']
      linarith
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hzd_uc : UniformContinuousOn zd (Ici 0) := by
    have hk_uc : UniformContinuousOn (fun t ↦ (-k) • zt t) (Ici 0) :=
      (UniformContinuous.const_smul uniformContinuous_id (-k)).comp_uniformContinuousOn hzt_uc
    rw [Metric.uniformContinuousOn_iff] at hk_uc hmul_uc ⊢
    intro η hη
    obtain ⟨δ₁, hδ₁, hk_d⟩ := hk_uc (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, hm_d⟩ := hmul_uc (η / 2) (half_pos hη)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs t ht hst ↦ ?_⟩
    have h1 := hk_d s hs t ht (hst.trans_le (min_le_left _ _))
    have h2 := hm_d s hs t ht (hst.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h1 h2 ⊢
    have hsub : zd s - zd t = ((-k) • zt s - (-k) • zt t) -
        (WithLp.toLp 2 (F (stateVec d x s) *ᵥ (θhat s - θ).ofLp) -
          WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)) := by
      dsimp [zd]; abel
    rw [hsub]
    exact (norm_sub_le _ _).trans_lt (add_lt_add h1 h2 |>.trans_eq (add_halves η))
  have hzd_lim : Tendsto zd atTop (𝓝 0) :=
    tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (continuousOn_Ici_of_hasDerivWithinAt hzt_deriv) hhz
      (fun t ht ↦ (hzt_deriv t ht).mono (Ici_subset_Ici.mpr ht)) hzd_uc
  have hF_lim : Tendsto (fun t ↦ WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp))
      atTop (𝓝 0) := by
    have heq : (fun t ↦ WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)) =
        fun t ↦ (-k) • zt t - zd t := by
      ext t i
      simp [zd, zt]
    rw [heq]
    simpa only [smul_zero, sub_zero] using ((hhz.const_smul (-k)).sub hzd_lim)
  exact ⟨hzd_lim, hF_lim⟩

end AuxDerivConvergence

end Papers.arxiv_2307_09806
