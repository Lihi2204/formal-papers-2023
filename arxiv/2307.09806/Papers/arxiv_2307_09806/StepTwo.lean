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

public import Papers.arxiv_2307_09806.StepOne

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Theorem 1 (Part 1, Step 2): Tracking Convergence, Noninvasiveness, and Input-Gain Extension

This module completes Part 1 of Theorem 1 in Rezaee–Renson (arXiv:2307.09806) in the full
generality of any locally Lipschitz `F`, continuous excitation `σ`, and bounded `C^{d+1}`
reference signal `xr` matching a natural response of the uncontrolled system:

1. **State-vector and natural-response helpers**: coordinate characterization
   `Papers.arxiv_2307_09806.stateVec_eq_iff`, the natural-response integral identity
   `Papers.arxiv_2307_09806.IsNaturalResponse.integral_sub_eq`, and zero mismatch on agreeing
   state trajectories
   `Papers.arxiv_2307_09806.IsSmoothRef.refMismatch_eq_zero_of_isNaturalResponse`.
2. **Hurwitz companion tracking-error convergence**: purely from Hurwitz stability of `lam`,
   `y(t) → 0` (or `y ≡ 0` on `[0, ∞)`) implies `e^{(j)}(t) → 0` for all `j ≤ d`.
3. **Lyapunov 2 (`W = ‖y‖²/2 + (φ - φ*)²/(2γ) + v²/2`) via `companionISSFilter`**: boundedness of
   `φ`, `L²([0, ∞))` integrability of `y`, and `y(t) → 0` via `BarbalatSplit` without requiring
   `σ` to be uniformly bounded.
4. **Part 1 convergence and noninvasiveness**: `e^{(j)}(t) → 0`, `ξ(t) - ξ^r(t) → 0` (or
   `ξ(t) - ξ*(t) → 0`), bounded `φ(t)`, and bounded vanishing control `u'(t) → 0`.
5. **Invertible input-gain extension**: unique inversion of `B u(t) = σ(t) + u'(t)` and
   reduction of `B`-gain closed-loop plants to `Papers.arxiv_2307_09806.IsClosedLoop`.

## Main declarations

* `Papers.arxiv_2307_09806.stateVec_eq_iff`,
  `Papers.arxiv_2307_09806.IsNaturalResponse.integral_sub_eq`,
  `Papers.arxiv_2307_09806.IsSmoothRef.refMismatch_eq_zero_of_isNaturalResponse`.
* `Papers.arxiv_2307_09806.trackingError_tendsto_zero_of_slidingOutput_tendsto_zero`,
  `Papers.arxiv_2307_09806.trackingError_tendsto_zero_of_slidingSurface`.
* `Papers.arxiv_2307_09806.IsClosedLoop.phi_bounded_and_sliding_l2`,
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_slidingOutput_zero`.
* `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part1`,
  `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part1_of_isNaturalResponse`.
* `Papers.arxiv_2307_09806.exists_adaptiveInput_of_isUnit_inputGain`,
  `Papers.arxiv_2307_09806.isClosedLoop_of_inputGain`.

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Section 3 (`\label{SecProblem}`, lines 215–216): invertible input-gain `B u(t)` extension.
- Eq. `\eqref{xstarnm1}` (line 257): `Papers.arxiv_2307_09806.IsNaturalResponse.integral_sub_eq`.
- Remark 3 (lines 516–518):
  `Papers.arxiv_2307_09806.trackingError_tendsto_zero_of_slidingSurface`.
- Theorem 1, Proof Part 1 Step 2 (`\label{theoremmain}`, `\label{ztilde4}`–`\label{obj}`,
  lines 304–309 and 404–474): `Papers.arxiv_2307_09806.IsClosedLoop.phi_bounded_and_sliding_l2`,
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_slidingOutput_zero`,
  `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part1`,
  `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part1_of_isNaturalResponse`.

## Formalization Notes

- In `docsiamonline.tex` (lines 410–414), Step 2 deduces `z̃'(t) → 0` from `z̃(t) → 0`, which relies
  on boundedness of `σ(t)` (isolated in
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_auxDeriv_and_regressor_zero` in
  `StepOne.lean`). Replacing `z̃'(t)` in the second Lyapunov analysis by the `CompanionISS`
  exponential filter `v(t)` yields `φ` boundedness, `y ∈ L²([0, ∞))`, `y(t) → 0`, tracking,
  and noninvasiveness for arbitrary continuous `σ` without assuming `σ` bounded.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

open ODE

namespace Papers.arxiv_2307_09806

/-! ### 1. State Vector Equivalence, Natural Response Integral, and Zero Mismatch -/

section RefAndNatural

/-- Equality of stacked state vectors `stateVec d x t = stateVec d y t` holds if and only if
`x j t = y j t` for every derivative order `j ≤ d`. -/
theorem stateVec_eq_iff {p d : ℕ} {x y : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {t : ℝ} :
    stateVec d x t = stateVec d y t ↔ ∀ j ≤ d, x j t = y j t := by
  constructor
  · intro h j hj
    ext i
    let k : Fin (d + 1) := ⟨d - j, by omega⟩
    have hk : d - k.1 = j := by dsimp [k]; omega
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1) × Fin p) ↦ v (k, i)) h
    simpa only [stateVec_apply, hk] using hcoord
  · intro h
    ext ⟨k, i⟩
    simp only [stateVec_apply, h (d - k.1) (Nat.sub_le d k.1)]

/-- Natural-response integral equation on `[0, t]`: for any continuous `F` and `σ`, a natural
response `xstar` satisfies
`xstar d 0 = xstar d t - ∫ τ in 0..t, (F (stateVec d xstar τ) θ + σ τ)`. -/
theorem IsNaturalResponse.integral_sub_eq {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0))
    (hx : IsNaturalResponse d F θ σ xstar) {t : ℝ} (ht : 0 ≤ t) :
    xstar d 0 = xstar d t -
      ∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 (F (stateVec d xstar τ) *ᵥ θ.ofLp) + σ τ) := by
  have hcc : ContinuousOn (xstar d) (Icc 0 t) :=
    (hx.continuousOn le_rfl).mono Icc_subset_Ici_self
  have hd : ∀ τ ∈ Ioo 0 t,
      HasDerivWithinAt (xstar d)
        (WithLp.toLp 2 (F (stateVec d xstar τ) *ᵥ θ.ofLp) + σ τ) (Ioi τ) τ := fun τ hτ ↦
    ((isNaturalResponse_iff.mp hx).2 τ hτ.1.le).mono (fun _ hu ↦ hτ.1.le.trans hu.le)
  have hFxi : ContinuousOn (fun τ ↦ F (stateVec d xstar τ)) (Ici 0) :=
    hF.continuousOn.comp (continuousOn_stateVec fun j hj ↦ hx.continuousOn hj)
      (mapsTo_univ _ _)
  have hint_cont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2 (F (stateVec d xstar τ) *ᵥ θ.ofLp) + σ τ) (Ici 0) :=
    (continuousOn_toLp_matrix_mulVec hFxi continuousOn_const).add hσ
  have hint : IntervalIntegrable
      (fun τ ↦ WithLp.toLp 2 (F (stateVec d xstar τ) *ᵥ θ.ofLp) + σ τ) volume 0 t :=
    (hint_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcc hd hint
  rw [hftc, sub_sub_cancel]

/-- If a `C^{d+1}` reference `xr` matches a natural response `xstar` on `[0, ∞)` at all state
orders `0..d`, then `refMismatch d F θ σ xr t = 0` for all `t ≥ 0`. -/
theorem IsSmoothRef.refMismatch_eq_zero_of_isNaturalResponse {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hxr : IsSmoothRef d xr) (hxstar : IsNaturalResponse d F θ σ xstar)
    (hstate : ∀ t ≥ (0 : ℝ), stateVec d xr t = stateVec d xstar t) :
    ∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0 := by
  have hxd_eq : EqOn (xr d) (xstar d) (Ici 0) := fun s hs ↦
    (stateVec_eq_iff.mp (hstate s hs)) d le_rfl
  intro t ht
  have hdr := (isSmoothRef_iff.mp hxr).1 d le_rfl t ht
  have hdn : HasDerivWithinAt (xr d)
      (WithLp.toLp 2 (F (stateVec d xstar t) *ᵥ θ.ofLp) + σ t) (Ici 0) t :=
    ((isNaturalResponse_iff.mp hxstar).2 t ht).congr hxd_eq (hxd_eq ht)
  have heq : xr (d + 1) t = WithLp.toLp 2 (F (stateVec d xstar t) *ᵥ θ.ofLp) + σ t :=
    (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hdr hdn
  rw [refMismatch_def, heq, hstate t ht, sub_self]

end RefAndNatural

/-! ### 2. Hurwitz Companion Convergence of Tracking Errors -/

section TrackingConvergence

private lemma trackingError_hasDerivAt_ge_one {p d : ℕ}
    {x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : ∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (x j) (x (j + 1) t) (Ici 0) t)
    (hxr : IsSmoothRef d xr) :
    ∀ j : Fin d, ∀ s ≥ (1 : ℝ),
      HasDerivAt (fun t ↦ trackingError x xr j.castSucc.1 t)
        (trackingError x xr j.succ.1 s) s := by
  intro j s hs
  have hs0 : 0 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  have hxd := hx j.1 j.2 s hs0
  have hxrd := (isSmoothRef_iff.mp hxr).1 j.1 j.2.le s hs0
  have hd_within : HasDerivWithinAt (fun t ↦ trackingError x xr j.1 t)
      (trackingError x xr (j.1 + 1) s) (Ici 0) s := by
    have hsub := hxd.sub hxrd
    refine hsub.congr (fun t _ ↦ (trackingError_def x xr j.1 t).symm) ?_
    exact (trackingError_def x xr j.1 s).symm
  exact hd_within.hasDerivAt (Ici_mem_nhds hspos)

/-- **Hurwitz sliding convergence**: if `monicFromCoeffs lam` has all complex roots in the open
left half-plane, `x j` differentiates to `x (j + 1)` on `[0, ∞)` for `j < d`, `xr` is `C^{d+1}`,
and `slidingOutput lam x xr` is continuous on `[0, ∞)` and tends to `0` at `+∞`, then every
tracking error `trackingError x xr j` (`j ≤ d`) tends to `0` at `+∞`. -/
theorem trackingError_tendsto_zero_of_slidingOutput_tendsto_zero {p d : ℕ}
    {lam : Fin d → ℝ}
    (hroots : ∀ z : ℂ, Polynomial.aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0)
    {x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : ∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (x j) (x (j + 1) t) (Ici 0) t)
    (hxr : IsSmoothRef d xr)
    (hy_cont : ContinuousOn (slidingOutput lam x xr) (Ici 0))
    (hy_lim : Tendsto (slidingOutput lam x xr) atTop (𝓝 0)) :
    ∀ j ≤ d, Tendsto (trackingError x xr j) atTop (𝓝 0) := by
  let e : Fin (d + 1) → ℝ → EuclideanSpace ℝ (Fin p) := fun k t ↦ trackingError x xr k.1 t
  have hy_eq : companionOutput lam e = slidingOutput lam x xr :=
    funext fun t ↦ (slidingOutput_def lam x xr t).symm
  have hy_norm : Tendsto (fun t ↦ ‖companionOutput lam e t‖) atTop (𝓝 0) :=
    (hy_eq ▸ tendsto_zero_iff_norm_tendsto_zero.mp hy_lim)
  have hlim_all := tendsto_zero_of_companion_hurwitz_tendsto_zero hroots
    (trackingError_hasDerivAt_ge_one hx hxr)
    (hy_eq ▸ hy_cont.mono (Ici_subset_Ici.mpr zero_le_one)) hy_norm
  intro j hj
  exact hlim_all ⟨j, Nat.lt_succ_of_le hj⟩

/-- **Exact sliding-surface tracking**: if `monicFromCoeffs lam` is Hurwitz stable,
`x j` differentiates to `x (j + 1)` on `[0, ∞)` for `j < d`, `xr` is `C^{d+1}`, and
`slidingOutput lam x xr t = 0` for all `t ≥ 0`, then every tracking error `trackingError x xr j`
(`j ≤ d`) tends to `0` at `+∞`. -/
theorem trackingError_tendsto_zero_of_slidingSurface {p d : ℕ}
    {lam : Fin d → ℝ}
    (hroots : ∀ z : ℂ, Polynomial.aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0)
    {x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : ∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (x j) (x (j + 1) t) (Ici 0) t)
    (hxr : IsSmoothRef d xr)
    (hy_zero : ∀ t ≥ (0 : ℝ), slidingOutput lam x xr t = 0) :
    ∀ j ≤ d, Tendsto (trackingError x xr j) atTop (𝓝 0) :=
  trackingError_tendsto_zero_of_slidingOutput_tendsto_zero hroots hx hxr
    (continuousOn_const.congr fun t ht ↦ hy_zero t ht)
    (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hy_zero t ht).symm))

end TrackingConvergence

/-! ### 3. Lyapunov 2 Analysis (`φ` Boundedness, `y ∈ L²`, and `y → 0`) -/

section LyapunovTwo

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

private lemma monotoneOn_phi_of_closedLoop {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hxr : IsSmoothRef d xr) (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    MonotoneOn φ (Ici 0) := by
  have hcont := hcl.continuousOn_all hxr
  have hcl_f := isClosedLoop_iff.mp hcl
  have hγ_nn : 0 ≤ γ := hcl_f.2.2.2.1.le
  have hφ_d := hcl_f.2.2.2.2.2.2.2.2.2
  intro a ha b _ hab
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -φ s)
    (V' := fun s ↦ -(γ * ‖slidingOutput lam x xr s‖ ^ 2)) (a := a) (b := b) (lam := 0)
    (hcont.2.2.1.neg.mono (fun _ hs ↦ ha.trans hs.1))
    (fun s hs ↦ ((hφ_d s (ha.trans hs.1)).neg).mono (Ici_subset_Ici.mpr (ha.trans hs.1)))
    (fun s _ ↦ by
      rw [neg_zero, zero_mul, neg_nonpos]
      exact mul_nonneg hγ_nn (sq_nonneg _))
    ⟨hab, le_rfl⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, neg_le_neg_iff] at hle
  exact hle

/-- **Step 2 Lyapunov boundedness and `L²([0, ∞))` integrability**: for any locally Lipschitz
`F`, continuous excitation `σ`, and bounded `C^{d+1}` reference `xr` with zero mismatch, the
adaptive gain `φ` stays uniformly bounded on `[0, ∞)` and `t ↦ ‖slidingOutput lam x xr t‖ ^ 2`
is integrable on `[0, ∞)`. -/
theorem IsClosedLoop.phi_bounded_and_sliding_l2 {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ : ∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    (∃ Bφ : ℝ, 0 ≤ Bφ ∧ ∀ t ≥ (0 : ℝ), |φ t| ≤ Bφ) ∧
      IntegrableOn (fun t ↦ ‖slidingOutput lam x xr t‖ ^ 2) (Ici 0) volume := by
  have hFc : Continuous F := hF.continuous
  have hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ :=
    ⟨0, fun t ht ↦ by rw [hΔ t ht, norm_zero]⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hl2⟩ := hcl.aux_bounded_and_l2 hFc hσ hxr
  obtain ⟨_, Bξ, _, _, _, _, _, _, _, hBξ_bd, _, _⟩ :=
    hcl.trackingError_and_state_bounded hFc hσ hxr hxr_bd hΔ_bd
  obtain ⟨Br, hBr⟩ := hxr_bd
  have hcl_f := isClosedLoop_iff.mp hcl
  have hk : 0 < k := hcl_f.1
  have hκ : 0 < κ := hcl_f.2.1
  have hγ : 0 < γ := hcl_f.2.2.2.1
  have hlam := hcl_f.2.2.2.2.2.1
  have hx_lt := hcl_f.2.2.2.2.2.2.1
  have hφ_d := hcl_f.2.2.2.2.2.2.2.2.2
  have hcont := hcl.continuousOn_all hxr
  let R : ℝ := max Bξ (max Br 0)
  obtain ⟨LF, hLF⟩ :=
    (hF.locallyLipschitzOn.mono (subset_univ _)).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) R)
  let y : ℝ → EuclideanSpace ℝ (Fin p) := slidingOutput lam x xr
  let e : Fin (d + 1) → ℝ → EuclideanSpace ℝ (Fin p) := fun j t ↦ trackingError x xr j.1 t
  have hy_eq : companionOutput lam e = y :=
    funext fun t ↦ (slidingOutput_def lam x xr t).symm
  have hy_cont_1 : ContinuousOn y (Ici 1) := hcont.2.2.2.mono (Ici_subset_Ici.mpr zero_le_one)
  obtain ⟨K₀, K₁, α, hK₀, hK₁, hα, hfilt⟩ := exists_companionISS_filter_bound (ι := Fin p) hlam
  let v : ℝ → ℝ := companionISSFilter α y 1
  have he_deriv : ∀ j : Fin d, ∀ s ≥ (1 : ℝ), HasDerivAt (e j.castSucc) (e j.succ s) s :=
    trackingError_hasDerivAt_ge_one hx_lt hxr
  have hv_bd : ∀ t ≥ (1 : ℝ), ∀ j : Fin (d + 1),
      ‖e j t‖ ≤ K₀ * Real.exp (-α * (t - 1)) * ‖companionErrorVec e 1‖ + K₁ * v t + ‖y t‖ :=
    fun t ht j ↦ by
      simpa only [hy_eq] using
        hfilt e 1 he_deriv (hy_eq.symm ▸ hy_cont_1) j t ht
  let C₀ : ℝ := (LF : ℝ) * Real.sqrt (d + 1) * ‖θ‖
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let C_exp : ℝ := C₀ * K₀ * ‖companionErrorVec e 1‖
  have hC_exp_nn : 0 ≤ C_exp := by positivity
  let h_exp : ℝ → ℝ := fun t ↦ C_exp * Real.exp (-α * (t - 1))
  have hh_exp_nn : ∀ t, 0 ≤ h_exp t := fun t ↦ mul_nonneg hC_exp_nn (Real.exp_pos _).le
  have hFdiff_bd : ∀ t ≥ (1 : ℝ),
      ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)‖ ≤
        h_exp t + C₀ * K₁ * v t + C₀ * ‖y t‖ := fun t ht ↦ by
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hmx : stateVec d x t ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) R := by
      rw [mem_closedBall_zero_iff]
      exact (hBξ_bd t ht0).trans (le_max_left _ _)
    have hmr : stateVec d xr t ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) R := by
      rw [mem_closedBall_zero_iff]
      exact (hBr t ht0).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hF_lip : ‖F (stateVec d x t) - F (stateVec d xr t)‖ ≤
        (LF : ℝ) * ‖stateVec d x t - stateVec d xr t‖ := by
      simpa only [dist_eq_norm] using hLF.dist_le_mul (stateVec d x t) hmx (stateVec d xr t) hmr
    let M : ℝ := K₀ * Real.exp (-α * (t - 1)) * ‖companionErrorVec e 1‖ + K₁ * v t + ‖y t‖
    have hM_nn : 0 ≤ M := by
      have hv_nn : 0 ≤ v t := companionISSFilter_nonneg ht
      positivity
    have hst_bd : ‖stateVec d x t - stateVec d xr t‖ ≤ Real.sqrt (d + 1) * M := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), stateVec_sub, norm_sq_stateVec]
      calc ∑ j : Fin (d + 1), ‖e j t‖ ^ 2
        _ ≤ ∑ _j : Fin (d + 1), M ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hv_bd t ht j) 2
        _ = (d + 1 : ℝ) * M ^ 2 := by simp
    have hmv := norm_toLp_mulVec_le (F (stateVec d x t) - F (stateVec d xr t)) θ
    calc ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)‖
      _ ≤ ‖F (stateVec d x t) - F (stateVec d xr t)‖ * ‖θ‖ := hmv
      _ ≤ ((LF : ℝ) * ‖stateVec d x t - stateVec d xr t‖) * ‖θ‖ :=
          mul_le_mul_of_nonneg_right hF_lip (norm_nonneg _)
      _ ≤ ((LF : ℝ) * (Real.sqrt (d + 1) * M)) * ‖θ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst_bd LF.coe_nonneg)
            (norm_nonneg _)
      _ = h_exp t + C₀ * K₁ * v t + C₀ * ‖y t‖ := by
          dsimp [h_exp, C_exp, C₀, M]; ring
  let zt : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0
  let g : ℝ → ℝ := adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ
  let φstar : ℝ := C₀ + (C₀ * K₁ + 1) ^ 2 / (2 * α) + 2
  let W : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * ‖y t‖ ^ 2 + (1 / (2 * γ)) * (φ t - φstar) ^ 2 + (1 / 2 : ℝ) * (v t) ^ 2
  let W' : ℝ → ℝ := fun t ↦
    ⟪y t, WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
        φ t • y t - g t • satVec ε (y t) + (-k) • zt t⟫ +
      (φ t - φstar) * ‖y t‖ ^ 2 + v t * (-α * v t + ‖y t‖)
  have hW_deriv : ∀ t ≥ (1 : ℝ), HasDerivWithinAt W (W' t) (Ici 1) t := fun t ht ↦ by
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hy_d : HasDerivWithinAt y
        (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
          φ t • y t - g t • satVec ε (y t) + (-k) • zt t) (Ici 1) t := by
      have h0 := (hcl.hasDerivWithinAt_slidingOutput hxr ht0).mono (Ici_subset_Ici.mpr zero_le_one)
      exact h0.congr_deriv (by rw [hΔ t ht0, sub_zero])
    have hy_sq_d : HasDerivWithinAt (fun u ↦ (1 / 2 : ℝ) * ‖y u‖ ^ 2)
        ⟪y t, WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
          φ t • y t - g t • satVec ε (y t) + (-k) • zt t⟫ (Ici 1) t := by
      have hinner := HasDerivWithinAt.inner ℝ hy_d hy_d
      simpa only [real_inner_self_eq_norm_sq] using
        (hinner.const_mul (1 / 2 : ℝ)).congr_deriv (by rw [real_inner_comm _ (y t)]; ring)
    have hφ_sub_d : HasDerivWithinAt (fun u ↦ (1 / (2 * γ)) * (φ u - φstar) ^ 2)
        ((φ t - φstar) * ‖y t‖ ^ 2) (Ici 1) t := by
      have h1 : HasDerivWithinAt (fun u ↦ φ u - φstar) (γ * ‖y t‖ ^ 2) (Ici 1) t :=
        ((hφ_d t ht0).mono (Ici_subset_Ici.mpr zero_le_one)).sub_const φstar
      refine ((h1.pow 2).const_mul (1 / (2 * γ))).congr_deriv ?_
      have h21 : (2 : ℕ) - 1 = 1 := rfl
      rw [h21, pow_one]
      simp only [Nat.cast_ofNat]
      field_simp [hγ.ne']
    have hv_d : HasDerivWithinAt (fun u ↦ (1 / 2 : ℝ) * (v u) ^ 2)
        (v t * (-α * v t + ‖y t‖)) (Ici 1) t := by
      have hv1 : HasDerivAt v (-α * v t + ‖y t‖) t := hasDerivAt_companionISSFilter hy_cont_1 ht
      have hv2 := ((hv1.hasDerivWithinAt (s := Ici 1)).pow 2).const_mul (1 / 2 : ℝ)
      refine hv2.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    exact (hy_sq_d.add hφ_sub_d).add hv_d
  let rhs : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (h_exp t) ^ 2 + (k ^ 2 / 2 : ℝ) * ‖zt t‖ ^ 2
  have hW'_le : ∀ t ≥ (1 : ℝ), W' t ≤ -‖y t‖ ^ 2 + rhs t := fun t ht ↦ by
    dsimp only [W', rhs]
    rw [inner_add_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    have hg_nn : 0 ≤ g t := by
      dsimp only [g]
      rw [adaptiveGain_def]
      linarith [norm_nonneg (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ
        (θhat t).ofLp)), hκ]
    have hsat_nonneg : 0 ≤ g t * ⟪y t, satVec ε (y t)⟫ :=
      mul_nonneg hg_nn (inner_satVec_self_nonneg ε (y t))
    have hF_inner : ⟪y t, WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)⟫ ≤
        ‖y t‖ * h_exp t + C₀ * K₁ * ‖y t‖ * v t + C₀ * ‖y t‖ ^ 2 := by
      have h1 : ⟪y t, WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)⟫ ≤
          ‖y t‖ * ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h2 := mul_le_mul_of_nonneg_left (hFdiff_bd t ht) (norm_nonneg (y t))
      linarith only [h1, h2, show ‖y t‖ * (h_exp t + C₀ * K₁ * v t + C₀ * ‖y t‖) =
        ‖y t‖ * h_exp t + C₀ * K₁ * ‖y t‖ * v t + C₀ * ‖y t‖ ^ 2 by ring]
    have hzt_inner :
        (-k) * ⟪y t, zt t⟫ ≤ (1 / 2 : ℝ) * ‖y t‖ ^ 2 + (k ^ 2 / 2 : ℝ) * ‖zt t‖ ^ 2 := by
      have h1 : (-k) * ⟪y t, zt t⟫ ≤ k * (‖y t‖ * ‖zt t‖) := by
        have ha : (-k) * ⟪y t, zt t⟫ ≤ |(-k) * ⟪y t, zt t⟫| := le_abs_self _
        rw [abs_mul, abs_neg, abs_of_pos hk] at ha
        exact ha.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hk.le)
      have hsq : 0 ≤ (‖y t‖ - k * ‖zt t‖) ^ 2 := sq_nonneg _
      have hid : (1 / 2 : ℝ) * ‖y t‖ ^ 2 + (k ^ 2 / 2 : ℝ) * ‖zt t‖ ^ 2 - k * (‖y t‖ * ‖zt t‖) =
          (1 / 2 : ℝ) * (‖y t‖ - k * ‖zt t‖) ^ 2 := by ring
      linarith only [h1, hsq, hid]
    have hexp_young : ‖y t‖ * h_exp t ≤ (1 / 2 : ℝ) * ‖y t‖ ^ 2 + (1 / 2 : ℝ) * (h_exp t) ^ 2 := by
      have hsq : 0 ≤ (‖y t‖ - h_exp t) ^ 2 := sq_nonneg _
      have hid : (1 / 2 : ℝ) * ‖y t‖ ^ 2 + (1 / 2 : ℝ) * (h_exp t) ^ 2 - ‖y t‖ * h_exp t =
          (1 / 2 : ℝ) * (‖y t‖ - h_exp t) ^ 2 := by ring
      linarith only [hsq, hid]
    have hv_young : (C₀ * K₁ + 1) * ‖y t‖ * v t - α * (v t) ^ 2 ≤
        ((C₀ * K₁ + 1) ^ 2 / (2 * α)) * ‖y t‖ ^ 2 := by
      have hsq : 0 ≤ (α * v t - (C₀ * K₁ + 1) * ‖y t‖) ^ 2 / (2 * α) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hpos2 : 0 ≤ (α / 2) * (v t) ^ 2 := by positivity
      have hid : ((C₀ * K₁ + 1) ^ 2 / (2 * α)) * ‖y t‖ ^ 2 -
          ((C₀ * K₁ + 1) * ‖y t‖ * v t - α * (v t) ^ 2) =
          (α * v t - (C₀ * K₁ + 1) * ‖y t‖) ^ 2 / (2 * α) + (α / 2) * (v t) ^ 2 := by
        field_simp [hα.ne']
        ring
      linarith only [hsq, hpos2, hid]
    have hφ_cancel : -(φ t * ‖y t‖ ^ 2) + (φ t - φstar) * ‖y t‖ ^ 2 = -φstar * ‖y t‖ ^ 2 := by ring
    have hφstar_eq : (C₀ + (C₀ * K₁ + 1) ^ 2 / (2 * α) + 1 / 2 + 1 / 2 - φstar) * ‖y t‖ ^ 2 =
        -‖y t‖ ^ 2 := by
      dsimp only [φstar]
      ring
    have hv_term : v t * (-α * v t + ‖y t‖) = -α * (v t) ^ 2 + ‖y t‖ * v t := by ring
    have hlin : (C₀ + (C₀ * K₁ + 1) ^ 2 / (2 * α) + 1 / 2 + 1 / 2 - φstar) * ‖y t‖ ^ 2 =
        C₀ * ‖y t‖ ^ 2 + ((C₀ * K₁ + 1) ^ 2 / (2 * α)) * ‖y t‖ ^ 2 +
          (1 / 2 : ℝ) * ‖y t‖ ^ 2 + (1 / 2 : ℝ) * ‖y t‖ ^ 2 - φstar * ‖y t‖ ^ 2 := by ring
    have hprod : (C₀ * K₁ + 1) * ‖y t‖ * v t = C₀ * K₁ * ‖y t‖ * v t + ‖y t‖ * v t := by ring
    linarith only [hsat_nonneg, hF_inner, hzt_inner, hexp_young, hv_young, hφ_cancel, hφstar_eq,
      hv_term, hlin, hprod]
  have hW_cont : ContinuousOn W (Ici 1) := fun t ht ↦ (hW_deriv t ht).continuousWithinAt
  have hW'_cont : ContinuousOn W' (Ici 1) := by
    have hxr_cc : ∀ j ≤ d, ContinuousOn (xr j) (Ici 0) := fun j hj ↦
      hxr.continuousOn (hj.trans (Nat.le_succ d))
    have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Ici 1) :=
      (hFc.continuousOn.comp (continuousOn_stateVec hcont.1) (mapsTo_univ _ _)).mono
        (Ici_subset_Ici.mpr zero_le_one)
    have hFxr : ContinuousOn (fun τ ↦ F (stateVec d xr τ)) (Ici 1) :=
      (hFc.continuousOn.comp (continuousOn_stateVec hxr_cc) (mapsTo_univ _ _)).mono
        (Ici_subset_Ici.mpr zero_le_one)
    have hzt_cont : ContinuousOn zt (Ici 1) := fun t ht ↦
      ((IsClosedLoop.hasDerivWithinAt_aux hFc hσ hxr hcl
        (zero_le_one.trans ht)).continuousWithinAt).mono (Ici_subset_Ici.mpr zero_le_one)
    have hv_cont : ContinuousOn v (Ici 1) := fun t ht ↦
      (hasDerivAt_companionISSFilter hy_cont_1 ht).continuousAt.continuousWithinAt
    have hφ_cont : ContinuousOn φ (Ici 1) := hcont.2.2.1.mono (Ici_subset_Ici.mpr zero_le_one)
    have hFθ_cont : ContinuousOn
        (fun τ ↦ WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ θ.ofLp)) (Ici 1) :=
      continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) continuousOn_const
    have hg_cont : ContinuousOn g (Ici 1) :=
      (continuousOn_toLp_matrix_mulVec (hFx.sub hFxr)
        (hcont.2.1.mono (Ici_subset_Ici.mpr zero_le_one))).norm.add continuousOn_const
    have hsat_cont : ContinuousOn (fun τ ↦ satVec ε (y τ)) (Ici 1) :=
      (continuous_satVec p ε).continuousOn.comp hy_cont_1 (mapsTo_univ _ _)
    have hvec_cont : ContinuousOn
        (fun τ ↦ WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ θ.ofLp) -
          φ τ • y τ - g τ • satVec ε (y τ) + (-k) • zt τ) (Ici 1) :=
      ((hFθ_cont.sub (hφ_cont.smul hy_cont_1)).sub (hg_cont.smul hsat_cont)).add
        (hzt_cont.const_smul (-k))
    exact ((hy_cont_1.inner hvec_cont).add ((hφ_cont.sub continuousOn_const).mul
      (hy_cont_1.norm.pow 2))).add (hv_cont.mul ((hv_cont.const_mul (-α)).add hy_cont_1.norm))
  have hrhs_int : IntegrableOn rhs (Ici 1) volume := by
    have hexp_int : IntegrableOn (fun t ↦ (h_exp t) ^ 2) (Ici 1) volume := by
      have hbase : IntegrableOn (fun t ↦ Real.exp ((-2 * α) * t)) (Ioi 1) volume :=
        integrableOn_exp_mul_Ioi (a := -2 * α) (by linarith) (1 : ℝ)
      have hici : IntegrableOn (fun t ↦ Real.exp ((-2 * α) * t)) (Ici 1) volume :=
        (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hbase
      have heq : (fun t ↦ (h_exp t) ^ 2) =
          fun t ↦ (C_exp ^ 2 * Real.exp (2 * α)) * Real.exp ((-2 * α) * t) := by
        ext t
        dsimp only [h_exp]
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 1
        congr 1
        ring
      rw [heq]
      exact hici.const_mul _
    have hl2_1 : IntegrableOn (fun t ↦ ‖zt t‖ ^ 2) (Ici 1) volume :=
      hl2.mono_set (Ici_subset_Ici.mpr zero_le_one)
    exact (hexp_int.const_mul (1 / 2 : ℝ)).add (hl2_1.const_mul (k ^ 2 / 2 : ℝ))
  let C_W : ℝ := W 1 + ∫ t in Ici (1 : ℝ), rhs t
  have hC_W_nn : 0 ≤ C_W := by
    have hW1_nn : 0 ≤ W 1 := by
      dsimp only [W]
      have h1 : 0 ≤ (1 / 2 : ℝ) * ‖y 1‖ ^ 2 := by positivity
      have h2 : 0 ≤ (1 / (2 * γ)) * (φ 1 - φstar) ^ 2 := by positivity
      have h3 : 0 ≤ (1 / 2 : ℝ) * (v 1) ^ 2 := by positivity
      linarith
    have hint_nn : 0 ≤ ∫ t in Ici (1 : ℝ), rhs t :=
      setIntegral_nonneg measurableSet_Ici fun t _ ↦ by dsimp only [rhs]; positivity
    exact add_nonneg hW1_nn hint_nn
  have hkey : ∀ T ≥ (1 : ℝ), (∫ t in (1 : ℝ)..T, ‖y t‖ ^ 2) + W T ≤ C_W := fun T hT ↦ by
    have hsub : Icc (1 : ℝ) T ⊆ Ici (1 : ℝ) := Icc_subset_Ici_self
    have hftc : ∫ t in (1 : ℝ)..T, W' t = W T - W 1 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT (hW_cont.mono hsub)
        (fun s hs ↦ (hW_deriv s hs.1.le).mono (fun _ hu ↦ hs.1.le.trans hu.le))
        ((hW'_cont.mono hsub).intervalIntegrable_of_Icc hT)
    have hint_y : IntervalIntegrable (fun t ↦ ‖y t‖ ^ 2) volume 1 T :=
      ((hy_cont_1.norm.pow 2).mono hsub).intervalIntegrable_of_Icc hT
    have hint_W' : IntervalIntegrable W' volume 1 T :=
      (hW'_cont.mono hsub).intervalIntegrable_of_Icc hT
    have hIoc_sub : Ioc (1 : ℝ) T ⊆ Ici (1 : ℝ) := fun _ h ↦ h.1.le
    have hint_rhs : IntervalIntegrable rhs volume 1 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hrhs_int.mono_set hIoc_sub)
    have hmono : ∫ t in (1 : ℝ)..T, (‖y t‖ ^ 2 + W' t) ≤ ∫ t in (1 : ℝ)..T, rhs t :=
      intervalIntegral.integral_mono_on hT (hint_y.add hint_W') hint_rhs fun t ht ↦ by
        linarith only [hW'_le t ht.1]
    have hadd : ∫ t in (1 : ℝ)..T, (‖y t‖ ^ 2 + W' t) =
        (∫ t in (1 : ℝ)..T, ‖y t‖ ^ 2) + (W T - W 1) := by
      rw [intervalIntegral.integral_add hint_y hint_W', hftc]
    have hset : ∫ t in (1 : ℝ)..T, rhs t ≤ ∫ t in Ici (1 : ℝ), rhs t := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set hrhs_int
        (Eventually.of_forall fun t ↦ by dsimp only [rhs]; positivity)
        hIoc_sub.eventuallySubset
    have hcw : C_W = W 1 + ∫ t in Ici (1 : ℝ), rhs t := rfl
    linarith only [hmono, hadd, hset, hcw]
  have hφ_ge1 : ∀ t ≥ (1 : ℝ), |φ t| ≤ |φstar| + Real.sqrt (2 * γ * C_W) := fun t ht ↦ by
    have hW_nn_y : 0 ≤ (1 / 2 : ℝ) * ‖y t‖ ^ 2 := by positivity
    have hW_nn_v : 0 ≤ (1 / 2 : ℝ) * (v t) ^ 2 := by positivity
    have hint_y_nn : 0 ≤ ∫ s in (1 : ℝ)..t, ‖y s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    have hkeyt := hkey t ht
    have hWT : W t ≤ C_W := by linarith only [hkeyt, hint_y_nn]
    have hW_eq : W t = (1 / 2 : ℝ) * ‖y t‖ ^ 2 + (1 / (2 * γ)) * (φ t - φstar) ^ 2 +
        (1 / 2 : ℝ) * (v t) ^ 2 := rfl
    have hquad : (1 / (2 * γ)) * (φ t - φstar) ^ 2 ≤ C_W := by
      linarith only [hWT, hW_eq, hW_nn_y, hW_nn_v]
    have hsq : (φ t - φstar) ^ 2 ≤ 2 * γ * C_W := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hquad
      linarith only [hquad]
    have habs : |φ t - φstar| ≤ Real.sqrt (2 * γ * C_W) :=
      Real.le_sqrt_of_sq_le (sq_abs (φ t - φstar) ▸ hsq)
    calc |φ t| = |(φ t - φstar) + φstar| := by ring_nf
      _ ≤ |φ t - φstar| + |φstar| := abs_add_le _ _
      _ ≤ |φstar| + Real.sqrt (2 * γ * C_W) := by linarith only [habs]
  let Bφ : ℝ := max |φ 0| (|φstar| + Real.sqrt (2 * γ * C_W))
  have hBφ_nn : 0 ≤ Bφ := (abs_nonneg _).trans (le_max_left _ _)
  have hφ_mono : MonotoneOn φ (Ici 0) := monotoneOn_phi_of_closedLoop hxr hcl
  have hφ_bd : ∀ t ≥ (0 : ℝ), |φ t| ≤ Bφ := fun t ht ↦ by
    rcases le_or_gt 1 t with ht1 | ht1
    · exact (hφ_ge1 t ht1).trans (le_max_right _ _)
    · have hlo : φ 0 ≤ φ t := hφ_mono le_rfl ht ht
      have hhi : φ t ≤ φ 1 := hφ_mono ht zero_le_one ht1.le
      have h1 : |φ 1| ≤ |φstar| + Real.sqrt (2 * γ * C_W) := hφ_ge1 1 le_rfl
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hle0 : -Bφ ≤ -|φ 0| := neg_le_neg (le_max_left _ _)
        linarith only [hle0, neg_abs_le (φ 0), hlo]
      · have hle1 : |φ 1| ≤ Bφ := h1.trans (le_max_right _ _)
        linarith only [hhi, (abs_le.mp hle1).2]
  have hy_l2_1 : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ici 1) volume := by
    have hfi : ∀ T : ℝ, IntegrableOn (fun s ↦ ‖y s‖ ^ 2) (Ioc 1 T) volume := fun T ↦ by
      by_cases hT : 1 ≤ T
      · exact (((hy_cont_1.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (not_lt.mpr (not_le.mp hT).le)]
        exact integrableOn_empty
    have hint_bnd : ∀ᶠ T in (atTop : Filter ℝ), ∫ s in (1 : ℝ)..T, ‖‖y s‖ ^ 2‖ ≤ C_W := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hWT_nn : 0 ≤ W T := by
        dsimp only [W]
        have h1 : 0 ≤ (1 / 2 : ℝ) * ‖y T‖ ^ 2 := by positivity
        have h2 : 0 ≤ (1 / (2 * γ)) * (φ T - φstar) ^ 2 := by positivity
        have h3 : 0 ≤ (1 / 2 : ℝ) * (v T) ^ 2 := by positivity
        linarith only [h1, h2, h3]
      have hkeyT := hkey T hT
      have hle : ∫ s in (1 : ℝ)..T, ‖y s‖ ^ 2 ≤ C_W := by linarith only [hkeyT, hWT_nn]
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_Ioi_of_intervalIntegral_norm_bounded C_W 1 hfi tendsto_id hint_bnd)
  have hy_l2_01 : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Icc 0 1) volume :=
    ((hcont.2.2.2.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc
  have hy_l2 : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ici 0) volume :=
    (hy_l2_01.union hy_l2_1).mono_set fun t ht ↦ by
      rcases le_or_gt t 1 with h1 | h1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr h1.le
  exact ⟨⟨Bφ, hBφ_nn, hφ_bd⟩, hy_l2⟩

/-- **Step 2 sliding-output convergence**: under locally Lipschitz `F`, continuous excitation `σ`,
and bounded `C^{d+1}` reference `xr` with zero mismatch, `slidingOutput lam x xr t → 0` as
`t → +∞`. -/
theorem IsClosedLoop.tendsto_slidingOutput_zero {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ : ∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    Tendsto (slidingOutput lam x xr) atTop (𝓝 0) := by
  have hFc : Continuous F := hF.continuous
  have hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ :=
    ⟨0, fun t ht ↦ by rw [hΔ t ht, norm_zero]⟩
  obtain ⟨⟨Bφ, hBφ_nn, hBφ_bd⟩, hy_l2⟩ :=
    hcl.phi_bounded_and_sliding_l2 hF hσ hxr hxr_bd hΔ
  obtain ⟨Bz, _, Bθh, hBz_nn, _, hBθh_nn, hBz_bd, _, hBθh_bd, _⟩ :=
    hcl.aux_bounded_and_l2 hFc hσ hxr
  obtain ⟨By, hBy_nn, hBy_bd⟩ :=
    hcl.slidingOutput_bounded_of_mismatch_bounded hFc hσ hxr hxr_bd hΔ_bd
  obtain ⟨_, _, BF, _, _, _, hBF_nn, _, _, _, hBF_bd, _⟩ :=
    hcl.trackingError_and_state_bounded hFc hσ hxr hxr_bd hΔ_bd
  obtain ⟨BFr, hBFr_nn, hBFr_bd⟩ := exists_bound_F_of_stateVec_bounded hFc hxr_bd
  have hcl_f := isClosedLoop_iff.mp hcl
  have hk : 0 < k := hcl_f.1
  have hκ : 0 < κ := hcl_f.2.1
  let Bg : ℝ := (BF + BFr) * Bθh + κ
  have hBg_nn : 0 ≤ Bg := by positivity
  let By' : ℝ := (BF + BFr) * ‖θ‖ + Bφ * By + Bg * Real.sqrt p + k * Bz
  let y : ℝ → EuclideanSpace ℝ (Fin p) := slidingOutput lam x xr
  let zt : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0
  let g : ℝ → ℝ := adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ
  let yd : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦
    WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
      φ t • y t - g t • satVec ε (y t) + (-k) • zt t
  have hy_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt y (yd t) (Ici 0) t := fun t ht ↦
    (hcl.hasDerivWithinAt_slidingOutput hxr ht).congr_deriv (by rw [hΔ t ht, sub_zero])
  have hcont := hcl.continuousOn_all hxr
  let u : ℝ → ℝ := fun t ↦ ‖y t‖ ^ 2
  let ν : ℝ → ℝ := fun t ↦ 2 * ⟪y t, yd t⟫
  have hu_cont : ContinuousOn u (Ici 0) := hcont.2.2.2.norm.pow 2
  have hu_deriv : ∀ t > (0 : ℝ), HasDerivWithinAt u (0 + ν t) (Ioi t) t := fun t ht ↦ by
    have hsq : HasDerivWithinAt (fun s ↦ ⟪y s, y s⟫)
        (⟪y t, yd t⟫ + ⟪yd t, y t⟫) (Ioi t) t :=
      HasDerivWithinAt.inner ℝ ((hy_deriv t ht.le).mono (Ioi_subset_Ici ht.le))
        ((hy_deriv t ht.le).mono (Ioi_subset_Ici ht.le))
    simpa only [u, real_inner_self_eq_norm_sq, zero_add, ν, real_inner_comm (yd t) (y t),
      two_mul] using hsq
  have hν_cont : ContinuousOn ν (Ici 0) := by
    have hxr_cc : ∀ j ≤ d, ContinuousOn (xr j) (Ici 0) := fun j hj ↦
      hxr.continuousOn (hj.trans (Nat.le_succ d))
    have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Ici 0) :=
      hFc.continuousOn.comp (continuousOn_stateVec hcont.1) (mapsTo_univ _ _)
    have hFxr : ContinuousOn (fun τ ↦ F (stateVec d xr τ)) (Ici 0) :=
      hFc.continuousOn.comp (continuousOn_stateVec hxr_cc) (mapsTo_univ _ _)
    have hzt_cont : ContinuousOn zt (Ici 0) := fun t ht ↦
      (IsClosedLoop.hasDerivWithinAt_aux hFc hσ hxr hcl ht).continuousWithinAt
    have hFθ_cont : ContinuousOn
        (fun τ ↦ WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ θ.ofLp)) (Ici 0) :=
      continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) continuousOn_const
    have hg_cont : ContinuousOn g (Ici 0) :=
      (continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) hcont.2.1).norm.add continuousOn_const
    have hsat_cont : ContinuousOn (fun τ ↦ satVec ε (y τ)) (Ici 0) :=
      (continuous_satVec p ε).continuousOn.comp hcont.2.2.2 (mapsTo_univ _ _)
    have hyd_cont : ContinuousOn yd (Ici 0) :=
      ((hFθ_cont.sub (hcont.2.2.1.smul hcont.2.2.2)).sub (hg_cont.smul hsat_cont)).add
        (hzt_cont.const_smul (-k))
    exact continuousOn_const.mul (hcont.2.2.2.inner hyd_cont)
  have hyd_bd : ∀ t ≥ (0 : ℝ), ‖yd t‖ ≤ By' := fun t ht ↦ by
    have h1 : ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)‖ ≤
        (BF + BFr) * ‖θ‖ :=
      (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add (hBF_bd t ht) (hBFr_bd t ht))) (norm_nonneg _))
    have h2 : ‖φ t • y t‖ ≤ Bφ * By := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hBφ_bd t ht) (hBy_bd t ht) (norm_nonneg _) hBφ_nn
    have hg_bd : g t ≤ Bg := by
      dsimp only [g]
      rw [adaptiveGain_def]
      have hF_bd : ‖F (stateVec d x t) - F (stateVec d xr t)‖ ≤ BF + BFr :=
        (norm_sub_le _ _).trans (add_le_add (hBF_bd t ht) (hBFr_bd t ht))
      have hmul := (norm_toLp_mulVec_le (F (stateVec d x t) - F (stateVec d xr t)) (θhat t)).trans
        (mul_le_mul hF_bd (hBθh_bd t ht) (norm_nonneg _) (by positivity))
      linarith
    have hg_nn : 0 ≤ g t := by
      dsimp only [g]
      rw [adaptiveGain_def]
      linarith [norm_nonneg (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ
        (θhat t).ofLp)), hκ]
    have h3 : ‖g t • satVec ε (y t)‖ ≤ Bg * Real.sqrt p := by
      rw [norm_smul, Real.norm_of_nonneg hg_nn]
      exact mul_le_mul hg_bd (norm_satVec_le_sqrt ε (y t)) (norm_nonneg _) hBg_nn
    have h4 : ‖(-k) • zt t‖ ≤ k * Bz := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hk.le]
      exact mul_le_mul_of_nonneg_left (hBz_bd t ht) hk.le
    calc ‖yd t‖
      _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
            φ t • y t - g t • satVec ε (y t)‖ + ‖(-k) • zt t‖ := norm_add_le _ _
      _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
            φ t • y t‖ + ‖g t • satVec ε (y t)‖ + ‖(-k) • zt t‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)‖ +
            ‖φ t • y t‖ + ‖g t • satVec ε (y t)‖ + ‖(-k) • zt t‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ By' := by dsimp only [By']; linarith
  have hν_lp : MemLp ν ∞ (volume.restrict (Ici 0)) := by
    refine memLp_top_of_bound (hν_cont.aestronglyMeasurable measurableSet_Ici)
      (2 * By * By') ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ ?_))
    calc ‖ν t‖ = 2 * |⟪y t, yd t⟫| := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * (‖y t‖ * ‖yd t‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
      _ ≤ 2 * (By * By') := mul_le_mul_of_nonneg_left
          (mul_le_mul (hBy_bd t ht) (hyd_bd t ht) (norm_nonneg _) hBy_nn) zero_le_two
      _ = 2 * By * By' := by ring
  have hlim_sq : Tendsto u atTop (𝓝 0) :=
    (tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add hy_l2 hu_cont hu_deriv
      integrableOn_zero hν_lp).2
  have hlim_norm : Tendsto (fun t ↦ ‖y t‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
    simpa [u, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm

end LyapunovTwo

/-! ### 4. Main Part 1 Convergence and Noninvasiveness Theorems -/

section TheoremOnePartOne

/-- **Asymptotic tracking and noninvasiveness along a zero-mismatch reference**: under locally
Lipschitz `F`, continuous excitation `σ`, and bounded `C^{d+1}` reference `xr` with
`refMismatch d F θ σ xr = 0` on `[0, ∞)`, every tracking error `trackingError x xr j` (`j ≤ d`)
and `stateVec d x - stateVec d xr` converge to `0`, `φ` and `adaptiveControl` remain uniformly
bounded on `[0, ∞)`, and `adaptiveControl` converges to `0` as `t → +∞`. -/
theorem IsClosedLoop.theoremmain_part1 {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ : ∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    (∀ j ≤ d, Tendsto (trackingError x xr j) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ stateVec d x t - stateVec d xr t) atTop (𝓝 0) ∧
      (∃ Bφ : ℝ, ∀ t ≥ (0 : ℝ), |φ t| ≤ Bφ) ∧
      (∃ Bu : ℝ, ∀ t ≥ (0 : ℝ), ‖adaptiveControl d F σ xr lam k κ ε x θhat φ t‖ ≤ Bu) ∧
      Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) := by
  have hFc : Continuous F := hF.continuous
  have hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ :=
    ⟨0, fun t ht ↦ by rw [hΔ t ht, norm_zero]⟩
  have hcl_f := isClosedLoop_iff.mp hcl
  have hk : 0 < k := hcl_f.1
  have hκ : 0 < κ := hcl_f.2.1
  have hlam := hcl_f.2.2.2.2.2.1
  have hx_lt := hcl_f.2.2.2.2.2.2.1
  have hcont := hcl.continuousOn_all hxr
  have hy_lim : Tendsto (slidingOutput lam x xr) atTop (𝓝 0) :=
    hcl.tendsto_slidingOutput_zero hF hσ hxr hxr_bd hΔ
  have he_lim : ∀ j ≤ d, Tendsto (trackingError x xr j) atTop (𝓝 0) :=
    trackingError_tendsto_zero_of_slidingOutput_tendsto_zero hlam hx_lt hxr hcont.2.2.2 hy_lim
  have hstate_lim : Tendsto (fun t ↦ stateVec d x t - stateVec d xr t) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun t ↦ ‖stateVec d x t - stateVec d xr t‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun t ↦ ‖stateVec d x t - stateVec d xr t‖ ^ 2) =
          fun t ↦ ∑ j : Fin (d + 1), ‖trackingError x xr j.1 t‖ ^ 2 := by
        ext t
        rw [stateVec_sub, norm_sq_stateVec]
        rfl
      rw [heq]
      have hterm : ∀ j : Fin (d + 1),
          Tendsto (fun t ↦ ‖trackingError x xr j.1 t‖ ^ 2) atTop (𝓝 0) := fun j ↦ by
        have h1 := (he_lim j.1 (Nat.lt_succ_iff.mp j.2)).norm.pow 2
        simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h1
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
    have hnorm_lim : Tendsto (fun t ↦ ‖stateVec d x t - stateVec d xr t‖) atTop (𝓝 0) := by
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  obtain ⟨⟨Bφ, hBφ_nn, hBφ_bd⟩, _⟩ := hcl.phi_bounded_and_sliding_l2 hF hσ hxr hxr_bd hΔ
  obtain ⟨Bz, _, Bθh, hBz_nn, _, hBθh_nn, hBz_bd, _, hBθh_bd, _⟩ :=
    hcl.aux_bounded_and_l2 hFc hσ hxr
  obtain ⟨By, hBy_nn, hBy_bd⟩ :=
    hcl.slidingOutput_bounded_of_mismatch_bounded hFc hσ hxr hxr_bd hΔ_bd
  obtain ⟨Be, _, BF, _, hBe_nn, _, hBF_nn, _, hBe_bd, _, hBF_bd, _⟩ :=
    hcl.trackingError_and_state_bounded hFc hσ hxr hxr_bd hΔ_bd
  obtain ⟨BFr, hBFr_nn, hBFr_bd⟩ := exists_bound_F_of_stateVec_bounded hFc hxr_bd
  let Bg : ℝ := (BF + BFr) * Bθh + κ
  have hBg_nn : 0 ≤ Bg := by positivity
  have hg_bd : ∀ t ≥ (0 : ℝ), adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t ≤ Bg :=
    fun t ht ↦ by
      rw [adaptiveGain_def]
      have hF_bd : ‖F (stateVec d x t) - F (stateVec d xr t)‖ ≤ BF + BFr :=
        (norm_sub_le _ _).trans (add_le_add (hBF_bd t ht) (hBFr_bd t ht))
      have hmul := (norm_toLp_mulVec_le (F (stateVec d x t) - F (stateVec d xr t)) (θhat t)).trans
        (mul_le_mul hF_bd (hBθh_bd t ht) (norm_nonneg _) (by positivity))
      linarith
  have hg_nn : ∀ t, 0 ≤ adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t := fun t ↦ by
    rw [adaptiveGain_def]
    linarith [norm_nonneg (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ
      (θhat t).ofLp)), hκ]
  let Bu : ℝ := k * Bz + (∑ j : Fin d, |lam j|) * Be + Bφ * By + Bg * Real.sqrt p
  have hu_bd : ∀ t ≥ (0 : ℝ), ‖adaptiveControl d F σ xr lam k κ ε x θhat φ t‖ ≤ Bu := fun t ht ↦ by
    rw [adaptiveControl_def, adaptiveFeedback_def]
    have h1 : ‖(-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)‖ ≤ k * Bz := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hk.le]
      exact mul_le_mul_of_nonneg_left (hBz_bd t ht) hk.le
    have h2 : ‖∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t‖ ≤
        (∑ j : Fin d, |lam j|) * Be := by
      calc ‖∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t‖
        _ ≤ ∑ j : Fin d, ‖lam j • trackingError x xr (j.1 + 1) t‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |lam j| * ‖trackingError x xr (j.1 + 1) t‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin d, |lam j| * Be := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hBe_bd (j.1 + 1) j.2 t ht) (abs_nonneg _)
        _ = (∑ j : Fin d, |lam j|) * Be := (Finset.sum_mul _ _ _).symm
    have h3 : ‖φ t • slidingOutput lam x xr t‖ ≤ Bφ * By := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hBφ_bd t ht) (hBy_bd t ht) (norm_nonneg _) hBφ_nn
    have h4 : ‖adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
        satVec ε (slidingOutput lam x xr t)‖ ≤ Bg * Real.sqrt p := by
      rw [norm_smul, Real.norm_of_nonneg (hg_nn t)]
      exact mul_le_mul (hg_bd t ht) (norm_satVec_le_sqrt ε _) (norm_nonneg _) hBg_nn
    have hsub1 := norm_sub_le
      (-∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t - φ t • slidingOutput lam x xr t)
      (adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
        satVec ε (slidingOutput lam x xr t))
    have hsub2 := norm_sub_le (-∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t)
      (φ t • slidingOutput lam x xr t)
    rw [norm_neg] at hsub2
    have hadd := norm_add_le
      ((-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0))
      (-∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t - φ t • slidingOutput lam x xr t -
        adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
          satVec ε (slidingOutput lam x xr t))
    have hBu : Bu = k * Bz + (∑ j : Fin d, |lam j|) * Be + Bφ * By + Bg * Real.sqrt p := rfl
    linarith only [h1, h2, h3, h4, hsub1, hsub2, hadd, hBu]
  have hu_lim : Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) := by
    have heq : adaptiveControl d F σ xr lam k κ ε x θhat φ = fun t ↦
        (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) +
        (-∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t -
          φ t • slidingOutput lam x xr t -
          adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
            satVec ε (slidingOutput lam x xr t)) := by
      ext t i
      rw [adaptiveControl_def, adaptiveFeedback_def]
    rw [heq]
    have hz_lim : Tendsto (fun t ↦
        (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0)) atTop (𝓝 0) := by
      have hz0 := hcl.tendsto_aux_zero hFc hσ hxr hxr_bd hΔ_bd
      simpa only [smul_zero] using hz0.const_smul (-k)
    have hsum_lim : Tendsto
        (fun t ↦ -∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t) atTop (𝓝 0) := by
      have hpos : Tendsto
          (fun t ↦ ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t) atTop (𝓝 0) := by
        have hsum0 : (∑ j : Fin d, (0 : EuclideanSpace ℝ (Fin p))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ rfl
        rw [← hsum0]
        exact tendsto_finsetSum Finset.univ fun j _ ↦ by
          simpa only [smul_zero] using (he_lim (j.1 + 1) j.2).const_smul (lam j)
      simpa only [neg_zero] using hpos.neg
    have hφy_lim : Tendsto (fun t ↦ φ t • slidingOutput lam x xr t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa only [norm_zero, mul_zero] using hy_lim.norm.const_mul Bφ)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBφ_bd t ht) (norm_nonneg _)
    have hsat_lim : Tendsto (fun t ↦ satVec ε (slidingOutput lam x xr t)) atTop (𝓝 0) := by
      have hcomp := ((continuous_satVec p ε).continuousAt (x := 0)).tendsto.comp hy_lim
      simpa only [Function.comp_def, satVec_zero] using hcomp
    have hgsat_lim : Tendsto (fun t ↦
        adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
          satVec ε (slidingOutput lam x xr t)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa only [norm_zero, mul_zero] using hsat_lim.norm.const_mul Bg)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [norm_smul, Real.norm_of_nonneg (hg_nn t)]
      exact mul_le_mul_of_nonneg_right (hg_bd t ht) (norm_nonneg _)
    simpa only [add_zero, sub_zero] using hz_lim.add ((hsum_lim.sub hφy_lim).sub hgsat_lim)
  exact ⟨he_lim, hstate_lim, ⟨Bφ, hBφ_bd⟩, ⟨Bu, hu_bd⟩, hu_lim⟩

/-- **Asymptotic tracking and noninvasiveness toward a bounded natural response**: if `xstar` is
a bounded natural response of the uncontrolled plant to excitation `σ` and `xr` is a `C^{d+1}`
reference whose stacked state agrees with `xstar` on `[0, ∞)`, then along any closed-loop
trajectory `stateVec d x t - stateVec d xstar t → 0`, `φ` and `adaptiveControl` stay uniformly
bounded on `[0, ∞)`, and `adaptiveControl` converges to `0` as `t → +∞`. -/
theorem IsClosedLoop.theoremmain_part1_of_isNaturalResponse {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0))
    (hxstar : IsNaturalResponse d F θ σ xstar)
    (hxstar_bd : ∃ Bs : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xstar t‖ ≤ Bs)
    (hxr : IsSmoothRef d xr)
    (href_eq : ∀ t ≥ (0 : ℝ), stateVec d xr t = stateVec d xstar t)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    Tendsto (fun t ↦ stateVec d x t - stateVec d xstar t) atTop (𝓝 0) ∧
      (∃ Bφ : ℝ, ∀ t ≥ (0 : ℝ), |φ t| ≤ Bφ) ∧
      (∃ Bu : ℝ, ∀ t ≥ (0 : ℝ), ‖adaptiveControl d F σ xr lam k κ ε x θhat φ t‖ ≤ Bu) ∧
      Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) := by
  obtain ⟨Bs, hBs⟩ := hxstar_bd
  have hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br :=
    ⟨Bs, fun t ht ↦ by rw [href_eq t ht]; exact hBs t ht⟩
  have hΔ : ∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0 :=
    hxr.refMismatch_eq_zero_of_isNaturalResponse hxstar href_eq
  obtain ⟨_, hstate_xr, hφ_bd, hu_bd, hu_lim⟩ :=
    hcl.theoremmain_part1 hF hσ hxr hxr_bd hΔ
  have hstate_xstar : Tendsto (fun t ↦ stateVec d x t - stateVec d xstar t) atTop (𝓝 0) :=
    hstate_xr.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [href_eq t ht])
  exact ⟨hstate_xstar, hφ_bd, hu_bd, hu_lim⟩

end TheoremOnePartOne

/-! ### 5. Invertible Input-Gain Extension `B u(t)` -/

section InputGainExtension

private lemma mulVec_inv_cancel_toLp {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : IsUnit B.det) (v : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (B *ᵥ (WithLp.toLp 2 (B⁻¹ *ᵥ v.ofLp)).ofLp) = v := by
  change WithLp.toLp 2 (B *ᵥ (B⁻¹ *ᵥ v.ofLp)) = v
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]

private lemma inv_mulVec_cancel_toLp {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : IsUnit B.det) {u v : EuclideanSpace ℝ (Fin p)}
    (h : WithLp.toLp 2 (B *ᵥ u.ofLp) = v) :
    u = WithLp.toLp 2 (B⁻¹ *ᵥ v.ofLp) := by
  have hof : B *ᵥ u.ofLp = v.ofLp := congrArg WithLp.ofLp h
  have hmul : B⁻¹ *ᵥ (B *ᵥ u.ofLp) = B⁻¹ *ᵥ v.ofLp := congrArg (B⁻¹ *ᵥ ·) hof
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec] at hmul
  exact congrArg (WithLp.toLp 2) hmul

/-- **Invertible input-gain realizability**: for any invertible input gain matrix
`B : Matrix (Fin p) (Fin p) ℝ` (`IsUnit B.det`), there exists a unique full plant input
`u_full` satisfying `B u_full(t) = σ(t) + u'(t)` for all `t`, given explicitly by
`B⁻¹ (σ(t) + u'(t))`. -/
theorem exists_adaptiveInput_of_isUnit_inputGain {p m d : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : IsUnit B.det)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin p)) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (lam : Fin d → ℝ) (k κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (θhat : ℝ → EuclideanSpace ℝ (Fin m)) (φ : ℝ → ℝ) :
    (∃! u_full : ℝ → EuclideanSpace ℝ (Fin p),
      ∀ t : ℝ, WithLp.toLp 2 (B *ᵥ (u_full t).ofLp) =
        σ t + adaptiveControl d F σ xr lam k κ ε x θhat φ t) ∧
      (∀ t : ℝ, WithLp.toLp 2 (B *ᵥ (WithLp.toLp 2
          (B⁻¹ *ᵥ (σ t + adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp) =
        σ t + adaptiveControl d F σ xr lam k κ ε x θhat φ t) := by
  let u_full : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦
    WithLp.toLp 2 (B⁻¹ *ᵥ (σ t + adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)
  have hsol : ∀ t : ℝ, WithLp.toLp 2 (B *ᵥ (u_full t).ofLp) =
      σ t + adaptiveControl d F σ xr lam k κ ε x θhat φ t := fun t ↦
    mulVec_inv_cancel_toLp hB _
  refine ⟨⟨u_full, hsol, fun v hv ↦ funext fun t ↦ ?_⟩, hsol⟩
  exact inv_mulVec_cancel_toLp hB (hv t)

/-- **Reduction of invertible input-gain closed loops to identity input gain**: if a plant with
input-gain term `B u_full(t)` satisfies `B u_full(t) = σ(t) + u'(t)` on `[0, ∞)` together with the
parameter/adaptation laws, then `Papers.arxiv_2307_09806.IsClosedLoop` holds; moreover
`u_ctrl(t) = B⁻¹ u'(t)` solves
`B u_ctrl(t) = u'(t)`, vanishes whenever `u'(t) → 0`, and satisfies
`u_full(t) = σ_in(t) + u_ctrl(t)` whenever `σ(t) = B σ_in(t)`. -/
theorem isClosedLoop_of_inputGain {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : IsUnit B.det)
    {u_full : ℝ → EuclideanSpace ℝ (Fin p)}
    (hk : 0 < k) (hκ : 0 < κ) (hε : 0 < ε) (hγ : 0 < γ) (hS : S.PosDef)
    (hlam : ∀ z : ℂ, Polynomial.aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0)
    (hx_lt : ∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (x j) (x (j + 1) t) (Ici 0) t)
    (hxd : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (x d)
        (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) +
          WithLp.toLp 2 (B *ᵥ (u_full t).ofLp)) (Ici 0) t)
    (hth : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt θhat
        (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ
          (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0).ofLp))) (Ici 0) t)
    (hph : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt φ (γ * ‖slidingOutput lam x xr t‖ ^ 2) (Ici 0) t)
    (hu_full : ∀ t ≥ (0 : ℝ),
      WithLp.toLp 2 (B *ᵥ (u_full t).ofLp) =
        σ t + adaptiveControl d F σ xr lam k κ ε x θhat φ t) :
    IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ ∧
      (∀ t : ℝ, WithLp.toLp 2 (B *ᵥ (WithLp.toLp 2
          (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp) =
        adaptiveControl d F σ xr lam k κ ε x θhat φ t) ∧
      (Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) →
        Tendsto (fun t ↦ WithLp.toLp 2
          (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)) atTop (𝓝 0)) ∧
      (∀ σ_in : ℝ → EuclideanSpace ℝ (Fin p),
        (∀ t ≥ (0 : ℝ), σ t = WithLp.toLp 2 (B *ᵥ (σ_in t).ofLp)) →
        ∀ t ≥ (0 : ℝ), u_full t = σ_in t + WithLp.toLp 2
          (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)) := by
  have hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ :=
    isClosedLoop_iff.mpr ⟨hk, hκ, hε, hγ, hS, hlam, hx_lt,
      fun t ht ↦ (hxd t ht).congr_deriv (by rw [hu_full t ht, add_assoc]), hth, hph⟩
  have hinv_u : ∀ t : ℝ, WithLp.toLp 2 (B *ᵥ (WithLp.toLp 2
      (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp) =
      adaptiveControl d F σ xr lam k κ ε x θhat φ t := fun t ↦
    mulVec_inv_cancel_toLp hB _
  have hlim_ctrl : Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) →
      Tendsto (fun t ↦ WithLp.toLp 2
        (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)) atTop (𝓝 0) := by
    intro hu_lim
    have hcont_lin : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦
        WithLp.toLp 2 (B⁻¹ *ᵥ v.ofLp)) :=
      continuous_toLp_matrix_mulVec continuous_const continuous_id
    have hzero : WithLp.toLp 2 (B⁻¹ *ᵥ (0 : EuclideanSpace ℝ (Fin p)).ofLp) = 0 := by
      ext i
      simp
    have hcomp := (hcont_lin.continuousAt (x := 0)).tendsto.comp hu_lim
    simpa only [Function.comp_def, hzero] using hcomp
  have hdecomp : ∀ σ_in : ℝ → EuclideanSpace ℝ (Fin p),
      (∀ t ≥ (0 : ℝ), σ t = WithLp.toLp 2 (B *ᵥ (σ_in t).ofLp)) →
      ∀ t ≥ (0 : ℝ), u_full t = σ_in t + WithLp.toLp 2
        (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp) := by
    intro σ_in hσ_in t ht
    have hsum : WithLp.toLp 2 (B *ᵥ (u_full t).ofLp) =
        WithLp.toLp 2 (B *ᵥ (σ_in t + WithLp.toLp 2
          (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp) := by
      have hadd : B *ᵥ (σ_in t + WithLp.toLp 2
          (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp =
          B *ᵥ (σ_in t).ofLp + B *ᵥ (WithLp.toLp 2
            (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp :=
        Matrix.mulVec_add B (σ_in t).ofLp _
      rw [hadd]
      have htoLp_add : WithLp.toLp 2 (B *ᵥ (σ_in t).ofLp + B *ᵥ (WithLp.toLp 2
          (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp) =
          WithLp.toLp 2 (B *ᵥ (σ_in t).ofLp) +
            WithLp.toLp 2 (B *ᵥ (WithLp.toLp 2
              (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp) := rfl
      rw [htoLp_add, ← hσ_in t ht, hinv_u t, hu_full t ht]
    exact (inv_mulVec_cancel_toLp hB hsum).trans
      (inv_mulVec_cancel_toLp hB (rfl : WithLp.toLp 2 (B *ᵥ (σ_in t + WithLp.toLp 2
        (B⁻¹ *ᵥ (adaptiveControl d F σ xr lam k κ ε x θhat φ t).ofLp)).ofLp) = _)).symm
  exact ⟨hcl, hinv_u, hlim_ctrl, hdecomp⟩

end InputGainExtension

end Papers.arxiv_2307_09806
