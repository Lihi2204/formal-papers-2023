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

public import Papers.arxiv_2307_09806.StepTwo

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Theorem 1 (Part 2): Bounded-Mismatch Tracking, Repaired Noninvasiveness, and PE Convergence

This module formalizes Part 2 of Theorem 1, the unified Theorem 1 statement, and the Persistent
Excitation (PE) parameter convergence theorem (Remark 2, Section 5.3) in Rezaee–Renson
(arXiv:2307.09806), incorporating the exact mathematical repairs matching `Errata.lean`:

1. **Bounded reference mismatch and unconditional Part 2 tracking convergence**:
   - `Papers.arxiv_2307_09806.refMismatch_bounded_of_bounded`: uniform boundedness of
     `refMismatch d F θ σ xr` from
     uniform bounds on `σ`, `stateVec d xr`, and `xr (d + 1)`.
   - `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_slidingOutput_zero_of_mismatch_bounded`:
     unconditional convergence
     `slidingOutput lam x xr t → 0` for any continuous `F` and bounded `C^{d+1}` reference with
     bounded mismatch, splitting on `BddAbove (φ '' Ici 0)` and reusing
     `Papers.arxiv_2307_09806.IsClosedLoop.slidingOutput_scaled_bounded` when `φ` is unbounded.
   - `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_trackingError_zero_of_mismatch_bounded`:
     convergence
     `trackingError x xr j t → 0` (`j ≤ d`) and `stateVec d x t - stateVec d xr t → 0`.
2. **Repaired noninvasiveness necessary conditions
(`Papers.arxiv_2307_09806.IsClosedLoop.noninvasiveness_only_if`)**:
   - Windowed integral residual `∫_t^{t+s} (u'(τ) - Δ(τ)) dτ → 0` for all `s > 0`;
   - Windowed mismatch vanishing `∫_t^{t+s} Δ(τ) dτ → 0` when `u'(t) → 0`;
   - Pointwise mismatch vanishing `Δ(t) → 0` when `Δ` is uniformly continuous on `[0, ∞)` and
     `u'(t) → 0`;
   - Exact periodic CBC noninvasiveness equivalence `u'(t) → 0 ↔ ∀ t ≥ 0, Δ(t) = 0`;
   - Exact tail `[T₀, ∞)` equivalence `u'(t) = Δ(t)` under exact tracking on `[T₀, ∞)` and
     equilibrium noninvasiveness impossibility `∀ t ≥ T₀, Δ(t) = 0`.
3. **Theorem 1 Part 2 and unified Theorem 1**:
`Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part2` and
   `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain` unifying zero-mismatch Part 1,
   natural-response Part 1, and
   bounded-mismatch Part 2.
4. **Persistent Excitation (PE) parameter convergence**: Gramian
`Papers.arxiv_2307_09806.peGramian` with
   `Papers.arxiv_2307_09806.peGramian_def`, `Papers.arxiv_2307_09806.peGramian_apply`,
   `Papers.arxiv_2307_09806.peGramian_transpose`, quadratic form identity
   `Papers.arxiv_2307_09806.peGramian_quadraticForm_eq`, and
   `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_theta_of_pe`.

## Main declarations

* `Papers.arxiv_2307_09806.refMismatch_bounded_of_bounded`,
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_slidingOutput_zero_of_mismatch_bounded`,
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_trackingError_zero_of_mismatch_bounded`.
* `Papers.arxiv_2307_09806.IsClosedLoop.noninvasiveness_only_if`,
  `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part2`,
  `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain`.
* `Papers.arxiv_2307_09806.peGramian`, `Papers.arxiv_2307_09806.peGramian_def`,
  `Papers.arxiv_2307_09806.peGramian_apply`, `Papers.arxiv_2307_09806.peGramian_transpose`,
  `Papers.arxiv_2307_09806.peGramian_quadraticForm_eq`,
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_theta_of_pe`.

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Theorem 1 (`\label{theoremmain}`, lines 304–310):
  `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part2`,
  `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain`.
- Proof Part 2 (`\label{systemopenloop2}`–`\label{ztilde52}`, lines 475–503):
  `Papers.arxiv_2307_09806.refMismatch_bounded_of_bounded`,
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_slidingOutput_zero_of_mismatch_bounded`,
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_trackingError_zero_of_mismatch_bounded`,
  `Papers.arxiv_2307_09806.IsClosedLoop.noninvasiveness_only_if`.
- Remark 2 (lines 511–513) and Section 5.3 (`\label{Ex3NonPE}`, lines 732–737):
  `Papers.arxiv_2307_09806.peGramian`,
  `Papers.arxiv_2307_09806.peGramian_def`, `Papers.arxiv_2307_09806.peGramian_apply`,
  `Papers.arxiv_2307_09806.peGramian_transpose`,
  `Papers.arxiv_2307_09806.peGramian_quadraticForm_eq`,
  `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_theta_of_pe`.

## Formalization Notes

- In `docsiamonline.tex` (lines 309, 502, 506, 567, 752), Part 2 claims that whenever `xr` is not
  a natural response, a stable equilibrium of the tracking-error system implies nonzero tracking
  error and nonzero control input. `Papers/arxiv_2307_09806/Errata.lean` gives explicit
  counterexamples for the unrestricted
  formulation via `Papers.arxiv_2307_09806.exists_closedLoop_tracking_nonnatural_nonvanishing`
  (tracking error
  converges to `0` under persistent mismatch via unbounded `φ`) and
  `Papers.arxiv_2307_09806.exists_closedLoop_noninvasive_nonnatural` (`ξ - ξ^r ≡ 0` and `u' ≡ 0`
  on `[1, ∞)` while
  `refMismatch (1 / 2) ≠ 0`).
- `Papers.arxiv_2307_09806.IsClosedLoop.tendsto_slidingOutput_zero_of_mismatch_bounded` eliminates
  the missing
  `φ`-boundedness step by splitting on `BddAbove (φ '' Ici 0)` and using
  `Papers.arxiv_2307_09806.IsClosedLoop.slidingOutput_scaled_bounded` on the unbounded branch,
  proving `y → 0` and
  `e^{(j)} → 0` unconditionally for bounded mismatch.
- `Papers.arxiv_2307_09806.IsClosedLoop.noninvasiveness_only_if` replaces the literal pointwise
  converse with the sharp
  windowed-integral, uniformly-continuous, periodic CBC, and tail `[T₀, ∞)` conditions.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

open ODE

namespace Papers.arxiv_2307_09806

/-! ### 1. Bounded Mismatch and Unconditional Part 2 Tracking Convergence -/

section BoundedMismatch

private lemma exists_bound_F_of_stateVec_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hF : Continuous F) (hx_bd : ∃ B : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d x t‖ ≤ B) :
    ∃ BF : ℝ, 0 ≤ BF ∧ ∀ t ≥ (0 : ℝ), ‖F (stateVec d x t)‖ ≤ BF := by
  obtain ⟨B, hB⟩ := hx_bd
  let B' : ℝ := max B 0
  obtain ⟨BF₀, hBF₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p))
      B').exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max BF₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hmem : stateVec d x t ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) B' := by
    rw [mem_closedBall_zero_iff]
    exact (hB t ht).trans (le_max_left _ _)
  exact (hBF₀ (stateVec d x t) hmem).trans (le_max_left _ _)

private lemma monotoneOn_phi_of_closedLoop {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hxr : IsSmoothRef d xr) (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    MonotoneOn φ (Ici 0) := by
  intro a ha b _ hab
  have hcont := (hcl.continuousOn_all hxr).2.2.1
  have hy_cont := (hcl.continuousOn_all hxr).2.2.2
  have hcl_f := isClosedLoop_iff.mp hcl
  have hγ_nn : 0 ≤ γ := hcl_f.2.2.2.1.le
  have hφ_d := hcl_f.2.2.2.2.2.2.2.2.2
  have hsub : Icc a b ⊆ Ici 0 := fun s hs ↦ ha.trans hs.1
  have hint : IntervalIntegrable (fun s ↦ γ * ‖slidingOutput lam x xr s‖ ^ 2) volume a b :=
    ((continuousOn_const.mul (hy_cont.norm.pow 2)).mono hsub).intervalIntegrable_of_Icc hab
  have hftc : ∫ s in a..b, γ * ‖slidingOutput lam x xr s‖ ^ 2 = φ b - φ a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hcont.mono hsub)
      (fun s hs ↦ (hφ_d s (ha.trans hs.1.le)).mono (fun _ hu ↦ ha.trans (hs.1.le.trans hu.le)))
      hint
  have hnn : 0 ≤ ∫ s in a..b, γ * ‖slidingOutput lam x xr s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ mul_nonneg hγ_nn (sq_nonneg _)
  linarith

private lemma continuousOn_fin_sum {n : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [ContinuousAdd F] {f : Fin n → E → F} {D : Set E}
    (hf : ∀ i : Fin n, ContinuousOn (f i) D) :
    ContinuousOn (fun x ↦ ∑ i : Fin n, f i x) D := by
  induction n with
  | zero => simpa only [Fin.sum_univ_zero] using continuousOn_const
  | succ n ih =>
    have h0 : ContinuousOn (f 0) D := hf 0
    have htail : ContinuousOn (fun x ↦ ∑ i : Fin n, f i.succ x) D :=
      ih (fun i ↦ hf i.succ)
    exact (h0.add htail).congr (fun x _ ↦ by rw [Fin.sum_univ_succ]; rfl)

private lemma tendsto_stateVec_sub_of_trackingError {p d : ℕ}
    {x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (he_lim : ∀ j ≤ d, Tendsto (trackingError x xr j) atTop (𝓝 0)) :
    Tendsto (fun t ↦ stateVec d x t - stateVec d xr t) atTop (𝓝 0) := by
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
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  have hnorm_lim : Tendsto (fun t ↦ ‖stateVec d x t - stateVec d xr t‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim

/-- Uniform boundedness of `refMismatch d F θ σ xr` on `[0, ∞)` whenever `F` is continuous and
`σ`, `stateVec d xr`, and `xr (d + 1)` are uniformly bounded on `[0, ∞)`. -/
theorem refMismatch_bounded_of_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hF : Continuous F)
    (hσ_bd : ∃ Bσ : ℝ, ∀ t ≥ (0 : ℝ), ‖σ t‖ ≤ Bσ)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hxr1_bd : ∃ Bxr1 : ℝ, ∀ t ≥ (0 : ℝ), ‖xr (d + 1) t‖ ≤ Bxr1) :
    ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ := by
  obtain ⟨BFr, _, hBFr_bd⟩ := exists_bound_F_of_stateVec_bounded hF hxr_bd
  obtain ⟨Bσ, hBσ⟩ := hσ_bd
  obtain ⟨Bxr1, hBxr1⟩ := hxr1_bd
  refine ⟨Bxr1 + (BFr * ‖θ‖ + Bσ), fun t ht ↦ ?_⟩
  rw [refMismatch_def]
  have h1 := hBxr1 t ht
  have h2 := (norm_toLp_mulVec_le (F (stateVec d xr t)) θ).trans
    (mul_le_mul_of_nonneg_right (hBFr_bd t ht) (norm_nonneg _))
  have h3 := hBσ t ht
  calc ‖xr (d + 1) t - (WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp) + σ t)‖
    _ ≤ ‖xr (d + 1) t‖ + ‖WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp) + σ t‖ :=
        norm_sub_le _ _
    _ ≤ ‖xr (d + 1) t‖ + (‖WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp)‖ + ‖σ t‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ ≤ Bxr1 + (BFr * ‖θ‖ + Bσ) := by linarith

/-- **Unconditional sliding-output convergence under bounded mismatch**: for any continuous `F`,
continuous excitation `σ`, and bounded `C^{d+1}` reference `xr` with uniformly bounded mismatch
`refMismatch d F θ σ xr`, `slidingOutput lam x xr t → 0` as `t → +∞` regardless of whether the
adaptive gain `φ` remains bounded or diverges to `+∞`. -/
theorem IsClosedLoop.tendsto_slidingOutput_zero_of_mismatch_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    Tendsto (slidingOutput lam x xr) atTop (𝓝 0) := by
  let y : ℝ → EuclideanSpace ℝ (Fin p) := slidingOutput lam x xr
  have hφ_mono : MonotoneOn φ (Ici 0) := monotoneOn_phi_of_closedLoop hxr hcl
  have hcont := hcl.continuousOn_all hxr
  have hcl_f := isClosedLoop_iff.mp hcl
  have hk : 0 < k := hcl_f.1
  have hκ : 0 < κ := hcl_f.2.1
  have hγ : 0 < γ := hcl_f.2.2.2.1
  have hφ_d := hcl_f.2.2.2.2.2.2.2.2.2
  by_cases hφ_bdd : BddAbove (φ '' Ici 0)
  · obtain ⟨M, hM⟩ := hφ_bdd
    have hM_ge : ∀ t ≥ (0 : ℝ), φ t ≤ M := fun t ht ↦ hM ⟨t, ht, rfl⟩
    let Bφ : ℝ := max |φ 0| |M|
    have hBφ_nn : 0 ≤ Bφ := (abs_nonneg _).trans (le_max_left _ _)
    have hBφ_bd : ∀ t ≥ (0 : ℝ), |φ t| ≤ Bφ := fun t ht ↦ by
      have hlo : φ 0 ≤ φ t := hφ_mono le_rfl ht ht
      have hhi : φ t ≤ M := hM_ge t ht
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith only [neg_abs_le (φ 0), le_max_left |φ 0| |M|, hlo]
      · linarith only [le_abs_self M, le_max_right |φ 0| |M|, hhi]
    let C_y : ℝ := (M - φ 0) / γ
    have hy_l2 : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ici 0) volume := by
      have hfi : ∀ T : ℝ, IntegrableOn (fun s ↦ ‖y s‖ ^ 2) (Ioc 0 T) volume := fun T ↦ by
        by_cases hT : 0 ≤ T
        · exact (((hcont.2.2.2.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set
            Ioc_subset_Icc_self
        · rw [Ioc_eq_empty (not_lt.mpr (not_le.mp hT).le)]
          exact integrableOn_empty
      have hint_bnd : ∀ᶠ T in (atTop : Filter ℝ), ∫ s in (0 : ℝ)..T, ‖‖y s‖ ^ 2‖ ≤ C_y := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        have hint : IntervalIntegrable (fun s ↦ γ * ‖y s‖ ^ 2) volume 0 T :=
          ((continuousOn_const.mul (hcont.2.2.2.norm.pow 2)).mono
            Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
        have hftc : ∫ s in (0 : ℝ)..T, γ * ‖y s‖ ^ 2 = φ T - φ 0 :=
          intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
            (hcont.2.2.1.mono Icc_subset_Ici_self)
            (fun s hs ↦ (hφ_d s hs.1.le).mono (fun _ hu ↦ hs.1.le.trans hu.le)) hint
        have hmul : γ * ∫ s in (0 : ℝ)..T, ‖y s‖ ^ 2 = φ T - φ 0 := by
          simpa only [intervalIntegral.integral_const_mul] using hftc
        have hle : ∫ s in (0 : ℝ)..T, ‖y s‖ ^ 2 ≤ C_y :=
          (le_div_iff₀' hγ).mpr (by linarith only [hmul, hM_ge T hT])
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle
      exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_Ioi_of_intervalIntegral_norm_bounded C_y 0 hfi tendsto_id hint_bnd)
    obtain ⟨Bz, _, Bθh, hBz_nn, _, hBθh_nn, hBz_bd, _, hBθh_bd, _⟩ :=
      hcl.aux_bounded_and_l2 hF hσ hxr
    obtain ⟨By, hBy_nn, hBy_bd⟩ :=
      hcl.slidingOutput_bounded_of_mismatch_bounded hF hσ hxr hxr_bd hΔ_bd
    obtain ⟨_, _, BF, _, _, _, hBF_nn, _, _, _, hBF_bd, _⟩ :=
      hcl.trackingError_and_state_bounded hF hσ hxr hxr_bd hΔ_bd
    obtain ⟨BFr, _, hBFr_bd⟩ := exists_bound_F_of_stateVec_bounded hF hxr_bd
    obtain ⟨BΔ, hBΔ⟩ := hΔ_bd
    let BΔ' : ℝ := max BΔ 0
    let Bg : ℝ := (BF + BFr) * Bθh + κ
    have hBg_nn : 0 ≤ Bg := by positivity
    let By' : ℝ := (BF + BFr) * ‖θ‖ + Bφ * By + Bg * Real.sqrt p + BΔ' + k * Bz
    let zt : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦
      adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0
    let g : ℝ → ℝ := adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ
    let yd : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦
      WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
        φ t • y t - g t • satVec ε (y t) - refMismatch d F θ σ xr t + (-k) • zt t
    have hy_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt y (yd t) (Ici 0) t := fun t ht ↦
      hcl.hasDerivWithinAt_slidingOutput hxr ht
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
        hF.continuousOn.comp (continuousOn_stateVec hcont.1) (mapsTo_univ _ _)
      have hFxr : ContinuousOn (fun τ ↦ F (stateVec d xr τ)) (Ici 0) :=
        hF.continuousOn.comp (continuousOn_stateVec hxr_cc) (mapsTo_univ _ _)
      have hzt_cont : ContinuousOn zt (Ici 0) := fun t ht ↦
        (IsClosedLoop.hasDerivWithinAt_aux hF hσ hxr hcl ht).continuousWithinAt
      have hFθ_cont : ContinuousOn
          (fun τ ↦ WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ θ.ofLp))
          (Ici 0) :=
        continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) continuousOn_const
      have hg_cont : ContinuousOn g (Ici 0) :=
        (continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) hcont.2.1).norm.add continuousOn_const
      have hsat_cont : ContinuousOn (fun τ ↦ satVec ε (y τ)) (Ici 0) :=
        (continuous_satVec p ε).continuousOn.comp hcont.2.2.2 (mapsTo_univ _ _)
      have hΔ_cont : ContinuousOn (refMismatch d F θ σ xr) (Ici 0) :=
        continuousOn_refMismatch hF hσ hxr
      have hyd_cont : ContinuousOn yd (Ici 0) :=
        (((hFθ_cont.sub (hcont.2.2.1.smul hcont.2.2.2)).sub (hg_cont.smul hsat_cont)).sub
          hΔ_cont).add (hzt_cont.const_smul (-k))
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
        have hmul := (norm_toLp_mulVec_le (F (stateVec d x t) - F (stateVec d xr t))
          (θhat t)).trans (mul_le_mul hF_bd (hBθh_bd t ht) (norm_nonneg _) (by positivity))
        linarith
      have hg_nn : 0 ≤ g t := by
        dsimp only [g]
        rw [adaptiveGain_def]
        linarith [norm_nonneg (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ
          (θhat t).ofLp)), hκ]
      have h3 : ‖g t • satVec ε (y t)‖ ≤ Bg * Real.sqrt p := by
        rw [norm_smul, Real.norm_of_nonneg hg_nn]
        exact mul_le_mul hg_bd (norm_satVec_le_sqrt ε (y t)) (norm_nonneg _) hBg_nn
      have hΔt : ‖refMismatch d F θ σ xr t‖ ≤ BΔ' := (hBΔ t ht).trans (le_max_left _ _)
      have h4 : ‖(-k) • zt t‖ ≤ k * Bz := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hk.le]
        exact mul_le_mul_of_nonneg_left (hBz_bd t ht) hk.le
      calc ‖yd t‖
        _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
              φ t • y t - g t • satVec ε (y t) - refMismatch d F θ σ xr t‖ +
              ‖(-k) • zt t‖ := norm_add_le _ _
        _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
              φ t • y t - g t • satVec ε (y t)‖ + ‖refMismatch d F θ σ xr t‖ +
            ‖(-k) • zt t‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
              φ t • y t‖ + ‖g t • satVec ε (y t)‖ + ‖refMismatch d F θ σ xr t‖ +
            ‖(-k) • zt t‖ :=
            add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
        _ ≤ ‖WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp)‖ +
              ‖φ t • y t‖ + ‖g t • satVec ε (y t)‖ + ‖refMismatch d F θ σ xr t‖ +
            ‖(-k) • zt t‖ :=
            add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
        _ ≤ By' := by dsimp only [By']; linarith
    have hν_lp : MemLp ν ∞ (volume.restrict (Ici 0)) := by
      refine memLp_top_of_bound (hν_cont.aestronglyMeasurable measurableSet_Ici)
        (2 * By * By') ((ae_restrict_iff' measurableSet_Ici).mpr
          (Eventually.of_forall fun t ht ↦ ?_))
      calc ‖ν t‖ = 2 * |⟪y t, yd t⟫| := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
        _ ≤ 2 * (‖y t‖ * ‖yd t‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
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
  · obtain ⟨Rφy, _, hRφy_bd⟩ := hcl.slidingOutput_scaled_bounded hF hσ hxr hxr_bd hΔ_bd
    have hφ_atTop : Tendsto φ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨y₀, ⟨t₀, ht₀, rfl⟩, hb⟩ := not_bddAbove_iff.mp hφ_bdd b
      refine ⟨t₀, fun t ht ↦ ?_⟩
      exact hb.le.trans (hφ_mono ht₀ (ht₀.trans ht) ht)
    have hdiv_lim : Tendsto (fun t ↦ Rφy / φ t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hφ_atTop
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hdiv_lim)
    · exact Eventually.of_forall fun t ↦ norm_nonneg (y t)
    · filter_upwards [eventually_ge_atTop (0 : ℝ), hφ_atTop.eventually_gt_atTop 0] with t ht hφpos
      have hsc : |φ t| * ‖y t‖ ≤ Rφy := by
        simpa only [norm_smul, Real.norm_eq_abs] using hRφy_bd t ht
      rw [abs_of_pos hφpos] at hsc
      exact (le_div_iff₀' hφpos).mpr hsc

/-- **Unconditional tracking-error convergence under bounded mismatch**: under continuous `F`,
continuous excitation `σ`, and bounded `C^{d+1}` reference `xr` with uniformly bounded mismatch
`refMismatch d F θ σ xr`, every tracking error `trackingError x xr j` (`j ≤ d`) and
`stateVec d x - stateVec d xr` converge to `0` as `t → +∞`. -/
theorem IsClosedLoop.tendsto_trackingError_zero_of_mismatch_bounded {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    (∀ j ≤ d, Tendsto (trackingError x xr j) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ stateVec d x t - stateVec d xr t) atTop (𝓝 0) := by
  have hcl_f := isClosedLoop_iff.mp hcl
  have hlam := hcl_f.2.2.2.2.2.1
  have hx_lt := hcl_f.2.2.2.2.2.2.1
  have hcont := hcl.continuousOn_all hxr
  have hy_lim : Tendsto (slidingOutput lam x xr) atTop (𝓝 0) :=
    hcl.tendsto_slidingOutput_zero_of_mismatch_bounded hF hσ hxr hxr_bd hΔ_bd
  have he_lim : ∀ j ≤ d, Tendsto (trackingError x xr j) atTop (𝓝 0) :=
    trackingError_tendsto_zero_of_slidingOutput_tendsto_zero hlam hx_lt hxr hcont.2.2.2 hy_lim
  exact ⟨he_lim, tendsto_stateVec_sub_of_trackingError he_lim⟩

end BoundedMismatch

/-! ### 2. Repaired Noninvasiveness Necessary Conditions -/

section Noninvasiveness

private lemma continuousOn_adaptiveControl {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    ContinuousOn (adaptiveControl d F σ xr lam k κ ε x θhat φ) (Ici 0) := by
  have hcont := hcl.continuousOn_all hxr
  have hxr_cc : ∀ j ≤ d, ContinuousOn (xr j) (Ici 0) := fun j hj ↦
    hxr.continuousOn (hj.trans (Nat.le_succ d))
  have hzt_cont : ContinuousOn
      (fun t ↦ adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) (Ici 0) :=
    fun t ht ↦ (IsClosedLoop.hasDerivWithinAt_aux hF hσ hxr hcl ht).continuousWithinAt
  have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Ici 0) :=
    hF.continuousOn.comp (continuousOn_stateVec hcont.1) (mapsTo_univ _ _)
  have hFxr : ContinuousOn (fun τ ↦ F (stateVec d xr τ)) (Ici 0) :=
    hF.continuousOn.comp (continuousOn_stateVec hxr_cc) (mapsTo_univ _ _)
  have hg_cont : ContinuousOn (adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ) (Ici 0) :=
    (continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) hcont.2.1).norm.add continuousOn_const
  have hsat_cont : ContinuousOn (fun τ ↦ satVec ε (slidingOutput lam x xr τ)) (Ici 0) :=
    (continuous_satVec p ε).continuousOn.comp hcont.2.2.2 (mapsTo_univ _ _)
  have hsum_cont : ContinuousOn
      (fun t ↦ ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t) (Ici 0) := by
    refine continuousOn_fin_sum fun j ↦ ?_
    have hj_le : j.1 + 1 ≤ d := j.2
    have he_cont : ContinuousOn (trackingError x xr (j.1 + 1)) (Ici 0) := by
      have heq : trackingError x xr (j.1 + 1) = fun t ↦ x (j.1 + 1) t - xr (j.1 + 1) t :=
        funext fun t ↦ trackingError_def x xr (j.1 + 1) t
      rw [heq]
      exact (hcont.1 (j.1 + 1) hj_le).sub (hxr_cc (j.1 + 1) hj_le)
    exact (continuousOn_const (c := lam j)).smul he_cont
  have hfb_cont : ContinuousOn (adaptiveFeedback F xr lam κ ε x θhat φ) (Ici 0) := by
    have heq : adaptiveFeedback F xr lam κ ε x θhat φ = fun t ↦
        -∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t -
          φ t • slidingOutput lam x xr t -
          adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
            satVec ε (slidingOutput lam x xr t) :=
      funext fun t ↦ adaptiveFeedback_def F xr lam κ ε x θhat φ t
    rw [heq]
    exact ((hsum_cont.neg).sub (hcont.2.2.1.smul hcont.2.2.2)).sub (hg_cont.smul hsat_cont)
  have hu_eq : adaptiveControl d F σ xr lam k κ ε x θhat φ = fun t ↦
      (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) +
        adaptiveFeedback F xr lam κ ε x θhat φ t :=
    funext fun t ↦ adaptiveControl_def d F σ xr lam k κ ε x θhat φ t
  rw [hu_eq]
  exact (hzt_cont.const_smul (-k)).add hfb_cont

private lemma tendsto_windowIntegral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf_lim : Tendsto f atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t ↦ ∫ τ in t..(t + s), f τ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf_lim (η / (2 * s)) (by positivity)
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [dist_zero_right]
  have hnorm_le : ∀ τ ∈ Ι t (t + s), ‖f τ‖ ≤ η / (2 * s) := fun τ hτ ↦ by
    have hle : t ≤ t + s := by linarith
    rw [uIoc_of_le hle] at hτ
    have hτT : T ≤ τ := ht.trans hτ.1.le
    simpa only [dist_zero_right] using (hT τ hτT).le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  have habs : |(t + s) - t| = s := by
    rw [add_sub_cancel_left, abs_of_pos hs]
  rw [habs] at hint
  have hlt : (η / (2 * s)) * s < η := by
    calc (η / (2 * s)) * s = η / 2 := by field_simp [hs.ne']
      _ < η := half_lt_self hη
  exact hint.trans_lt hlt

/-- **Repaired Part 2 noninvasiveness necessary conditions**: under locally Lipschitz `F`,
continuous excitation `σ`, and bounded `C^{d+1}` reference `xr` with uniformly bounded mismatch
`Δ := refMismatch d F θ σ xr`, any closed-loop solution satisfies:
1. Windowed integral residual `∫_t^{t+s} (u'(τ) - Δ(τ)) dτ → 0` for every `s > 0`;
2. If `u'(t) → 0`, then `∫_t^{t+s} Δ(τ) dτ → 0` for every `s > 0`;
3. If `Δ` is uniformly continuous on `[0, ∞)` and `u'(t) → 0`, then `Δ(t) → 0`;
4. If `Δ` is `T`-periodic (`0 < T`) on `[0, ∞)`, then `u'(t) → 0 ↔ ∀ t ≥ 0, Δ(t) = 0`;
5. On any tail `[T₀, ∞)` (`T₀ ≥ 0`), exact tracking `x j t = xr j t` (`j ≤ d`) implies
   `u'(t) = Δ(t)`, and joint exact tracking plus `u'(t) = 0` implies `Δ(t) = 0`. -/
theorem IsClosedLoop.noninvasiveness_only_if {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    (∀ s > (0 : ℝ),
        Tendsto (fun t ↦ ∫ τ in t..(t + s),
          (adaptiveControl d F σ xr lam k κ ε x θhat φ τ - refMismatch d F θ σ xr τ))
          atTop (𝓝 0)) ∧
      (Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) →
        ∀ s > (0 : ℝ),
          Tendsto (fun t ↦ ∫ τ in t..(t + s), refMismatch d F θ σ xr τ) atTop (𝓝 0)) ∧
      (UniformContinuousOn (refMismatch d F θ σ xr) (Ici 0) →
        Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) →
        Tendsto (refMismatch d F θ σ xr) atTop (𝓝 0)) ∧
      (∀ {T : ℝ}, 0 < T →
        (∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr (t + T) = refMismatch d F θ σ xr t) →
        (Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) ↔
          ∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0)) ∧
      (∀ T₀ ≥ (0 : ℝ), (∀ t ≥ T₀, ∀ j ≤ d, x j t = xr j t) →
        ∀ t ≥ T₀, adaptiveControl d F σ xr lam k κ ε x θhat φ t = refMismatch d F θ σ xr t) ∧
      (∀ T₀ ≥ (0 : ℝ),
        (∀ t ≥ T₀, (∀ j ≤ d, x j t = xr j t) ∧
          adaptiveControl d F σ xr lam k κ ε x θhat φ t = 0) →
        ∀ t ≥ T₀, refMismatch d F θ σ xr t = 0) := by
  let u' := adaptiveControl d F σ xr lam k κ ε x θhat φ
  let Δ := refMismatch d F θ σ xr
  let Fdiff : ℝ → EuclideanSpace ℝ (Fin p) := fun τ ↦
    WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ θ.ofLp)
  have hFc : Continuous F := hF.continuous
  have hcont := hcl.continuousOn_all hxr
  have hcl_f := isClosedLoop_iff.mp hcl
  have hxd := hcl_f.2.2.2.2.2.2.2.1
  have hxr_cc : ∀ j ≤ d, ContinuousOn (xr j) (Ici 0) := fun j hj ↦
    hxr.continuousOn (hj.trans (Nat.le_succ d))
  have hxrd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (xr d) (xr (d + 1) t) (Ici 0) t :=
    ((isSmoothRef_iff).mp hxr).1 d le_rfl
  have hΔ_cont : ContinuousOn Δ (Ici 0) := continuousOn_refMismatch hFc hσ hxr
  have hu'_cont : ContinuousOn u' (Ici 0) := continuousOn_adaptiveControl hFc hσ hxr hcl
  have hFdiff_cont : ContinuousOn Fdiff (Ici 0) := by
    have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Ici 0) :=
      hFc.continuousOn.comp (continuousOn_stateVec hcont.1) (mapsTo_univ _ _)
    have hFxr : ContinuousOn (fun τ ↦ F (stateVec d xr τ)) (Ici 0) :=
      hFc.continuousOn.comp (continuousOn_stateVec hxr_cc) (mapsTo_univ _ _)
    exact continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) continuousOn_const
  obtain ⟨he_lim, hstate_lim⟩ :=
    hcl.tendsto_trackingError_zero_of_mismatch_bounded hFc hσ hxr hxr_bd hΔ_bd
  obtain ⟨_, Bξ, _, _, _, _, _, _, _, hBξ_bd, _, _⟩ :=
    hcl.trackingError_and_state_bounded hFc hσ hxr hxr_bd hΔ_bd
  obtain ⟨Br, hBr⟩ := hxr_bd
  let R : ℝ := max Bξ (max Br 0)
  obtain ⟨LF, hLF⟩ :=
    (hF.locallyLipschitzOn.mono (subset_univ _)).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) R)
  have hFdiff_lim : Tendsto Fdiff atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun τ ↦ ((LF : ℝ) * ‖θ‖) * ‖stateVec d x τ - stateVec d xr τ‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hstate_lim.norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun τ ↦ norm_nonneg (Fdiff τ)) ?_ hnorm_lim)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have hmx : stateVec d x τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) R := by
      rw [mem_closedBall_zero_iff]
      exact (hBξ_bd τ hτ).trans (le_max_left _ _)
    have hmr : stateVec d xr τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1) × Fin p)) R := by
      rw [mem_closedBall_zero_iff]
      exact (hBr τ hτ).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hF_lip : ‖F (stateVec d x τ) - F (stateVec d xr τ)‖ ≤
        (LF : ℝ) * ‖stateVec d x τ - stateVec d xr τ‖ := by
      simpa only [dist_eq_norm] using hLF.dist_le_mul (stateVec d x τ) hmx (stateVec d xr τ) hmr
    calc ‖Fdiff τ‖
      _ ≤ ‖F (stateVec d x τ) - F (stateVec d xr τ)‖ * ‖θ‖ := norm_toLp_mulVec_le _ _
      _ ≤ ((LF : ℝ) * ‖stateVec d x τ - stateVec d xr τ‖) * ‖θ‖ :=
          mul_le_mul_of_nonneg_right hF_lip (norm_nonneg _)
      _ = ((LF : ℝ) * ‖θ‖) * ‖stateVec d x τ - stateVec d xr τ‖ := by ring
  have he_d_deriv : ∀ τ ≥ (0 : ℝ),
      HasDerivWithinAt (trackingError x xr d) (Fdiff τ + (u' τ - Δ τ)) (Ici 0) τ := by
    intro τ hτ
    have hsub_d : HasDerivWithinAt (trackingError x xr d)
        ((WithLp.toLp 2 (F (stateVec d x τ) *ᵥ θ.ofLp) + σ τ + u' τ) - xr (d + 1) τ)
        (Ici 0) τ := by
      have heq : trackingError x xr d = fun r ↦ x d r - xr d r :=
        funext fun r ↦ trackingError_def x xr d r
      rw [heq]
      exact (hxd τ hτ).sub (hxrd τ hτ)
    refine hsub_d.congr_deriv ?_
    dsimp only [Fdiff, u', Δ]
    rw [refMismatch_def]
    ext i
    simp [Matrix.sub_mulVec]
    ring
  have h1 : ∀ s > (0 : ℝ),
      Tendsto (fun t ↦ ∫ τ in t..(t + s), (u' τ - Δ τ)) atTop (𝓝 0) := by
    intro s hs
    have he_d_cont : ContinuousOn (trackingError x xr d) (Ici 0) := fun τ hτ ↦
      (he_d_deriv τ hτ).continuousWithinAt
    have heq : ∀ t ≥ (0 : ℝ), ∫ τ in t..(t + s), (u' τ - Δ τ) =
        (trackingError x xr d (t + s) - trackingError x xr d t) -
          ∫ τ in t..(t + s), Fdiff τ := by
      intro t ht
      have hle : t ≤ t + s := by linarith
      have hsub : Icc t (t + s) ⊆ Ici 0 := fun τ hτ ↦ ht.trans hτ.1
      have hi_F : IntervalIntegrable Fdiff volume t (t + s) :=
        (hFdiff_cont.mono hsub).intervalIntegrable_of_Icc hle
      have hi_uΔ : IntervalIntegrable (fun τ ↦ u' τ - Δ τ) volume t (t + s) :=
        ((hu'_cont.sub hΔ_cont).mono hsub).intervalIntegrable_of_Icc hle
      have hftc : ∫ τ in t..(t + s), (Fdiff τ + (u' τ - Δ τ)) =
          trackingError x xr d (t + s) - trackingError x xr d t :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle (he_d_cont.mono hsub)
          (fun τ hτ ↦ (he_d_deriv τ (ht.trans hτ.1.le)).mono
            (fun _ hu ↦ ht.trans (hτ.1.le.trans hu.le)))
          (hi_F.add hi_uΔ)
      rw [intervalIntegral.integral_add hi_F hi_uΔ] at hftc
      exact eq_sub_of_add_eq' hftc
    have hlim_rhs : Tendsto (fun t ↦ (trackingError x xr d (t + s) - trackingError x xr d t) -
        ∫ τ in t..(t + s), Fdiff τ) atTop (𝓝 0) := by
      have he_shift : Tendsto (fun t ↦ trackingError x xr d (t + s)) atTop (𝓝 0) :=
        (he_lim d le_rfl).comp (tendsto_atTop_add_const_right atTop s tendsto_id)
      have hint_F : Tendsto (fun t ↦ ∫ τ in t..(t + s), Fdiff τ) atTop (𝓝 0) :=
        tendsto_windowIntegral_zero hFdiff_lim hs
      simpa only [sub_zero] using (he_shift.sub (he_lim d le_rfl)).sub hint_F
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (heq t ht).symm
  have h2 : Tendsto u' atTop (𝓝 0) →
      ∀ s > (0 : ℝ), Tendsto (fun t ↦ ∫ τ in t..(t + s), Δ τ) atTop (𝓝 0) := by
    intro hu_lim s hs
    have hint_u : Tendsto (fun t ↦ ∫ τ in t..(t + s), u' τ) atTop (𝓝 0) :=
      tendsto_windowIntegral_zero hu_lim hs
    have hlim_sub : Tendsto (fun t ↦ (∫ τ in t..(t + s), u' τ) -
        ∫ τ in t..(t + s), (u' τ - Δ τ)) atTop (𝓝 0) := by
      simpa only [sub_zero] using hint_u.sub (h1 s hs)
    refine hlim_sub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hle : t ≤ t + s := by linarith
    have hsub : Icc t (t + s) ⊆ Ici 0 := fun τ hτ ↦ ht.trans hτ.1
    have hi_u : IntervalIntegrable u' volume t (t + s) :=
      (hu'_cont.mono hsub).intervalIntegrable_of_Icc hle
    have hi_uΔ : IntervalIntegrable (fun τ ↦ u' τ - Δ τ) volume t (t + s) :=
      ((hu'_cont.sub hΔ_cont).mono hsub).intervalIntegrable_of_Icc hle
    rw [← intervalIntegral.integral_sub hi_u hi_uΔ]
    congr 1
    ext τ
    abel_nf
  have h3 : UniformContinuousOn Δ (Ici 0) → Tendsto u' atTop (𝓝 0) → Tendsto Δ atTop (𝓝 0) := by
    intro hΔ_uc hu_lim
    have hwin := h2 hu_lim
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hΔ_uc (η / 2) (by positivity)
    let s : ℝ := δ / 2
    have hs : 0 < s := by positivity
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hwin s hs) (s * (η / 2)) (by positivity)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have hle : t ≤ t + s := by linarith
    have hsub : Icc t (t + s) ⊆ Ici 0 := fun τ hτ ↦ ht0.trans hτ.1
    have hi_Δ : IntervalIntegrable Δ volume t (t + s) :=
      (hΔ_cont.mono hsub).intervalIntegrable_of_Icc hle
    have hi_c : IntervalIntegrable (fun _ ↦ Δ t) volume t (t + s) :=
      intervalIntegrable_const
    have hsplit : s • Δ t = (∫ τ in t..(t + s), Δ τ) - ∫ τ in t..(t + s), (Δ τ - Δ t) := by
      rw [intervalIntegral.integral_sub hi_Δ hi_c, intervalIntegral.integral_const,
        add_sub_cancel_left]
      abel
    have hdiff_bd : ∀ τ ∈ Ι t (t + s), ‖Δ τ - Δ t‖ ≤ η / 2 := fun τ hτ ↦ by
      rw [uIoc_of_le hle] at hτ
      have hτ0 : 0 ≤ τ := ht0.trans hτ.1.le
      have hdist : dist τ t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
        have hle_s : τ - t ≤ s := by linarith [hτ.2]
        have hs_lt : s < δ := half_lt_self hδ
        exact hle_s.trans_lt hs_lt
      simpa only [dist_eq_norm] using (huc τ hτ0 t ht0 hdist).le
    have hint_diff : ‖∫ τ in t..(t + s), (Δ τ - Δ t)‖ ≤ s * (η / 2) := by
      have hle_i := intervalIntegral.norm_integral_le_of_norm_le_const hdiff_bd
      have habs : |(t + s) - t| = s := by rw [add_sub_cancel_left, abs_of_pos hs]
      rw [habs] at hle_i
      linarith
    have hint_Δ : ‖∫ τ in t..(t + s), Δ τ‖ < s * (η / 2) := by
      simpa only [dist_zero_right] using hT t htT
    have hsnorm : s * ‖Δ t‖ < s * η := by
      calc s * ‖Δ t‖ = ‖s • Δ t‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
        _ ≤ ‖∫ τ in t..(t + s), Δ τ‖ + ‖∫ τ in t..(t + s), (Δ τ - Δ t)‖ := by
            rw [hsplit]; exact norm_sub_le _ _
        _ < s * (η / 2) + s * (η / 2) := add_lt_add_of_lt_of_le hint_Δ hint_diff
        _ = s * η := by ring
    rw [dist_zero_right]
    exact lt_of_mul_lt_mul_left hsnorm hs.le
  have h4 : ∀ {T : ℝ}, 0 < T → (∀ t ≥ (0 : ℝ), Δ (t + T) = Δ t) →
      (Tendsto u' atTop (𝓝 0) ↔ ∀ t ≥ (0 : ℝ), Δ t = 0) := by
    intro T hT hper
    constructor
    · intro hu_lim t ht
      have hwin := h2 hu_lim
      have hper_nat : ∀ n : ℕ, ∀ τ ≥ (0 : ℝ), Δ (τ + (n : ℝ) * T) = Δ τ := fun n ↦ by
        induction n with
        | zero => intro τ _; simp
        | succ n ih =>
          intro τ hτ
          have hτn : 0 ≤ τ + (n : ℝ) * T := by positivity
          calc Δ (τ + ((n + 1 : ℕ) : ℝ) * T)
            _ = Δ ((τ + (n : ℝ) * T) + T) := by push_cast; ring_nf
            _ = Δ (τ + (n : ℝ) * T) := hper (τ + (n : ℝ) * T) hτn
            _ = Δ τ := ih τ hτ
      have hint_zero : ∀ s > (0 : ℝ), ∫ τ in t..(t + s), Δ τ = 0 := fun s hs ↦ by
        have hconst_seq : ∀ n : ℕ,
            ∫ τ in (t + (n : ℝ) * T)..(t + (n : ℝ) * T + s), Δ τ =
              ∫ τ in t..(t + s), Δ τ := fun n ↦ by
          have heq1 : (∫ τ in (t + (n : ℝ) * T)..(t + (n : ℝ) * T + s), Δ τ) =
              ∫ τ in t..(t + s), Δ (τ + (n : ℝ) * T) := by
            rw [intervalIntegral.integral_comp_add_right Δ ((n : ℝ) * T)]
            congr 1
            ring
          rw [heq1]
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le (by linarith : t ≤ t + s)] at hτ
          exact hper_nat n τ (ht.trans hτ.1)
        have hshift_atTop : Tendsto (fun n : ℕ ↦ t + (n : ℝ) * T) atTop atTop :=
          tendsto_atTop_add_const_left atTop t (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
        have hlim_seq : Tendsto
            (fun n : ℕ ↦ ∫ τ in (t + (n : ℝ) * T)..(t + (n : ℝ) * T + s), Δ τ)
            atTop (𝓝 0) :=
          (hwin s hs).comp hshift_atTop
        have hlim_const : Tendsto (fun _ : ℕ ↦ ∫ τ in t..(t + s), Δ τ) atTop (𝓝 0) :=
          hlim_seq.congr hconst_seq
        exact tendsto_const_nhds_iff.mp hlim_const
      refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun η hη ↦ ?_)
      rw [zero_add]
      obtain ⟨δ, hδ, hcont_t⟩ := Metric.continuousWithinAt_iff.mp (hΔ_cont t ht) (η / 2)
        (by positivity)
      let s : ℝ := δ / 2
      have hs : 0 < s := by positivity
      have hle : t ≤ t + s := by linarith
      have hsub : Icc t (t + s) ⊆ Ici 0 := fun τ hτ ↦ ht.trans hτ.1
      have hi_Δ : IntervalIntegrable Δ volume t (t + s) :=
        (hΔ_cont.mono hsub).intervalIntegrable_of_Icc hle
      have hi_c : IntervalIntegrable (fun _ ↦ Δ t) volume t (t + s) :=
        intervalIntegrable_const
      have hsplit : s • Δ t = -∫ τ in t..(t + s), (Δ τ - Δ t) := by
        rw [intervalIntegral.integral_sub hi_Δ hi_c, hint_zero s hs, zero_sub,
          intervalIntegral.integral_const, add_sub_cancel_left, neg_neg]
      have hdiff_bd : ∀ τ ∈ Ι t (t + s), ‖Δ τ - Δ t‖ ≤ η / 2 := fun τ hτ ↦ by
        rw [uIoc_of_le hle] at hτ
        have hτ0 : 0 ≤ τ := ht.trans hτ.1.le
        have hdist : dist τ t < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
          have hle_s : τ - t ≤ s := by linarith [hτ.2]
          exact hle_s.trans_lt (half_lt_self hδ)
        simpa only [dist_eq_norm] using (hcont_t hτ0 hdist).le
      have hint_diff : ‖∫ τ in t..(t + s), (Δ τ - Δ t)‖ ≤ s * (η / 2) := by
        have hle_i := intervalIntegral.norm_integral_le_of_norm_le_const hdiff_bd
        have habs : |(t + s) - t| = s := by rw [add_sub_cancel_left, abs_of_pos hs]
        rw [habs] at hle_i
        linarith
      have hsnorm : s * ‖Δ t‖ ≤ s * η := by
        calc s * ‖Δ t‖ = ‖s • Δ t‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
          _ = ‖∫ τ in t..(t + s), (Δ τ - Δ t)‖ := by rw [hsplit, norm_neg]
          _ ≤ s * (η / 2) := hint_diff
          _ ≤ s * η := by nlinarith
      exact le_of_mul_le_mul_left hsnorm hs
    · intro hΔ_zero
      exact (hcl.theoremmain_part1 hF hσ hxr ⟨Br, hBr⟩ hΔ_zero).2.2.2.2
  have h5a : ∀ T₀ ≥ (0 : ℝ), (∀ t ≥ T₀, ∀ j ≤ d, x j t = xr j t) →
      ∀ t ≥ T₀, u' t = Δ t := by
    intro T₀ hT₀ hx_eq t ht
    have ht0 : 0 ≤ t := hT₀.trans ht
    have hdiff1 : HasDerivWithinAt (fun r ↦ x d r - xr d r) 0 (Ici T₀) t := by
      refine (hasDerivWithinAt_const t (Ici T₀) (0 : EuclideanSpace ℝ (Fin p))).congr
        (fun r hr ↦ ?_) ?_
      · rw [hx_eq r hr d le_rfl, sub_self]
      · rw [hx_eq t ht d le_rfl, sub_self]
    have hdiff2 : HasDerivWithinAt (fun r ↦ x d r - xr d r)
        ((WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t + u' t) - xr (d + 1) t)
        (Ici T₀) t :=
      ((hxd t ht0).sub (hxrd t ht0)).mono (Ici_subset_Ici.mpr hT₀)
    have heq_d := (uniqueDiffOn_Ici T₀ t ht).eq_deriv _ hdiff1 hdiff2
    have hst : stateVec d x t = stateVec d xr t := stateVec_eq_iff.mpr (hx_eq t ht)
    have heq_d' : WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t + u' t = xr (d + 1) t :=
      sub_eq_zero.mp heq_d.symm
    dsimp only [u', Δ]
    rw [refMismatch_def, ← hst, ← heq_d']
    abel
  have h5b : ∀ T₀ ≥ (0 : ℝ),
      (∀ t ≥ T₀, (∀ j ≤ d, x j t = xr j t) ∧ u' t = 0) →
      ∀ t ≥ T₀, Δ t = 0 := by
    intro T₀ hT₀ hboth t ht
    have heq := h5a T₀ hT₀ (fun r hr ↦ (hboth r hr).1) t ht
    rw [← heq, (hboth t ht).2]
  exact ⟨h1, h2, h3, h4, h5a, h5b⟩

end Noninvasiveness

/-! ### 3. Theorem 1 Part 2 and Unified Theorem 1 -/

section TheoremOneMain

/-- **Part 2 of the closed-loop tracking and noninvasiveness theorem**: under locally Lipschitz `F`,
continuous excitation `σ`, and bounded `C^{d+1}` reference `xr` with uniformly bounded mismatch
`refMismatch d F θ σ xr`, the closed-loop state `stateVec d x` stays uniformly bounded on `[0, ∞)`
and satisfies all repaired noninvasiveness necessary conditions of
`Papers.arxiv_2307_09806.IsClosedLoop.noninvasiveness_only_if`. -/
theorem IsClosedLoop.theoremmain_part2 {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    (∃ Bξ : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d x t‖ ≤ Bξ) ∧
      (∀ s > (0 : ℝ),
        Tendsto (fun t ↦ ∫ τ in t..(t + s),
          (adaptiveControl d F σ xr lam k κ ε x θhat φ τ - refMismatch d F θ σ xr τ))
          atTop (𝓝 0)) ∧
      (Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) →
        ∀ s > (0 : ℝ),
          Tendsto (fun t ↦ ∫ τ in t..(t + s), refMismatch d F θ σ xr τ) atTop (𝓝 0)) ∧
      (UniformContinuousOn (refMismatch d F θ σ xr) (Ici 0) →
        Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) →
        Tendsto (refMismatch d F θ σ xr) atTop (𝓝 0)) ∧
      (∀ {T : ℝ}, 0 < T →
        (∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr (t + T) = refMismatch d F θ σ xr t) →
        (Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) ↔
          ∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0)) ∧
      (∀ T₀ ≥ (0 : ℝ), (∀ t ≥ T₀, ∀ j ≤ d, x j t = xr j t) →
        ∀ t ≥ T₀, adaptiveControl d F σ xr lam k κ ε x θhat φ t = refMismatch d F θ σ xr t) ∧
      (∀ T₀ ≥ (0 : ℝ),
        (∀ t ≥ T₀, (∀ j ≤ d, x j t = xr j t) ∧
          adaptiveControl d F σ xr lam k κ ε x θhat φ t = 0) →
        ∀ t ≥ T₀, refMismatch d F θ σ xr t = 0) := by
  obtain ⟨_, Bξ, _, _, _, _, _, _, _, hBξ_bd, _, _⟩ :=
    hcl.trackingError_and_state_bounded hF.continuous hσ hxr hxr_bd hΔ_bd
  exact ⟨⟨Bξ, hBξ_bd⟩, hcl.noninvasiveness_only_if hF hσ hxr hxr_bd hΔ_bd⟩

/-- **Unified closed-loop tracking and noninvasiveness theorem**: for any locally Lipschitz `F`,
continuous excitation `σ`, and bounded `C^{d+1}` reference `xr` with uniformly bounded mismatch,
combines:
1. Part 1 convergence and noninvasiveness when `refMismatch d F θ σ xr = 0` on `[0, ∞)`;
2. Part 1 convergence and noninvasiveness along any natural response `xstar` with
   `stateVec d xr = stateVec d xstar` on `[0, ∞)`;
3. Part 2 state boundedness and the six repaired noninvasiveness necessary conditions. -/
theorem IsClosedLoop.theoremmain {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) :
    ((∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0) →
      (∀ j ≤ d, Tendsto (trackingError x xr j) atTop (𝓝 0)) ∧
        Tendsto (fun t ↦ stateVec d x t - stateVec d xr t) atTop (𝓝 0) ∧
        (∃ Bφ : ℝ, ∀ t ≥ (0 : ℝ), |φ t| ≤ Bφ) ∧
        (∃ Bu : ℝ, ∀ t ≥ (0 : ℝ), ‖adaptiveControl d F σ xr lam k κ ε x θhat φ t‖ ≤ Bu) ∧
        Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0)) ∧
      (∀ xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p),
        IsNaturalResponse d F θ σ xstar →
        (∀ t ≥ (0 : ℝ), stateVec d xr t = stateVec d xstar t) →
        Tendsto (fun t ↦ stateVec d x t - stateVec d xstar t) atTop (𝓝 0) ∧
          (∃ Bφ : ℝ, ∀ t ≥ (0 : ℝ), |φ t| ≤ Bφ) ∧
          (∃ Bu : ℝ, ∀ t ≥ (0 : ℝ), ‖adaptiveControl d F σ xr lam k κ ε x θhat φ t‖ ≤ Bu) ∧
          Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0)) ∧
      ((∃ Bξ : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d x t‖ ≤ Bξ) ∧
        (∀ s > (0 : ℝ),
          Tendsto (fun t ↦ ∫ τ in t..(t + s),
            (adaptiveControl d F σ xr lam k κ ε x θhat φ τ - refMismatch d F θ σ xr τ))
            atTop (𝓝 0)) ∧
        (Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) →
          ∀ s > (0 : ℝ),
            Tendsto (fun t ↦ ∫ τ in t..(t + s), refMismatch d F θ σ xr τ) atTop (𝓝 0)) ∧
        (UniformContinuousOn (refMismatch d F θ σ xr) (Ici 0) →
          Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) →
          Tendsto (refMismatch d F θ σ xr) atTop (𝓝 0)) ∧
        (∀ {T : ℝ}, 0 < T →
          (∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr (t + T) = refMismatch d F θ σ xr t) →
          (Tendsto (adaptiveControl d F σ xr lam k κ ε x θhat φ) atTop (𝓝 0) ↔
            ∀ t ≥ (0 : ℝ), refMismatch d F θ σ xr t = 0)) ∧
        (∀ T₀ ≥ (0 : ℝ), (∀ t ≥ T₀, ∀ j ≤ d, x j t = xr j t) →
          ∀ t ≥ T₀, adaptiveControl d F σ xr lam k κ ε x θhat φ t = refMismatch d F θ σ xr t) ∧
        (∀ T₀ ≥ (0 : ℝ),
          (∀ t ≥ T₀, (∀ j ≤ d, x j t = xr j t) ∧
            adaptiveControl d F σ xr lam k κ ε x θhat φ t = 0) →
          ∀ t ≥ T₀, refMismatch d F θ σ xr t = 0)) := by
  refine ⟨fun hΔ ↦ hcl.theoremmain_part1 hF hσ hxr hxr_bd hΔ, fun xstar hxstar href_eq ↦ ?_,
    hcl.theoremmain_part2 hF hσ hxr hxr_bd hΔ_bd⟩
  obtain ⟨Br, hBr⟩ := hxr_bd
  have hxstar_bd : ∃ Bs : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xstar t‖ ≤ Bs :=
    ⟨Br, fun t ht ↦ by rw [← href_eq t ht]; exact hBr t ht⟩
  exact hcl.theoremmain_part1_of_isNaturalResponse hF hσ hxstar hxstar_bd hxr href_eq

end TheoremOneMain

/-! ### 4. Persistent Excitation (PE) Parameter Convergence -/

section PersistentExcitation

/-- Windowed regressor Gramian `∫_t^{t+s} F(ξ(τ))ᵀ F(ξ(τ)) dτ ∈ ℝ^{m×m}` along a trajectory `x`
over the time window `[t, t + s]`. -/
noncomputable def peGramian {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (s t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ τ in t..(t + s), ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j

/-- Definitional unfolding of `Papers.arxiv_2307_09806.peGramian`. -/
theorem peGramian_def {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (s t : ℝ) :
    peGramian d F x s t =
      Matrix.of fun i j ↦ ∫ τ in t..(t + s), ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2307_09806.peGramian`. -/
@[simp, grind =]
theorem peGramian_apply {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (s t : ℝ) (i j : Fin m) :
    peGramian d F x s t i j =
      ∫ τ in t..(t + s), ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j := rfl

/-- Symmetry of `Papers.arxiv_2307_09806.peGramian`:
`(peGramian d F x s t)ᵀ = peGramian d F x s t`. -/
theorem peGramian_transpose {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (s t : ℝ) :
    (peGramian d F x s t)ᵀ = peGramian d F x s t := by
  ext i j
  simp only [Matrix.transpose_apply, peGramian_apply, Matrix.mul_apply]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma continuousOn_matrix_entry {p m : ℕ} {A : ℝ → Matrix (Fin p) (Fin m) ℝ} {D : Set ℝ}
    (hA : ContinuousOn A D) (i : Fin p) (j : Fin m) :
    ContinuousOn (fun τ ↦ A τ i j) D := by
  intro t ht
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  have hlim : Tendsto (fun u ↦ |A u i j - A t i j|) (𝓝[D] t) (𝓝 0) := by
    have htend : Tendsto (fun u ↦ ‖A u - A t‖) (𝓝[D] t) (𝓝 0) := by
      have hc : Tendsto (fun u ↦ ‖A u - A t‖) (𝓝[D] t) (𝓝 ‖A t - A t‖) :=
        ((hA t ht).sub continuousWithinAt_const).norm
      simpa only [sub_self, norm_zero] using hc
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun u ↦ ?_) htend
    simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
      Matrix.norm_apply_le_l2_opNorm (A u - A t) i j
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [← Real.norm_eq_abs] using hlim)

/-- Quadratic-form identity for `Papers.arxiv_2307_09806.peGramian`: whenever `F` is continuous
and `x j` (`j ≤ d`)
are continuous on `[0, ∞)`, for all `t ≥ 0` and `t + s ≥ 0`,
`⟪v, peGramian d F x s t *ᵥ v⟫ = ∫ τ in t..(t + s), ‖F (stateVec d x τ) *ᵥ v‖ ^ 2`. -/
theorem peGramian_quadraticForm_eq {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hF : Continuous F) (hx : ∀ j ≤ d, ContinuousOn (x j) (Ici 0))
    {s t : ℝ} (ht : 0 ≤ t) (hts : 0 ≤ t + s) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, WithLp.toLp 2 (peGramian d F x s t *ᵥ v.ofLp)⟫ =
      ∫ τ in t..(t + s), ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ v.ofLp)‖ ^ 2 := by
  have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Ici 0) :=
    hF.continuousOn.comp (continuousOn_stateVec hx) (mapsTo_univ _ _)
  have hsub : uIcc t (t + s) ⊆ Ici 0 := fun τ hτ ↦ (le_inf ht hts).trans hτ.1
  have hentry_cont : ∀ i j : Fin m,
      ContinuousOn (fun τ ↦ ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j) (Ici 0) :=
    fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine continuousOn_fin_sum fun r ↦ ?_
      exact (continuousOn_matrix_entry hFx r i).mul (continuousOn_matrix_entry hFx r j)
  have hint_prod : ∀ i j : Fin m,
      IntervalIntegrable (fun τ ↦ (v i * v j) *
        ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j) volume t (t + s) :=
    fun i j ↦ ((continuousOn_const.mul (hentry_cont i j)).mono hsub).intervalIntegrable
  have hlhs : ⟪v, WithLp.toLp 2 (peGramian d F x s t *ᵥ v.ofLp)⟫ =
      ∑ i : Fin m, ∑ j : Fin m,
        ∫ τ in t..(t + s), (v i * v j) * ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, peGramian_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  rw [hlhs]
  have hsum_j : ∀ i : Fin m,
      (∑ j : Fin m, ∫ τ in t..(t + s),
        (v i * v j) * ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j) =
      ∫ τ in t..(t + s), ∑ j : Fin m,
        (v i * v j) * ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j :=
    fun i ↦ (intervalIntegral.integral_finsetSum fun j _ ↦ hint_prod i j).symm
  simp_rw [hsum_j]
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun τ ↦ ∑ j : Fin m,
        (v i * v j) * ((F (stateVec d x τ))ᵀ * F (stateVec d x τ)) i j) volume t (t + s) :=
    fun i _ ↦ (((continuousOn_fin_sum fun j ↦
      continuousOn_const.mul (hentry_cont i j)).mono hsub).intervalIntegrable)
  rw [← intervalIntegral.integral_finsetSum hint_i]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hnorm_sq : ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ v.ofLp)‖ ^ 2 =
      ⟪v, WithLp.toLp 2 ((F (stateVec d x τ))ᵀ *ᵥ
        (WithLp.toLp 2 (F (stateVec d x τ) *ᵥ v.ofLp)).ofLp)⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_mulVec_eq_inner_transpose]
    exact real_inner_comm _ _
  rw [hnorm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Persistent Excitation (PE) parameter convergence**: under locally Lipschitz `F`, continuous
bounded excitation `σ`, bounded `C^{d+1}` reference `xr` with uniformly bounded mismatch
`refMismatch d F θ σ xr`, and the PE lower bound
`μ ‖v‖² ≤ ⟪v, peGramian d F x s t *ᵥ v⟫` uniformly for `t ≥ T₀`, the adaptive parameter estimate
`θhat t` converges to the true parameter vector `θ` as `t → +∞`. -/
theorem IsClosedLoop.tendsto_theta_of_pe {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hF : LocallyLipschitz F) (hσ : ContinuousOn σ (Ici 0))
    (hσ_bd : ∃ Bσ : ℝ, ∀ t ≥ (0 : ℝ), ‖σ t‖ ≤ Bσ) (hxr : IsSmoothRef d xr)
    (hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec d xr t‖ ≤ Br)
    (hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch d F θ σ xr t‖ ≤ BΔ)
    (hcl : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ)
    (hpe : ∃ s > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      ∀ v : EuclideanSpace ℝ (Fin m),
        μ * ‖v‖ ^ 2 ≤ ⟪v, WithLp.toLp 2 (peGramian d F x s t *ᵥ v.ofLp)⟫) :
    Tendsto θhat atTop (𝓝 θ) := by
  obtain ⟨s, hs, μ, hμ, T₀, hT₀, hpe_bd⟩ := hpe
  have hFc : Continuous F := hF.continuous
  have hcont := hcl.continuousOn_all hxr
  have hcl_f := isClosedLoop_iff.mp hcl
  have hθ_d := hcl_f.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, BF, _, _, _, hBF_nn, _, _, _, hBF_bd, _⟩ :=
    hcl.trackingError_and_state_bounded hFc hσ hxr hxr_bd hΔ_bd
  have hzt_lim := hcl.tendsto_aux_zero hFc hσ hxr hxr_bd hΔ_bd
  have hFθ_lim :=
    (hcl.tendsto_auxDeriv_and_regressor_zero hF hσ hσ_bd hxr hxr_bd hΔ_bd).2
  let θtilde : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θhat t - θ
  have hθtilde_deriv : ∀ r ≥ (0 : ℝ),
      HasDerivWithinAt θtilde (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x r))ᵀ *ᵥ
        (adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0).ofLp))) (Ici 0) r :=
    fun r hr ↦ (hθ_d r hr).sub_const θ
  have hθtilde_deriv_bd : ∀ r ≥ (0 : ℝ),
      ‖WithLp.toLp 2 (S *ᵥ ((F (stateVec d x r))ᵀ *ᵥ
        (adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0).ofLp))‖ ≤
        ‖S‖ * BF * ‖adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0‖ := fun r hr ↦ by
    have h1 := norm_toLp_mulVec_le S
      (WithLp.toLp 2 ((F (stateVec d x r))ᵀ *ᵥ
        (adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0).ofLp))
    have h2 := norm_toLp_mulVec_le (F (stateVec d x r))ᵀ
      (adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0)
    rw [norm_l2OpNorm_transpose] at h2
    calc ‖WithLp.toLp 2 (S *ᵥ ((F (stateVec d x r))ᵀ *ᵥ
            (adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0).ofLp))‖
      _ ≤ ‖S‖ * (‖F (stateVec d x r)‖ *
            ‖adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ ≤ ‖S‖ * (BF * ‖adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hBF_bd r hr) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖S‖ * BF * ‖adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0‖ := by ring
  rw [← tendsto_sub_nhds_zero_iff]
  rw [Metric.tendsto_atTop]
  intro η hη
  let η' : ℝ := η / 2
  have hη' : 0 < η' := by positivity
  let a : ℝ := Real.sqrt (μ * η' ^ 2 / (4 * s))
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hFθ_lim a ha
  let b : ℝ := Real.sqrt (μ * η' ^ 2 / (4 * s))
  let c : ℝ := (‖S‖ * BF + 1) * (BF + 1) * s
  have hc : 0 < c := by positivity
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hzt_lim (b / c) (by positivity)
  refine ⟨max T₀ (max T₁ T₂), fun t ht ↦ ?_⟩
  have htT₀ : T₀ ≤ t := (le_max_left _ _).trans ht
  have htT₁ : T₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htT₂ : T₂ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 ≤ t := hT₀.trans htT₀
  have hts0 : 0 ≤ t + s := by linarith
  have hle : t ≤ t + s := by linarith
  have hpe_t := hpe_bd t htT₀ (θtilde t)
  rw [peGramian_quadraticForm_eq hFc hcont.1 ht0 hts0 (θtilde t)] at hpe_t
  have hmvt_bd : ∀ τ ∈ Icc t (t + s),
      ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t - θtilde τ).ofLp)‖ ≤ b := by
    intro τ hτ
    have hsub_t : Icc t (t + s) ⊆ Ici 0 := fun r hr ↦ ht0.trans hr.1
    have hderiv_Icc : ∀ r ∈ Icc t (t + s),
        HasDerivWithinAt θtilde (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x r))ᵀ *ᵥ
          (adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0).ofLp))) (Icc t (t + s)) r :=
      fun r hr ↦ (hθtilde_deriv r (hsub_t hr)).mono hsub_t
    have hbound_Icc : ∀ r ∈ Icc t (t + s),
        ‖WithLp.toLp 2 (S *ᵥ ((F (stateVec d x r))ᵀ *ᵥ
          (adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0).ofLp))‖ ≤
          (‖S‖ * BF + 1) * (b / c) := fun r hr ↦ by
      have hr0 : 0 ≤ r := hsub_t hr
      have hrT₂ : T₂ ≤ r := htT₂.trans hr.1
      have hzt_r : ‖adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0‖ ≤ b / c := by
        simpa only [dist_zero_right] using (hT₂ r hrT₂).le
      calc ‖WithLp.toLp 2 (S *ᵥ ((F (stateVec d x r))ᵀ *ᵥ
              (adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0).ofLp))‖
        _ ≤ ‖S‖ * BF * ‖adaptiveAux d F σ xr lam κ ε x θhat φ r - xr d 0‖ :=
            hθtilde_deriv_bd r hr0
        _ ≤ (‖S‖ * BF + 1) * (b / c) := by
            have hSBF : ‖S‖ * BF ≤ ‖S‖ * BF + 1 := le_add_of_nonneg_right zero_le_one
            exact mul_le_mul hSBF hzt_r (norm_nonneg _) (by positivity)
    have hmvt := (convex_Icc t (t + s)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_Icc hbound_Icc hτ (left_mem_Icc.mpr hle)
    have hdist_τ : ‖t - τ‖ ≤ s := by
      rw [norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr hτ.1)]
      linarith [hτ.2]
    have hθ_diff : ‖θtilde t - θtilde τ‖ ≤ (‖S‖ * BF + 1) * (b / c) * s :=
      hmvt.trans (mul_le_mul_of_nonneg_left hdist_τ (by positivity))
    have hFτ : ‖F (stateVec d x τ)‖ ≤ BF + 1 :=
      (hBF_bd τ (hsub_t hτ)).trans (le_add_of_nonneg_right zero_le_one)
    calc ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t - θtilde τ).ofLp)‖
      _ ≤ ‖F (stateVec d x τ)‖ * ‖θtilde t - θtilde τ‖ := norm_toLp_mulVec_le _ _
      _ ≤ (BF + 1) * ((‖S‖ * BF + 1) * (b / c) * s) :=
          mul_le_mul hFτ hθ_diff (norm_nonneg _) (by positivity)
      _ = b := by
          dsimp only [c]
          field_simp [hc.ne']
  have hint_bd : ∀ τ ∈ Icc t (t + s),
      ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t).ofLp)‖ ^ 2 ≤ μ * η' ^ 2 / s := by
    intro τ hτ
    have hsplit : WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t).ofLp) =
        WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde τ).ofLp) +
          WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t - θtilde τ).ofLp) := by
      ext i
      simp [Matrix.mulVec_sub]
    have h1 : ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde τ).ofLp)‖ ≤ a := by
      simpa only [dist_zero_right, θtilde] using (hT₁ τ (htT₁.trans hτ.1)).le
    have h2 : ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t - θtilde τ).ofLp)‖ ≤ b :=
      hmvt_bd τ hτ
    have htri : ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t).ofLp)‖ ≤ a + b := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hsq_sum : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      have h0 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      linarith
    have ha_sq : a ^ 2 = μ * η' ^ 2 / (4 * s) := Real.sq_sqrt (by positivity)
    calc ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t).ofLp)‖ ^ 2
      _ ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := hsq_sum
      _ = μ * η' ^ 2 / s := by rw [ha_sq]; field_simp [hs.ne']; ring
  have hFx_cont : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Ici 0) :=
    hFc.continuousOn.comp (continuousOn_stateVec hcont.1) (mapsTo_univ _ _)
  have hint_sq_cont : ContinuousOn
      (fun τ ↦ ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t).ofLp)‖ ^ 2) (Icc t (t + s)) :=
    ((continuousOn_toLp_matrix_mulVec (hFx_cont.mono (fun r (hr : r ∈ Icc t (t + s)) ↦
      ht0.trans hr.1)) continuousOn_const).norm.pow 2)
  have hint_le : ∫ τ in t..(t + s),
      ‖WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θtilde t).ofLp)‖ ^ 2 ≤
      ∫ _ in t..(t + s), (μ * η' ^ 2 / s) :=
    intervalIntegral.integral_mono_on hle (hint_sq_cont.intervalIntegrable_of_Icc hle)
      intervalIntegrable_const hint_bd
  have hconst_int : ∫ _ in t..(t + s), (μ * η' ^ 2 / s) = μ * η' ^ 2 := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    field_simp [hs.ne']
  have hμ_sq : μ * ‖θtilde t‖ ^ 2 ≤ μ * η' ^ 2 := hpe_t.trans (hint_le.trans_eq hconst_int)
  have hsq_le : ‖θtilde t‖ ^ 2 ≤ η' ^ 2 := le_of_mul_le_mul_left hμ_sq hμ
  have hnorm_le : ‖θtilde t‖ ≤ η' := le_of_pow_le_pow_left₀ two_ne_zero hη'.le hsq_le
  rw [dist_zero_right]
  exact hnorm_le.trans_lt (half_lt_self hη)

end PersistentExcitation

end Papers.arxiv_2307_09806
