module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Papers.arxiv_2310_05792.RateBounds
public import Papers.arxiv_2310_05792.InnerEpoch
public import Papers.arxiv_2310_05792.Algorithm
public import Papers.arxiv_2310_05792.TermBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Infinite

/-!
# Collision-Free History Tree for Lipschitz-Loss Counterexample

This module constructs an explicit Markovian performative prediction model `(ℓ, D, T)` on
`EuclideanSpace ℝ (Fin 1)` and binary sample space `Bool` demonstrating that parameterwise
Lipschitz continuity of the instantaneous loss (`HasLipschitzLoss`, Assumption E.1) cannot be
omitted from either the conditional epoch-bias bound (`lem:bound_term_2`, Appendix C Lemma C.2,
and `lem:bound_four_terms`, Section 4 Lemma 4.2) or the main convergence rate theorem (`thm1`,
Section 3 Theorem 3.1) of Haitong Liu, Qiang Li, and Hoi-To Wai, *Two-timescale Derivative Free
Optimization for Performative Prediction with Markovian Data* (`arXiv:2310.05792v1`) when
`0 < lam < 1` and `0 < ρ < 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_05792.counterexample_lemmaC2_missing_lipschitzLoss`: refutes Lemma C.2
  (`appendix.tex`) and Lemma 4.2 (`proof_outline.tex`) for every threshold pair `(t₁, t₂)` under
  Assumptions 3.1–3.5
  alone when `0 < lam < 1` and `0 < ρ < 1` without `HasLipschitzLoss`.
* `Papers.arxiv_2310_05792.counterexample_thm1_missing_lipschitzLoss`: refutes Theorem 3.1
  (`main_results.tex`) for every threshold `t₀` under Assumptions 3.1–3.5 alone
  when `0 < lam < 1` and `0 < ρ < 1` without `HasLipschitzLoss`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `appendix.tex`, `\label{lem:bound_term_2}` (Lemma C.2, lines 105–232) and `proof_outline.tex`,
  `\label{lem:bound_four_terms}` (Lemma 4.2, lines 89–115):
  `counterexample_lemmaC2_missing_lipschitzLoss`.
* `main_results.tex`, `\label{thm1}` (Theorem 3.1, lines 45–66):
  `counterexample_thm1_missing_lipschitzLoss`.

## Formalization Notes

Documents the sharpness discrepancy in `appendix.tex` Lemma C.2, `proof_outline.tex` Lemma 4.2,
and `main_results.tex` Theorem 3.1, which omit Assumption E.1 from their
formal statements when `λ ∈ (0, 1)`.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Basic Euclidean, Sign, and Schedule Helpers -/

section Helpers

lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp hsq

private lemma sphere_fin1_ofLp_eq_one_or_neg_one
    (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 ∨
      (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 = -1 := by
  have h1 : |(u : EuclideanSpace ℝ (Fin 1)).ofLp 0| = 1 := by
    rw [← norm_fin1_eq_abs]
    exact norm_eq_of_mem_sphere u
  exact (abs_eq zero_le_one).mp h1

lemma hasGradientAt_perfRisk_sin {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin 1) → Z → ℝ} {D : EuclideanSpace ℝ (Fin 1) → Measure Z}
    {a b : ℝ} (hperf : ∀ θ, perfRisk ℓ D θ = a * Real.sin (b * θ.ofLp 0))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (perfRisk ℓ D)
      ((a * b * Real.cos (b * θ.ofLp 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) θ := by
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd_lin : HasDerivAt (fun t : ℝ ↦ b * t) b (L0 θ) := by
    simpa using (hasDerivAt_id (L0 θ)).const_mul b
  have hd1 : HasDerivAt (fun t : ℝ ↦ a * Real.sin (b * t))
      (a * b * Real.cos (b * θ.ofLp 0)) (L0 θ) := by
    refine (((Real.hasDerivAt_sin (b * L0 θ)).comp (L0 θ) hd_lin).const_mul a).congr_deriv ?_
    dsimp [L0]
    ring
  have hf : HasFDerivAt (perfRisk ℓ D) ((a * b * Real.cos (b * θ.ofLp 0)) • L0) θ :=
    (hd1.comp_hasFDerivAt θ L0.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hperf)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [L0, toDual_apply_apply, EuclideanSpace.inner_single_left]

lemma isSmoothPerfRisk_of_perfRisk_sin {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin 1) → Z → ℝ} {D : EuclideanSpace ℝ (Fin 1) → Measure Z}
    {a b L : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (hab : |a| * b ^ 2 ≤ L)
    (hperf : ∀ θ, perfRisk ℓ D θ = a * Real.sin (b * θ.ofLp 0)) :
    IsSmoothPerfRisk ℓ D L := by
  rw [isSmoothPerfRisk_iff]
  refine ⟨hL, fun θ ↦ (hasGradientAt_perfRisk_sin hperf θ).differentiableAt, fun v₁ v₂ ↦ ?_⟩
  rw [(hasGradientAt_perfRisk_sin hperf v₁).gradient,
    (hasGradientAt_perfRisk_sin hperf v₂).gradient, ← sub_smul, norm_smul, Real.norm_eq_abs,
    show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one,
    show a * b * Real.cos (b * v₁.ofLp 0) - a * b * Real.cos (b * v₂.ofLp 0) =
      (a * b) * (Real.cos (b * v₁.ofLp 0) - Real.cos (b * v₂.ofLp 0)) by ring,
    abs_mul, abs_mul, abs_of_nonneg hb]
  have hcos : |Real.cos (b * v₁.ofLp 0) - Real.cos (b * v₂.ofLp 0)| ≤ b * ‖v₁ - v₂‖ := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [show b * v₁.ofLp 0 - b * v₂.ofLp 0 = b * (v₁ - v₂).ofLp 0 by simp [mul_sub],
      abs_mul, abs_of_nonneg hb, ← norm_fin1_eq_abs]
  calc
    |a| * b * |Real.cos (b * v₁.ofLp 0) - Real.cos (b * v₂.ofLp 0)|
        ≤ |a| * b * (b * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left hcos (mul_nonneg (abs_nonneg a) hb)
    _ = (|a| * b ^ 2) * ‖v₁ - v₂‖ := by ring
    _ ≤ L * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hab (norm_nonneg _)

lemma hasLipschitzDistMap_const {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) {L₁ : ℝ} (hL₁ : 0 < L₁) :
    HasLipschitzDistMap (fun _ : EuclideanSpace ℝ (Fin d) ↦ μ) L₁ := by
  rw [hasLipschitzDistMap_iff]
  refine ⟨hL₁, fun θ₁ θ₂ ↦ ?_⟩
  rw [probTvDist_self]
  exact mul_nonneg hL₁.le (norm_nonneg _)

lemma hasSmoothKernel_const {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel Z Z) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) :
    HasSmoothKernel (fun _ : EuclideanSpace ℝ (Fin d) ↦ κ) L₂ := by
  rw [hasSmoothKernel_iff]
  refine ⟨hL₂, fun θ₁ θ₂ z ↦ ?_⟩
  rw [probTvDist_self]
  exact mul_nonneg hL₂ (norm_nonneg _)

private lemma map_eval_zero_dfoTrajectoryMeasure {d : ℕ} [NeZero d]
    {Z : Type*} [MeasurableSpace Z]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    (dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀).map (fun ω ↦ ω 0) =
      Measure.dirac (θ₀, z₀) := by
  rw [dfoTrajectoryMeasure_def, Kernel.trajMeasure]
  let e := MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ OuterX d Z i
  have heval : (fun ω : Π n, OuterX d Z n ↦ ω 0) = e ∘ frestrictLe 0 := rfl
  rw [heval, ← Measure.map_map e.measurable (measurable_frestrictLe 0),
    Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map e.measurable e.symm.measurable]
  simp

lemma ae_eval_zero_dfoTrajectoryMeasure {d : ℕ} [NeZero d]
    {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    ∀ᵐ ω ∂(dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀), ω 0 = (θ₀, z₀) := by
  rw [ae_iff]
  have hsing : MeasurableSet ({(θ₀, z₀)}ᶜ : Set (EuclideanSpace ℝ (Fin d) × Z)) :=
    (measurableSet_singleton (θ₀, z₀)).compl
  have hmap := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d) × Z) ↦ ν {(θ₀, z₀)}ᶜ)
    (map_eval_zero_dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀)
  rw [Measure.map_apply (measurable_pi_apply 0) hsing,
    Measure.dirac_apply' (θ₀, z₀) hsing] at hmap
  simpa [Set.preimage, Set.indicator_of_notMem] using hmap

/-- Maps boolean state `true`/`false` to `1`/`-1`. -/
@[expose] def zSign (b : Bool) : ℝ := if b then 1 else -1

lemma zSign_eq_one_or_neg_one (b : Bool) : zSign b = 1 ∨ zSign b = -1 := by
  cases b <;> simp [zSign]

private lemma zSign_ne_zero (b : Bool) : zSign b ≠ 0 := by
  cases b <;> norm_num [zSign]

private lemma zSign_sq (b : Bool) : zSign b ^ 2 = 1 := by
  cases b <;> norm_num [zSign]

private lemma zSign_inj : Function.Injective zSign := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp only [zSign, Bool.false_eq_true, ↓reduceIte] at h; norm_num at h
  · simp only [zSign, ↓reduceIte] at h; norm_num at h
  · rfl

private lemma zSign_neg_of_ne {a b : Bool} (h : a ≠ b) : zSign a = -zSign b := by
  cases a <;> cases b
  · exact absurd rfl h
  · norm_num [zSign]
  · norm_num [zSign]
  · exact absurd rfl h

/-- Maps boolean direction flag `true`/`false` to `1`/`-1`. -/
@[expose] def uSign : Bool → ℝ := zSign

/-- Extracts the sign boolean from a unit vector in `S^0 ⊂ ℝ^1`. -/
@[expose] def dirToBool (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : Bool :=
  decide (0 ≤ (u : EuclideanSpace ℝ (Fin 1)).ofLp 0)

lemma uSign_dirToBool (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    uSign (dirToBool u) = (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 := by
  rcases sphere_fin1_ofLp_eq_one_or_neg_one u with hu | hu <;>
    simp [dirToBool, uSign, zSign, hu]

/-- Amplitude `1 / 2000` of the oscillatory counterexample perturbation `cePerturb`. -/
@[expose] def ceB : ℝ := 1 / 2000

/-- Amplitude `1 / 200000` of the smooth performative sine component in `ceLipLoss`. -/
@[expose] def ceEps : ℝ := 1 / 200000

/-- Loss bound constant `ceB + ceEps` for `ceLipLoss`. -/
@[expose] def ceG : ℝ := ceB + ceEps

/-- Forgetting factor `1 / 4` used in the non-Lipschitz counterexample. -/
@[expose] def ceLam : ℝ := 1 / 4

/-- Geometric mixing rate `7 / 8` of `ceLipKernel`. -/
@[expose] def ceRho : ℝ := 7 / 8

/-- Query radius schedule `k ↦ (1 + k) ^ (-1 / 6)` for the counterexample. -/
@[expose] def ceDelta (k : ℕ) : ℝ := powerStepSize 1 (1 / 6) k

/-- Outer step-size schedule `k ↦ (1 + k) ^ (-2 / 3)` for the counterexample. -/
@[expose] def ceEta (k : ℕ) : ℝ := powerStepSize 1 (2 / 3) k

/-- Mixing-adapted epoch lengths `max 1 ⌈(2 / log (1 / max ceRho ceLam)) * log (1 + k)⌉₊`. -/
@[expose] def ceTau (k : ℕ) : ℕ :=
  max 1 ⌈(2 / Real.log (1 / max ceRho ceLam)) * Real.log (1 + (k : ℝ))⌉₊

private lemma ceB_pos : 0 < ceB := by norm_num [ceB]
lemma ceEps_pos : 0 < ceEps := by norm_num [ceEps]
lemma ceG_pos : 0 < ceG := by norm_num [ceG, ceB, ceEps]
lemma ceLam_pos : 0 < ceLam := by norm_num [ceLam]
lemma ceLam_lt_one : ceLam < 1 := by norm_num [ceLam]
lemma ceRho_pos : 0 < ceRho := by norm_num [ceRho]
lemma ceRho_lt_one : ceRho < 1 := by norm_num [ceRho]
lemma ceDelta_pos (k : ℕ) : 0 < ceDelta k := powerStepSize_pos zero_lt_one _ k
lemma ceEta_pos (k : ℕ) : 0 < ceEta k := powerStepSize_pos zero_lt_one _ k

lemma ceEta_div_ceDelta_le_one (k : ℕ) : ceEta k / ceDelta k ≤ 1 := by
  rw [div_le_one (ceDelta_pos k)]
  dsimp [ceEta, ceDelta]
  rw [powerStepSize_apply, powerStepSize_apply, one_mul, one_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)

lemma ceEta_div_ceDelta_sq (k : ℕ) :
    ceEta k / ceDelta k ^ 2 = (1 + (k : ℝ)) ^ (-(1 / 3 : ℝ)) := by
  have hk : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  dsimp [ceEta, ceDelta]
  rw [powerStepSize_apply, powerStepSize_apply, one_mul, one_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul hk.le, ← Real.rpow_sub hk]
  norm_num

private lemma ceMax_rho_lam : max ceRho ceLam = 7 / 8 := by norm_num [ceRho, ceLam]

lemma ceTau_ge_one (k : ℕ) : 1 ≤ ceTau k := le_max_left 1 _

lemma ceTau_ge_two_of_pos {k : ℕ} (hk : 1 ≤ k) : 2 ≤ ceTau k := by
  have hmax : (1 : ℝ) / max ceRho ceLam = 8 / 7 := by rw [ceMax_rho_lam]; norm_num
  have hlog_pos : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
  have hlog_ub : Real.log (8 / 7) ≤ 1 / 7 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
  have hinv_ge : (14 : ℝ) ≤ 2 / Real.log (8 / 7) := by
    rw [le_div_iff₀ hlog_pos]
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hk_ge : (2 : ℝ) ≤ 1 + (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log (1 + (k : ℝ)) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) hk_ge)
  have hprod : (2 : ℝ) ≤ (2 / Real.log (1 / max ceRho ceLam)) * Real.log (1 + (k : ℝ)) := by
    rw [hmax]
    nlinarith
  have hceil : 2 ≤ ⌈(2 / Real.log (1 / max ceRho ceLam)) * Real.log (1 + (k : ℝ))⌉₊ := by
    rw [← Nat.cast_le (α := ℝ)]
    exact hprod.trans (Nat.le_ceil _)
  exact hceil.trans (le_max_right 1 _)

lemma ceTau_log_lb (k : ℕ) :
    (1 / Real.log (1 / max ceRho ceLam)) *
      (Real.log (1 + (k : ℝ)) + max (Real.log (1 / 1)) 0) ≤ (ceTau k : ℝ) := by
  have hmax : (1 : ℝ) / max ceRho ceLam = 8 / 7 := by rw [ceMax_rho_lam]; norm_num
  have hlog_pos : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
  have hk_ge : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlogk : 0 ≤ Real.log (1 + (k : ℝ)) := Real.log_nonneg hk_ge
  rw [div_one, Real.log_one, max_self, add_zero]
  have hle1 : (1 / Real.log (1 / max ceRho ceLam)) * Real.log (1 + (k : ℝ)) ≤
      (2 / Real.log (1 / max ceRho ceLam)) * Real.log (1 + (k : ℝ)) := by
    rw [hmax]
    gcongr
    norm_num
  have hmax_cast :
      (⌈(2 / Real.log (1 / max ceRho ceLam)) * Real.log (1 + (k : ℝ))⌉₊ : ℝ) ≤ (ceTau k : ℝ) := by
    rw [Nat.cast_le]
    exact le_max_right 1 _
  exact hle1.trans ((Nat.le_ceil _).trans hmax_cast)

lemma ceMaxPowTau_le (k : ℕ) : (max ceRho ceLam) ^ ceTau k ≤ 1 / (1 + (k : ℝ)) := by
  have hlb := ceTau_log_lb k
  rw [div_one, Real.log_one, max_self, add_zero, one_div_mul_eq_div] at hlb
  exact max_pow_tau_le_inv ceRho_pos.le ceRho_lt_one ceLam_lt_one (ceTau_ge_one k) hlb

end Helpers

/-! ### 2. Discrete History Tree and Collision-Free Oscillatory Perturbation -/

section HistoryTree

/-- Maps global step index `N` to `(epoch k, inner step m)` under epoch schedule `ceTau`. -/
@[expose] def stepIdx : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | N + 1 =>
    let p := stepIdx N
    if p.2 + 1 < ceTau p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

lemma stepIdx_snd_lt (N : ℕ) : (stepIdx N).2 < ceTau (stepIdx N).1 := by
  induction N with
  | zero => exact ceTau_ge_one 0
  | succ N ih =>
    dsimp [stepIdx]
    split_ifs with h
    · exact h
    · exact ceTau_ge_one _

/-- Total number of inner steps strictly before outer epoch `k`. -/
@[expose] def epochPrefixSum (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, ceTau j

private lemma epochPrefixSum_zero : epochPrefixSum 0 = 0 := rfl

lemma epochPrefixSum_succ (k : ℕ) :
    epochPrefixSum (k + 1) = epochPrefixSum k + ceTau k :=
  Finset.sum_range_succ ceTau k

lemma stepIdx_epochPrefixSum_add :
    ∀ k m : ℕ, m < ceTau k → stepIdx (epochPrefixSum k + m) = (k, m) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [epochPrefixSum_zero, zero_add]
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : m < ceTau 0 := Nat.lt_of_succ_lt hm
      simp [stepIdx, ih hm', hm]
  | succ k ih =>
    have hprev : stepIdx (epochPrefixSum k + (ceTau k - 1)) = (k, ceTau k - 1) :=
      ih (ceTau k - 1) (by have := ceTau_ge_one k; omega)
    have hend : stepIdx (epochPrefixSum (k + 1)) = (k + 1, 0) := by
      have heq : epochPrefixSum (k + 1) = (epochPrefixSum k + (ceTau k - 1)) + 1 := by
        rw [epochPrefixSum_succ]; have := ceTau_ge_one k; omega
      rw [heq]
      dsimp [stepIdx]
      rw [hprev]
      have hnot : ¬ (ceTau k - 1 + 1 < ceTau k) := by have := ceTau_ge_one k; omega
      simp [hnot]
    intro m hm
    induction m with
    | zero => simpa using hend
    | succ m ihm =>
      have hm' : m < ceTau (k + 1) := Nat.lt_of_succ_lt hm
      rw [← Nat.add_assoc]
      dsimp [stepIdx]
      rw [ihm hm']
      simp [hm]

lemma stepIdx_epochPrefixSum_sub_one (k : ℕ) :
    stepIdx (epochPrefixSum k + (ceTau k - 1)) = (k, ceTau k - 1) :=
  stepIdx_epochPrefixSum_add k (ceTau k - 1) (Nat.sub_lt (ceTau_ge_one k) zero_lt_one)

/-- Returns `true` iff global step `N` is the final inner iteration of its epoch. -/
@[expose] def isEpochEnd (N : ℕ) : Bool :=
  decide (¬ ((stepIdx N).2 + 1 < ceTau (stepIdx N).1))

/-- Discrete branching choice at global step `N` (`stay z` within an epoch, `turn z u` at an
epoch boundary). -/
inductive StepChoice : Bool → Type
  | stay (z : Bool) : StepChoice false
  | turn (z u : Bool) : StepChoice true

/-- Sample observation `z` selected by a `StepChoice`. -/
@[expose] def choiceZ {b : Bool} : StepChoice b → Bool
  | .stay z => z
  | .turn z _ => z

/-- Updated spherical direction flag after applying a `StepChoice`. -/
@[expose] def choiceU (uOld : Bool) {b : Bool} : StepChoice b → Bool
  | .stay _ => uOld
  | .turn _ u => u

/-- Replaces the new direction flag in a `StepChoice` when `b = true`. -/
@[expose] def setChoiceU (uNew : Bool) {b : Bool} : StepChoice b → StepChoice b
  | .stay z => .stay z
  | .turn z _ => .turn z uNew

/-- Returns `true` iff the branch is an epoch-boundary `turn` choice. -/
@[expose] def choiceIsTurn {b : Bool} : StepChoice b → Bool
  | .stay _ => false
  | .turn _ _ => true

lemma choiceIsTurn_eq {b : Bool} (br : StepChoice b) : choiceIsTurn br = b := by
  cases br <;> rfl

lemma choiceIsTurn_setChoiceU (uNew : Bool) {b : Bool} (br : StepChoice b) :
    choiceIsTurn (setChoiceU uNew br) = choiceIsTurn br := by
  cases br <;> rfl

lemma choiceZ_setChoiceU (uNew : Bool) {b : Bool} (br : StepChoice b) :
    choiceZ (setChoiceU uNew br) = choiceZ br := by
  cases br <;> rfl

lemma choiceU_setChoiceU (uOld uNew : Bool) {b : Bool} (br : StepChoice b) :
    choiceU uOld (setChoiceU uNew br) = if choiceIsTurn br then uNew else uOld := by
  cases br <;> rfl

/-- Equivalence `StepChoice false ≃ Bool`. -/
@[expose] def equivStepChoiceFalse : StepChoice false ≃ Bool where
  toFun := fun | .stay z => z
  invFun := fun z ↦ .stay z
  left_inv := fun | .stay _ => rfl
  right_inv := fun _ ↦ rfl

/-- Equivalence `StepChoice true ≃ Bool × Bool`. -/
@[expose] def equivStepChoiceTrue : StepChoice true ≃ Bool × Bool where
  toFun := fun | .turn z u => (z, u)
  invFun := fun p ↦ .turn p.1 p.2
  left_inv := fun | .turn _ _ => rfl
  right_inv := fun _ ↦ rfl

instance instFintypeStepChoice (b : Bool) : Fintype (StepChoice b) :=
  match b with
  | false => Fintype.ofEquiv Bool equivStepChoiceFalse.symm
  | true => Fintype.ofEquiv (Bool × Bool) equivStepChoiceTrue.symm

instance instDecidableEqStepChoice : (b : Bool) → DecidableEq (StepChoice b)
  | false => fun x y ↦ match x, y with
    | .stay z₁, .stay z₂ =>
      if h : z₁ = z₂ then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
  | true => fun x y ↦ match x, y with
    | .turn z₁ u₁, .turn z₂ u₂ =>
      if hz : z₁ = z₂ then
        if hu : u₁ = u₂ then isTrue (by rw [hz, hu])
        else isFalse (by intro heq; cases heq; exact hu rfl)
      else isFalse (by intro heq; cases heq; exact hz rfl)

private lemma stepChoice_ne_implies {b : Bool} (uOld : Bool) {br₁ br₂ : StepChoice b}
    (hne : br₁ ≠ br₂) :
    choiceZ br₁ ≠ choiceZ br₂ ∨ choiceU uOld br₁ ≠ choiceU uOld br₂ := by
  cases br₁ with
  | stay z₁ =>
    cases br₂ with
    | stay z₂ => exact Or.inl fun h ↦ hne (by congr 1)
  | turn z₁ u₁ =>
    cases br₂ with
    | turn z₂ u₂ =>
      by_cases hz : z₁ = z₂
      · exact Or.inr fun hu ↦ hne (by congr 1)
      · exact Or.inl hz

/-- Finite history tree at global step `N`. -/
@[expose] def Hist : ℕ → Type
  | 0 => Bool
  | N + 1 => Hist N × StepChoice (isEpochEnd N)

instance instFintypeHist : (N : ℕ) → Fintype (Hist N)
  | 0 => inferInstanceAs (Fintype Bool)
  | N + 1 => @instFintypeProd _ _ (instFintypeHist N) inferInstance

instance instDecidableEqHist : (N : ℕ) → DecidableEq (Hist N)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | N + 1 => @instDecidableEqProd _ _ (instDecidableEqHist N) inferInstance

/-- State recorded at a node of the history tree (`θEpoch`, `θCurr`, `zCurr`, `uCurr`). -/
structure NodeState where
  /-- Outer epoch parameter at the start of the current epoch. -/
  θEpoch : ℝ
  /-- Current inner parameter coordinate. -/
  θCurr : ℝ
  /-- Latest discrete sample `z`. -/
  zCurr : Bool
  /-- Active spherical direction flag. -/
  uCurr : Bool

/-- Desired drift-inducing sign of `cePerturb` at node state `s`. -/
@[expose] def targetSign (s : NodeState) : ℝ :=
  zSign s.zCurr * uSign s.uCurr * (if 0 ≤ s.θEpoch then 1 else -1)

private lemma targetSign_eq_one_or_neg_one (s : NodeState) :
    targetSign s = 1 ∨ targetSign s = -1 := by
  dsimp [targetSign]
  rcases zSign_eq_one_or_neg_one s.zCurr with hz | hz <;>
    rcases zSign_eq_one_or_neg_one s.uCurr with hu | hu <;>
    split_ifs <;> simp [hz, uSign, hu]

/-- Target perturbation value interval `[3/4 * ceB, ceB]` (or negated) aligned with `targetSign`.
-/
@[expose] def targetInterval (s : NodeState) : Set ℝ :=
  if 0 ≤ targetSign s then Set.Icc (3 / 4 * ceB) ceB else Set.Icc (-ceB) (-(3 / 4 * ceB))

private lemma abs_le_of_mem_targetInterval {v : ℝ} {s : NodeState}
    (hv : v ∈ targetInterval s) : |v| ≤ ceB := by
  have hB := ceB_pos
  dsimp [targetInterval] at hv
  split_ifs at hv with hs
  · rw [Set.mem_Icc] at hv
    exact abs_le.mpr ⟨by linarith, hv.2⟩
  · rw [Set.mem_Icc] at hv
    exact abs_le.mpr ⟨hv.1, by linarith⟩

lemma targetSign_mul_ge_of_mem_targetInterval {v : ℝ} {s : NodeState}
    (hv : v ∈ targetInterval s) : 3 / 4 * ceB ≤ targetSign s * v := by
  dsimp [targetInterval] at hv
  rcases targetSign_eq_one_or_neg_one s with hs | hs
  · split_ifs at hv with hpos
    · rw [Set.mem_Icc] at hv
      rw [hs, one_mul]
      exact hv.1
    · exfalso; apply hpos; rw [hs]; norm_num
  · split_ifs at hv with hpos
    · exfalso; rw [hs] at hpos; norm_num at hpos
    · rw [Set.mem_Icc] at hv
      rw [hs, neg_one_mul]
      linarith [hv.2]

private lemma targetInterval_infinite (s : NodeState) : (targetInterval s).Infinite := by
  have hB := ceB_pos
  dsimp [targetInterval]
  split_ifs
  · exact Set.Icc_infinite (by linarith)
  · exact Set.Icc_infinite (by linarith)

/-- Advances `NodeState` across one inner or epoch-boundary step using perturbation value `v`. -/
@[expose] def stepNodeState (N : ℕ) (s : NodeState) (v : ℝ)
    (br : StepChoice (isEpochEnd N)) : NodeState :=
  let k := (stepIdx N).1
  let m := (stepIdx N).2
  let q := s.θCurr + ceDelta k * uSign s.uCurr
  let c := ceEta k * ceLam ^ (ceTau k - (m + 1)) / ceDelta k
  let θNext := s.θCurr - c * (ceEps * Real.sin q + zSign (choiceZ br) * v) * uSign s.uCurr
  { θEpoch := if choiceIsTurn br then θNext else s.θEpoch
    θCurr := θNext
    zCurr := choiceZ br
    uCurr := choiceU s.uCurr br }

/-- Query point `θ' + δ u'` reached at step `N + 1` after taking branch `br`. -/
@[expose] def nextQueryX (N : ℕ) (s : NodeState) (v : ℝ)
    (br : StepChoice (isEpochEnd N)) : ℝ :=
  let s' := stepNodeState N s v br
  s'.θCurr + ceDelta (stepIdx (N + 1)).1 * uSign s'.uCurr

lemma exists_good_val (N : ℕ) (s : NodeState) (avoid : Finset ℝ) :
    ∃ v ∈ targetInterval s,
      (∀ br, nextQueryX N s v br ∉ avoid) ∧
      (∀ br₁ br₂, br₁ ≠ br₂ → nextQueryX N s v br₁ ≠ nextQueryX N s v br₂) := by
  let k := (stepIdx N).1
  let m := (stepIdx N).2
  let q := s.θCurr + ceDelta k * uSign s.uCurr
  let c := ceEta k * ceLam ^ (ceTau k - (m + 1)) / ceDelta k
  have hc : 0 < c := div_pos (mul_pos (ceEta_pos k) (pow_pos ceLam_pos _)) (ceDelta_pos k)
  let A : StepChoice (isEpochEnd N) → ℝ := fun br ↦
    s.θCurr - c * ceEps * Real.sin q * uSign s.uCurr +
      ceDelta (stepIdx (N + 1)).1 * uSign (choiceU s.uCurr br)
  let α : StepChoice (isEpochEnd N) → ℝ := fun br ↦
    c * zSign (choiceZ br) * uSign s.uCurr
  have hα_ne (br : StepChoice (isEpochEnd N)) : α br ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc.ne' (zSign_ne_zero _)) (zSign_ne_zero _)
  have hnq_eq (v : ℝ) (br : StepChoice (isEpochEnd N)) :
      nextQueryX N s v br = A br - α br * v := by
    dsimp [nextQueryX, stepNodeState, A, α, k, m, q, c]; ring
  let bad1 : Finset ℝ :=
    avoid.biUnion fun a ↦ Finset.univ.image fun br ↦ (A br - a) / α br
  let bad2 : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image fun p :
        StepChoice (isEpochEnd N) × StepChoice (isEpochEnd N) ↦
      (A p.1 - A p.2) / (α p.1 - α p.2)
  obtain ⟨v, hv_mem, hv_not⟩ :=
    (targetInterval_infinite s).exists_notMem_finset (bad1 ∪ bad2)
  rw [Finset.mem_union, not_or] at hv_not
  have hsep (br₁ br₂ : StepChoice (isEpochEnd N)) (hz : choiceZ br₁ ≠ choiceZ br₂) :
      A br₁ - α br₁ * v ≠ A br₂ - α br₂ * v := by
    have hdiff_ne : α br₁ - α br₂ ≠ 0 := by
      have h2 : α br₁ - α br₂ = 2 * α br₁ := by
        dsimp [α]; rw [zSign_neg_of_ne hz]; ring
      rw [h2]; exact mul_ne_zero two_ne_zero (hα_ne br₁)
    intro heq
    apply hv_not.2
    rw [Finset.mem_image]
    refine ⟨(br₁, br₂), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    field_simp [hdiff_ne]; linarith
  refine ⟨v, hv_mem, fun br hmem ↦ hv_not.1 ?_, fun br₁ br₂ hne heq ↦ ?_⟩
  · rw [Finset.mem_biUnion]
    refine ⟨nextQueryX N s v br, hmem, Finset.mem_image.mpr ⟨br, Finset.mem_univ _, ?_⟩⟩
    rw [hnq_eq]; have hα := hα_ne br; field_simp [hα]; ring
  · rw [hnq_eq, hnq_eq] at heq
    rcases stepChoice_ne_implies s.uCurr hne with hz | hu
    · exact hsep br₁ br₂ hz heq
    · by_cases hz : choiceZ br₁ = choiceZ br₂
      · have hα_eq : α br₁ = α br₂ := by dsimp [α]; rw [hz]
        rw [hα_eq] at heq
        have hA_eq : A br₁ = A br₂ := sub_left_inj.mp heq
        dsimp only [A] at hA_eq
        have hmul : ceDelta (stepIdx (N + 1)).1 * uSign (choiceU s.uCurr br₁) =
            ceDelta (stepIdx (N + 1)).1 * uSign (choiceU s.uCurr br₂) := add_left_cancel hA_eq
        exact hu (zSign_inj (mul_left_cancel₀ (ceDelta_pos _).ne' hmul))
      · exact hsep br₁ br₂ hz heq

/-- Partial assignment of perturbation values and accumulated forbidden query coordinates at level
`N`. -/
structure ListChoice (N : ℕ) where
  /-- Assigned perturbation values at histories of level `N`. -/
  val : Hist N → ℝ
  /-- Finite set of all query points occupied by earlier histories. -/
  avoid : Finset ℝ

/-- Inductively selects collision-free perturbation values over a list of level-`N` histories. -/
@[expose] def chooseList (N : ℕ) (st : Hist N → NodeState) (avoid₀ : Finset ℝ) :
    List (Hist N) → ListChoice N
  | [] => { val := fun _ ↦ 0, avoid := avoid₀ }
  | h :: rest =>
    let prevCh := chooseList N st avoid₀ rest
    let ex := exists_good_val N (st h) prevCh.avoid
    let v := Classical.choose ex
    { val := Function.update prevCh.val h v
      avoid := prevCh.avoid ∪ Finset.univ.image (nextQueryX N (st h) v) }

private lemma avoid₀_subset_chooseList (N : ℕ) (st : Hist N → NodeState) (avoid₀ : Finset ℝ)
    (l : List (Hist N)) :
    avoid₀ ⊆ (chooseList N st avoid₀ l).avoid := by
  induction l with
  | nil => exact Finset.Subset.refl _
  | cons h rest ih => exact ih.trans Finset.subset_union_left

private lemma chooseList_props (N : ℕ) (st : Hist N → NodeState) (avoid₀ : Finset ℝ)
    (l : List (Hist N)) :
    (∀ h ∈ l, (chooseList N st avoid₀ l).val h ∈ targetInterval (st h)) ∧
    (∀ h ∈ l, ∀ br, nextQueryX N (st h) ((chooseList N st avoid₀ l).val h) br ∈
      (chooseList N st avoid₀ l).avoid) ∧
    (∀ h ∈ l, ∀ br, ∀ a ∈ avoid₀,
      nextQueryX N (st h) ((chooseList N st avoid₀ l).val h) br ≠ a) ∧
    (∀ h ∈ l, ∀ br₁ br₂, br₁ ≠ br₂ →
      nextQueryX N (st h) ((chooseList N st avoid₀ l).val h) br₁ ≠
      nextQueryX N (st h) ((chooseList N st avoid₀ l).val h) br₂) ∧
    (l.Nodup → ∀ h₁ ∈ l, ∀ h₂ ∈ l, h₁ ≠ h₂ → ∀ br₁ br₂,
      nextQueryX N (st h₁) ((chooseList N st avoid₀ l).val h₁) br₁ ≠
      nextQueryX N (st h₂) ((chooseList N st avoid₀ l).val h₂) br₂) := by
  induction l with
  | nil => simp [chooseList]
  | cons h rest ih =>
    obtain ⟨ih_mem, ih_in, ih_av, ih_br, ih_pair⟩ := ih
    let prevCh := chooseList N st avoid₀ rest
    let ex := exists_good_val N (st h) prevCh.avoid
    let v := Classical.choose ex
    obtain ⟨hv_mem, hv_av, hv_br⟩ := Classical.choose_spec ex
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h' hh'
      dsimp [chooseList]
      rcases List.mem_cons.mp hh' with rfl | hh'
      · simpa [v] using hv_mem
      · by_cases heq : h' = h
        · rw [heq]; simpa [v] using hv_mem
        · rw [Function.update_of_ne heq]; exact ih_mem h' hh'
    · intro h' hh' br
      dsimp [chooseList]
      rcases List.mem_cons.mp hh' with rfl | hh'
      · rw [Function.update_self]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨br, Finset.mem_univ _, rfl⟩)
      · by_cases heq : h' = h
        · rw [heq, Function.update_self]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨br, Finset.mem_univ _, rfl⟩)
        · rw [Function.update_of_ne heq]; exact Finset.mem_union_left _ (ih_in h' hh' br)
    · intro h' hh' br a ha
      dsimp [chooseList]
      rcases List.mem_cons.mp hh' with rfl | hh'
      · rw [Function.update_self]
        exact fun heq ↦ hv_av br (heq ▸ avoid₀_subset_chooseList N st avoid₀ rest ha)
      · by_cases heq : h' = h
        · rw [heq, Function.update_self]
          exact fun h_eq ↦ hv_av br (h_eq ▸ avoid₀_subset_chooseList N st avoid₀ rest ha)
        · rw [Function.update_of_ne heq]; exact ih_av h' hh' br a ha
    · intro h' hh' br₁ br₂ hne
      dsimp [chooseList]
      rcases List.mem_cons.mp hh' with rfl | hh'
      · rw [Function.update_self]; exact hv_br br₁ br₂ hne
      · by_cases heq : h' = h
        · rw [heq, Function.update_self]; exact hv_br br₁ br₂ hne
        · rw [Function.update_of_ne heq]; exact ih_br h' hh' br₁ br₂ hne
    · intro hnodup h₁ hh₁ h₂ hh₂ hne br₁ br₂
      rw [List.nodup_cons] at hnodup
      dsimp [chooseList]
      rcases List.mem_cons.mp hh₁ with rfl | hh₁' <;> rcases List.mem_cons.mp hh₂ with rfl | hh₂'
      · exact absurd rfl hne
      · have h2_ne : h₂ ≠ h₁ := fun e ↦ absurd e.symm hne
        rw [Function.update_self, Function.update_of_ne h2_ne]
        exact fun heq ↦ hv_av br₁ (heq ▸ ih_in h₂ hh₂' br₂)
      · have h1_ne : h₁ ≠ h₂ := hne
        rw [Function.update_of_ne h1_ne, Function.update_self]
        exact fun heq ↦ hv_av br₂ (heq.symm ▸ ih_in h₁ hh₁' br₁)
      · have h1_ne : h₁ ≠ h := fun e ↦ hnodup.1 (e ▸ hh₁')
        have h2_ne : h₂ ≠ h := fun e ↦ hnodup.1 (e ▸ hh₂')
        rw [Function.update_of_ne h1_ne, Function.update_of_ne h2_ne]
        exact ih_pair hnodup.2 h₁ hh₁' h₂ hh₂' hne br₁ br₂

attribute [irreducible] chooseList

/-- Complete level-`N` tree data containing states, chosen perturbation values, and occupied query
points. -/
structure LevelData (N : ℕ) where
  /-- Node state at each level-`N` history. -/
  state : Hist N → NodeState
  /-- Perturbation value assigned at each level-`N` history. -/
  val : Hist N → ℝ
  /-- Finite set of all query points generated up through level `N + 1`. -/
  avoid : Finset ℝ

/-- Query coordinate `θCurr + ceDelta k * uSign uCurr` computed from a `NodeState`. -/
@[expose] def queryXOfState (N : ℕ) (s : NodeState) : ℝ :=
  s.θCurr + ceDelta (stepIdx N).1 * uSign s.uCurr

/-- Initial node state `(0, 0, false, u₀)` at step `0`. -/
@[expose] def initState0 (u₀ : Hist 0) : NodeState :=
  { θEpoch := 0, θCurr := 0, zCurr := false, uCurr := u₀ }

/-- Finite set of the two initial query coordinates `{±ceDelta 0}`. -/
@[expose] def avoid0 : Finset ℝ :=
  Finset.univ.image fun u₀ : Hist 0 ↦ queryXOfState 0 (initState0 u₀)

/-- Recursively builds `LevelData N` so all query coordinates across all finite histories are
mutually distinct. -/
@[expose] def buildLevelData : (N : ℕ) → LevelData N
  | 0 =>
    let ch := chooseList 0 initState0 avoid0 Finset.univ.toList
    { state := initState0, val := ch.val, avoid := ch.avoid }
  | N + 1 =>
    let prev := buildLevelData N
    let st : Hist (N + 1) → NodeState := fun p ↦
      stepNodeState N (prev.state p.1) (prev.val p.1) p.2
    let ch := chooseList (N + 1) st prev.avoid Finset.univ.toList
    { state := st, val := ch.val, avoid := ch.avoid }

lemma buildLevelData_state_zero (u₀ : Hist 0) :
    (buildLevelData 0).state u₀ =
      { θEpoch := 0, θCurr := 0, zCurr := false, uCurr := u₀ } := rfl

lemma buildLevelData_state_succ (N : ℕ) (h : Hist N)
    (br : StepChoice (isEpochEnd N)) :
    (buildLevelData (N + 1)).state (h, br) =
      stepNodeState N ((buildLevelData N).state h) ((buildLevelData N).val h) br := rfl

/-- Query coordinate `queryXOfState N ((buildLevelData N).state h)` realized at history `h`. -/
@[expose] def queryX (N : ℕ) (h : Hist N) : ℝ :=
  queryXOfState N ((buildLevelData N).state h)

private lemma queryX_succ (N : ℕ) (h : Hist N) (br : StepChoice (isEpochEnd N)) :
    queryX (N + 1) (h, br) =
      nextQueryX N ((buildLevelData N).state h) ((buildLevelData N).val h) br := rfl

private lemma buildLevelData_props (N : ℕ) :
    (∀ h : Hist N, (buildLevelData N).val h ∈ targetInterval ((buildLevelData N).state h)) ∧
    (∀ (h : Hist N) br, nextQueryX N ((buildLevelData N).state h) ((buildLevelData N).val h) br ∈
      (buildLevelData N).avoid) ∧
    (∀ (h : Hist N) br,
      ∀ a ∈ (if N = 0 then avoid0 else (buildLevelData (N - 1)).avoid),
      nextQueryX N ((buildLevelData N).state h) ((buildLevelData N).val h) br ≠ a) ∧
    (∀ (h : Hist N) br₁ br₂, br₁ ≠ br₂ →
      nextQueryX N ((buildLevelData N).state h) ((buildLevelData N).val h) br₁ ≠
      nextQueryX N ((buildLevelData N).state h) ((buildLevelData N).val h) br₂) ∧
    (∀ h₁ h₂ : Hist N, h₁ ≠ h₂ → ∀ br₁ br₂,
      nextQueryX N ((buildLevelData N).state h₁) ((buildLevelData N).val h₁) br₁ ≠
      nextQueryX N ((buildLevelData N).state h₂) ((buildLevelData N).val h₂) br₂) := by
  cases N with
  | zero =>
    have hp := chooseList_props 0 initState0 avoid0 Finset.univ.toList
    refine ⟨fun h ↦ hp.1 h (Finset.mem_toList.mpr (Finset.mem_univ h)),
      fun h br ↦ hp.2.1 h (Finset.mem_toList.mpr (Finset.mem_univ h)) br,
      fun h br a ha ↦ ?_,
      fun h br₁ br₂ hne ↦ hp.2.2.2.1 h (Finset.mem_toList.mpr (Finset.mem_univ h)) br₁ br₂ hne,
      fun h₁ h₂ hne br₁ br₂ ↦ hp.2.2.2.2 (Finset.nodup_toList _)
        h₁ (Finset.mem_toList.mpr (Finset.mem_univ h₁))
        h₂ (Finset.mem_toList.mpr (Finset.mem_univ h₂)) hne br₁ br₂⟩
    simp only [↓reduceIte] at ha
    exact hp.2.2.1 h (Finset.mem_toList.mpr (Finset.mem_univ h)) br a ha
  | succ N =>
    let st : Hist (N + 1) → NodeState := fun p ↦
      stepNodeState N ((buildLevelData N).state p.1) ((buildLevelData N).val p.1) p.2
    have hp := chooseList_props (N + 1) st (buildLevelData N).avoid Finset.univ.toList
    refine ⟨fun h ↦ hp.1 h (Finset.mem_toList.mpr (Finset.mem_univ h)),
      fun h br ↦ hp.2.1 h (Finset.mem_toList.mpr (Finset.mem_univ h)) br,
      fun h br a ha ↦ ?_,
      fun h br₁ br₂ hne ↦ hp.2.2.2.1 h (Finset.mem_toList.mpr (Finset.mem_univ h)) br₁ br₂ hne,
      fun h₁ h₂ hne br₁ br₂ ↦ hp.2.2.2.2 (Finset.nodup_toList _)
        h₁ (Finset.mem_toList.mpr (Finset.mem_univ h₁))
        h₂ (Finset.mem_toList.mpr (Finset.mem_univ h₂)) hne br₁ br₂⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ha
    exact hp.2.2.1 h (Finset.mem_toList.mpr (Finset.mem_univ h)) br a ha

lemma levelVal_mem_targetInterval (N : ℕ) (h : Hist N) :
    (buildLevelData N).val h ∈ targetInterval ((buildLevelData N).state h) :=
  (buildLevelData_props N).1 h

private lemma queryX_mem_avoid {N M : ℕ} (hNM : N ≤ M + 1) (h : Hist N) :
    queryX N h ∈ (buildLevelData M).avoid := by
  induction M with
  | zero =>
    rcases Nat.le_add_one_iff.mp hNM with hN0 | rfl
    · have h0 : N = 0 := Nat.le_zero.mp hN0
      subst h0
      refine avoid₀_subset_chooseList 0 _ _ _ ?_
      exact Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩
    · rcases h with ⟨h', br⟩
      rw [queryX_succ]
      exact (buildLevelData_props 0).2.1 h' br
  | succ M ih =>
    rcases Nat.le_add_one_iff.mp hNM with hle | rfl
    · exact avoid₀_subset_chooseList (M + 1) _ _ _ (ih hle)
    · rcases h with ⟨h', br⟩
      rw [queryX_succ]
      exact (buildLevelData_props (M + 1)).2.1 h' br

private lemma queryX_inj_aux {N₁ N₂ : ℕ} (h12 : N₁ ≤ N₂) (h₁ : Hist N₁) (h₂ : Hist N₂)
    (heq : queryX N₁ h₁ = queryX N₂ h₂) :
    (⟨N₁, h₁⟩ : Σ N, Hist N) = ⟨N₂, h₂⟩ := by
  rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
  · cases N₁ with
    | zero =>
      have hu : uSign h₁ = uSign h₂ := by
        dsimp [queryX, queryXOfState, stepIdx] at heq
        rw [buildLevelData_state_zero, buildLevelData_state_zero] at heq
        dsimp at heq
        exact mul_left_cancel₀ (ceDelta_pos 0).ne' (by linarith)
      have h_eq : h₁ = h₂ := zSign_inj hu
      rw [h_eq]
    | succ N =>
      rcases h₁ with ⟨h₁', br₁⟩
      rcases h₂ with ⟨h₂', br₂⟩
      rw [queryX_succ, queryX_succ] at heq
      by_cases hh : h₁' = h₂'
      · subst hh
        by_cases hbr : br₁ = br₂
        · rw [hbr]
        · exact absurd heq ((buildLevelData_props N).2.2.2.1 h₁' br₁ br₂ hbr)
      · exact absurd heq ((buildLevelData_props N).2.2.2.2 h₁' h₂' hh br₁ br₂)
  · obtain ⟨N, rfl⟩ : ∃ N, N₂ = N + 1 := ⟨N₂ - 1, by omega⟩
    rcases h₂ with ⟨h₂', br₂⟩
    rw [queryX_succ] at heq
    cases N with
    | zero =>
      have hN0 : N₁ = 0 := by omega
      subst hN0
      have hmem : queryX 0 h₁ ∈ avoid0 := Finset.mem_image.mpr ⟨h₁, Finset.mem_univ _, rfl⟩
      have ha : queryX 0 h₁ ∈ (if (0 : ℕ) = 0 then avoid0 else (buildLevelData (0 - 1)).avoid) := by
        simp only [↓reduceIte]; exact hmem
      exact absurd heq.symm ((buildLevelData_props 0).2.2.1 h₂' br₂ (queryX 0 h₁) ha)
    | succ N =>
      have hmem : queryX N₁ h₁ ∈ (buildLevelData N).avoid := queryX_mem_avoid (by omega) h₁
      have ha : queryX N₁ h₁ ∈
          (if N + 1 = 0 then avoid0 else (buildLevelData ((N + 1) - 1)).avoid) := by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact hmem
      exact absurd heq.symm ((buildLevelData_props (N + 1)).2.2.1 h₂' br₂ (queryX N₁ h₁) ha)

attribute [irreducible] buildLevelData

private lemma queryX_injective : Function.Injective (fun p : Σ N, Hist N ↦ queryX p.1 p.2) := by
  intro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ heq
  rcases le_total N₁ N₂ with h12 | h21
  · exact queryX_inj_aux h12 h₁ h₂ heq
  · exact (queryX_inj_aux h21 h₂ h₁ heq.symm).symm

/-- Bounded measurable function `ℝ → ℝ` assigning `(buildLevelData N).val h` at each realized
query point `queryX N h` and `0` elsewhere. -/
@[expose] def cePerturb (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ p : Σ N, Hist N, queryX p.1 p.2 = x then
    (buildLevelData (Classical.choose h).1).val (Classical.choose h).2
  else 0

lemma cePerturb_queryX (N : ℕ) (h : Hist N) :
    cePerturb (queryX N h) = (buildLevelData N).val h := by
  classical
  change (if h' : ∃ p : Σ N, Hist N, queryX p.1 p.2 = queryX N h then
    (buildLevelData (Classical.choose h').1).val (Classical.choose h').2 else 0) =
    (buildLevelData N).val h
  split_ifs with hex
  · have heq : Classical.choose hex = ⟨N, h⟩ := queryX_injective (Classical.choose_spec hex)
    rw [heq]
  · exact absurd ⟨⟨N, h⟩, rfl⟩ hex

lemma abs_cePerturb_le (x : ℝ) : |cePerturb x| ≤ ceB := by
  classical
  dsimp [cePerturb]
  split_ifs with h
  · exact abs_le_of_mem_targetInterval (levelVal_mem_targetInterval _ _)
  · simp [ceB_pos.le]

private lemma cePerturb_eq_zero_of_notMem {x : ℝ}
    (hx : ¬ ∃ p : Σ N, Hist N, queryX p.1 p.2 = x) :
    cePerturb x = 0 := by
  classical
  dsimp [cePerturb]
  exact dite_eq_right (fun h ↦ absurd h hx)

lemma measurable_cePerturb : Measurable cePerturb := by
  classical
  intro s hs
  let g : (Σ N, Hist N) → ℝ := fun p ↦ queryX p.1 p.2
  have hpre : cePerturb ⁻¹' s =
      ((cePerturb ⁻¹' s) ∩ Set.range g) ∪ (if (0 : ℝ) ∈ s then (Set.range g)ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_range]
    by_cases hx : ∃ p, g p = x
    · rcases hx with ⟨p, rfl⟩
      simp only [exists_apply_eq_apply, and_true]
      split_ifs <;> simp
    · have h0 : cePerturb x = 0 := cePerturb_eq_zero_of_notMem hx
      simp only [hx, and_false, false_or, h0]
      split_ifs with h0s
      · simp [h0s, hx]
      · simp [h0s]
  rw [hpre]
  have hrange : (Set.range g).Countable := Set.countable_range g
  refine MeasurableSet.union (hrange.mono Set.inter_subset_right).measurableSet ?_
  split_ifs
  · exact hrange.measurableSet.compl
  · exact MeasurableSet.empty

attribute [irreducible] cePerturb

end HistoryTree

theorem zSign_def (b : Bool) : zSign b = if b then 1 else -1 := rfl
theorem ceB_def : ceB = 1 / 2000 := rfl
theorem ceEps_def : ceEps = 1 / 200000 := rfl
theorem ceG_def : ceG = ceB + ceEps := rfl
theorem ceLam_def : ceLam = 1 / 4 := rfl
theorem ceRho_def : ceRho = 7 / 8 := rfl
theorem ceDelta_def (k : ℕ) : ceDelta k = powerStepSize 1 (1 / 6) k := rfl
theorem ceEta_def (k : ℕ) : ceEta k = powerStepSize 1 (2 / 3) k := rfl
theorem ceTau_def (k : ℕ) :
    ceTau k = max 1 ⌈(2 / Real.log (1 / max ceRho ceLam)) * Real.log (1 + (k : ℝ))⌉₊ := rfl
theorem stepIdx_succ (N : ℕ) :
    stepIdx (N + 1) =
      let p := stepIdx N
      if p.2 + 1 < ceTau p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0) := rfl
theorem isEpochEnd_def (N : ℕ) :
    isEpochEnd N = decide (¬ ((stepIdx N).2 + 1 < ceTau (stepIdx N).1)) := rfl
theorem targetSign_def (s : NodeState) :
    targetSign s = zSign s.zCurr * uSign s.uCurr * (if 0 ≤ s.θEpoch then 1 else -1) := rfl
theorem stepNodeState_def (N : ℕ) (s : NodeState) (v : ℝ)
    (br : StepChoice (isEpochEnd N)) :
    stepNodeState N s v br =
      let k := (stepIdx N).1
      let m := (stepIdx N).2
      let q := s.θCurr + ceDelta k * uSign s.uCurr
      let c := ceEta k * ceLam ^ (ceTau k - (m + 1)) / ceDelta k
      let θNext := s.θCurr - c * (ceEps * Real.sin q + zSign (choiceZ br) * v) * uSign s.uCurr
      { θEpoch := if choiceIsTurn br then θNext else s.θEpoch
        θCurr := θNext
        zCurr := choiceZ br
        uCurr := choiceU s.uCurr br } := rfl
theorem queryXOfState_def (N : ℕ) (s : NodeState) :
    queryXOfState N s = s.θCurr + ceDelta (stepIdx N).1 * uSign s.uCurr := rfl
theorem queryX_def (N : ℕ) (h : Hist N) :
    queryX N h = queryXOfState N ((buildLevelData N).state h) := rfl

end Papers.arxiv_2310_05792
