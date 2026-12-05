module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18929.DPClipBoxMechanism

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Adaptive Multi-Round Composition for Bounded-Gaussian `DP-Clip21-GD`

Deterministic transcript-to-state reconstruction for `DP-Clip21-GD`, adaptive `K`-round transcript
and final-iterate probability laws on `[-τ / √d, τ / √d]^d`, sharp hyperbolic-cosine concentrated
differential privacy moment bounds, and `(ε, δ)`-indistinguishability under `K`-step adaptive
composition (`arXiv:2305.18929v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_18929.dpClip21TranscriptStep`,
  `Papers.arxiv_2305_18929.dpClip21TranscriptPreState`,
  `Papers.arxiv_2305_18929.dpClip21TranscriptPreState_eq_dpClip21State`: deterministic recovery
  of `(x_K, v_{K-1})` from any `K`-round message transcript and exact agreement with
  `dpClip21Iter` / `dpClip21PrevVel`.
* `Papers.arxiv_2305_18929.dpClip21RoundRefMeasure`,
  `Papers.arxiv_2305_18929.dpClip21RoundDensity`,
  `Papers.arxiv_2305_18929.dpClip21TranscriptRefMeasure`,
  `Papers.arxiv_2305_18929.dpClip21TranscriptDensity`,
  `Papers.arxiv_2305_18929.dpClip21BoxTranscriptMeasure`,
  `Papers.arxiv_2305_18929.dpClip21BoxFinalIterMeasure`: adaptive `K`-round communication
  transcript law and pushed-forward final iterate `x_K` law under `dpClip21BoxMeasure`.
* `Papers.arxiv_2305_18929.cosh_add_div_cosh_le_exp`,
  `Papers.arxiv_2305_18929.lintegral_dpClip21TranscriptDensity_rpow_le`,
  `Papers.arxiv_2305_18929.isApproxIndistinguishable_dpClip21BoxTranscriptMeasure_of_step`,
  `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxTranscript_of_step`,
  `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxFinalIter_of_step`: sharp
  `cosh`-ratio moment bound, `K`-step adaptive Rényi moment induction, and `(ε, δ)`-differential
  privacy of transcripts and final iterates.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`), Appendix L
(`alg:DP-Clip21-GD`, `thm:DPclipEF21_privacy`) and Appendix O (lines 2178–2216, adaptive
composition over `K` rounds).

## Formalization Notes

Counterexamples to literal additive `clip_ν` noise and to the `τ ≥ 6ν ≥ 6σ` variance cap, together
with the repaired `σ_min^2(K)` privacy theorems, are proved in `DPClipPrivacy`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Transcript-driven state reconstruction of `DP-Clip21-GD` -/

section TranscriptState

/-- One-round server/worker state update mapping `(x_k, v_{k-1})` and round-`k` worker messages
`g_k : Fin n → E` to `(x_{k+1}, v_k)`. -/
def dpClip21TranscriptStep {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (γ : ℝ)
    (st : E × (Fin n → E)) (gRound : Fin n → E) : E × (Fin n → E) :=
  let vNext : Fin n → E := fun i ↦ st.2 i + gRound i
  (st.1 - γ • ((n : ℝ)⁻¹ • ∑ j : Fin n, vNext j), vNext)

/-- Unfolding formula for `dpClip21TranscriptStep`. -/
theorem dpClip21TranscriptStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (γ : ℝ)
    (st : E × (Fin n → E)) (gRound : Fin n → E) :
    dpClip21TranscriptStep γ st gRound =
      (st.1 - γ • ((n : ℝ)⁻¹ • ∑ j : Fin n, (st.2 j + gRound j)), fun i ↦ st.2 i + gRound i) :=
  by rfl

/-- Deterministic pre-round state `(x_K, v_{K-1})` reconstructed from the initial state
`(x₀, vInit)` and a `K`-round message transcript `g : Fin K → Fin n → E`. -/
def dpClip21TranscriptPreState {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (γ : ℝ)
    (x₀ : E) (vInit : Fin n → E) : ∀ (K : ℕ), (Fin K → Fin n → E) → E × (Fin n → E)
  | 0, _ => (x₀, vInit)
  | K + 1, g =>
      dpClip21TranscriptStep γ (dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g))
        (g (Fin.last K))

/-- Base-case evaluation of `dpClip21TranscriptPreState` at `K = 0`. -/
@[simp, grind =]
theorem dpClip21TranscriptPreState_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (γ : ℝ)
    (x₀ : E) (vInit : Fin n → E) (g : Fin 0 → Fin n → E) :
    dpClip21TranscriptPreState γ x₀ vInit 0 g = (x₀, vInit) := by rfl

/-- Step evaluation of `dpClip21TranscriptPreState` at `K + 1`. -/
@[simp, grind =]
theorem dpClip21TranscriptPreState_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (γ : ℝ)
    (x₀ : E) (vInit : Fin n → E) (K : ℕ) (g : Fin (K + 1) → Fin n → E) :
    dpClip21TranscriptPreState γ x₀ vInit (K + 1) g =
      dpClip21TranscriptStep γ (dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g))
        (g (Fin.last K)) := by rfl

/-- Continuity of `dpClip21TranscriptPreState` with respect to the `K`-round transcript `g`. -/
theorem continuous_dpClip21TranscriptPreState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (γ : ℝ) (x₀ : E) (vInit : Fin n → E) (K : ℕ) :
    Continuous (dpClip21TranscriptPreState γ x₀ vInit K) := by
  induction K with
  | zero =>
      rw [show dpClip21TranscriptPreState γ x₀ vInit 0 = fun _ ↦ (x₀, vInit) from rfl]
      exact continuous_const
  | succ K ih =>
      have hinit : Continuous (Fin.init : (Fin (K + 1) → Fin n → E) → (Fin K → Fin n → E)) :=
        continuous_pi fun j ↦ continuous_apply j.castSucc
      have hpre : Continuous (fun g : Fin (K + 1) → Fin n → E ↦
          dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)) := ih.comp hinit
      have hlast : Continuous (fun g : Fin (K + 1) → Fin n → E ↦ g (Fin.last K)) :=
        continuous_apply (Fin.last K)
      have hv : Continuous (fun g : Fin (K + 1) → Fin n → E ↦
          fun i : Fin n ↦ (dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)).2 i +
            g (Fin.last K) i) :=
        continuous_pi fun i ↦
          ((continuous_apply i).comp hpre.snd).add ((continuous_apply i).comp hlast)
      have hsum : Continuous (fun g : Fin (K + 1) → Fin n → E ↦
          ∑ j : Fin n, ((dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)).2 j +
            g (Fin.last K) j)) := by
        classical
        refine Finset.univ.induction_on (by simpa using continuous_const) fun j s hj hs ↦ ?_
        simp_rw [Finset.sum_insert hj]
        exact ((continuous_apply j).comp hv).add hs
      have hx : Continuous (fun g : Fin (K + 1) → Fin n → E ↦
          (dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)).1 -
            γ • ((n : ℝ)⁻¹ • ∑ j : Fin n,
              ((dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)).2 j +
                g (Fin.last K) j))) :=
        hpre.fst.sub ((hsum.const_smul (n : ℝ)⁻¹).const_smul γ)
      exact hx.prodMk hv

/-- Borel measurability of `dpClip21TranscriptPreState` in the `K`-round transcript `g`. -/
theorem measurable_dpClip21TranscriptPreState {n d : ℕ} (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    Measurable (dpClip21TranscriptPreState γ x₀ vInit K) :=
  (continuous_dpClip21TranscriptPreState γ x₀ vInit K).measurable

/-- Exact agreement between `dpClip21TranscriptPreState` fed with `DP-Clip21-GD`'s round messages
and `(dpClip21Iter, dpClip21PrevVel)` for all `K : ℕ`. -/
theorem dpClip21TranscriptPreState_eq_dpClip21State {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ)
    (x₀ : E) (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (K : ℕ) :
    let msg : ℕ → Fin n → E := fun t i ↦
      clip τ (gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ t) -
        dpClip21PrevVel f γ τ ν x₀ vInit ζ t i) + clip ν (ζ t i)
    dpClip21TranscriptPreState γ x₀ vInit K (fun k : Fin K ↦ msg k.1) =
      (dpClip21Iter f γ τ ν x₀ vInit ζ K, dpClip21PrevVel f γ τ ν x₀ vInit ζ K) := by
  intro msg
  induction K with
  | zero => simp [dpClip21Iter_zero, dpClip21PrevVel_zero]
  | succ K ih =>
      rw [dpClip21TranscriptPreState_succ]
      have hinit : Fin.init (fun k : Fin (K + 1) ↦ msg k.1) = fun k : Fin K ↦ msg k.1 := by
        ext k i; rfl
      rw [hinit, ih]
      simp only [Fin.val_last, dpClip21TranscriptStep_def]
      have hv : (fun i : Fin n ↦ dpClip21PrevVel f γ τ ν x₀ vInit ζ K i + msg K i) =
          dpClip21Vel f γ τ ν x₀ vInit ζ K := by
        ext i; dsimp only [msg]
        cases K with
        | zero => simp [dpClip21Vel_zero, dpClip21Iter_zero, dpClip21PrevVel_zero, add_assoc]
        | succ m => simp [dpClip21PrevVel_succ, add_assoc]
      rw [hv, dpClip21PrevVel_succ, dpClip21Iter_succ, dpClip21AvgVel_def]

end TranscriptState

/-! ### Multi-worker adaptive bounded-Gaussian transcript and final-iterate laws -/

section AdaptiveBoxMechanism

/-- Product reference measure on a single communication round `Fin n → EuclideanSpace ℝ (Fin d)`. -/
def dpClip21RoundRefMeasure (n d : ℕ) (τ : ℝ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ dpClip21BoxRefMeasure d τ

/-- Unfolding formula for `dpClip21RoundRefMeasure`. -/
theorem dpClip21RoundRefMeasure_def (n d : ℕ) (τ : ℝ) :
    dpClip21RoundRefMeasure n d τ = Measure.pi fun _ : Fin n ↦ dpClip21BoxRefMeasure d τ := by rfl

/-- `dpClip21RoundRefMeasure n d τ` is a finite measure. -/
instance isFiniteMeasure_dpClip21RoundRefMeasure (n d : ℕ) (τ : ℝ) :
    IsFiniteMeasure (dpClip21RoundRefMeasure n d τ) := by
  rw [dpClip21RoundRefMeasure_def]; infer_instance

/-- Conditional single-round bounded-Gaussian density across all `n` workers given pre-round state
`st = (x_k, v_{k-1})` and dataset `S : Fin n → Z`. -/
def dpClip21RoundDensity {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (τ s : ℝ) (S : Fin n → Z)
    (st : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)))
    (gRound : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin n, dpClip21BoxDensity d τ s
    (dpClip21BoxClip d τ (gradient (clientObj i (S i)) st.1 - st.2 i)) (gRound i)

/-- Unfolding formula for `dpClip21RoundDensity`. -/
theorem dpClip21RoundDensity_def {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (τ s : ℝ) (S : Fin n → Z)
    (st : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)))
    (gRound : Fin n → EuclideanSpace ℝ (Fin d)) :
    dpClip21RoundDensity clientObj τ s S st gRound =
      ∏ i : Fin n, dpClip21BoxDensity d τ s
        (dpClip21BoxClip d τ (gradient (clientObj i (S i)) st.1 - st.2 i)) (gRound i) := by rfl

/-- Strict positivity of `dpClip21RoundDensity` when `0 < τ`. -/
theorem dpClip21RoundDensity_pos {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (S : Fin n → Z) (st : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)))
    (gRound : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 < dpClip21RoundDensity clientObj τ s S st gRound := by
  rw [dpClip21RoundDensity_def]
  exact Finset.prod_pos fun i _ ↦ dpClip21BoxDensity_pos d hτ s _ (gRound i)

private lemma measurable_dpClip21RoundDensity_comp {Z Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (S : Fin n → Z) {x : Ω → EuclideanSpace ℝ (Fin d)}
    {v z : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hv : Measurable v) (hz : Measurable z) :
    Measurable (fun ω ↦ dpClip21RoundDensity clientObj τ s S (x ω, v ω) (z ω)) := by
  simp_rw [dpClip21RoundDensity_def]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hgrad : Measurable (gradient (clientObj i (S i))) :=
    TauCeti.measurable_gradient (clientObj i (S i))
  have hy : Measurable (fun ω ↦
      dpClip21BoxClip d τ (gradient (clientObj i (S i)) (x ω) - v ω i)) :=
    (measurable_dpClip21BoxClip d τ).comp ((hgrad.comp hx).sub ((measurable_pi_apply i).comp hv))
  exact (continuous_dpClip21BoxDensity_uncurry d hτ s).measurable.comp
    (hy.prodMk ((measurable_pi_apply i).comp hz))

private lemma integral_dpClip21BoxRefMeasure_density (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ x, dpClip21BoxDensity d τ s y x ∂dpClip21BoxRefMeasure d τ = 1 := by
  simp_rw [dpClip21BoxDensity_def]
  rw [integral_const_mul, integral_dpClip21BoxRefMeasure_exp, dpClip21BoxNormConst_def,
    inv_mul_cancel₀ (dpClip21BoxIntegral_pos d hτ s y).ne']

private lemma lintegral_dpClip21RoundDensity_eq_one {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (S : Fin n → Z) (st : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    ∫⁻ z, ENNReal.ofReal (dpClip21RoundDensity clientObj τ s S st z)
      ∂dpClip21RoundRefMeasure n d τ = 1 := by
  set y : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ dpClip21BoxClip d τ (gradient (clientObj i (S i)) st.1 - st.2 i)
  have hcont : Continuous (dpClip21RoundDensity clientObj τ s S st) := by
    rw [funext (dpClip21RoundDensity_def clientObj τ s S st)]
    classical
    refine Finset.univ.induction_on (by simpa using continuous_const) fun i S' hi hs ↦ ?_
    simp_rw [Finset.prod_insert hi]
    exact ((continuous_dpClip21BoxDensity_uncurry d hτ s).comp
      (continuous_const.prodMk (continuous_apply i))).mul hs
  have hint : Integrable (dpClip21RoundDensity clientObj τ s S st)
      (dpClip21RoundRefMeasure n d τ) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (∏ i : Fin n, dpClip21BoxNormConst d τ s (y i)) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (dpClip21RoundDensity_pos clientObj hτ s S st z).le,
      dpClip21RoundDensity_def]
    refine Finset.prod_le_prod₀ (fun i _ ↦ (dpClip21BoxDensity_pos d hτ s (y i) (z i)).le)
      fun i _ ↦ ?_
    rw [dpClip21BoxDensity_def]
    exact mul_le_of_le_one_right (dpClip21BoxNormConst_pos d hτ s _).le <|
      Real.exp_zero ▸ Real.exp_le_exp.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (sq_nonneg s))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z ↦ (dpClip21RoundDensity_pos clientObj hτ s S st z).le)]
  simp_rw [dpClip21RoundDensity_def, dpClip21RoundRefMeasure_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) ↦ dpClip21BoxDensity d τ s (y i) x)
    (μ := fun _ : Fin n ↦ dpClip21BoxRefMeasure d τ)]
  simp_rw [integral_dpClip21BoxRefMeasure_density d hτ s]
  simp

/-- Product reference measure on `K`-round transcripts `Fin K → Fin n → EuclideanSpace ℝ (Fin d)`.
-/
def dpClip21TranscriptRefMeasure (n d : ℕ) (τ : ℝ) (K : ℕ) :
    Measure (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin K ↦ dpClip21RoundRefMeasure n d τ

/-- Unfolding formula for `dpClip21TranscriptRefMeasure`. -/
theorem dpClip21TranscriptRefMeasure_def (n d : ℕ) (τ : ℝ) (K : ℕ) :
    dpClip21TranscriptRefMeasure n d τ K =
      Measure.pi fun _ : Fin K ↦ dpClip21RoundRefMeasure n d τ := by rfl

/-- `dpClip21TranscriptRefMeasure n d τ K` is a finite measure. -/
instance isFiniteMeasure_dpClip21TranscriptRefMeasure (n d : ℕ) (τ : ℝ) (K : ℕ) :
    IsFiniteMeasure (dpClip21TranscriptRefMeasure n d τ K) := by
  rw [dpClip21TranscriptRefMeasure_def]; infer_instance

/-- Joint `K`-round adaptive density of `DP-Clip21-GD` under `dpClip21BoxMeasure` on dataset `S`.
-/
def dpClip21TranscriptDensity {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ τ s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (S : Fin n → Z) :
    ∀ (K : ℕ), (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) → ℝ
  | 0, _ => 1
  | K + 1, g =>
      dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K (Fin.init g) *
        dpClip21RoundDensity clientObj τ s S
          (dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)) (g (Fin.last K))

/-- Base-case evaluation of `dpClip21TranscriptDensity` at `K = 0`. -/
@[simp, grind =]
theorem dpClip21TranscriptDensity_zero {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ τ s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (g : Fin 0 → Fin n → EuclideanSpace ℝ (Fin d)) :
    dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S 0 g = 1 := by rfl

/-- Step evaluation of `dpClip21TranscriptDensity` at `K + 1`. -/
@[simp, grind =]
theorem dpClip21TranscriptDensity_succ {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ τ s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (K : ℕ) (g : Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin d)) :
    dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S (K + 1) g =
      dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K (Fin.init g) *
        dpClip21RoundDensity clientObj τ s S
          (dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)) (g (Fin.last K)) := by rfl

/-- Strict positivity of `dpClip21TranscriptDensity` when `0 < τ`. -/
theorem dpClip21TranscriptDensity_pos {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (S : Fin n → Z) :
    ∀ (K : ℕ) (g : Fin K → Fin n → EuclideanSpace ℝ (Fin d)),
      0 < dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K g
  | 0, _ => zero_lt_one
  | K + 1, g => mul_pos (dpClip21TranscriptDensity_pos clientObj γ hτ s x₀ vInit S K (Fin.init g))
      (dpClip21RoundDensity_pos clientObj hτ s S _ (g (Fin.last K)))

/-- Borel measurability of `dpClip21TranscriptDensity` when `0 < τ`. -/
theorem measurable_dpClip21TranscriptDensity {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (S : Fin n → Z)
    (K : ℕ) : Measurable (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K) := by
  induction K with
  | zero =>
      rw [show dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S 0 = fun _ ↦ 1 from rfl]
      exact measurable_const
  | succ K ih =>
      rw [show dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S (K + 1) =
        fun g ↦ dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K (Fin.init g) *
          dpClip21RoundDensity clientObj τ s S
            (dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)) (g (Fin.last K)) from rfl]
      have hinit : Measurable (Fin.init : (Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin d)) →
          (Fin K → Fin n → EuclideanSpace ℝ (Fin d))) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castSucc j)
      exact (ih.comp hinit).mul (measurable_dpClip21RoundDensity_comp clientObj hτ s S
        ((continuous_dpClip21TranscriptPreState γ x₀ vInit K).fst.measurable.comp hinit)
        ((continuous_dpClip21TranscriptPreState γ x₀ vInit K).snd.measurable.comp hinit)
        (measurable_pi_apply (Fin.last K)))

private lemma lintegral_transcriptRefMeasure_succ {n d : ℕ} (τ : ℝ) (K : ℕ)
    {F : (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {H : (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hF : Measurable F)
    (hH : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
        (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) ↦ H p.2 p.1)) :
    (∫⁻ g, F (Fin.init g) * H (Fin.init g) (g (Fin.last K))
      ∂dpClip21TranscriptRefMeasure n d τ (K + 1)) =
      ∫⁻ h, F h * (∫⁻ z, H h z ∂dpClip21RoundRefMeasure n d τ)
        ∂dpClip21TranscriptRefMeasure n d τ K := by
  let α := Fin n → EuclideanSpace ℝ (Fin d)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ α) (Fin.last K)
  have hmp : MeasurePreserving e (dpClip21TranscriptRefMeasure n d τ (K + 1))
      ((dpClip21RoundRefMeasure n d τ).prod (dpClip21TranscriptRefMeasure n d τ K)) := by
    simp only [dpClip21TranscriptRefMeasure_def]
    exact MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (K + 1) ↦ dpClip21RoundRefMeasure n d τ) (Fin.last K)
  let Ψ : α × (Fin K → α) → ℝ≥0∞ := fun p ↦ F p.2 * H p.2 p.1
  have hΨ_meas : Measurable Ψ := (hF.comp measurable_snd).mul hH
  have hΨ_eq : ∀ g : Fin (K + 1) → α,
      F (Fin.init g) * H (Fin.init g) (g (Fin.last K)) = Ψ (e g) := fun g ↦ by
    have h2 : (e g).2 = Fin.init g := by
      ext j; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
    have h1 : (e g).1 = g (Fin.last K) := rfl
    simp only [Ψ, h1, h2]
  simp_rw [hΨ_eq]
  rw [hmp.lintegral_comp_emb e.measurableEmbedding Ψ,
    MeasureTheory.lintegral_prod_symm Ψ hΨ_meas.aemeasurable]
  refine lintegral_congr fun h ↦ ?_
  exact lintegral_const_mul (F h) (hH.comp (measurable_id.prodMk measurable_const))

private lemma lintegral_transcriptRefMeasure_zero {n d : ℕ} (τ : ℝ) :
    dpClip21TranscriptRefMeasure n d τ 0 Set.univ = 1 := by
  rw [dpClip21TranscriptRefMeasure_def, Measure.pi_univ]
  simp

/-- Adaptive `K`-round communication transcript probability measure of `DP-Clip21-GD` instantiated
with the bounded Gaussian mechanism on `[-τ / √d, τ / √d]^d`. -/
def dpClip21BoxTranscriptMeasure {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ τ s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (S : Fin n → Z) : Measure (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) :=
  (dpClip21TranscriptRefMeasure n d τ K).withDensity
    (fun g ↦ ENNReal.ofReal (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K g))

/-- Unfolding formula for `dpClip21BoxTranscriptMeasure`. -/
theorem dpClip21BoxTranscriptMeasure_def {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ τ s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (S : Fin n → Z) :
    dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K S =
      (dpClip21TranscriptRefMeasure n d τ K).withDensity
        (fun g ↦ ENNReal.ofReal (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K g)) :=
  by rfl

/-- Pushed-forward final model iterate `x_K` probability measure of bounded-Gaussian `DP-Clip21-GD`
after `K` rounds. -/
def dpClip21BoxFinalIterMeasure {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ τ s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (S : Fin n → Z) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K S).map
    (fun g ↦ (dpClip21TranscriptPreState γ x₀ vInit K g).1)

/-- Unfolding formula for `dpClip21BoxFinalIterMeasure`. -/
theorem dpClip21BoxFinalIterMeasure_def {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ τ s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (S : Fin n → Z) :
    dpClip21BoxFinalIterMeasure clientObj γ τ s x₀ vInit K S =
      (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K S).map
        (fun g ↦ (dpClip21TranscriptPreState γ x₀ vInit K g).1) := by rfl

/-- For `0 < τ`, `dpClip21BoxTranscriptMeasure` is a probability measure for every `K : ℕ` and
dataset `S`. -/
theorem isProbabilityMeasure_dpClip21BoxTranscriptMeasure {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (S : Fin n → Z) :
    IsProbabilityMeasure (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K S) := by
  refine ⟨?_⟩
  rw [dpClip21BoxTranscriptMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  induction K with
  | zero =>
      simp [dpClip21TranscriptDensity_zero, lintegral_transcriptRefMeasure_zero]
  | succ K ih =>
      let F : (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun h ↦
        ENNReal.ofReal (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K h)
      let H : (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) →
          (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun h z ↦
        ENNReal.ofReal
          (dpClip21RoundDensity clientObj τ s S (dpClip21TranscriptPreState γ x₀ vInit K h) z)
      have hsplit : (fun g : Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S (K + 1) g)) =
          fun g ↦ F (Fin.init g) * H (Fin.init g) (g (Fin.last K)) := by
        ext g
        simp only [F, H, dpClip21TranscriptDensity_succ]
        exact ENNReal.ofReal_mul
          (dpClip21TranscriptDensity_pos clientObj γ hτ s x₀ vInit S K (Fin.init g)).le
      have hF_meas : Measurable F :=
        (measurable_dpClip21TranscriptDensity clientObj γ hτ s x₀ vInit S K).ennreal_ofReal
      have hH_meas : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
          (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) ↦ H p.2 p.1) :=
        (measurable_dpClip21RoundDensity_comp clientObj hτ s S
          ((continuous_dpClip21TranscriptPreState γ x₀ vInit K).fst.measurable.comp measurable_snd)
          ((continuous_dpClip21TranscriptPreState γ x₀ vInit K).snd.measurable.comp measurable_snd)
          measurable_fst).ennreal_ofReal
      rw [hsplit, lintegral_transcriptRefMeasure_succ τ K hF_meas hH_meas]
      simp_rw [H, lintegral_dpClip21RoundDensity_eq_one clientObj hτ s S, mul_one]
      exact ih

/-- For `0 < τ`, `dpClip21BoxFinalIterMeasure` is a probability measure for every `K : ℕ` and
dataset `S`. -/
theorem isProbabilityMeasure_dpClip21BoxFinalIterMeasure {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (S : Fin n → Z) :
    IsProbabilityMeasure (dpClip21BoxFinalIterMeasure clientObj γ τ s x₀ vInit K S) := by
  have hprob := isProbabilityMeasure_dpClip21BoxTranscriptMeasure clientObj γ hτ s x₀ vInit K S
  rw [dpClip21BoxFinalIterMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_dpClip21TranscriptPreState γ x₀ vInit K).fst.measurable.aemeasurable).2 hprob

end AdaptiveBoxMechanism

/-! ### Sharp `cosh` concentrated-DP moment bound and `K`-step adaptive composition -/

section CoshAdaptiveComposition

private lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun z : ℝ ↦ z * Real.cosh z - Real.sinh z) (x * Real.sinh x) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun z : ℝ ↦ z * Real.cosh z - Real.sinh z)
        (1 * Real.cosh x + x * Real.sinh x - Real.cosh x) x :=
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    rwa [show 1 * Real.cosh x + x * Real.sinh x - Real.cosh x = x * Real.sinh x by ring] at h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * Real.sinh x) volume 0 t :=
    (by fun_prop : Continuous fun x : ℝ ↦ x * Real.sinh x).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [zero_mul, Real.sinh_zero, sub_zero] at hftc
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..t, x * Real.sinh x :=
    intervalIntegral.integral_nonneg ht fun x hx ↦
      mul_nonneg hx.1 (Real.sinh_nonneg_iff.2 hx.1)
  linarith

/-- Sharp hyperbolic-cosine ratio bound: for `0 ≤ lam` and `0 ≤ u`,
`cosh ((lam + 1 / 2) * u) / cosh (u / 2) ≤ exp (lam * (lam + 1) * u ^ 2 / 2)`. -/
theorem cosh_add_div_cosh_le_exp {lam u : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u) :
    Real.cosh ((lam + 1 / 2) * u) / Real.cosh (u / 2) ≤
      Real.exp (lam * (lam + 1) * u ^ 2 / 2) := by
  set a : ℝ := u / 2
  set b : ℝ := (lam + 1 / 2) * u
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  have ha0 : 0 ≤ a := by positivity
  have hderiv_log : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun z : ℝ ↦ Real.log (Real.cosh z)) (Real.sinh t / Real.cosh t) t :=
    fun t _ ↦ (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.sinh t / Real.cosh t) volume a b :=
    ((Real.continuous_sinh.div Real.continuous_cosh fun t ↦
      (Real.cosh_pos t).ne').intervalIntegrable a b)
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log hint1
  have hftc2 : ∫ t in a..b, t = (b ^ 2 - a ^ 2) / 2 := by
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) t t := fun t _ ↦ by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable a b) |>.trans (by ring)
  have hmono : (∫ t in a..b, Real.sinh t / Real.cosh t) ≤ ∫ t in a..b, t :=
    intervalIntegral.integral_mono_on hab hint1 (continuous_id.intervalIntegrable a b) fun t ht ↦
      (div_le_iff₀ (Real.cosh_pos t)).2 (sinh_le_mul_cosh (ha0.trans ht.1))
  have halg : (b ^ 2 - a ^ 2) / 2 = lam * (lam + 1) * u ^ 2 / 2 := by dsimp only [a, b]; ring
  have hlog : Real.log (Real.cosh b) - Real.log (Real.cosh a) ≤ lam * (lam + 1) * u ^ 2 / 2 := by
    linarith
  rw [← Real.log_div (Real.cosh_pos b).ne' (Real.cosh_pos a).ne'] at hlog
  have hexp := Real.exp_le_exp.2 hlog
  rwa [Real.exp_log (div_pos (Real.cosh_pos b) (Real.cosh_pos a))] at hexp

private lemma rpow_density_le_secant {p q u lam : ℝ} (hq : 0 < q) (hu : 0 < u) (hlam : 0 ≤ lam)
    (hlow : Real.exp (-u) * q ≤ p) (hhigh : p ≤ Real.exp u * q) :
    p ^ (lam + 1) * q ^ (-lam) ≤
      ((p - Real.exp (-u) * q) * Real.exp ((lam + 1) * u) +
        (Real.exp u * q - p) * Real.exp (-(lam + 1) * u)) /
      (Real.exp u - Real.exp (-u)) := by
  set r : ℝ := p / q
  have hr_low : Real.exp (-u) ≤ r := (le_div_iff₀ hq).2 hlow
  have hr_high : r ≤ Real.exp u := (div_le_iff₀ hq).2 hhigh
  have hdiff_pos : 0 < Real.exp u - Real.exp (-u) :=
    sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  set θ : ℝ := (r - Real.exp (-u)) / (Real.exp u - Real.exp (-u))
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hr_low) hdiff_pos.le
  have hθ1 : 0 ≤ 1 - θ := by
    rw [show 1 - θ = (Real.exp u - r) / (Real.exp u - Real.exp (-u)) by
      dsimp only [θ]; field_simp [hdiff_pos.ne']; ring]
    exact div_nonneg (sub_nonneg.2 hr_high) hdiff_pos.le
  have hcomb : θ * Real.exp u + (1 - θ) * Real.exp (-u) = r := by
    dsimp only [θ]; field_simp [hdiff_pos.ne']; ring
  have hconv := (convexOn_rpow (by linarith : (1 : ℝ) ≤ lam + 1)).2
    (show Real.exp u ∈ Set.Ici (0 : ℝ) from (Real.exp_pos u).le)
    (show Real.exp (-u) ∈ Set.Ici (0 : ℝ) from (Real.exp_pos (-u)).le) hθ0 hθ1 (by ring)
  simp only [smul_eq_mul] at hconv
  rw [hcomb, ← Real.exp_mul, ← Real.exp_mul,
    show u * (lam + 1) = (lam + 1) * u by ring,
    show -u * (lam + 1) = -(lam + 1) * u by ring] at hconv
  have hp_nonneg : 0 ≤ p := le_trans (by positivity) hlow
  have hmul := mul_le_mul_of_nonneg_right hconv hq.le
  have hlhs : r ^ (lam + 1) * q = p ^ (lam + 1) * q ^ (-lam) := by
    dsimp only [r]
    rw [Real.div_rpow hp_nonneg hq.le, div_eq_mul_inv, ← Real.rpow_neg hq.le, mul_assoc,
      ← Real.rpow_add_one hq.ne', show -(lam + 1) + 1 = -lam by ring]
  have hrhs : (θ * Real.exp ((lam + 1) * u) + (1 - θ) * Real.exp (-(lam + 1) * u)) * q =
      ((p - Real.exp (-u) * q) * Real.exp ((lam + 1) * u) +
        (Real.exp u * q - p) * Real.exp (-(lam + 1) * u)) /
      (Real.exp u - Real.exp (-u)) := by
    dsimp only [θ, r]; field_simp [hq.ne', hdiff_pos.ne']; ring
  linarith

private lemma secant_coeff_eq_cosh_ratio {lam u : ℝ} (hu : 0 < u) :
    ((1 - Real.exp (-u)) * Real.exp ((lam + 1) * u) +
      (Real.exp u - 1) * Real.exp (-(lam + 1) * u)) /
      (Real.exp u - Real.exp (-u)) =
      Real.cosh ((lam + 1 / 2) * u) / Real.cosh (u / 2) := by
  have he1 : Real.exp ((lam + 1 / 2) * u) * Real.exp (u / 2) = Real.exp ((lam + 1) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp ((lam + 1 / 2) * u) * Real.exp (-(u / 2)) =
      Real.exp (-u) * Real.exp ((lam + 1) * u) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-((lam + 1 / 2) * u)) * Real.exp (u / 2) =
      Real.exp u * Real.exp (-(lam + 1) * u) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he4 : Real.exp (-((lam + 1 / 2) * u)) * Real.exp (-(u / 2)) =
      Real.exp (-(lam + 1) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hd1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have hd2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnum : (1 - Real.exp (-u)) * Real.exp ((lam + 1) * u) +
      (Real.exp u - 1) * Real.exp (-(lam + 1) * u) =
      (Real.exp ((lam + 1 / 2) * u) + Real.exp (-((lam + 1 / 2) * u))) *
        (Real.exp (u / 2) - Real.exp (-(u / 2))) := by
    linear_combination -he1 + he2 - he3 + he4
  have hden : Real.exp u - Real.exp (-u) =
      (Real.exp (u / 2) + Real.exp (-(u / 2))) * (Real.exp (u / 2) - Real.exp (-(u / 2))) := by
    linear_combination -hd1 + hd2
  have hsub_ne : Real.exp (u / 2) - Real.exp (-(u / 2)) ≠ 0 :=
    (sub_pos.2 (Real.exp_lt_exp.2 (by linarith))).ne'
  have hpos_den : 0 < Real.exp (u / 2) + Real.exp (-(u / 2)) := by positivity
  rw [hnum, hden, mul_div_mul_right _ _ hsub_ne,
    div_eq_div_iff hpos_den.ne' (Real.cosh_pos (u / 2)).ne', Real.cosh_eq, Real.cosh_eq]
  ring

private lemma lintegral_dpClip21BoxDensity_rpow_le (d : ℕ) {τ s ε' lam : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hlam : 0 ≤ lam) {y y' : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ dpClip21BoxSet d τ) (hy' : y' ∈ dpClip21BoxSet d τ)
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε') :
    ∫⁻ x, ENNReal.ofReal
      (dpClip21BoxDensity d τ s y x ^ (lam + 1) * dpClip21BoxDensity d τ s y' x ^ (-lam))
      ∂dpClip21BoxRefMeasure d τ ≤
      ENNReal.ofReal (Real.exp (lam * (lam + 1) * ε' ^ 2 / 2)) := by
  have hD_ge : 1 ≤ dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) :=
    one_le_dpClip21BoxDeltaC_optShift d hτ s
  have hε'_pos : 0 < ε' := by
    have hlog_nn : 0 ≤ Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) :=
      Real.log_nonneg hD_ge
    have h6_pos : 0 < 6 * τ ^ 2 / s ^ 2 := by positivity
    linarith
  set p := dpClip21BoxDensity d τ s y
  set q := dpClip21BoxDensity d τ s y'
  set μ := dpClip21BoxRefMeasure d τ
  have hp_cont : Continuous p := by
    dsimp only [p]; rw [funext (dpClip21BoxDensity_def d τ s y)]; fun_prop
  have hq_cont : Continuous q := by
    dsimp only [q]; rw [funext (dpClip21BoxDensity_def d τ s y')]; fun_prop
  have hp_int : Integrable p μ := by
    refine Integrable.of_bound hp_cont.aestronglyMeasurable (dpClip21BoxNormConst d τ s y)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (dpClip21BoxDensity_pos d hτ s y x).le, dpClip21BoxDensity_def]
    exact mul_le_of_le_one_right (dpClip21BoxNormConst_pos d hτ s y).le <|
      Real.exp_zero ▸ Real.exp_le_exp.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (sq_nonneg s))
  have hq_int : Integrable q μ := by
    refine Integrable.of_bound hq_cont.aestronglyMeasurable (dpClip21BoxNormConst d τ s y')
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (dpClip21BoxDensity_pos d hτ s y' x).le, dpClip21BoxDensity_def]
    exact mul_le_of_le_one_right (dpClip21BoxNormConst_pos d hτ s y').le <|
      Real.exp_zero ▸ Real.exp_le_exp.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (sq_nonneg s))
  have hlhs_cont : Continuous (fun x ↦ p x ^ (lam + 1) * q x ^ (-lam)) :=
    (hp_cont.rpow_const fun x ↦ Or.inl (dpClip21BoxDensity_pos d hτ s y x).ne').mul
      (hq_cont.rpow_const fun x ↦ Or.inl (dpClip21BoxDensity_pos d hτ s y' x).ne')
  have hae_le : ∀ᵐ x ∂μ, p x ^ (lam + 1) * q x ^ (-lam) ≤
      ((p x - Real.exp (-ε') * q x) * Real.exp ((lam + 1) * ε') +
        (Real.exp ε' * q x - p x) * Real.exp (-(lam + 1) * ε')) /
      (Real.exp ε' - Real.exp (-ε')) := by
    filter_upwards [ae_mem_dpClip21BoxSet_dpClip21BoxRefMeasure d τ] with x hx
    exact rpow_density_le_secant (dpClip21BoxDensity_pos d hτ s y' x) hε'_pos hlam
      (exp_neg_mul_dpClip21BoxDensity_le d hτ hs hy hy' hx hε')
      (dpClip21BoxDensity_le_exp_mul d hτ hs hy hy' hx hε')
  have hrhs_int : Integrable (fun x ↦
      ((p x - Real.exp (-ε') * q x) * Real.exp ((lam + 1) * ε') +
        (Real.exp ε' * q x - p x) * Real.exp (-(lam + 1) * ε')) /
      (Real.exp ε' - Real.exp (-ε'))) μ :=
    (((hp_int.sub (hq_int.const_mul _)).mul_const _).add
      (((hq_int.const_mul _).sub hp_int).mul_const _)).div_const _
  have hlhs_int : Integrable (fun x ↦ p x ^ (lam + 1) * q x ^ (-lam)) μ := by
    refine Integrable.mono' hrhs_int hlhs_cont.aestronglyMeasurable ?_
    filter_upwards [hae_le] with x hx
    have hp0 : 0 ≤ p x := (dpClip21BoxDensity_pos d hτ s y x).le
    have hq0 : 0 ≤ q x := (dpClip21BoxDensity_pos d hτ s y' x).le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp0 _) (Real.rpow_nonneg hq0 _))]
    exact hx
  have hint_le := integral_mono_ae hlhs_int hrhs_int hae_le
  have hp1 : ∫ x, p x ∂μ = 1 := integral_dpClip21BoxRefMeasure_density d hτ s y
  have hq1 : ∫ x, q x ∂μ = 1 := integral_dpClip21BoxRefMeasure_density d hτ s y'
  have hrhs_eval : (∫ x, ((p x - Real.exp (-ε') * q x) * Real.exp ((lam + 1) * ε') +
        (Real.exp ε' * q x - p x) * Real.exp (-(lam + 1) * ε')) /
      (Real.exp ε' - Real.exp (-ε')) ∂μ) =
      ((1 - Real.exp (-ε')) * Real.exp ((lam + 1) * ε') +
        (Real.exp ε' - 1) * Real.exp (-(lam + 1) * ε')) /
      (Real.exp ε' - Real.exp (-ε')) := by
    set c₁ : ℝ := (Real.exp ((lam + 1) * ε') - Real.exp (-(lam + 1) * ε')) /
      (Real.exp ε' - Real.exp (-ε'))
    set c₂ : ℝ := (Real.exp ε' * Real.exp (-(lam + 1) * ε') -
      Real.exp (-ε') * Real.exp ((lam + 1) * ε')) / (Real.exp ε' - Real.exp (-ε'))
    have hlin : ∀ x, ((p x - Real.exp (-ε') * q x) * Real.exp ((lam + 1) * ε') +
          (Real.exp ε' * q x - p x) * Real.exp (-(lam + 1) * ε')) /
        (Real.exp ε' - Real.exp (-ε')) = c₁ * p x + c₂ * q x := fun x ↦ by
      dsimp only [c₁, c₂]; ring
    simp_rw [hlin]
    rw [integral_add (hp_int.const_mul c₁) (hq_int.const_mul c₂),
      integral_const_mul, integral_const_mul, hp1, hq1]
    dsimp only [c₁, c₂]; ring
  have hbochner : (∫ x, p x ^ (lam + 1) * q x ^ (-lam) ∂μ) ≤
      Real.exp (lam * (lam + 1) * ε' ^ 2 / 2) :=
    hint_le.trans ((hrhs_eval.trans (secant_coeff_eq_cosh_ratio hε'_pos)).trans_le
      (cosh_add_div_cosh_le_exp hlam hε'_pos.le))
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int (Filter.Eventually.of_forall fun x ↦
    mul_nonneg (Real.rpow_nonneg (dpClip21BoxDensity_pos d hτ s y x).le _)
      (Real.rpow_nonneg (dpClip21BoxDensity_pos d hτ s y' x).le _))]
  exact ENNReal.ofReal_le_ofReal hbochner

private lemma lintegral_dpClip21BoxDensity_rpow_self (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, ENNReal.ofReal
      (dpClip21BoxDensity d τ s y x ^ (lam + 1) * dpClip21BoxDensity d τ s y x ^ (-lam))
      ∂dpClip21BoxRefMeasure d τ = 1 := by
  have heq : ∀ x : EuclideanSpace ℝ (Fin d),
      dpClip21BoxDensity d τ s y x ^ (lam + 1) * dpClip21BoxDensity d τ s y x ^ (-lam) =
        dpClip21BoxDensity d τ s y x := fun x ↦ by
    rw [← Real.rpow_add (dpClip21BoxDensity_pos d hτ s y x), show lam + 1 + -lam = (1 : ℝ) by ring,
      Real.rpow_one]
  simp_rw [heq]
  have hc : Continuous (dpClip21BoxDensity d τ s y) := by
    rw [funext (dpClip21BoxDensity_def d τ s y)]; fun_prop
  have hint : Integrable (dpClip21BoxDensity d τ s y) (dpClip21BoxRefMeasure d τ) := by
    refine Integrable.of_bound hc.aestronglyMeasurable (dpClip21BoxNormConst d τ s y)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (dpClip21BoxDensity_pos d hτ s y x).le, dpClip21BoxDensity_def]
    exact mul_le_of_le_one_right (dpClip21BoxNormConst_pos d hτ s y).le <|
      Real.exp_zero ▸ Real.exp_le_exp.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (sq_nonneg s))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x ↦ (dpClip21BoxDensity_pos d hτ s y x).le),
    integral_dpClip21BoxRefMeasure_density d hτ s y, ENNReal.ofReal_one]

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma lintegral_dpClip21RoundDensity_rpow_le {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) {τ s ε' lam : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hlam : 0 ≤ lam) {S S' : Fin n → Z}
    (hadj : InformationTheory.AdjacentDatasets S S')
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε')
    (st : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    ∫⁻ z, ENNReal.ofReal
      (dpClip21RoundDensity clientObj τ s S st z ^ (lam + 1) *
        dpClip21RoundDensity clientObj τ s S' st z ^ (-lam))
      ∂dpClip21RoundRefMeasure n d τ ≤
      ENNReal.ofReal (Real.exp (lam * (lam + 1) * ε' ^ 2 / 2)) := by
  obtain ⟨i₀, hi₀⟩ := InformationTheory.adjacentDatasets_iff S S' |>.1 hadj
  set y : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ dpClip21BoxClip d τ (gradient (clientObj i (S i)) st.1 - st.2 i)
  set y' : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ dpClip21BoxClip d τ (gradient (clientObj i (S' i)) st.1 - st.2 i)
  let factor : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    dpClip21BoxDensity d τ s (y i) x ^ (lam + 1) * dpClip21BoxDensity d τ s (y' i) x ^ (-lam)
  have hprod_ofReal : ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (dpClip21RoundDensity clientObj τ s S st z ^ (lam + 1) *
        dpClip21RoundDensity clientObj τ s S' st z ^ (-lam)) =
      ∏ i : Fin n, ENNReal.ofReal (factor i (z i)) := fun z ↦ by
    have hprod_eq : dpClip21RoundDensity clientObj τ s S st z ^ (lam + 1) *
        dpClip21RoundDensity clientObj τ s S' st z ^ (-lam) = ∏ i : Fin n, factor i (z i) := by
      rw [dpClip21RoundDensity_def, dpClip21RoundDensity_def,
        real_finset_prod_rpow Finset.univ
          (fun i _ ↦ (dpClip21BoxDensity_pos d hτ s (y i) (z i)).le),
        real_finset_prod_rpow Finset.univ
          (fun i _ ↦ (dpClip21BoxDensity_pos d hτ s (y' i) (z i)).le),
        ← Finset.prod_mul_distrib]
    rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (dpClip21BoxDensity_pos d hτ s (y i) (z i)).le _)
        (Real.rpow_nonneg (dpClip21BoxDensity_pos d hτ s (y' i) (z i)).le _)]
  have hmeas_factor : ∀ i : Fin n, Measurable (fun x ↦ ENNReal.ofReal (factor i x)) := fun i ↦ by
    have hc1 : Continuous (fun x ↦ dpClip21BoxDensity d τ s (y i) x) :=
      (continuous_dpClip21BoxDensity_uncurry d hτ s).comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun x ↦ dpClip21BoxDensity d τ s (y' i) x) :=
      (continuous_dpClip21BoxDensity_uncurry d hτ s).comp (continuous_const.prodMk continuous_id)
    exact ((hc1.rpow_const fun x ↦ Or.inl (dpClip21BoxDensity_pos d hτ s (y i) x).ne').mul
      (hc2.rpow_const fun x ↦ Or.inl (dpClip21BoxDensity_pos d hτ s (y' i) x).ne')).measurable
        |>.ennreal_ofReal
  simp_rw [hprod_ofReal, dpClip21RoundRefMeasure_def]
  rw [TauCeti.lintegral_fintype_prod_eq_prod
    (μ := fun _ : Fin n ↦ dpClip21BoxRefMeasure d τ)
    (f := fun i x ↦ ENNReal.ofReal (factor i x)) hmeas_factor]
  classical
  have hle_prod : (∏ i : Fin n, ∫⁻ x, ENNReal.ofReal (factor i x) ∂dpClip21BoxRefMeasure d τ) ≤
      ∏ i : Fin n, (if i = i₀ then ENNReal.ofReal (Real.exp (lam * (lam + 1) * ε' ^ 2 / 2))
        else 1) := by
    refine Finset.prod_le_prod fun i _ ↦ ?_
    split_ifs with h
    · subst h
      exact lintegral_dpClip21BoxDensity_rpow_le d hτ hs hlam (dpClip21BoxClip_mem hτ.le _)
        (dpClip21BoxClip_mem hτ.le _) hε'
    · have hy_eq : y i = y' i := by dsimp only [y, y']; rw [hi₀ i h]
      dsimp only [factor]; rw [hy_eq]
      exact (lintegral_dpClip21BoxDensity_rpow_self d hτ s lam (y' i)).le
  simpa using hle_prod

/-- `K`-step adaptive Rényi moment bound for `dpClip21TranscriptDensity` on adjacent datasets `S`
and `S'`. -/
theorem lintegral_dpClip21TranscriptDensity_rpow_le {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s ε' lam : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hlam : 0 ≤ lam)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d))
    {S S' : Fin n → Z} (hadj : InformationTheory.AdjacentDatasets S S')
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε') (K : ℕ) :
    ∫⁻ g, ENNReal.ofReal
      (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K g ^ (lam + 1) *
        dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S' K g ^ (-lam))
      ∂dpClip21TranscriptRefMeasure n d τ K ≤
      ENNReal.ofReal (Real.exp ((K : ℝ) * lam * (lam + 1) * ε' ^ 2 / 2)) := by
  induction K with
  | zero =>
      simp [dpClip21TranscriptDensity_zero, lintegral_transcriptRefMeasure_zero]
  | succ K ih =>
      let F : (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun h ↦
        ENNReal.ofReal
          (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K h ^ (lam + 1) *
            dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S' K h ^ (-lam))
      let H : (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) →
          (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun h z ↦
        ENNReal.ofReal
          (dpClip21RoundDensity clientObj τ s S
              (dpClip21TranscriptPreState γ x₀ vInit K h) z ^ (lam + 1) *
            dpClip21RoundDensity clientObj τ s S'
              (dpClip21TranscriptPreState γ x₀ vInit K h) z ^ (-lam))
      have hsplit : (fun g : Fin (K + 1) → Fin n → EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal
            (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S (K + 1) g ^ (lam + 1) *
              dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S' (K + 1) g ^ (-lam))) =
          fun g ↦ F (Fin.init g) * H (Fin.init g) (g (Fin.last K)) := by
        ext g
        set st := dpClip21TranscriptPreState γ x₀ vInit K (Fin.init g)
        have hp1 := (dpClip21TranscriptDensity_pos clientObj γ hτ s x₀ vInit S K (Fin.init g)).le
        have hp2 := (dpClip21RoundDensity_pos clientObj hτ s S st (g (Fin.last K))).le
        have hq1 := (dpClip21TranscriptDensity_pos clientObj γ hτ s x₀ vInit S' K (Fin.init g)).le
        have hq2 := (dpClip21RoundDensity_pos clientObj hτ s S' st (g (Fin.last K))).le
        simp only [dpClip21TranscriptDensity_succ, F, H]
        rw [Real.mul_rpow hp1 hp2, Real.mul_rpow hq1 hq2,
          show (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K (Fin.init g) ^ (lam + 1) *
              dpClip21RoundDensity clientObj τ s S st (g (Fin.last K)) ^ (lam + 1)) *
            (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S' K (Fin.init g) ^ (-lam) *
              dpClip21RoundDensity clientObj τ s S' st (g (Fin.last K)) ^ (-lam)) =
            (dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S K (Fin.init g) ^ (lam + 1) *
              dpClip21TranscriptDensity clientObj γ τ s x₀ vInit S' K (Fin.init g) ^ (-lam)) *
            (dpClip21RoundDensity clientObj τ s S st (g (Fin.last K)) ^ (lam + 1) *
              dpClip21RoundDensity clientObj τ s S' st (g (Fin.last K)) ^ (-lam)) by ring,
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hp1 _) (Real.rpow_nonneg hq1 _))]
      have hF_meas : Measurable F :=
        (((measurable_dpClip21TranscriptDensity clientObj γ hτ s x₀ vInit S K).pow_const
          (lam + 1)).mul
          ((measurable_dpClip21TranscriptDensity clientObj γ hτ s x₀ vInit S' K).pow_const
            (-lam))).ennreal_ofReal
      have hH_meas : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
          (Fin K → Fin n → EuclideanSpace ℝ (Fin d)) ↦ H p.2 p.1) := by
        have hm1 := measurable_dpClip21RoundDensity_comp clientObj hτ s S
          ((continuous_dpClip21TranscriptPreState γ x₀ vInit K).fst.measurable.comp measurable_snd)
          ((continuous_dpClip21TranscriptPreState γ x₀ vInit K).snd.measurable.comp measurable_snd)
          measurable_fst
        have hm2 := measurable_dpClip21RoundDensity_comp clientObj hτ s S'
          ((continuous_dpClip21TranscriptPreState γ x₀ vInit K).fst.measurable.comp measurable_snd)
          ((continuous_dpClip21TranscriptPreState γ x₀ vInit K).snd.measurable.comp measurable_snd)
          measurable_fst
        exact ((hm1.pow_const (lam + 1)).mul (hm2.pow_const (-lam))).ennreal_ofReal
      rw [hsplit, lintegral_transcriptRefMeasure_succ τ K hF_meas hH_meas]
      set B1 := Real.exp (lam * (lam + 1) * ε' ^ 2 / 2)
      set BK := Real.exp ((K : ℝ) * lam * (lam + 1) * ε' ^ 2 / 2)
      have hstep : ∀ h, ∫⁻ z, H h z ∂dpClip21RoundRefMeasure n d τ ≤ ENNReal.ofReal B1 :=
        fun h ↦ lintegral_dpClip21RoundDensity_rpow_le clientObj hτ hs hlam hadj hε' _
      calc (∫⁻ h, F h * (∫⁻ z, H h z ∂dpClip21RoundRefMeasure n d τ)
            ∂dpClip21TranscriptRefMeasure n d τ K)
          ≤ ∫⁻ h, F h * ENNReal.ofReal B1 ∂dpClip21TranscriptRefMeasure n d τ K := by
            refine lintegral_mono fun h ↦ ?_
            have hs1 := hstep h
            gcongr
        _ = (∫⁻ h, F h ∂dpClip21TranscriptRefMeasure n d τ K) * ENNReal.ofReal B1 :=
            lintegral_mul_const _ hF_meas
        _ ≤ ENNReal.ofReal BK * ENNReal.ofReal B1 := by gcongr
        _ = ENNReal.ofReal (Real.exp (((K + 1 : ℕ) : ℝ) * lam * (lam + 1) * ε' ^ 2 / 2)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            dsimp only [BK, B1]
            rw [← Real.exp_add]
            congr 2; push_cast; ring

private lemma measureReal_withDensity_le_of_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : Ω → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ ω, 0 < p ω) (hq_pos : ∀ ω, 0 < q ω)
    (hQ_prob : IsProbabilityMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (q ω)))
    {lam ε B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hmom : ∫⁻ ω, ENNReal.ofReal (p ω ^ (lam + 1) * q ω ^ (-lam)) ∂μ ≤ ENNReal.ofReal B)
    {E : Set Ω} (hE : MeasurableSet E) :
    (μ.withDensity fun ω ↦ ENNReal.ofReal (p ω)).real E ≤
      Real.exp ε * (μ.withDensity fun ω ↦ ENNReal.ofReal (q ω)).real E +
        Real.exp (-lam * ε) * B := by
  set P := μ.withDensity fun ω ↦ ENNReal.ofReal (p ω)
  set Q := μ.withDensity fun ω ↦ ENNReal.ofReal (q ω)
  set G : Set Ω := {ω | p ω ≤ Real.exp ε * q ω}
  have hGm : MeasurableSet G := measurableSet_le hp_meas (hq_meas.const_mul (Real.exp ε))
  have hEG : E = (E ∩ G) ∪ (E ∩ Gᶜ) := (Set.inter_union_compl E G).symm
  have hdisj : Disjoint (E ∩ G) (E ∩ Gᶜ) :=
    Disjoint.inter_left' E (Disjoint.inter_right' E disjoint_compl_right)
  have hpart1 : P (E ∩ G) ≤ ENNReal.ofReal (Real.exp ε) * Q E := by
    calc P (E ∩ G)
        = ∫⁻ ω in E ∩ G, ENNReal.ofReal (p ω) ∂μ := withDensity_apply _ (hE.inter hGm)
      _ ≤ ∫⁻ ω in E ∩ G, ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (q ω) ∂μ := by
          refine setLIntegral_mono' (hE.inter hGm) fun ω hω ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
          exact ENNReal.ofReal_le_ofReal hω.2
      _ = ENNReal.ofReal (Real.exp ε) * Q (E ∩ G) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, withDensity_apply _ (hE.inter hGm)]
      _ ≤ ENNReal.ofReal (Real.exp ε) * Q E := by
          have hm : Q (E ∩ G) ≤ Q E := measure_mono Set.inter_subset_left
          gcongr
  have hpart2 : P (E ∩ Gᶜ) ≤ ENNReal.ofReal (Real.exp (-lam * ε) * B) := by
    calc P (E ∩ Gᶜ)
        = ∫⁻ ω in E ∩ Gᶜ, ENNReal.ofReal (p ω) ∂μ := withDensity_apply _ (hE.inter hGm.compl)
      _ ≤ ∫⁻ ω in E ∩ Gᶜ, ENNReal.ofReal (Real.exp (-lam * ε)) *
            ENNReal.ofReal (p ω ^ (lam + 1) * q ω ^ (-lam)) ∂μ := by
          refine setLIntegral_mono' (hE.inter hGm.compl) fun ω hω ↦ ?_
          have hgt : Real.exp ε * q ω < p ω := not_le.1 hω.2
          have h1lt : 1 ≤ (p ω / q ω) * Real.exp (-ε) := by
            have hdiv : Real.exp ε < p ω / q ω := (lt_div_iff₀ (hq_pos ω)).2 hgt
            have hprod := mul_le_mul_of_nonneg_right hdiv.le (Real.exp_pos (-ε)).le
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hprod
          have hrpow : 1 ≤ ((p ω / q ω) * Real.exp (-ε)) ^ lam :=
            Real.one_le_rpow h1lt hlam.le
          have hexpand : ((p ω / q ω) * Real.exp (-ε)) ^ lam * p ω =
              Real.exp (-lam * ε) * (p ω ^ (lam + 1) * q ω ^ (-lam)) := by
            have hp0 := (hp_pos ω).le; have hq0 := (hq_pos ω).le
            rw [Real.mul_rpow (div_nonneg hp0 hq0) (Real.exp_pos (-ε)).le,
              Real.div_rpow hp0 hq0, div_eq_mul_inv, ← Real.rpow_neg hq0, ← Real.exp_mul,
              show -ε * lam = -lam * ε by ring,
              show p ω ^ lam * q ω ^ (-lam) * Real.exp (-lam * ε) * p ω =
                Real.exp (-lam * ε) * ((p ω ^ lam * p ω) * q ω ^ (-lam)) by ring,
              ← Real.rpow_add_one (hp_pos ω).ne']
          have hp_le : p ω ≤ Real.exp (-lam * ε) * (p ω ^ (lam + 1) * q ω ^ (-lam)) := by
            have hm := mul_le_mul_of_nonneg_right hrpow (hp_pos ω).le
            rwa [one_mul, hexpand] at hm
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal hp_le
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * ε)) *
            ENNReal.ofReal (p ω ^ (lam + 1) * q ω ^ (-lam)) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (-lam * ε)) *
            ∫⁻ ω, ENNReal.ofReal (p ω ^ (lam + 1) * q ω ^ (-lam)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (-lam * ε)) * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal (Real.exp (-lam * ε) * B) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hPE : P E ≤ ENNReal.ofReal (Real.exp ε) * Q E + ENNReal.ofReal (Real.exp (-lam * ε) * B) :=
    by rw [hEG, measure_union hdisj (hE.inter hGm.compl), ← hEG]; exact add_le_add hpart1 hpart2
  have hfin : ENNReal.ofReal (Real.exp ε) * Q E + ENNReal.ofReal (Real.exp (-lam * ε) * B) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E),
      ENNReal.ofReal_ne_top⟩
  have htoReal := ENNReal.toReal_mono hfin hPE
  rwa [← measureReal_def, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le, ← measureReal_def,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hB)] at htoReal

/-- `(ε, δ)`-indistinguishability of `dpClip21BoxTranscriptMeasure` on adjacent datasets whenever
the single-step budget `ε'` satisfies `log ΔC(s, c⋆) + 6 * τ ^ 2 / s ^ 2 ≤ ε'` and the `K`-round
concentrated composition bound `(K : ℝ) * ε' ^ 2 / 2 + ε' * √(2 * K * log (1 / δ)) ≤ ε` holds. -/
theorem isApproxIndistinguishable_dpClip21BoxTranscriptMeasure_of_step {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s ε' ε δ : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    {S S' : Fin n → Z} (hadj : InformationTheory.AdjacentDatasets S S')
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε')
    (hbudget : (K : ℝ) * ε' ^ 2 / 2 + ε' * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) ≤ ε) :
    InformationTheory.IsApproxIndistinguishable ε δ
      (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K S)
      (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K S') := by
  have _ := isProbabilityMeasure_dpClip21BoxTranscriptMeasure clientObj γ hτ s x₀ vInit K S
  have _ := isProbabilityMeasure_dpClip21BoxTranscriptMeasure clientObj γ hτ s x₀ vInit K S'
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hsame : dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit 0 S =
        dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit 0 S' := by
      simp [dpClip21BoxTranscriptMeasure_def, dpClip21TranscriptDensity_zero]
    rw [hsame]
    exact InformationTheory.isApproxIndistinguishable_refl _ hε hδ0.le
  · have hε'_pos : 0 < ε' := by
      have := Real.log_nonneg (one_le_dpClip21BoxDeltaC_optShift d hτ s)
      have : 0 < 6 * τ ^ 2 / s ^ 2 := by positivity
      linarith
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).2 hδ1)
    set ρ : ℝ := (K : ℝ) * ε' ^ 2 / 2
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
    set lam : ℝ := Real.sqrt (Real.log (1 / δ) / ρ)
    have hlam_pos : 0 < lam := Real.sqrt_pos.2 (div_pos hlog_pos hρ_pos)
    have hρ_lam_sq : ρ * lam ^ 2 = Real.log (1 / δ) := by
      dsimp only [lam]
      rw [Real.sq_sqrt (div_nonneg hlog_pos.le hρ_pos.le), mul_div_cancel₀ _ hρ_pos.ne']
    have h2ρ_lam : 2 * ρ * lam = ε' * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) := by
      have hsq : (2 * ρ * lam) ^ 2 = (ε' * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ))) ^ 2 := by
        rw [show (2 * ρ * lam) ^ 2 = 4 * ρ * (ρ * lam ^ 2) by ring, hρ_lam_sq, mul_pow,
          Real.sq_sqrt (by positivity : 0 ≤ 2 * (K : ℝ) * Real.log (1 / δ))]
        dsimp only [ρ]; ring
      nlinarith [show 0 ≤ 2 * ρ * lam by positivity,
        show 0 ≤ ε' * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) by positivity]
    have htail_le_δ :
        Real.exp (-lam * ε) * Real.exp ((K : ℝ) * lam * (lam + 1) * ε' ^ 2 / 2) ≤ δ := by
      rw [← Real.exp_add]
      have hexp_le : -lam * ε + (K : ℝ) * lam * (lam + 1) * ε' ^ 2 / 2 ≤ Real.log δ := by
        have hsub : ρ - ε ≤ -(2 * ρ * lam) := by linarith [hbudget, h2ρ_lam]
        have hmul := mul_le_mul_of_nonneg_left hsub hlam_pos.le
        have hid : -lam * ε + (K : ℝ) * lam * (lam + 1) * ε' ^ 2 / 2 =
            lam * (ρ - ε) + ρ * lam ^ 2 := by dsimp only [ρ]; ring
        have hlog_inv : -Real.log (1 / δ) = Real.log δ := by
          rw [one_div, Real.log_inv, neg_neg]
        linarith [show lam * -(2 * ρ * lam) = -2 * (ρ * lam ^ 2) by ring]
      exact (Real.exp_le_exp.2 hexp_le).trans_eq (Real.exp_log hδ0)
    have hone : ∀ {T₁ T₂ : Fin n → Z}, InformationTheory.AdjacentDatasets T₁ T₂ →
        ∀ E : Set (Fin K → Fin n → EuclideanSpace ℝ (Fin d)), MeasurableSet E →
          (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K T₁).real E ≤
            Real.exp ε * (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K T₂).real E +
              δ := by
      intro T₁ T₂ hadjT E hE
      have hQ_prob := isProbabilityMeasure_dpClip21BoxTranscriptMeasure clientObj γ hτ s x₀ vInit
        K T₂
      have hmom := lintegral_dpClip21TranscriptDensity_rpow_le clientObj γ hτ hs hlam_pos.le x₀
        vInit hadjT hε' K
      have hbase := measureReal_withDensity_le_of_rpow (ε := ε)
        (measurable_dpClip21TranscriptDensity clientObj γ hτ s x₀ vInit T₁ K)
        (measurable_dpClip21TranscriptDensity clientObj γ hτ s x₀ vInit T₂ K)
        (dpClip21TranscriptDensity_pos clientObj γ hτ s x₀ vInit T₁ K)
        (dpClip21TranscriptDensity_pos clientObj γ hτ s x₀ vInit T₂ K)
        hQ_prob hlam_pos (Real.exp_pos _).le hmom hE
      simp only [dpClip21BoxTranscriptMeasure_def]
      linarith
    rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    intro E hE
    rw [InformationTheory.approxIndistinguishableReal_iff]
    exact ⟨hone hadj E hE, hone hadj.symm E hE⟩

/-- `(ε, δ)`-differential privacy of the `K`-round interactive transcript
`dpClip21BoxTranscriptMeasure` given single-step budget `ε'` and `K`-round composition budget. -/
theorem isDifferentiallyPrivate_dpClip21BoxTranscript_of_step {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s ε' ε δ : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε')
    (hbudget : (K : ℝ) * ε' ^ 2 / 2 + ε' * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) ≤ ε) :
    InformationTheory.IsDifferentiallyPrivate
      (dpClip21BoxTranscriptMeasure clientObj γ τ s x₀ vInit K) ε δ := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  exact fun S S' hadj ↦ isApproxIndistinguishable_dpClip21BoxTranscriptMeasure_of_step
    clientObj γ hτ hs hε hδ0 hδ1 x₀ vInit K hadj hε' hbudget

/-- `(ε, δ)`-differential privacy of the final model iterate `x_K` (`dpClip21BoxFinalIterMeasure`)
by post-processing invariance of `dpClip21BoxTranscriptMeasure`. -/
theorem isDifferentiallyPrivate_dpClip21BoxFinalIter_of_step {Z : Type*} {n d : ℕ}
    (clientObj : Fin n → Z → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) {τ s ε' ε δ : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (vInit : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ)
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε')
    (hbudget : (K : ℝ) * ε' ^ 2 / 2 + ε' * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) ≤ ε) :
    InformationTheory.IsDifferentiallyPrivate
      (dpClip21BoxFinalIterMeasure clientObj γ τ s x₀ vInit K) ε δ := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro S S' hadj
  rw [dpClip21BoxFinalIterMeasure_def, dpClip21BoxFinalIterMeasure_def]
  exact (isApproxIndistinguishable_dpClip21BoxTranscriptMeasure_of_step clientObj γ hτ hs hε hδ0
    hδ1 x₀ vInit K hadj hε' hbudget).map
      (measurable_fst.comp (measurable_dpClip21TranscriptPreState γ x₀ vInit K))

end CoshAdaptiveComposition

end Papers.arxiv_2305_18929

end
