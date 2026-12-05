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

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Distributions.Uniform.Finite
public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Papers.arxiv_2310_05792.InnerEpoch

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Epoch DFO(λ) Trajectory Process and Four-Term Decomposition

This module formalizes the outer multi-epoch Ionescu–Tulcea trajectory process of the
two-timescale `DFO(λ)` algorithm (`alg:dfo_lambda`), uniform random stopping over `{0, ..., T}`,
one-epoch filtration disintegration, the conditional epoch bias vector `Δ_{k,m}`, and the
four-term gradient-norm decomposition (`lem:decomposition`, Section 4 Lemma 4.1 and Appendix B)
from `arXiv:2310.05792v1` under standard Lean axioms.

## Main declarations

* **Outer multi-epoch DFO(λ) trajectory process & disintegration**:
  `Papers.arxiv_2310_05792.OuterX`, `Papers.arxiv_2310_05792.outerStateStep`,
  `Papers.arxiv_2310_05792.dfoPrefixState`, `Papers.arxiv_2310_05792.outerEpochKernel`,
  `Papers.arxiv_2310_05792.outerStepKernel`,
  `Papers.arxiv_2310_05792.dfoTrajectoryMeasureOfLaw`,
  `Papers.arxiv_2310_05792.dfoTrajectoryMeasure`, `Papers.arxiv_2310_05792.dfoTheta`,
  `Papers.arxiv_2310_05792.dfoState`, `Papers.arxiv_2310_05792.dfoDir`,
  `Papers.arxiv_2310_05792.dfoInnerZ`, `Papers.arxiv_2310_05792.dfoInnerTheta`,
  `Papers.arxiv_2310_05792.dfoGradEst`, `Papers.arxiv_2310_05792.dfoEpochSum`,
  `Papers.arxiv_2310_05792.dfoTheta_succ`, `Papers.arxiv_2310_05792.dfoState_succ`,
  `Papers.arxiv_2310_05792.dfo_uniform_stop_expectation`,
  `Papers.arxiv_2310_05792.dfo_uniform_stop_expectation_prod`,
  `Papers.arxiv_2310_05792.disintegrate_outerEpoch_vector`,
  `Papers.arxiv_2310_05792.disintegrate_outerEpoch`,
  `Papers.arxiv_2310_05792.disintegrate_outerEpoch_of_measurable`.
* **Four-term decomposition & conditional epoch bias**:
  `Papers.arxiv_2310_05792.gradNormSqSum`, `Papers.arxiv_2310_05792.avgGradNormSq`,
  `Papers.arxiv_2310_05792.termI1`, `Papers.arxiv_2310_05792.termI2`,
  `Papers.arxiv_2310_05792.termI3`, `Papers.arxiv_2310_05792.termI4`,
  `Papers.arxiv_2310_05792.epochBiasDelta`,
  `Papers.arxiv_2310_05792.gradNormSqSum_le_sum_four_terms_of_integrable`,
  `Papers.arxiv_2310_05792.gradNormSqSum_le_sum_four_terms`,
  `Papers.arxiv_2310_05792.termI2_eq_neg_sum_inner_epochBiasDelta`,
  `Papers.arxiv_2310_05792.termI2_le_sum_norm_epochBiasDelta`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `problem_setup.tex`, Algorithm 1: `OuterX`, `outerStateStep`,
  `dfoPrefixState`, `outerEpochKernel`, `outerStepKernel`, `dfoTrajectoryMeasureOfLaw`,
  `dfoTrajectoryMeasure`, `dfoTheta`, `dfoState`, `dfoDir`, `dfoInnerZ`, `dfoInnerTheta`,
  `dfoGradEst`, `dfoEpochSum`, `dfoTheta_succ`, `dfoState_succ`,
  `dfo_uniform_stop_expectation`, `dfo_uniform_stop_expectation_prod`.
* `proof_outline.tex`, `\label{lem:decomposition}` (Lemma 4.1), line 33 (`{\cal A}(t)`), and
  `\eqref{eq:aa}`, together with `appendix.tex`, Section B (`\label{ap:decompose}`, lines 17–69)
  and lines 130–135: `gradNormSqSum`, `avgGradNormSq`, `termI1`, `termI2`, `termI3`, `termI4`,
  `epochBiasDelta`, `gradNormSqSum_le_sum_four_terms_of_integrable`,
  `gradNormSqSum_le_sum_four_terms`, `termI2_eq_neg_sum_inner_epochBiasDelta`,
  `termI2_le_sum_norm_epochBiasDelta`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Outer Multi-Epoch DFO(λ) Trajectory Process and Disintegration -/

private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp 0) h; simp at this⟩⟩

/-- State space at outer time `n` for the multi-epoch `DFO(λ)` Ionescu–Tulcea process:
`OuterX d Z 0 = EuclideanSpace ℝ (Fin d) × Z` stores `(θ₀, Z₀)`, and
`OuterX d Z (k + 1) = sphere 0 1 × (ℕ → Z)` stores `(u_k, Z_k^{(·)})`. -/
abbrev OuterX (d : ℕ) (Z : Type*) : ℕ → Type _
  | 0 => EuclideanSpace ℝ (Fin d) × Z
  | _ + 1 => sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → Z)

/-- Measurable space instance on each outer coordinate `OuterX d Z n`. -/
instance instMeasurableSpaceOuterX (d : ℕ) (Z : Type*) [MeasurableSpace Z] :
    (n : ℕ) → MeasurableSpace (OuterX d Z n)
  | 0 => inferInstance
  | _ + 1 => inferInstance

section OuterAlgebra

variable {d : ℕ} {Z : Type*}

/-- One-epoch state transition `(θ_k, Z_k) ↦ (θ_{k+1}, Z_{k+1})` given `(u_k, Z_k^{(·)})`. -/
def outerStateStep (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (k : ℕ) (st : EuclideanSpace ℝ (Fin d) × Z)
    (p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → Z)) : EuclideanSpace ℝ (Fin d) × Z :=
  (epochIterate ℓ (δ k) (η k) lam (τ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (τ k), p.2 (τ k))

/-- Definitional unfolding of `outerStateStep`. -/
theorem outerStateStep_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ)
    (τ : ℕ → ℕ) (k : ℕ) (st : EuclideanSpace ℝ (Fin d) × Z)
    (p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → Z)) :
    outerStateStep ℓ δ η lam τ k st p =
      (epochIterate ℓ (δ k) (η k) lam (τ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (τ k),
        p.2 (τ k)) := by rfl

private def dfoPrefixStateAux (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ)
    (τ : ℕ → ℕ) {k : ℕ} (x : Π i : Finset.Iic k, OuterX d Z i) :
    (j : ℕ) → j ≤ k → EuclideanSpace ℝ (Fin d) × Z
  | 0, hj => x ⟨0, Finset.mem_Iic.2 hj⟩
  | j + 1, hj =>
    outerStateStep ℓ δ η lam τ j
      (dfoPrefixStateAux ℓ δ η lam τ x j (Nat.le_of_succ_le hj)) (x ⟨j + 1, Finset.mem_Iic.2 hj⟩)

/-- Current state `(θ_k, Z_k)` computed recursively from an outer prefix
`x : Π i : Finset.Iic k, OuterX d Z i`. -/
def dfoPrefixState (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (k : ℕ) (x : Π i : Finset.Iic k, OuterX d Z i) : EuclideanSpace ℝ (Fin d) × Z :=
  dfoPrefixStateAux ℓ δ η lam τ x k le_rfl

/-- Base value of `dfoPrefixState` at `k = 0`. -/
@[simp]
theorem dfoPrefixState_zero (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ)
    (τ : ℕ → ℕ) (x : Π i : Finset.Iic (0 : ℕ), OuterX d Z i) :
    dfoPrefixState ℓ δ η lam τ 0 x = x ⟨0, Finset.mem_Iic.2 le_rfl⟩ := by rfl

private def dfoThetaState (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ)
    (τ : ℕ → ℕ) (k : ℕ) (ω : Π n, OuterX d Z n) : EuclideanSpace ℝ (Fin d) × Z :=
  Nat.rec (ω 0) (fun j prev ↦ outerStateStep ℓ δ η lam τ j prev (ω (j + 1))) k

/-- Outer iterate `θ_k` extracted from a trajectory `ω : Π n, OuterX d Z n`. -/
def dfoTheta (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    (ω : Π n, OuterX d Z n) : EuclideanSpace ℝ (Fin d) :=
  (dfoThetaState ℓ δ η lam τ k ω).1

/-- Outer sample state `Z_k` extracted from a trajectory `ω : Π n, OuterX d Z n`. -/
def dfoState (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    (ω : Π n, OuterX d Z n) : Z :=
  (dfoThetaState ℓ δ η lam τ k ω).2

/-- Random unit-sphere direction `u_k` drawn in epoch `k`. -/
def dfoDir (k : ℕ) (ω : Π n, OuterX d Z n) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  (ω (k + 1)).1

/-- Inner sample trajectory `Z_k^{(·)}` generated in epoch `k`. -/
def dfoInnerZ (k : ℕ) (ω : Π n, OuterX d Z n) : ℕ → Z :=
  (ω (k + 1)).2

/-- Within-epoch iterate `θ_k^{(m + 1)}` on trajectory `ω`. -/
def dfoInnerTheta (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (k m : ℕ) (ω : Π n, OuterX d Z n) : EuclideanSpace ℝ (Fin d) :=
  epochIterate ℓ (δ k) (η k) lam (τ k) (dfoTheta ℓ δ η lam τ k ω)
    (dfoDir k ω : EuclideanSpace ℝ (Fin d)) (dfoInnerZ k ω) m

/-- Within-epoch one-point gradient estimator `g_k^{(m)}` (for `1 ≤ m ≤ τ k`, using inner
iterate `dfoInnerTheta ... k (m - 1) ω` and sample `dfoInnerZ k ω m`). -/
def dfoGradEst (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (k m : ℕ) (ω : Π n, OuterX d Z n) : EuclideanSpace ℝ (Fin d) :=
  onePointGradEst ℓ (δ k) (dfoInnerTheta ℓ δ η lam τ k (m - 1) ω)
    (dfoDir k ω : EuclideanSpace ℝ (Fin d)) (dfoInnerZ k ω m)

/-- Accumulated epoch gradient estimator sum `∑ m ∈ Icc 1 (τ k), lam ^ (τ k - m) • g_k^{(m)}`. -/
def dfoEpochSum (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    (ω : Π n, OuterX d Z n) : EuclideanSpace ℝ (Fin d) :=
  epochGradSum ℓ (δ k) (η k) lam (τ k) (dfoTheta ℓ δ η lam τ k ω)
    (dfoDir k ω : EuclideanSpace ℝ (Fin d)) (dfoInnerZ k ω)

/-- Initial iterate `dfoTheta ... 0 ω = (ω 0).1`. -/
@[simp]
theorem dfoTheta_zero (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (ω : Π n, OuterX d Z n) : dfoTheta ℓ δ η lam τ 0 ω = (ω 0).1 := by rfl

/-- Initial state `dfoState ... 0 ω = (ω 0).2`. -/
@[simp]
theorem dfoState_zero (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (ω : Π n, OuterX d Z n) : dfoState ℓ δ η lam τ 0 ω = (ω 0).2 := by rfl

/-- Definitional unfolding of `dfoDir`. -/
theorem dfoDir_def (k : ℕ) (ω : Π n, OuterX d Z n) : dfoDir k ω = (ω (k + 1)).1 := by rfl

/-- Definitional unfolding of `dfoInnerZ`. -/
theorem dfoInnerZ_def (k : ℕ) (ω : Π n, OuterX d Z n) : dfoInnerZ k ω = (ω (k + 1)).2 := by rfl

/-- Definitional unfolding of `dfoInnerTheta`. -/
theorem dfoInnerTheta_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ)
    (τ : ℕ → ℕ) (k m : ℕ) (ω : Π n, OuterX d Z n) :
    dfoInnerTheta ℓ δ η lam τ k m ω =
      epochIterate ℓ (δ k) (η k) lam (τ k) (dfoTheta ℓ δ η lam τ k ω)
        (dfoDir k ω : EuclideanSpace ℝ (Fin d)) (dfoInnerZ k ω) m := by rfl

/-- Definitional unfolding of `dfoGradEst`. -/
theorem dfoGradEst_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (k m : ℕ) (ω : Π n, OuterX d Z n) :
    dfoGradEst ℓ δ η lam τ k m ω =
      onePointGradEst ℓ (δ k) (dfoInnerTheta ℓ δ η lam τ k (m - 1) ω)
        (dfoDir k ω : EuclideanSpace ℝ (Fin d)) (dfoInnerZ k ω m) := by rfl

/-- Definitional unfolding of `dfoEpochSum`. -/
theorem dfoEpochSum_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (k : ℕ) (ω : Π n, OuterX d Z n) :
    dfoEpochSum ℓ δ η lam τ k ω =
      epochGradSum ℓ (δ k) (η k) lam (τ k) (dfoTheta ℓ δ η lam τ k ω)
        (dfoDir k ω : EuclideanSpace ℝ (Fin d)) (dfoInnerZ k ω) := by rfl

/-- Expressing `dfoEpochSum` directly in terms of `dfoGradEst`. -/
theorem dfoEpochSum_eq_sum_dfoGradEst (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ)
    (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) (ω : Π n, OuterX d Z n) :
    dfoEpochSum ℓ δ η lam τ k ω =
      ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • dfoGradEst ℓ δ η lam τ k m ω := by
  rw [dfoEpochSum_def, epochGradSum_def]; rfl

/-- Outer parameter update `dfoTheta (k + 1) ω = dfoTheta k ω - η k • dfoEpochSum k ω`. -/
theorem dfoTheta_succ (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (k : ℕ) (ω : Π n, OuterX d Z n) :
    dfoTheta ℓ δ η lam τ (k + 1) ω =
      dfoTheta ℓ δ η lam τ k ω - η k • dfoEpochSum ℓ δ η lam τ k ω := by
  change (outerStateStep ℓ δ η lam τ k (dfoThetaState ℓ δ η lam τ k ω) (ω (k + 1))).1 = _
  rw [outerStateStep_def, dfoEpochSum_def]
  exact epochIterate_tau_eq_sub_smul_epochGradSum ℓ (δ k) (η k) lam (τ k)
    (dfoTheta ℓ δ η lam τ k ω) (dfoDir k ω : EuclideanSpace ℝ (Fin d)) (dfoInnerZ k ω)

/-- Outer state update `dfoState (k + 1) ω = dfoInnerZ k ω (τ k)`. -/
theorem dfoState_succ (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (k : ℕ) (ω : Π n, OuterX d Z n) :
    dfoState ℓ δ η lam τ (k + 1) ω = dfoInnerZ k ω (τ k) := by rfl

/-- Coherence between `dfoPrefixState (frestrictLe k ω)` and `(dfoTheta k ω, dfoState k ω)`. -/
@[simp]
theorem dfoPrefixState_frestrictLe (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℕ → ℝ) (lam : ℝ)
    (τ : ℕ → ℕ) (k : ℕ) (ω : Π n, OuterX d Z n) :
    dfoPrefixState ℓ δ η lam τ k (frestrictLe k ω) =
      (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) := by
  have haux : ∀ (j : ℕ) (hj : j ≤ k),
      dfoPrefixStateAux ℓ δ η lam τ (frestrictLe k ω) j hj = dfoThetaState ℓ δ η lam τ j ω := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => simp only [dfoPrefixStateAux, dfoThetaState]; rw [ih (Nat.le_of_succ_le hj)]; rfl
  exact haux k le_rfl

end OuterAlgebra

section OuterProcess

/-- Integrating a function `f : ℕ → ℝ` over `s ~ uniformOfFinset univ` on `Fin (T + 1)` gives
`(1 / (1 + T : ℝ)) * ∑ k ∈ Finset.range (T + 1), f k`. -/
theorem integral_uniformOfFinset_univ_fin (T : ℕ) (f : ℕ → ℝ) :
    ∫ s : Fin (T + 1), f s ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1)))) =
      (1 / (1 + T : ℝ)) * ∑ k ∈ Finset.range (T + 1), f k := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_uniformOn_finset,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fin.sum_univ_eq_sum_range]
  push_cast
  rw [one_div, add_comm (1 : ℝ)]

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Joint measurability of `outerStateStep ... k`. -/
theorem measurable_outerStateStep {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    Measurable (Function.uncurry (outerStateStep ℓ δ η lam τ k)) := by
  have h1 : Measurable fun q : (EuclideanSpace ℝ (Fin d) × Z) ×
        (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → Z)) ↦
      epochIterate ℓ (δ k) (η k) lam (τ k) q.1.1 (q.2.1 : EuclideanSpace ℝ (Fin d)) q.2.2 (τ k) :=
    (measurable_epochIterate hℓ (δ k) (η k) lam (τ k) (τ k)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
  have h2 : Measurable fun q : (EuclideanSpace ℝ (Fin d) × Z) ×
        (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → Z)) ↦ q.2.2 (τ k) :=
    (measurable_pi_apply (τ k)).comp (measurable_snd.comp measurable_snd)
  have heq : Function.uncurry (outerStateStep ℓ δ η lam τ k) =
      fun q ↦ (epochIterate ℓ (δ k) (η k) lam (τ k) q.1.1 (q.2.1 : EuclideanSpace ℝ (Fin d))
          q.2.2 (τ k), q.2.2 (τ k)) :=
    funext fun ⟨st, p⟩ ↦ outerStateStep_def ℓ δ η lam τ k st p
  rw [heq]
  exact h1.prodMk h2

private lemma measurable_dfoPrefixStateAux {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k j : ℕ)
    (hj : j ≤ k) :
    Measurable fun x : Π i : Finset.Iic k, OuterX d Z i ↦ dfoPrefixStateAux ℓ δ η lam τ x j hj := by
  induction j with
  | zero => exact measurable_pi_apply (⟨0, Finset.mem_Iic.2 hj⟩ : Finset.Iic k)
  | succ j ih =>
    exact (measurable_outerStateStep hℓ δ η lam τ j).comp
      ((ih (Nat.le_of_succ_le hj)).prodMk
        (measurable_pi_apply (⟨j + 1, Finset.mem_Iic.2 hj⟩ : Finset.Iic k)))

/-- Measurability of `dfoPrefixState ... k`. -/
theorem measurable_dfoPrefixState {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    Measurable (dfoPrefixState (Z := Z) ℓ δ η lam τ k) :=
  measurable_dfoPrefixStateAux hℓ δ η lam τ k k le_rfl

/-- Single-epoch Markov kernel mapping `(θ_k, Z_k)` to the joint law of `(u_k, Z_k^{(·)})` on
`sphere 0 1 × (ℕ → Z)`. -/
def outerEpochKernel {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d) × Z) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → Z)) :=
  (Kernel.const (EuclideanSpace ℝ (Fin d) × Z)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) ⊗ₖ
    ((innerTrajKernel hT ℓ hℓ (δ k) (η k) lam (τ k)).comap
      (fun p : (EuclideanSpace ℝ (Fin d) × Z) × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (p.1.1, p.2, p.1.2))
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))

/-- Evaluation of `outerEpochKernel` at `(θ, z)` as a composition-product of
`uniformSphereMeasure` and `innerTrajKernel`. -/
theorem outerEpochKernel_apply {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (z : Z) :
    outerEpochKernel hT ℓ hℓ δ η lam τ k (θ, z) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ⊗ₘ
        ((innerTrajKernel hT ℓ hℓ (δ k) (η k) lam (τ k)).comap
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ (θ, u, z))
          (measurable_const.prodMk (measurable_id.prodMk measurable_const))) := by
  rw [outerEpochKernel, Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply]
  congr 1

/-- `outerEpochKernel` is a Markov kernel when `d ≠ 0`. -/
instance instIsMarkovKernelOuterEpochKernel [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    IsMarkovKernel (outerEpochKernel hT ℓ hℓ δ η lam τ k) := by
  have := nontrivial_euclideanSpace_of_neZero d
  rw [outerEpochKernel]; infer_instance

/-- Outer Ionescu–Tulcea step kernel from `Π i : Iic k, OuterX d Z i` to `OuterX d Z (k + 1)`. -/
def outerStepKernel {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    Kernel (Π i : Finset.Iic k, OuterX d Z i) (OuterX d Z (k + 1)) :=
  (outerEpochKernel hT ℓ hℓ δ η lam τ k).comap
    (dfoPrefixState ℓ δ η lam τ k) (measurable_dfoPrefixState hℓ δ η lam τ k)

/-- Evaluation of `outerStepKernel` through `dfoPrefixState` and `outerEpochKernel`. -/
theorem outerStepKernel_apply {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    (x : Π i : Finset.Iic k, OuterX d Z i) :
    outerStepKernel hT ℓ hℓ δ η lam τ k x =
      outerEpochKernel hT ℓ hℓ δ η lam τ k (dfoPrefixState ℓ δ η lam τ k x) := by rfl

/-- `outerStepKernel` is a Markov kernel when `d ≠ 0`. -/
instance instIsMarkovKernelOuterStepKernel [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    IsMarkovKernel (outerStepKernel hT ℓ hℓ δ η lam τ k) := by
  rw [outerStepKernel]; infer_instance

/-- Integration against `outerEpochKernel ... k (θ, z)` unfolds into an iterated integral over
`u ~ uniformSphereMeasure` and `zSeq ~ innerTrajKernel ... (θ, u, z)`. -/
theorem integral_outerEpochKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) (z : Z)
    {f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℕ → Z) → F}
    (hf : Integrable f (outerEpochKernel hT ℓ hℓ δ η lam τ k (θ, z))) :
    ∫ p, f p ∂outerEpochKernel hT ℓ hℓ δ η lam τ k (θ, z) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ zSeq, f (u, zSeq) ∂innerTrajKernel hT ℓ hℓ (δ k) (η k) lam (τ k) (θ, u, z))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have := nontrivial_euclideanSpace_of_neZero d
  rw [outerEpochKernel_apply] at hf ⊢
  simpa [Kernel.comap_apply] using Measure.integral_compProd hf

/-- Outer `DFO(λ)` trajectory probability measure with general initial law `μ₀` on `(θ₀, Z₀)`. -/
def dfoTrajectoryMeasureOfLaw [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z))
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) :
    Measure (Π n, OuterX d Z n) :=
  Kernel.trajMeasure μ₀ (outerStepKernel hT ℓ hℓ δ η lam τ)

/-- Definitional unfolding of `dfoTrajectoryMeasureOfLaw`. -/
theorem dfoTrajectoryMeasureOfLaw_def [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z))
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) :
    dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ =
      Kernel.trajMeasure μ₀ (outerStepKernel hT ℓ hℓ δ η lam τ) := by rfl

/-- `dfoTrajectoryMeasureOfLaw` is a probability measure whenever `μ₀` is. -/
instance instIsProbabilityMeasureDfoTrajectoryMeasureOfLaw [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) :
    IsProbabilityMeasure (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ) := by
  rw [dfoTrajectoryMeasureOfLaw_def]; infer_instance

/-- Outer `DFO(λ)` trajectory probability measure initialized deterministically at `(θ₀, z₀)`. -/
def dfoTrajectoryMeasure [NeZero d] {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) : Measure (Π n, OuterX d Z n) :=
  dfoTrajectoryMeasureOfLaw (Measure.dirac (θ₀, z₀)) hT ℓ hℓ δ η lam τ

/-- Definitional unfolding of `dfoTrajectoryMeasure`. -/
theorem dfoTrajectoryMeasure_def [NeZero d] {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀ =
      Kernel.trajMeasure (Measure.dirac (θ₀, z₀)) (outerStepKernel hT ℓ hℓ δ η lam τ) := by rfl

/-- `dfoTrajectoryMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDfoTrajectoryMeasure [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    IsProbabilityMeasure (dfoTrajectoryMeasure hT ℓ hℓ δ η lam τ θ₀ z₀) := by
  rw [dfoTrajectoryMeasure]; infer_instance

private lemma dfoThetaState_measurable {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    Measurable (dfoThetaState (Z := Z) ℓ δ η lam τ k) := by
  have heq : dfoThetaState (Z := Z) ℓ δ η lam τ k =
      (dfoPrefixState ℓ δ η lam τ k) ∘ frestrictLe k :=
    funext fun ω ↦ (dfoPrefixState_frestrictLe ℓ δ η lam τ k ω).symm
  rw [heq]
  exact (measurable_dfoPrefixState hℓ δ η lam τ k).comp (measurable_frestrictLe k)

/-- Measurability of `dfoTheta ... k`. -/
theorem dfoTheta_measurable {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    Measurable (dfoTheta (Z := Z) ℓ δ η lam τ k) :=
  measurable_fst.comp (dfoThetaState_measurable hℓ δ η lam τ k)

/-- Measurability of `dfoState ... k`. -/
theorem dfoState_measurable {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    Measurable (dfoState (Z := Z) ℓ δ η lam τ k) :=
  measurable_snd.comp (dfoThetaState_measurable hℓ δ η lam τ k)

/-- Measurability of `dfoDir k`. -/
theorem dfoDir_measurable (k : ℕ) : Measurable (dfoDir (d := d) (Z := Z) k) :=
  measurable_fst.comp (measurable_pi_apply (k + 1))

/-- Measurability of `dfoInnerZ k`. -/
theorem dfoInnerZ_measurable (k : ℕ) : Measurable (dfoInnerZ (d := d) (Z := Z) k) :=
  measurable_snd.comp (measurable_pi_apply (k + 1))

/-- Measurability of `dfoInnerTheta ... k m`. -/
theorem dfoInnerTheta_measurable {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k m : ℕ) :
    Measurable (dfoInnerTheta (Z := Z) ℓ δ η lam τ k m) :=
  (measurable_epochIterate hℓ (δ k) (η k) lam (τ k) m).comp
    ((dfoTheta_measurable hℓ δ η lam τ k).prodMk
      ((measurable_subtype_coe.comp (dfoDir_measurable k)).prodMk (dfoInnerZ_measurable k)))

/-- Measurability of `dfoGradEst ... k m`. -/
theorem dfoGradEst_measurable {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k m : ℕ) :
    Measurable (dfoGradEst (Z := Z) ℓ δ η lam τ k m) :=
  (measurable_onePointGradEst hℓ (δ k)).comp
    ((dfoInnerTheta_measurable hℓ δ η lam τ k (m - 1)).prodMk
      ((measurable_subtype_coe.comp (dfoDir_measurable k)).prodMk
        ((measurable_pi_apply m).comp (dfoInnerZ_measurable k))))

/-- Measurability of `dfoEpochSum ... k`. -/
theorem dfoEpochSum_measurable {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ) :
    Measurable (dfoEpochSum (Z := Z) ℓ δ η lam τ k) :=
  (measurable_epochGradSum hℓ (δ k) (η k) lam (τ k)).comp
    ((dfoTheta_measurable hℓ δ η lam τ k).prodMk
      ((measurable_subtype_coe.comp (dfoDir_measurable k)).prodMk (dfoInnerZ_measurable k)))

/-- Pointwise norm bound `‖dfoGradEst ... k m ω‖ ≤ d * G / δ k`. -/
theorem norm_dfoGradEst_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G : ℝ} {δ η : ℕ → ℝ} {lam : ℝ}
    {τ : ℕ → ℕ} (hG : HasBoundedLoss ℓ G) {k : ℕ} (hδ : 0 < δ k) (m : ℕ) (ω : Π n, OuterX d Z n) :
    ‖dfoGradEst ℓ δ η lam τ k m ω‖ ≤ (d : ℝ) * G / δ k := by
  rw [dfoGradEst_def]; exact norm_onePointGradEst_sphere_le hδ (hG.abs_le _ _)

/-- Pointwise inner drift bound `‖dfoInnerTheta ... k m ω - dfoTheta ... k ω‖ ≤
η k * (d * G / δ k) * (lam ^ (τ k - m) / (1 - lam))` for `m ≤ τ k`. -/
theorem norm_dfoInnerTheta_sub_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G : ℝ} {δ η : ℕ → ℝ}
    {lam : ℝ} {τ : ℕ → ℕ} (hG : HasBoundedLoss ℓ G) {k m : ℕ} (hδ : 0 < δ k) (hη : 0 ≤ η k)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hm : m ≤ τ k) (ω : Π n, OuterX d Z n) :
    ‖dfoInnerTheta ℓ δ η lam τ k m ω - dfoTheta ℓ δ η lam τ k ω‖ ≤
      η k * ((d : ℝ) * G / δ k) * (lam ^ (τ k - m) / (1 - lam)) := by
  rw [dfoInnerTheta_def]
  exact norm_epochIterate_sub_le hG hδ hη hlam0 hlam1 (norm_eq_of_mem_sphere (dfoDir k ω)) hm

/-- Pointwise norm bound `‖dfoEpochSum ... k ω‖ ≤ (d * G / δ k) / (1 - lam)`. -/
theorem norm_dfoEpochSum_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G : ℝ} {δ η : ℕ → ℝ} {lam : ℝ}
    {τ : ℕ → ℕ} (hG : HasBoundedLoss ℓ G) {k : ℕ} (hδ : 0 < δ k) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (ω : Π n, OuterX d Z n) :
    ‖dfoEpochSum ℓ δ η lam τ k ω‖ ≤ ((d : ℝ) * G / δ k) / (1 - lam) := by
  rw [dfoEpochSum_def]
  exact norm_epochGradSum_le hG hδ hlam0 hlam1 (norm_eq_of_mem_sphere (dfoDir k ω))

/-- Uniform random stopping identity (iterated integral form): drawing `s ~ Unif {0, ..., T}`
yields `(1 / (1 + T : ℝ)) * ∑ k ∈ range (T + 1), ∫ ω, ‖∇𝓛(θ_k(ω))‖ ^ 2 ∂P`. -/
theorem dfo_uniform_stop_expectation (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (T : ℕ) :
    ∫ s : Fin (T + 1),
        (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ s ω)‖ ^ 2 ∂P)
        ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1)))) =
      (1 / (1 + T : ℝ)) * ∑ k ∈ Finset.range (T + 1),
        ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P :=
  integral_uniformOfFinset_univ_fin T
    fun k ↦ ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P

/-- Uniform random stopping identity on the product probability space
`P.prod (Measure.uniformOfFinset univ)` when each epoch's squared gradient norm is `P`-integrable.
-/
theorem dfo_uniform_stop_expectation_prod (P : Measure (Π n, OuterX d Z n))
    [IsProbabilityMeasure P] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (T : ℕ)
    (hint : ∀ k : Fin (T + 1),
      Integrable (fun ω ↦ ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2) P) :
    ∫ p : (Π n, OuterX d Z n) × Fin (T + 1),
        ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ p.2 p.1)‖ ^ 2
        ∂(P.prod (Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1))))) =
      (1 / (1 + T : ℝ)) * ∑ k ∈ Finset.range (T + 1),
        ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P := by
  let ν := Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1)))
  let g : Fin (T + 1) → (Π n, OuterX d Z n) → ℝ :=
    fun k ω ↦ ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2
  have hsum_eq : (fun p : (Π n, OuterX d Z n) × Fin (T + 1) ↦ g p.2 p.1) =
      fun p ↦ ∑ k : Fin (T + 1), g k p.1 * (if p.2 = k then (1 : ℝ) else 0) := by
    funext ⟨ω, s⟩; simp
  have h_ind (k : Fin (T + 1)) :
      Integrable (fun s : Fin (T + 1) ↦ if s = k then (1 : ℝ) else 0) ν := Integrable.of_finite
  have hint_prod :
      Integrable (fun p : (Π n, OuterX d Z n) × Fin (T + 1) ↦ g p.2 p.1) (P.prod ν) := by
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hint k).mul_prod (h_ind k)
  rw [integral_prod_symm _ hint_prod]
  exact dfo_uniform_stop_expectation P ℓ D δ η lam τ T

/-- **One-epoch disintegration (Bochner-integrable normed-space valued)**: under
`dfoTrajectoryMeasureOfLaw μ₀`, conditioning an integrable strongly measurable observable on the
history through outer epoch `k` replaces `ω (k + 1)` by an inner integral against
`outerEpochKernel ... k (dfoTheta k ω, dfoState k ω)`. -/
theorem disintegrate_outerEpoch_vector_of_integrable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    {f : (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → F}
    (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_int : Integrable
      (fun ω ↦ f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1)))
      (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ)) :
    ∫ ω, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1))
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ =
      ∫ ω,
        (∫ p, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) p
          ∂outerEpochKernel hT ℓ hℓ δ η lam τ k
            (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω))
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ := by
  let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ
  let κ := outerStepKernel hT ℓ hℓ δ η lam τ
  let g : (Π i : Finset.Iic k, OuterX d Z i) → OuterX d Z (k + 1) → F :=
    fun x p ↦ f (dfoPrefixState ℓ δ η lam τ k x) p
  have hg_meas : StronglyMeasurable (Function.uncurry g) :=
    hf_meas.comp_measurable ((measurable_dfoPrefixState hℓ δ η lam τ k).prodMap measurable_id)
  let φ : (Π n, OuterX d Z n) → (Π i : Finset.Iic k, OuterX d Z i) × OuterX d Z (k + 1) :=
    fun ω ↦ (frestrictLe k ω, ω (k + 1))
  have hφ : Measurable φ := (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
  have hcomp_eq : (Function.uncurry g ∘ φ) =
      fun ω ↦ f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1)) :=
    funext fun ω ↦ by simp only [Function.comp_apply, Function.uncurry_apply_pair, g, φ,
      dfoPrefixState_frestrictLe]
  have hmap_law : (P.map (frestrictLe k)) ⊗ₘ κ k = P.map φ := by
    dsimp only [P, κ, φ]; rw [dfoTrajectoryMeasureOfLaw_def]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hg_int : Integrable (Function.uncurry g) ((P.map (frestrictLe k)) ⊗ₘ κ k) := by
    rw [hmap_law, integrable_map_measure hg_meas.aestronglyMeasurable hφ.aemeasurable, hcomp_eq]
    exact hf_int
  have hL : ∫ ω, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1)) ∂P =
      ∫ q, Function.uncurry g q ∂(P.map φ) := by
    rw [integral_map hφ.aemeasurable (hmap_law ▸ hg_int.aestronglyMeasurable)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Function.uncurry_apply_pair, g, φ, dfoPrefixState_frestrictLe])
  have hM : ∫ q, Function.uncurry g q ∂((P.map (frestrictLe k)) ⊗ₘ κ k) =
      ∫ x, (∫ p, g x p ∂κ k x) ∂(P.map (frestrictLe k)) := Measure.integral_compProd hg_int
  have houter_meas : StronglyMeasurable fun x ↦ ∫ p, g x p ∂κ k x :=
    hg_meas.integral_kernel_prod_right
  rw [hL, ← hmap_law, hM,
    integral_map (measurable_frestrictLe k).aemeasurable houter_meas.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [g, κ]
    rw [outerStepKernel_apply, dfoPrefixState_frestrictLe])

/-- **One-epoch disintegration (bounded normed-space valued)**: under
`dfoTrajectoryMeasureOfLaw μ₀`, conditioning a bounded strongly measurable observable on the
history through outer epoch `k` replaces `ω (k + 1)` by an inner integral against
`outerEpochKernel ... k (dfoTheta k ω, dfoState k ω)`. -/
theorem disintegrate_outerEpoch_vector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    {f : (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → F}
    (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bdd : ∃ C : ℝ, ∀ st p, ‖f st p‖ ≤ C) :
    ∫ ω, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1))
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ =
      ∫ ω,
        (∫ p, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) p
          ∂outerEpochKernel hT ℓ hℓ δ η lam τ k
            (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω))
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hobs_meas : StronglyMeasurable (fun ω : Π n, OuterX d Z n ↦
      f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1))) :=
    hf_meas.comp_measurable (((dfoTheta_measurable hℓ δ η lam τ k).prodMk
      (dfoState_measurable hℓ δ η lam τ k)).prodMk (measurable_pi_apply (k + 1)))
  exact disintegrate_outerEpoch_vector_of_integrable μ₀ hT ℓ hℓ δ η lam τ k hf_meas
    (Integrable.of_bound hobs_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ hC _ _))

/-- **One-epoch disintegration (`ℝ`-valued)**: conditioning on the outer history through epoch `k`
for bounded measurable `f : (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → ℝ`. -/
theorem disintegrate_outerEpoch [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    {f : (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∃ C : ℝ, ∀ st p, |f st p| ≤ C) :
    ∫ ω, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1))
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ =
      ∫ ω,
        (∫ p, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) p
          ∂outerEpochKernel hT ℓ hℓ δ η lam τ k
            (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω))
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ :=
  disintegrate_outerEpoch_vector μ₀ hT ℓ hℓ δ η lam τ k hf_meas.stronglyMeasurable
    (by simpa [Real.norm_eq_abs] using hf_bdd)

/-- **One-epoch disintegration (measurable vector-valued)**: specialization to any
second-countable Borel normed space `F` (including `EuclideanSpace ℝ (Fin d)`). -/
theorem disintegrate_outerEpoch_of_measurable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k : ℕ)
    {f : (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → F}
    (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∃ C : ℝ, ∀ st p, ‖f st p‖ ≤ C) :
    ∫ ω, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1))
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ =
      ∫ ω,
        (∫ p, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) p
          ∂outerEpochKernel hT ℓ hℓ δ η lam τ k
            (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω))
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ :=
  disintegrate_outerEpoch_vector μ₀ hT ℓ hℓ δ η lam τ k hf_meas.stronglyMeasurable hf_bdd

end OuterProcess

/-! ### 2. Four-Term Gradient-Norm Decomposition and Conditional Epoch Bias -/

section Decomposition

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Cumulative expected squared gradient norm
`∑ k ∈ range (t + 1), ∫ ω, ‖∇𝓛(θ_k(ω))‖ ^ 2 ∂P` over outer epochs `0 ≤ k ≤ t`. -/
def gradNormSqSum (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P

/-- Definitional unfolding of `gradNormSqSum`. -/
theorem gradNormSqSum_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    gradNormSqSum P ℓ D δ η lam τ t =
      ∑ k ∈ Finset.range (t + 1),
        ∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P := by rfl

/-- Time-averaged expected squared gradient norm
`𝓐(t) = (1 / (1 + t)) * gradNormSqSum P ℓ D δ η lam τ t`. -/
def avgGradNormSq (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  (1 / (1 + (t : ℝ))) * gradNormSqSum P ℓ D δ η lam τ t

/-- Definitional unfolding of `avgGradNormSq`. -/
theorem avgGradNormSq_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    avgGradNormSq P ℓ D δ η lam τ t =
      (1 / (1 + (t : ℝ))) * gradNormSqSum P ℓ D δ η lam τ t := by rfl

/-- Uniform random stopping expectation equals `avgGradNormSq`. -/
theorem dfo_uniform_stop_expectation_eq_avgGradNormSq (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (T : ℕ) :
    ∫ s : Fin (T + 1),
        (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ s ω)‖ ^ 2 ∂P)
        ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1)))) =
      avgGradNormSq P ℓ D δ η lam τ T := by
  rw [avgGradNormSq_def, gradNormSqSum_def]
  exact dfo_uniform_stop_expectation P ℓ D δ η lam τ T

/-- First decomposition term `I₁(t)`: telescoping objective progress scaled by `(1 - lam) / η_k`. -/
def termI1 (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), ((1 - lam) / η k) *
    ((∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) ∂P) -
      (∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω) ∂P))

/-- Definitional unfolding of `termI1`. -/
theorem termI1_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    termI1 P ℓ D δ η lam τ t = ∑ k ∈ Finset.range (t + 1), ((1 - lam) / η k) *
      ((∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) ∂P) -
        (∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω) ∂P)) := by rfl

/-- Second decomposition term `I₂(t)`: Markovian and within-epoch drift gradient-noise inner
product. -/
def termI2 (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  -∑ k ∈ Finset.range (t + 1), ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
    (1 - lam) • ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω -
      ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
        (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
        ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d)))))⟫ ∂P

/-- Definitional unfolding of `termI2`. -/
theorem termI2_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    termI2 P ℓ D δ η lam τ t = -∑ k ∈ Finset.range (t + 1), ∫ ω,
      ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
        (1 - lam) • ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω -
          ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
            (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
            ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d)))))⟫ ∂P :=
  by rfl

/-- Third decomposition term `I₃(t)`: zeroth-order smoothing and finite-epoch geometric-weight
bias inner product. -/
def termI3 (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  -∑ k ∈ Finset.range (t + 1), ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
    (1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)) -
      gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)⟫ ∂P

/-- Definitional unfolding of `termI3`. -/
theorem termI3_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    termI3 P ℓ D δ η lam τ t = -∑ k ∈ Finset.range (t + 1), ∫ ω,
      ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
        (1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k),
          lam ^ (τ k - m) • gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)) -
          gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)⟫ ∂P := by rfl

/-- Fourth decomposition term `I₄(t)`: quadratic smoothness penalty from accumulated epoch updates.
-/
def termI4 (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (L : ℝ)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  (L * (1 - lam) / 2) * ∑ k ∈ Finset.range (t + 1), η k * ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P

/-- Definitional unfolding of `termI4`. -/
theorem termI4_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (L : ℝ)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    termI4 P ℓ L δ η lam τ t = (L * (1 - lam) / 2) *
      ∑ k ∈ Finset.range (t + 1), η k * ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P := by rfl

/-- Conditional bias vector `Δ_{k,m}(θ, z₀)` of step `m` in outer epoch `k` given initial epoch
state `(θ, z₀)`. -/
def epochBiasDelta {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k m : ℕ)
    (st : EuclideanSpace ℝ (Fin d) × Z) : EuclideanSpace ℝ (Fin d) :=
  ∫ p, (onePointGradEst ℓ (δ k)
      (epochIterate ℓ (δ k) (η k) lam (τ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
      (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) -
    ∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
      ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))) ∂outerEpochKernel hT ℓ hℓ δ η lam τ k st

/-- Definitional unfolding of `epochBiasDelta`. -/
theorem epochBiasDelta_def {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k m : ℕ) (st : EuclideanSpace ℝ (Fin d) × Z) :
    epochBiasDelta hT ℓ hℓ D δ η lam τ k m st = ∫ p, (onePointGradEst ℓ (δ k)
        (epochIterate ℓ (δ k) (η k) lam (τ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
        (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) -
      ∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
        ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d)))))
      ∂outerEpochKernel hT ℓ hℓ δ η lam τ k st := by rfl

/-- Evaluation of `epochBiasDelta` on an explicit pair `(θ, z₀)`. -/
@[simp]
theorem epochBiasDelta_mk {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k m : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    epochBiasDelta hT ℓ hℓ D δ η lam τ k m (θ, z₀) = ∫ p, (onePointGradEst ℓ (δ k)
        (epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
        (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) -
      ∫ z, onePointGradEst ℓ (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) z
        ∂(D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d)))))
      ∂outerEpochKernel hT ℓ hℓ δ η lam τ k (θ, z₀) := by rfl

private lemma continuous_gradient_smoothedPerfRisk
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z} {δ : ℝ}
    (hcont : Continuous (perfRisk ℓ D)) (hδ : 0 < δ) :
    Continuous (gradient (smoothedPerfRisk ℓ D δ)) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    ((contDiff_smoothedPerfRisk hcont hδ).continuous_fderiv one_ne_zero)

private lemma continuous_stationaryGradEst
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z} (δ : ℝ)
    (hcont : Continuous (perfRisk ℓ D)) (h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ')) :
    Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∫ z, onePointGradEst ℓ δ q.1 q.2 z ∂(D (q.1 + δ • q.2)) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ z, onePointGradEst ℓ δ q.1 q.2 z ∂(D (q.1 + δ • q.2))) =
      fun q ↦ ((d : ℝ) / δ) • (perfRisk ℓ D (q.1 + δ • q.2) • q.2) :=
    funext fun ⟨θ, u⟩ ↦ integral_onePointGradEst_eq δ θ u (h_loss_int (θ + δ • u))
  rw [heq]; fun_prop

private lemma integral_inner_stationaryGradEst_sub_gradient_smoothedPerfRisk_eq_zero
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L : ℝ}
    (hLip : IsSmoothPerfRisk ℓ D L) (h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ'))
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k : ℕ} (hδ : 0 < δ k)
    (h_int : Integrable (fun ω ↦ ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
        (∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
            (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
            ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))) -
          gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)⟫)
      (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ)) :
    ∫ ω, ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
        (∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
            (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
            ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))) -
          gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)⟫
      ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ = 0 := by
  have := nontrivial_euclideanSpace_of_neZero d
  let f : (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → ℝ := fun st p ↦
    ⟪gradient (perfRisk ℓ D) st.1,
      (∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
          ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))) -
        gradient (smoothedPerfRisk ℓ D (δ k)) st.1⟫
  have hf_meas : Measurable (Function.uncurry f) := by
    let Q := (EuclideanSpace ℝ (Fin d) × Z) × OuterX d Z (k + 1)
    have hgrad_meas : Measurable fun q : Q ↦ gradient (perfRisk ℓ D) q.1.1 :=
      hLip.lipschitzWith_gradient.continuous.measurable.comp (measurable_fst.comp measurable_fst)
    have hstat_meas : Measurable fun q : Q ↦
        ∫ z, onePointGradEst ℓ (δ k) q.1.1 (q.2.1 : EuclideanSpace ℝ (Fin d)) z
          ∂(D (q.1.1 + δ k • (q.2.1 : EuclideanSpace ℝ (Fin d)))) :=
      (continuous_stationaryGradEst (δ k) hLip.continuous h_loss_int).measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
    have hsm_meas : Measurable fun q : Q ↦ gradient (smoothedPerfRisk ℓ D (δ k)) q.1.1 :=
      (continuous_gradient_smoothedPerfRisk hLip.continuous hδ).measurable.comp
        (measurable_fst.comp measurable_fst)
    exact (continuous_inner (𝕜 := ℝ)).measurable.comp
      (hgrad_meas.prodMk (hstat_meas.sub hsm_meas))
  change ∫ ω, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1))
    ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ = 0
  rw [disintegrate_outerEpoch_vector_of_integrable μ₀ hT ℓ hℓ δ η lam τ k
    hf_meas.stronglyMeasurable h_int]
  have hinner_zero (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
      ∫ p, f (θ, z₀) p ∂outerEpochKernel hT ℓ hℓ δ η lam τ k (θ, z₀) = 0 := by
    let ψ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) := fun u ↦
      (∫ z, onePointGradEst ℓ (δ k) θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ k • (u : EuclideanSpace ℝ (Fin d))))) -
        gradient (smoothedPerfRisk ℓ D (δ k)) θ
    have hψ_cont : Continuous ψ :=
      ((continuous_stationaryGradEst (δ k) hLip.continuous h_loss_int).comp
        (continuous_const.prodMk continuous_subtype_val)).sub continuous_const
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
    have hψ_int : Integrable ψ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      Integrable.of_bound hψ_cont.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun u ↦ hB u (Set.mem_univ u))
    let Lθ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (perfRisk ℓ D) θ)
    have hf_int_epoch : Integrable (fun p : OuterX d Z (k + 1) ↦ f (θ, z₀) p)
        (outerEpochKernel hT ℓ hℓ δ η lam τ k (θ, z₀)) := by
      have hmeas_p : Measurable fun p : OuterX d Z (k + 1) ↦ Lθ (ψ p.1) :=
        (Lθ.continuous.comp hψ_cont).measurable.comp measurable_fst
      refine Integrable.of_bound hmeas_p.aestronglyMeasurable (‖Lθ‖ * max B 0)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      change ‖Lθ (ψ p.1)‖ ≤ ‖Lθ‖ * max B 0
      exact (Lθ.le_opNorm (ψ p.1)).trans (mul_le_mul_of_nonneg_left
        ((hB p.1 (Set.mem_univ p.1)).trans (le_max_left B 0)) (norm_nonneg Lθ))
    rw [integral_outerEpochKernel hT ℓ hℓ δ η lam τ k θ z₀ hf_int_epoch]
    have hconst_z (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ∫ _zSeq, f (θ, z₀) (u, _zSeq)
          ∂innerTrajKernel hT ℓ hℓ (δ k) (η k) lam (τ k) (θ, u, z₀) = Lθ (ψ u) := by
      change ∫ _zSeq, Lθ (ψ u) ∂innerTrajKernel hT ℓ hℓ (δ k) (η k) lam (τ k) (θ, u, z₀) = Lθ (ψ u)
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hconst_z]; rw [Lθ.integral_comp_comm hψ_int]
    have hstat_u_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ z, onePointGradEst ℓ (δ k) θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ k • (u : EuclideanSpace ℝ (Fin d)))))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
      refine Integrable.of_bound
        (((continuous_stationaryGradEst (δ k) hLip.continuous h_loss_int).comp
          (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable)
        (B + ‖gradient (smoothedPerfRisk ℓ D (δ k)) θ‖) (Filter.Eventually.of_forall fun u ↦ ?_)
      have h1 := hB u (Set.mem_univ u)
      have h2 := norm_sub_norm_le (∫ z, onePointGradEst ℓ (δ k) θ (u : EuclideanSpace ℝ (Fin d)) z
        ∂(D (θ + δ k • (u : EuclideanSpace ℝ (Fin d))))) (gradient (smoothedPerfRisk ℓ D (δ k)) θ)
      linarith
    have hψ_zero : ∫ u, ψ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
      dsimp only [ψ]
      rw [integral_sub hstat_u_int (integrable_const _),
        expected_onePointGradEst_eq_gradient_smoothedPerfRisk hδ hLip.continuous h_loss_int θ,
        integral_const, probReal_univ, one_smul, sub_self]
    rw [hψ_zero, map_zero]
  simp_rw [hinner_zero, integral_zero]

/-- **Four-term gradient-norm decomposition (integrable form)**: under `IsSmoothPerfRisk ℓ D L`
and Bochner integrability of the epoch quantities over `P = dfoTrajectoryMeasureOfLaw ...`,
`gradNormSqSum P ℓ D δ η lam τ t ≤ termI1 + termI2 + termI3 + termI4`. -/
theorem gradNormSqSum_le_sum_four_terms_of_integrable
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L : ℝ}
    (hLip : IsSmoothPerfRisk ℓ D L) (h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ'))
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {t : ℕ}
    (hη : ∀ k ≤ t, 0 < η k) (hδ : ∀ k ≤ t, 0 < δ k) (hlam : lam < 1)
    (h_risk_int : ∀ k ≤ t + 1, Integrable (fun ω ↦ perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω))
      (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ))
    (h_grad_sq_int : ∀ k ≤ t,
      Integrable (fun ω ↦ ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2)
        (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ))
    (h_sum_sq_int : ∀ k ≤ t, Integrable (fun ω ↦ ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2)
      (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ))
    (h_stat_int : ∀ k ≤ t, Integrable (fun ω ↦
        ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
          ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
            (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
            ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))⟫)
      (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ)) :
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hℓ δ η lam τ
    gradNormSqSum P ℓ D δ η lam τ t ≤
      termI1 P ℓ D δ η lam τ t + termI2 P ℓ D δ η lam τ t +
        termI3 P ℓ D δ η lam τ t + termI4 P ℓ L δ η lam τ t := by
  intro P; have h1m : 0 < 1 - lam := sub_pos.mpr hlam
  rw [gradNormSqSum_def, termI1_def, termI2_def, termI3_def, termI4_def, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hηk : 0 < η k := hη k hkt; have hδk : 0 < δ k := hδ k hkt
  let gk := fun ω : Π n, OuterX d Z n ↦ gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)
  let Sk := fun ω : Π n, OuterX d Z n ↦ dfoEpochSum ℓ δ η lam τ k ω
  let μk := fun ω : Π n, OuterX d Z n ↦ ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
    (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
    ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))
  let gtk := fun ω : Π n, OuterX d Z n ↦
    gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)
  let Wk : ℝ := ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m)
  have hgk_meas : Measurable gk :=
    hLip.lipschitzWith_gradient.continuous.measurable.comp (dfoTheta_measurable hℓ δ η lam τ k)
  have hSk_meas : Measurable Sk := dfoEpochSum_measurable hℓ δ η lam τ k
  have hgtk_meas : Measurable gtk :=
    (continuous_gradient_smoothedPerfRisk hLip.continuous hδk).measurable.comp
      (dfoTheta_measurable hℓ δ η lam τ k)
  have hnorm_gk_int : Integrable (fun ω ↦ ‖gk ω‖) P := by
    refine Integrable.mono'
      (((integrable_const (1 : ℝ)).fun_add (h_grad_sq_int k hkt)).div_const 2)
      hgk_meas.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; have := sq_nonneg (‖gk ω‖ - 1); linarith
  have hinner_gS_int : Integrable (fun ω ↦ ⟪gk ω, Sk ω⟫) P := by
    have hm : Measurable fun ω ↦ ⟪gk ω, Sk ω⟫ :=
      Continuous.measurable2 continuous_inner hgk_meas hSk_meas
    refine Integrable.mono' (((h_grad_sq_int k hkt).fun_add (h_sum_sq_int k hkt)).div_const 2)
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; have := abs_real_inner_le_norm (gk ω) (Sk ω)
    have := sq_nonneg (‖gk ω‖ - ‖Sk ω‖); linarith
  have hinner_ggt_int : Integrable (fun ω ↦ ⟪gk ω, gtk ω⟫) P := by
    have hm : Measurable fun ω ↦ ⟪gk ω, gtk ω⟫ :=
      Continuous.measurable2 continuous_inner hgk_meas hgtk_meas
    refine Integrable.mono'
      ((h_grad_sq_int k hkt).fun_add (hnorm_gk_int.const_mul (δ k * L)))
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hbias := norm_gradient_smoothedPerfRisk_sub_gradient_le hLip hδk (dfoTheta ℓ δ η lam τ k ω)
    have hgtk_le : ‖gtk ω‖ ≤ ‖gk ω‖ + δ k * L := by
      have htri := norm_add_le (gk ω) (gtk ω - gk ω); rw [add_sub_cancel] at htri; linarith
    calc
      |⟪gk ω, gtk ω⟫| ≤ ‖gk ω‖ * ‖gtk ω‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖gk ω‖ * (‖gk ω‖ + δ k * L) := mul_le_mul_of_nonneg_left hgtk_le (norm_nonneg _)
      _ = ‖gk ω‖ ^ 2 + δ k * L * ‖gk ω‖ := by ring
  have hI2_fun_eq : (fun ω ↦ ⟪gk ω, (1 - lam) • ∑ m ∈ Finset.Icc 1 (τ k),
        lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω - μk ω)⟫) =
      fun ω ↦ (1 - lam) * ⟪gk ω, Sk ω⟫ - ((1 - lam) * Wk) * ⟪gk ω, μk ω⟫ := by
    funext ω
    have hsum_sub : (∑ m ∈ Finset.Icc 1 (τ k),
        lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω - μk ω)) = Sk ω - Wk • μk ω := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [← dfoEpochSum_eq_sum_dfoGradEst]
    rw [hsum_sub, smul_sub, inner_sub_right, real_inner_smul_right, smul_smul,
      real_inner_smul_right]
  have hI2_int : Integrable (fun ω ↦ ⟪gk ω, (1 - lam) • ∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω - μk ω)⟫) P := by
    rw [hI2_fun_eq]
    exact (hinner_gS_int.const_mul (1 - lam)).sub ((h_stat_int k hkt).const_mul ((1 - lam) * Wk))
  have hI3_fun_eq : (fun ω ↦
        ⟪gk ω, (1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • gtk ω) - gk ω⟫) =
      fun ω ↦ ((1 - lam) * Wk) * ⟪gk ω, gtk ω⟫ - ‖gk ω‖ ^ 2 := by
    funext ω; rw [← Finset.sum_smul, smul_smul, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hI3_int : Integrable (fun ω ↦
      ⟪gk ω, (1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • gtk ω) - gk ω⟫) P := by
    rw [hI3_fun_eq]
    exact (hinner_ggt_int.const_mul ((1 - lam) * Wk)).sub (h_grad_sq_int k hkt)
  have hmid_int : Integrable (fun ω ↦ ⟪gk ω, μk ω - gtk ω⟫) P := by
    have heq : (fun ω ↦ ⟪gk ω, μk ω - gtk ω⟫) = fun ω ↦ ⟪gk ω, μk ω⟫ - ⟪gk ω, gtk ω⟫ :=
      funext fun ω ↦ inner_sub_right _ _ _
    rw [heq]; exact (h_stat_int k hkt).sub hinner_ggt_int
  have hmid_zero : ∫ ω, ⟪gk ω, μk ω - gtk ω⟫ ∂P = 0 :=
    integral_inner_stationaryGradEst_sub_gradient_smoothedPerfRisk_eq_zero μ₀ hT hℓ hLip
      h_loss_int hδk hmid_int
  let rhsFun : (Π n, OuterX d Z n) → ℝ := fun ω ↦
    ((1 - lam) / η k) * (perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) -
        perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω)) +
      (-⟪gk ω, (1 - lam) • ∑ m ∈ Finset.Icc 1 (τ k),
          lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω - μk ω)⟫) +
      (-((1 - lam) * Wk) * ⟪gk ω, μk ω - gtk ω⟫) +
      (-⟪gk ω, (1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • gtk ω) - gk ω⟫) +
      ((L * (1 - lam) / 2) * η k) * ‖Sk ω‖ ^ 2
  have hpw (ω : Π n, OuterX d Z n) : ‖gk ω‖ ^ 2 ≤ rhsFun ω := by
    have hdesc := hLip.perfRisk_sub_le (dfoTheta ℓ δ η lam τ k ω) (dfoTheta ℓ δ η lam τ (k + 1) ω)
    have hdiff : dfoTheta ℓ δ η lam τ (k + 1) ω - dfoTheta ℓ δ η lam τ k ω = -(η k • Sk ω) := by
      rw [dfoTheta_succ]; abel
    have hinner_step : ⟪gk ω, -(η k • Sk ω)⟫ = -η k * ⟪gk ω, Sk ω⟫ := by
      rw [inner_neg_right, real_inner_smul_right]; ring
    have hnorm_step : ‖-(η k • Sk ω)‖ ^ 2 = (η k) ^ 2 * ‖Sk ω‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hηk.le, mul_pow]
    rw [hdiff, hinner_step, hnorm_step] at hdesc
    have hmul := mul_le_mul_of_nonneg_left hdesc (div_pos h1m hηk).le
    have hmul_simp : ((1 - lam) / η k) * (perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) - -η k * ⟪gk ω, Sk ω⟫) =
        -((1 - lam) / η k) * (perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω)) + (1 - lam) * ⟪gk ω, Sk ω⟫ := by
      field_simp [hηk.ne']; ring
    have hmul_rhs : ((1 - lam) / η k) * ((L / 2) * ((η k) ^ 2 * ‖Sk ω‖ ^ 2)) =
        ((L * (1 - lam) / 2) * η k) * ‖Sk ω‖ ^ 2 := by field_simp [hηk.ne']
    rw [hmul_simp, hmul_rhs] at hmul
    have hrhs_alg : rhsFun ω = ((1 - lam) / η k) * (perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω)) +
        (‖gk ω‖ ^ 2 - (1 - lam) * ⟪gk ω, Sk ω⟫) + ((L * (1 - lam) / 2) * η k) * ‖Sk ω‖ ^ 2 := by
      dsimp only [rhsFun]; rw [congrFun hI2_fun_eq ω, congrFun hI3_fun_eq ω, inner_sub_right]; ring
    linarith
  have hrk : Integrable (fun ω ↦ perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)) P :=
    h_risk_int k (hkt.trans (Nat.le_succ t))
  have hrk1 : Integrable (fun ω ↦ perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω)) P :=
    h_risk_int (k + 1) (Nat.succ_le_succ hkt)
  have ht1 : Integrable (fun ω ↦ ((1 - lam) / η k) *
      (perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) -
        perfRisk ℓ D (dfoTheta ℓ δ η lam τ (k + 1) ω))) P :=
    (hrk.sub hrk1).const_mul ((1 - lam) / η k)
  have ht2 : Integrable (fun ω ↦ -⟪gk ω, (1 - lam) • ∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω - μk ω)⟫) P := hI2_int.neg
  have ht3 : Integrable (fun ω ↦ (-((1 - lam) * Wk)) * ⟪gk ω, μk ω - gtk ω⟫) P :=
    hmid_int.const_mul (-((1 - lam) * Wk))
  have ht4 : Integrable (fun ω ↦ -⟪gk ω,
      (1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • gtk ω) - gk ω⟫) P := hI3_int.neg
  have ht5 : Integrable (fun ω ↦ ((L * (1 - lam) / 2) * η k) * ‖Sk ω‖ ^ 2) P :=
    (h_sum_sq_int k hkt).const_mul ((L * (1 - lam) / 2) * η k)
  have hrhs_int : Integrable rhsFun P :=
    (((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5
  refine (integral_mono (h_grad_sq_int k hkt) hrhs_int hpw).trans_eq ?_
  dsimp only [rhsFun]
  rw [integral_add (((ht1.fun_add ht2).fun_add ht3).fun_add ht4) ht5,
    integral_add ((ht1.fun_add ht2).fun_add ht3) ht4,
    integral_add (ht1.fun_add ht2) ht3,
    integral_add ht1 ht2,
    integral_const_mul, integral_sub hrk hrk1,
    integral_neg, integral_const_mul, hmid_zero, mul_zero, add_zero,
    integral_neg, integral_const_mul, mul_assoc]

/-- **Four-term gradient-norm decomposition**: under `IsSmoothPerfRisk ℓ D L`,
`HasBoundedLoss ℓ G`, `HasSmoothKernel T L₂`, `0 < η k`, `0 < δ k` (`k ≤ t`), and `lam < 1`,
`gradNormSqSum P ℓ D δ η lam τ t ≤ termI1 + termI2 + termI3 + termI4` for
`P = dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ`. -/
theorem gradNormSqSum_le_sum_four_terms
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {t : ℕ}
    (hη : ∀ k ≤ t, 0 < η k) (hδ : ∀ k ≤ t, 0 < δ k) (hlam : lam < 1) :
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    gradNormSqSum P ℓ D δ η lam τ t ≤
      termI1 P ℓ D δ η lam τ t + termI2 P ℓ D δ η lam τ t +
        termI3 P ℓ D δ η lam τ t + termI4 P ℓ L δ η lam τ t := by
  refine gradNormSqSum_le_sum_four_terms_of_integrable μ₀ hT hG.measurable_uncurry hLip
    (fun θ' ↦ hG.integrable θ' (D θ')) hη hδ hlam ?_ ?_ ?_ ?_
  · intro k _
    have hm := hLip.continuous.measurable.comp
      (dfoTheta_measurable (Z := Z) hG.measurable_uncurry δ η lam τ k)
    refine Integrable.of_bound hm.aestronglyMeasurable G (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using hG.abs_perfRisk_le D (dfoTheta ℓ δ η lam τ k ω)
  · intro k _
    have hm := ((hLip.lipschitzWith_gradient.continuous.measurable.comp
      (dfoTheta_measurable (Z := Z) hG.measurable_uncurry δ η lam τ k)).norm).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * Real.sqrt (L * G)) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_perfRisk_le hLip hG (dfoTheta ℓ δ η lam τ k ω)) 2
  · intro k hk
    have hδk : 0 < δ k := hδ k hk
    have hm := (dfoEpochSum_measurable (Z := Z) hG.measurable_uncurry δ η lam τ k).norm.pow_const 2
    let Ck : ℝ := ∑ m ∈ Finset.Icc 1 (τ k), |lam| ^ (τ k - m) * ((d : ℝ) * G / δ k)
    refine Integrable.of_bound hm.aestronglyMeasurable (Ck ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [dfoEpochSum_eq_sum_dfoGradEst]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (norm_dfoGradEst_le hG hδk m ω) (pow_nonneg (abs_nonneg lam) _)
  · intro k hk
    have hδk : 0 < δ k := hδ k hk
    have hgk_meas : Measurable fun ω ↦ gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω) :=
      hLip.lipschitzWith_gradient.continuous.measurable.comp
        (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
    have hstat_meas : Measurable fun ω ↦
        ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
          (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
          ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d)))) :=
      (continuous_stationaryGradEst (δ k) hLip.continuous
        (fun θ' ↦ hG.integrable θ' (D θ'))).measurable.comp
        ((dfoTheta_measurable hG.measurable_uncurry δ η lam τ k).prodMk
          (measurable_subtype_coe.comp (dfoDir_measurable k)))
    have hm : Measurable fun ω ↦
        ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
          ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
            (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
            ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))⟫ :=
      Continuous.measurable2 continuous_inner hgk_meas hstat_meas
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((2 * Real.sqrt (L * G)) * ((d : ℝ) * G / δ k)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hstat_norm :
        ‖∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
            (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
            ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))‖ ≤
          (d : ℝ) * G / δ k :=
      (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ k))
        (Filter.Eventually.of_forall fun _ ↦ norm_onePointGradEst_sphere_le hδk
          (hG.abs_le _ _))).trans_eq (by simp)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_gradient_perfRisk_le hLip hG _) hstat_norm (norm_nonneg _) (by positivity))

private lemma measurable_epochBiasIntegrand
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} (hcont : Continuous (perfRisk ℓ D))
    (h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ')) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k m : ℕ) :
    Measurable
      (Function.uncurry fun (st : EuclideanSpace ℝ (Fin d) × Z) (p : OuterX d Z (k + 1)) ↦
        onePointGradEst ℓ (δ k)
            (epochIterate ℓ (δ k) (η k) lam (τ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) p.2
              (m - 1))
            (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) -
          ∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
            ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))) := by
  let Q := (EuclideanSpace ℝ (Fin d) × Z) × OuterX d Z (k + 1)
  have hθ : Measurable fun q : Q ↦ q.1.1 := measurable_fst.comp measurable_fst
  have hu : Measurable fun q : Q ↦ (q.2.1 : EuclideanSpace ℝ (Fin d)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hzSeq : Measurable fun q : Q ↦ q.2.2 := measurable_snd.comp measurable_snd
  have hit : Measurable fun q : Q ↦
      epochIterate ℓ (δ k) (η k) lam (τ k) q.1.1 (q.2.1 : EuclideanSpace ℝ (Fin d)) q.2.2
        (m - 1) :=
    (measurable_epochIterate hℓ (δ k) (η k) lam (τ k) (m - 1)).comp (hθ.prodMk (hu.prodMk hzSeq))
  have h1 : Measurable fun q : Q ↦ onePointGradEst ℓ (δ k)
      (epochIterate ℓ (δ k) (η k) lam (τ k) q.1.1 (q.2.1 : EuclideanSpace ℝ (Fin d)) q.2.2 (m - 1))
      (q.2.1 : EuclideanSpace ℝ (Fin d)) (q.2.2 m) :=
    (measurable_onePointGradEst hℓ (δ k)).comp
      (hit.prodMk (hu.prodMk ((measurable_pi_apply m).comp hzSeq)))
  have h2 : Measurable fun q : Q ↦
      ∫ z, onePointGradEst ℓ (δ k) q.1.1 (q.2.1 : EuclideanSpace ℝ (Fin d)) z
        ∂(D (q.1.1 + δ k • (q.2.1 : EuclideanSpace ℝ (Fin d)))) :=
    (continuous_stationaryGradEst (δ k) hcont h_loss_int).measurable.comp (hθ.prodMk hu)
  exact h1.sub h2

private lemma norm_epochBiasIntegrand_le
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G : ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    [∀ θ, IsProbabilityMeasure (D θ)] (hG : HasBoundedLoss ℓ G) {δ η : ℕ → ℝ} {lam : ℝ}
    {τ : ℕ → ℕ} {k : ℕ} (hδ : 0 < δ k) (m : ℕ)
    (st : EuclideanSpace ℝ (Fin d) × Z) (p : OuterX d Z (k + 1)) :
    ‖onePointGradEst ℓ (δ k)
        (epochIterate ℓ (δ k) (η k) lam (τ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
        (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) -
      ∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
        ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))‖ ≤ 2 * ((d : ℝ) * G / δ k) := by
  have h1 := norm_onePointGradEst_sphere_le (ℓ := ℓ) (θ := epochIterate ℓ (δ k) (η k) lam (τ k)
    st.1 (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1)) (u := p.1) (z := p.2 m) hδ (hG.abs_le _ _)
  have h2 : ‖∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
      ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))‖ ≤ (d : ℝ) * G / δ k :=
    (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ k))
      (Filter.Eventually.of_forall fun _ ↦ norm_onePointGradEst_sphere_le hδ
        (hG.abs_le _ _))).trans_eq (by simp)
  exact (norm_sub_le _ _).trans (by linarith)

/-- Joint measurability of `epochBiasDelta ... k m` on `EuclideanSpace ℝ (Fin d) × Z` when
`perfRisk ℓ D` is continuous and `ℓ θ'` is `(D θ')`-integrable. -/
theorem measurable_epochBiasDelta [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (hcont : Continuous (perfRisk ℓ D)) (h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ'))
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (k m : ℕ) :
    Measurable (epochBiasDelta hT ℓ hℓ D δ η lam τ k m) :=
  (measurable_epochBiasIntegrand hℓ hcont h_loss_int δ η lam τ k m).stronglyMeasurable
    |>.integral_kernel_prod_right.measurable

/-- Uniform norm bound `‖epochBiasDelta ... k m st‖ ≤ 2 * (d * G / δ k)` under `HasBoundedLoss`. -/
theorem norm_epochBiasDelta_le [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G : ℝ}
    (hG : HasBoundedLoss ℓ G) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    [∀ θ, IsProbabilityMeasure (D θ)] {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k : ℕ} (hδ : 0 < δ k)
    (m : ℕ) (st : EuclideanSpace ℝ (Fin d) × Z) :
    ‖epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m st‖ ≤ 2 * ((d : ℝ) * G / δ k) := by
  rw [epochBiasDelta_def]
  exact (norm_integral_le_of_norm_le (integrable_const (2 * ((d : ℝ) * G / δ k)))
    (Filter.Eventually.of_forall fun p ↦ norm_epochBiasIntegrand_le hG hδ m st p)).trans_eq
    (by simp)

/-- Conditioning the inner product of any bounded measurable vector field `V (dfoTheta ... k ω)`
against the epoch gradient-estimator deviation replaces each deviation by `epochBiasDelta`. -/
theorem integral_inner_sum_dfoGradEst_sub_eq_epochBiasDelta
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G : ℝ}
    (hG : HasBoundedLoss ℓ G) {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    [∀ θ, IsProbabilityMeasure (D θ)] (hcont : Continuous (perfRisk ℓ D))
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) {k : ℕ} (hδ : 0 < δ k)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV_meas : Measurable V) (hV_bdd : ∃ C : ℝ, ∀ θ, ‖V θ‖ ≤ C) :
    ∫ ω,
        ⟪V (dfoTheta ℓ δ η lam τ k ω),
          ∑ m ∈ Finset.Icc 1 (τ k),
            lam ^ (τ k - m) •
              (dfoGradEst ℓ δ η lam τ k m ω -
                ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
                  (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
                  ∂(D (dfoTheta ℓ δ η lam τ k ω +
                    δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d)))))⟫
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ =
      ∫ ω,
        ⟪V (dfoTheta ℓ δ η lam τ k ω),
          ∑ m ∈ Finset.Icc 1 (τ k),
            lam ^ (τ k - m) •
              epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
                (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω)⟫
        ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ := by
  obtain ⟨CV, hCV⟩ := hV_bdd
  have hCV0 : 0 ≤ CV := (norm_nonneg (V 0)).trans (hCV 0)
  let h : ℕ → (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → EuclideanSpace ℝ (Fin d) :=
    fun m st p ↦
      onePointGradEst ℓ (δ k)
          (epochIterate ℓ (δ k) (η k) lam (τ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
          (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) -
        ∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
          ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))
  let f : (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → ℝ :=
    fun st p ↦ ⟪V st.1, ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • h m st p⟫
  have hf_meas : Measurable (Function.uncurry f) := by
    let Q := (EuclideanSpace ℝ (Fin d) × Z) × OuterX d Z (k + 1)
    have hV_comp : Measurable fun q : Q ↦ V q.1.1 :=
      hV_meas.comp (measurable_fst.comp measurable_fst)
    have hsum_meas : Measurable fun q : Q ↦
        ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • h m q.1 q.2 := by
      refine Finset.measurable_fun_sum _ fun m _ ↦ ?_
      have hm : Measurable fun q : Q ↦ h m q.1 q.2 :=
        measurable_epochBiasIntegrand hG.measurable_uncurry hcont
          (fun θ' ↦ hG.integrable θ' (D θ')) δ η lam τ k m
      fun_prop
    exact (continuous_inner (𝕜 := ℝ)).measurable.comp (hV_comp.prodMk hsum_meas)
  let Bsum : ℝ := ∑ m ∈ Finset.Icc 1 (τ k), |lam| ^ (τ k - m) * (2 * ((d : ℝ) * G / δ k))
  have hf_bdd : ∃ C : ℝ, ∀ st p, |f st p| ≤ C := by
    refine ⟨CV * Bsum, fun st p ↦ ?_⟩
    have hsum_le : ‖∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • h m st p‖ ≤ Bsum := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_mul_of_nonneg_left (norm_epochBiasIntegrand_le hG hδ m st p)
        (pow_nonneg (abs_nonneg lam) _)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hCV st.1) hsum_le (norm_nonneg _) hCV0)
  have hdis := disintegrate_outerEpoch μ₀ hT ℓ hG.measurable_uncurry δ η lam τ k hf_meas hf_bdd
  have hLHS :
      (fun ω ↦ ⟪V (dfoTheta ℓ δ η lam τ k ω), ∑ m ∈ Finset.Icc 1 (τ k),
          lam ^ (τ k - m) • (dfoGradEst ℓ δ η lam τ k m ω -
            ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
              (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
              ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d)))))⟫) =
        fun ω ↦ f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1)) := rfl
  rw [hLHS, hdis]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  set st := (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω)
  set μst := outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k st
  have hh_smul (m : ℕ) : Integrable (fun p ↦ lam ^ (τ k - m) • h m st p) μst := by
    have hm_st : Measurable fun p : OuterX d Z (k + 1) ↦ h m st p :=
      (measurable_epochBiasIntegrand hG.measurable_uncurry hcont
        (fun θ' ↦ hG.integrable θ' (D θ')) δ η lam τ k m).comp
        (measurable_const.prodMk measurable_id)
    exact (Integrable.of_bound hm_st.aestronglyMeasurable (2 * ((d : ℝ) * G / δ k))
      (Filter.Eventually.of_forall fun p ↦ norm_epochBiasIntegrand_le hG hδ m st p)).smul
      (lam ^ (τ k - m))
  have hsum_int : Integrable (fun p ↦ ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • h m st p) μst :=
    integrable_finsetSum _ fun m _ ↦ hh_smul m
  let LV : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := toDual ℝ (EuclideanSpace ℝ (Fin d)) (V st.1)
  change ∫ p, LV (∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) • h m st p) ∂μst =
    LV (∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m st)
  rw [LV.integral_comp_comm hsum_int, integral_finsetSum _ (fun m _ ↦ hh_smul m)]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_smul]; rfl

/-- Reformulation of `termI2` in terms of the conditional bias vectors `epochBiasDelta`. -/
theorem termI2_eq_neg_sum_inner_epochBiasDelta
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {t : ℕ} (hδ : ∀ k ≤ t, 0 < δ k) :
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    termI2 P ℓ D δ η lam τ t =
      -∑ k ∈ Finset.range (t + 1),
        ∫ ω,
          ⟪gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω),
            (1 - lam) • ∑ m ∈ Finset.Icc 1 (τ k),
              lam ^ (τ k - m) •
                epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
                  (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω)⟫ ∂P := by
  intro P
  rw [termI2_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp_rw [real_inner_smul_right, integral_const_mul]
  congr 1
  exact integral_inner_sum_dfoGradEst_sub_eq_epochBiasDelta μ₀ hT hG hLip.continuous δ η lam τ
    (hδ k hkt) hLip.lipschitzWith_gradient.continuous.measurable
    ⟨2 * Real.sqrt (L * G), norm_gradient_perfRisk_le hLip hG⟩

/-- Cauchy–Schwarz upper bound on `termI2` in terms of `‖∇𝓛(θ_k)‖` and the weighted sum of
`epochBiasDelta` for `lam ≤ 1`. -/
theorem termI2_le_sum_norm_epochBiasDelta
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {t : ℕ} (hδ : ∀ k ≤ t, 0 < δ k) (hlam : lam ≤ 1) :
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    termI2 P ℓ D δ η lam τ t ≤
      (1 - lam) * ∑ k ∈ Finset.range (t + 1),
        ∫ ω,
          ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ *
            ‖∑ m ∈ Finset.Icc 1 (τ k),
              lam ^ (τ k - m) •
                epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
                  (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω)‖ ∂P := by
  intro P
  have h1m : 0 ≤ 1 - lam := sub_nonneg.mpr hlam
  rw [termI2_eq_neg_sum_inner_epochBiasDelta μ₀ hT hLip hG hδ, ← Finset.sum_neg_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hδk : 0 < δ k := hδ k hkt
  let gk := fun ω : Π n, OuterX d Z n ↦ gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)
  let Bk := fun ω : Π n, OuterX d Z n ↦ ∑ m ∈ Finset.Icc 1 (τ k),
    lam ^ (τ k - m) • epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
      (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω)
  have hgk_meas : Measurable gk :=
    hLip.lipschitzWith_gradient.continuous.measurable.comp
      (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
  have hBk_meas : Measurable Bk := by
    refine Finset.measurable_fun_sum _ fun m _ ↦ ?_
    have hm : Measurable fun ω : Π n, OuterX d Z n ↦
        epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
          (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) :=
      (measurable_epochBiasDelta hT ℓ hG.measurable_uncurry D hLip.continuous
        (fun θ' ↦ hG.integrable θ' (D θ')) δ η lam τ k m).comp
        ((dfoTheta_measurable hG.measurable_uncurry δ η lam τ k).prodMk
          (dfoState_measurable hG.measurable_uncurry δ η lam τ k))
    fun_prop
  let CB : ℝ := ∑ m ∈ Finset.Icc 1 (τ k), |lam| ^ (τ k - m) * (2 * ((d : ℝ) * G / δ k))
  have hBk_le (ω : Π n, OuterX d Z n) : ‖Bk ω‖ ≤ CB := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (norm_epochBiasDelta_le hT hG D hδk m _)
      (pow_nonneg (abs_nonneg lam) _)
  have h_inner_int : Integrable (fun ω ↦ -⟪gk ω, Bk ω⟫) P := by
    have hm : Measurable fun ω ↦ -⟪gk ω, Bk ω⟫ :=
      (Continuous.measurable2 continuous_inner hgk_meas hBk_meas).neg
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * Real.sqrt (L * G)) * CB)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_gradient_perfRisk_le hLip hG _) (hBk_le ω) (norm_nonneg _) (by positivity))
  have h_prod_int : Integrable (fun ω ↦ ‖gk ω‖ * ‖Bk ω‖) P := by
    have hm : Measurable fun ω ↦ ‖gk ω‖ * ‖Bk ω‖ := hgk_meas.norm.mul hBk_meas.norm
    refine Integrable.of_bound hm.aestronglyMeasurable ((2 * Real.sqrt (L * G)) * CB)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (norm_gradient_perfRisk_le hLip hG _) (hBk_le ω) (norm_nonneg _)
      (by positivity)
  have hlhs : -(∫ ω, ⟪gk ω, (1 - lam) • Bk ω⟫ ∂P) = (1 - lam) * ∫ ω, -⟪gk ω, Bk ω⟫ ∂P := by
    simp_rw [real_inner_smul_right, integral_const_mul, integral_neg]; ring
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left (integral_mono h_inner_int h_prod_int fun ω ↦ ?_) h1m
  exact (le_abs_self _).trans ((abs_neg _).trans_le (abs_real_inner_le_norm _ _))

end Decomposition

end Papers.arxiv_2310_05792
