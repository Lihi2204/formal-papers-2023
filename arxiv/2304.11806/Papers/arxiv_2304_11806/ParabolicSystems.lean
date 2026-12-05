module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "Prohorov Metric-Based Nonparametric Estimation of the Distribution of Random
   Parameters in Abstract Parabolic Systems with Application to the Transdermal Transport of
   Alcohol", arXiv:2304.11806 (v1), https://arxiv.org/abs/2304.11806. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11806.ProhorovModel
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Abstract Parabolic Systems and Galerkin Approximation

Formalizes Section 5 (`\label{sec:5}`, lines 585–663) of Asserian, Luczak, and Rosen
(`arXiv:2304.11806v1`):
- Gelfand triple `V ↪ H ↪ V^*` via `ContinuousLinearMap.gelfandDual`, parameter-dependent
  bilinear form hypotheses **C1–C4** (`FormBoundedC1`, `FormCoerciveC2`, `FormLipschitzC3`,
  `GalerkinApproxC4`), and the induced operator `formOperatorA a q : V →L[ℝ] StrongDual ℝ V`.
- Shifted coercive form `a_λ(q; ψ₁, ψ₂) = a(q; ψ₁, ψ₂) + λ ⟪ι ψ₁, ι ψ₂⟫_H` (`λ ≥ max λ₀ 0`),
  uniform-in-`q` Lax–Milgram resolvent bound `‖R_λ(q)‖ ≤ μ₀⁻¹`, Lipschitz parameter dependence,
  Céa's lemma `‖u(q) - u^N(q)‖ ≤ (α_λ / μ₀) * ‖u(q) - v^N‖`, and uniform-in-`q` Galerkin
  resolvent convergence on compact `Q`.
- Finite-dimensional Galerkin operators `A^N(q)`, `B^N(q)`, `C^N(q)`, discrete-time zero-order
  hold operators `Â^N(q) = exp(τ A^N(q))` and `B̂^N(q) = ∫₀^τ exp(s A^N(q)) B^N(q) ds`,
  closed-form discrete-time convolution expansion, and continuity of `q ↦ y^N_{k,i}(q)`.
- Propositions 5.1–5.3 verifying assumptions **B1–B3** (`satisfies_B1`, `satisfies_B2`,
  `satisfies_B3`) on `(LevyProkhorov (ProbabilityMeasure Q), ρ)`.

## Main declarations

* `Papers.«arxiv-2304.11806».FormBoundedC1` / `FormCoerciveC2` / `FormLipschitzC3` /
  `GalerkinApproxC4`: Section 5 hypotheses **C1–C4**.
* `Papers.«arxiv-2304.11806».formOperatorA`: Induced operator `A(q) : V →L[ℝ] V^*`.
* `Papers.«arxiv-2304.11806».shiftedForm` / `stationaryResolvent` / `galerkinResolvent`:
  Coercive shifted form and Lax–Milgram stationary resolvents.
* `Papers.«arxiv-2304.11806».cea_lemma`: Céa's quasi-optimality bound for Galerkin resolvents.
* `Papers.«arxiv-2304.11806».tendstoUniformly_galerkinResolvent`: Uniform-in-`q` Galerkin
  resolvent convergence on compact `Q`.
* `Papers.«arxiv-2304.11806».galerkinOperatorA` / `galerkinOperatorB` / `galerkinOperatorC`:
  Finite-dimensional Galerkin semidiscrete operators.
* `Papers.«arxiv-2304.11806».discreteOpA` / `discreteOpB` / `galerkinDiscreteOutput`:
  Discrete-time zero-order hold operators and Galerkin outputs (`\label{eq.21}`–`\label{eq.22}`).
* `Papers.«arxiv-2304.11806».satisfies_B1` / `satisfies_B2` / `satisfies_B3`: Propositions 5.1–5.3.

## Source correspondence

* Section 5 (`\label{sec:5}`, lines 585–663) of `main.tex`
  (`arXiv:2304.11806v1`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators InnerProductSpace Interval

namespace Papers.arxiv_2304_11806

section GelfandForms

variable {Q V H : Type*}

/-- **Condition C1 (Boundedness)** (`main.tex:591-594`): uniform boundedness of the
parameter-dependent bilinear form `a(q; ·, ·)` on `V × V`. -/
def FormBoundedC1 [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (α₀ : ℝ) : Prop :=
  ∀ (q : Q) (ψ₁ ψ₂ : V), |a q ψ₁ ψ₂| ≤ α₀ * ‖ψ₁‖ * ‖ψ₂‖

/-- **Condition C2 (Coercivity)** (`main.tex:595-598`): Gårding-type coercivity of `a(q; ·, ·)`
with respect to the Gelfand triple embedding `ι : V →L[ℝ] H`. -/
def FormCoerciveC2 [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (lam₀ μ₀ : ℝ) : Prop :=
  0 < μ₀ ∧ ∀ (q : Q) (ψ : V), μ₀ * ‖ψ‖ ^ 2 ≤ a q ψ ψ + lam₀ * ‖ι ψ‖ ^ 2

/-- **Condition C3 (Continuity)** (`main.tex:599`): Lipschitz continuity of `q ↦ a(q; ·, ·)` in
the operator norm on `V × V`. -/
def FormLipschitzC3 [PseudoMetricSpace Q] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ (q₁ q₂ : Q) (ψ₁ ψ₂ : V),
    |a q₁ ψ₁ ψ₂ - a q₂ ψ₁ ψ₂| ≤ dist q₁ q₂ * ‖ψ₁‖ * ‖ψ₂‖

/-- **Condition C4 (Approximation)** (`main.tex:600`): every `x ∈ V` is approximated in `V`-norm
by elements `x^N ∈ V^N` as `N → ∞`. -/
def GalerkinApproxC4 [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (V_sub : ℕ → Submodule ℝ V) : Prop :=
  ∀ x : V, ∃ xN : ℕ → V, (∀ N, xN N ∈ V_sub N) ∧ Tendsto xN atTop (𝓝 x)

/-- Equivalent norm formulation of **C4**: `‖x - x^N‖ → 0` as `N → ∞`. -/
theorem galerkinApproxC4_iff_norm [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (V_sub : ℕ → Submodule ℝ V) :
    GalerkinApproxC4 V_sub ↔
      ∀ x : V, ∃ xN : ℕ → V, (∀ N, xN N ∈ V_sub N) ∧
        Tendsto (fun N ↦ ‖x - xN N‖) atTop (𝓝 0) := by
  refine forall_congr' fun x ↦ exists_congr fun xN ↦ and_congr_right fun _ ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [norm_sub_rev]

/-- Gelfand triple embedding properties (`main.tex:588`): when `ι : V →L[ℝ] H` is injective with
dense range, both `ι` and `ι.gelfandDual : H →L[ℝ] StrongDual ℝ V` are injective and satisfy
`⟨ι.gelfandDual h, ψ⟩_{V^*,V} = ⟪h, ι ψ⟫_H`. -/
theorem gelfandTriple_embeddings [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} (hinj : Function.Injective ι) (hdense : DenseRange ι) :
    Function.Injective ι ∧ Function.Injective ι.gelfandDual ∧
      ∀ (h : H) (ψ : V), ι.gelfandDual h ψ = ⟪h, ι ψ⟫_ℝ :=
  ⟨hinj, ι.gelfandDual_injective hdense, fun h ψ ↦ ι.gelfandDual_apply h ψ⟩

/-- The induced operator `A(q) : V →L[ℝ] V^*` defined by `⟨A(q) ψ₁, ψ₂⟩_{V^*,V} = -a(q; ψ₁, ψ₂)`
(`main.tex:611-614`). -/
@[expose] def formOperatorA [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (q : Q) : V →L[ℝ] StrongDual ℝ V :=
  -a q

@[simp]
theorem formOperatorA_apply [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (q : Q) (ψ₁ ψ₂ : V) :
    formOperatorA a q ψ₁ ψ₂ = -a q ψ₁ ψ₂ := rfl

/-- Uniform operator-norm bound `‖A(q)‖ ≤ max α₀ 0` under **C1**. -/
theorem norm_formOperatorA_le [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {α₀ : ℝ} (hC1 : FormBoundedC1 a α₀) (q : Q) :
    ‖formOperatorA a q‖ ≤ max α₀ 0 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun ψ₁ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ₂ ↦ ?_
  rw [formOperatorA_apply, Real.norm_eq_abs, abs_neg]
  exact (hC1 q ψ₁ ψ₂).trans (by gcongr; exact le_max_left _ _)

/-- Parameter Lipschitz bound `‖A(q₁) - A(q₂)‖ ≤ dist q₁ q₂` under **C3**. -/
theorem norm_formOperatorA_sub_le [PseudoMetricSpace Q]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} (hC3 : FormLipschitzC3 a) (q₁ q₂ : Q) :
    ‖formOperatorA a q₁ - formOperatorA a q₂‖ ≤ dist q₁ q₂ := by
  refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun ψ₁ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ₂ ↦ ?_
  simp only [sub_apply, formOperatorA_apply, Real.norm_eq_abs]
  have heq : -a q₁ ψ₁ ψ₂ - -a q₂ ψ₁ ψ₂ = -(a q₁ ψ₁ ψ₂ - a q₂ ψ₁ ψ₂) := by ring
  rw [heq, abs_neg]
  exact hC3 q₁ q₂ ψ₁ ψ₂

end GelfandForms

section LaxMilgramAndCea

variable {Q V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The shifted bilinear form `a_λ(q; ψ₁, ψ₂) = a(q; ψ₁, ψ₂) + λ ⟪ι ψ₁, ι ψ₂⟫_H`. -/
@[expose] def shiftedForm (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (lam : ℝ) (q : Q) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  a q + lam • (ι.gelfandDual.comp ι)

@[simp]
theorem shiftedForm_apply (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (lam : ℝ) (q : Q)
    (ψ₁ ψ₂ : V) :
    shiftedForm a ι lam q ψ₁ ψ₂ = a q ψ₁ ψ₂ + lam * ⟪ι ψ₁, ι ψ₂⟫_ℝ := by
  simp [shiftedForm]

/-- For `λ ≥ λ₀`, the shifted form `a_λ(q; ·, ·)` is uniformly coercive with constant `μ₀ > 0`
under **C2**. -/
theorem shiftedForm_isCoercive {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam₀ μ₀ lam : ℝ}
    (hC2 : FormCoerciveC2 a ι lam₀ μ₀) (hlam : lam₀ ≤ lam) (q : Q) :
    IsCoercive (shiftedForm a ι lam q) := by
  refine ⟨μ₀, hC2.1, fun ψ ↦ ?_⟩
  rw [shiftedForm_apply, real_inner_self_eq_norm_sq, sq]
  have h1 := hC2.2 q ψ
  have h2 : lam₀ * ‖ι ψ‖ ^ 2 ≤ lam * ‖ι ψ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
  linarith

/-- Uniform boundedness of the shifted form `a_λ(q; ·, ·)` under **C1** for `λ ≥ 0`. -/
theorem shiftedForm_bounded {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {α₀ lam : ℝ}
    (hC1 : FormBoundedC1 a α₀) (hlam : 0 ≤ lam) (q : Q) (ψ₁ ψ₂ : V) :
    |shiftedForm a ι lam q ψ₁ ψ₂| ≤ (max α₀ 0 + lam * ‖ι‖ ^ 2) * ‖ψ₁‖ * ‖ψ₂‖ := by
  rw [shiftedForm_apply]
  have h1 : |a q ψ₁ ψ₂| ≤ max α₀ 0 * ‖ψ₁‖ * ‖ψ₂‖ :=
    (hC1 q ψ₁ ψ₂).trans (by gcongr; exact le_max_left _ _)
  have h2 : |lam * ⟪ι ψ₁, ι ψ₂⟫_ℝ| ≤ lam * ‖ι‖ ^ 2 * ‖ψ₁‖ * ‖ψ₂‖ := by
    rw [abs_mul, abs_of_nonneg hlam]
    calc lam * |⟪ι ψ₁, ι ψ₂⟫_ℝ|
        ≤ lam * (‖ι ψ₁‖ * ‖ι ψ₂‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ lam * ((‖ι‖ * ‖ψ₁‖) * (‖ι‖ * ‖ψ₂‖)) := by
          gcongr
          · exact ι.le_opNorm ψ₁
          · exact ι.le_opNorm ψ₂
      _ = lam * ‖ι‖ ^ 2 * ‖ψ₁‖ * ‖ψ₂‖ := by ring
  calc |a q ψ₁ ψ₂ + lam * ⟪ι ψ₁, ι ψ₂⟫_ℝ|
      ≤ |a q ψ₁ ψ₂| + |lam * ⟪ι ψ₁, ι ψ₂⟫_ℝ| := abs_add_le _ _
    _ ≤ max α₀ 0 * ‖ψ₁‖ * ‖ψ₂‖ + lam * ‖ι‖ ^ 2 * ‖ψ₁‖ * ‖ψ₂‖ := add_le_add h1 h2
    _ = (max α₀ 0 + lam * ‖ι‖ ^ 2) * ‖ψ₁‖ * ‖ψ₂‖ := by ring

section CompleteResolvent

variable [CompleteSpace V]

/-- The stationary Lax–Milgram resolvent operator `R_λ(q) : V^* →L[ℝ] V` solving
`a_λ(q; R_λ(q) ℓ, v) = ℓ v` for all `v ∈ V`. -/
@[expose] def stationaryResolvent {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam : ℝ}
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q)) (q : Q) : StrongDual ℝ V →L[ℝ] V :=
  (hcoerc q).solutionOfFunctional

theorem stationaryResolvent_def {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam : ℝ}
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q)) (q : Q) :
    stationaryResolvent hcoerc q = (hcoerc q).solutionOfFunctional := rfl

@[simp]
theorem shiftedForm_stationaryResolvent {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam : ℝ}
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q)) (q : Q) (ℓ : StrongDual ℝ V) (v : V) :
    a q (stationaryResolvent hcoerc q ℓ) v +
      lam * ⟪ι (stationaryResolvent hcoerc q ℓ), ι v⟫_ℝ = ℓ v := by
  rw [← shiftedForm_apply]
  exact (hcoerc q).apply_solutionOfFunctional_eq ℓ v

/-- Variational identity `a_λ(q; R_λ(q) ℓ, v) = ℓ v` in terms of `shiftedForm`. -/
theorem shiftedForm_stationaryResolvent_eq {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam : ℝ}
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q)) (q : Q) (ℓ : StrongDual ℝ V) (v : V) :
    shiftedForm a ι lam q (stationaryResolvent hcoerc q ℓ) v = ℓ v :=
  (hcoerc q).apply_solutionOfFunctional_eq ℓ v

/-- Uniform-in-`q` operator norm bound `‖R_λ(q)‖ ≤ μ₀⁻¹` for the stationary resolvent. -/
theorem norm_stationaryResolvent_le {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H}
    {lam₀ μ₀ lam : ℝ} (hC2 : FormCoerciveC2 a ι lam₀ μ₀) (hlam : lam₀ ≤ lam)
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q)) (q : Q) :
    ‖stationaryResolvent hcoerc q‖ ≤ μ₀⁻¹ := by
  have hμ : 0 < μ₀ := hC2.1
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hμ.le) fun ℓ ↦ ?_
  set u := stationaryResolvent hcoerc q ℓ
  rcases eq_or_ne u 0 with hu0 | hu0
  · simp only [hu0, norm_zero]
    positivity
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have h1 : μ₀ * ‖u‖ ^ 2 ≤ shiftedForm a ι lam q u u := by
      rw [shiftedForm_apply, real_inner_self_eq_norm_sq]
      linarith [hC2.2 q u, mul_le_mul_of_nonneg_right hlam (sq_nonneg ‖ι u‖)]
    have h2 : shiftedForm a ι lam q u u = ℓ u :=
      shiftedForm_stationaryResolvent_eq hcoerc q ℓ u
    have h3 : ℓ u ≤ ‖ℓ‖ * ‖u‖ := le_trans (Real.le_norm_self _) (ℓ.le_opNorm u)
    have h4 : μ₀ * ‖u‖ * ‖u‖ ≤ ‖ℓ‖ * ‖u‖ := by
      calc μ₀ * ‖u‖ * ‖u‖ = μ₀ * ‖u‖ ^ 2 := by ring
        _ ≤ ℓ u := h2 ▸ h1
        _ ≤ ‖ℓ‖ * ‖u‖ := h3
    have h5 : μ₀ * ‖u‖ ≤ ‖ℓ‖ := le_of_mul_le_mul_right h4 hu_pos
    rw [le_inv_mul_iff₀ hμ]
    exact h5

/-- Lipschitz dependence of `q ↦ R_λ(q) ℓ` on `Q` under **C2** and **C3**. -/
theorem norm_stationaryResolvent_sub_le [PseudoMetricSpace Q]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam₀ μ₀ lam : ℝ}
    (hC2 : FormCoerciveC2 a ι lam₀ μ₀) (hC3 : FormLipschitzC3 a) (hlam : lam₀ ≤ lam)
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q))
    (q₁ q₂ : Q) (ℓ : StrongDual ℝ V) :
    ‖stationaryResolvent hcoerc q₁ ℓ - stationaryResolvent hcoerc q₂ ℓ‖ ≤
      μ₀⁻¹ ^ 2 * ‖ℓ‖ * dist q₁ q₂ := by
  have hμ : 0 < μ₀ := hC2.1
  set u₁ := stationaryResolvent hcoerc q₁ ℓ
  set u₂ := stationaryResolvent hcoerc q₂ ℓ
  set e := u₁ - u₂
  rcases eq_or_ne e 0 with he0 | he0
  · rw [he0, norm_zero]
    positivity
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he0
    have hcoerc_e : μ₀ * ‖e‖ ^ 2 ≤ shiftedForm a ι lam q₁ e e := by
      rw [shiftedForm_apply, real_inner_self_eq_norm_sq]
      linarith [hC2.2 q₁ e, mul_le_mul_of_nonneg_right hlam (sq_nonneg ‖ι e‖)]
    have hid : shiftedForm a ι lam q₁ e e = a q₂ u₂ e - a q₁ u₂ e := by
      have hsub : shiftedForm a ι lam q₁ e e =
          shiftedForm a ι lam q₁ u₁ e - shiftedForm a ι lam q₁ u₂ e := by
        have hlin : shiftedForm a ι lam q₁ (u₁ - u₂) =
            shiftedForm a ι lam q₁ u₁ - shiftedForm a ι lam q₁ u₂ := map_sub _ u₁ u₂
        change shiftedForm a ι lam q₁ (u₁ - u₂) e = _
        rw [hlin, sub_apply]
      have h1 : shiftedForm a ι lam q₁ u₁ e = ℓ e :=
        shiftedForm_stationaryResolvent_eq hcoerc q₁ ℓ e
      have h2 : shiftedForm a ι lam q₂ u₂ e = ℓ e :=
        shiftedForm_stationaryResolvent_eq hcoerc q₂ ℓ e
      rw [hsub, h1, ← h2]
      simp only [shiftedForm_apply]
      ring
    have hu₂_norm : ‖u₂‖ ≤ μ₀⁻¹ * ‖ℓ‖ := by
      have hres := norm_stationaryResolvent_le hC2 hlam hcoerc q₂
      exact (ContinuousLinearMap.le_opNorm _ ℓ).trans
        (mul_le_mul_of_nonneg_right hres (norm_nonneg _))
    have hbound : a q₂ u₂ e - a q₁ u₂ e ≤ dist q₁ q₂ * (μ₀⁻¹ * ‖ℓ‖) * ‖e‖ := by
      calc a q₂ u₂ e - a q₁ u₂ e
          ≤ |a q₂ u₂ e - a q₁ u₂ e| := le_abs_self _
        _ ≤ dist q₂ q₁ * ‖u₂‖ * ‖e‖ := hC3 q₂ q₁ u₂ e
        _ = dist q₁ q₂ * ‖u₂‖ * ‖e‖ := by rw [dist_comm]
        _ ≤ dist q₁ q₂ * (μ₀⁻¹ * ‖ℓ‖) * ‖e‖ := by gcongr
    have hmul : μ₀ * ‖e‖ * ‖e‖ ≤ dist q₁ q₂ * (μ₀⁻¹ * ‖ℓ‖) * ‖e‖ := by
      calc μ₀ * ‖e‖ * ‖e‖ = μ₀ * ‖e‖ ^ 2 := by ring
        _ ≤ shiftedForm a ι lam q₁ e e := hcoerc_e
        _ = a q₂ u₂ e - a q₁ u₂ e := hid
        _ ≤ dist q₁ q₂ * (μ₀⁻¹ * ‖ℓ‖) * ‖e‖ := hbound
    have hdiv : μ₀ * ‖e‖ ≤ dist q₁ q₂ * (μ₀⁻¹ * ‖ℓ‖) := le_of_mul_le_mul_right hmul he_pos
    calc ‖e‖ = μ₀⁻¹ * (μ₀ * ‖e‖) := by field_simp [hμ.ne']
      _ ≤ μ₀⁻¹ * (dist q₁ q₂ * (μ₀⁻¹ * ‖ℓ‖)) := by gcongr
      _ = μ₀⁻¹ ^ 2 * ‖ℓ‖ * dist q₁ q₂ := by ring

/-- Continuity of `q ↦ R_λ(q) (ℓ q)` when `q ↦ ℓ q` is continuous (`main.tex:615, 645`). -/
theorem continuous_stationaryResolvent_apply [PseudoMetricSpace Q]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam₀ μ₀ lam : ℝ}
    (hC2 : FormCoerciveC2 a ι lam₀ μ₀) (hC3 : FormLipschitzC3 a) (hlam : lam₀ ≤ lam)
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q))
    {ℓ : Q → StrongDual ℝ V} (hℓ : Continuous ℓ) :
    Continuous (fun q ↦ stationaryResolvent hcoerc q (ℓ q)) := by
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  have hμ : 0 < μ₀ := hC2.1
  set C₁ := μ₀⁻¹
  set C₂ := μ₀⁻¹ ^ 2 * ‖ℓ q₀‖ + 1
  have hC₁ : 0 < C₁ := inv_pos.2 hμ
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨δ₁, hδ₁, hℓ_cont⟩ := Metric.continuous_iff.mp hℓ q₀ (ε / (2 * C₁)) (by positivity)
  refine ⟨min δ₁ (ε / (2 * C₂)), lt_min hδ₁ (by positivity), fun q hq ↦ ?_⟩
  have hq₁ : dist q q₀ < δ₁ := hq.trans_le (min_le_left _ _)
  have hq₂ : dist q q₀ < ε / (2 * C₂) := hq.trans_le (min_le_right _ _)
  have hterm1 : ‖stationaryResolvent hcoerc q (ℓ q - ℓ q₀)‖ ≤ C₁ * dist (ℓ q) (ℓ q₀) := by
    rw [dist_eq_norm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_stationaryResolvent_le hC2 hlam hcoerc q) (norm_nonneg _))
  have hterm2 : ‖stationaryResolvent hcoerc q (ℓ q₀) - stationaryResolvent hcoerc q₀ (ℓ q₀)‖ ≤
      C₂ * dist q q₀ := by
    refine (norm_stationaryResolvent_sub_le hC2 hC3 hlam hcoerc q q₀ (ℓ q₀)).trans ?_
    have : μ₀⁻¹ ^ 2 * ‖ℓ q₀‖ ≤ C₂ := by dsimp [C₂]; linarith
    gcongr
  calc dist (stationaryResolvent hcoerc q (ℓ q)) (stationaryResolvent hcoerc q₀ (ℓ q₀))
      = ‖stationaryResolvent hcoerc q (ℓ q) - stationaryResolvent hcoerc q₀ (ℓ q₀)‖ :=
        dist_eq_norm _ _
    _ = ‖stationaryResolvent hcoerc q (ℓ q - ℓ q₀) +
          (stationaryResolvent hcoerc q (ℓ q₀) - stationaryResolvent hcoerc q₀ (ℓ q₀))‖ := by
        rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖stationaryResolvent hcoerc q (ℓ q - ℓ q₀)‖ +
          ‖stationaryResolvent hcoerc q (ℓ q₀) - stationaryResolvent hcoerc q₀ (ℓ q₀)‖ :=
        norm_add_le _ _
    _ ≤ C₁ * dist (ℓ q) (ℓ q₀) + C₂ * dist q q₀ := add_le_add hterm1 hterm2
    _ < C₁ * (ε / (2 * C₁)) + C₂ * (ε / (2 * C₂)) := by
        gcongr
        exact hℓ_cont q hq₁
    _ = ε := by field_simp [hC₁.ne', hC₂.ne']; ring

end CompleteResolvent

/-- Restriction of the shifted form `a_λ(q; ·, ·)` to a closed subspace `W ≤ V`. -/
@[expose] def shiftedFormSub (W : Submodule ℝ V)
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (lam : ℝ) (q : Q) :
    W →L[ℝ] W →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ W V ℝ).flip W.subtypeL).comp
    ((shiftedForm a ι lam q).comp W.subtypeL)

@[simp]
theorem shiftedFormSub_apply (W : Submodule ℝ V)
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (lam : ℝ) (q : Q) (w₁ w₂ : W) :
    shiftedFormSub W a ι lam q w₁ w₂ = shiftedForm a ι lam q (w₁ : V) (w₂ : V) := rfl

/-- Coercivity of the restricted shifted form on any subspace `W ≤ V` with the same `μ₀`. -/
theorem shiftedFormSub_isCoercive (W : Submodule ℝ V)
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam₀ μ₀ lam : ℝ}
    (hC2 : FormCoerciveC2 a ι lam₀ μ₀) (hlam : lam₀ ≤ lam) (q : Q) :
    IsCoercive (shiftedFormSub W a ι lam q) := by
  refine ⟨μ₀, hC2.1, fun w ↦ ?_⟩
  rw [shiftedFormSub_apply, shiftedForm_apply, real_inner_self_eq_norm_sq, ← Submodule.norm_coe w]
  have h1 : μ₀ * ‖(w : V)‖ ^ 2 ≤ a q (w : V) (w : V) + lam₀ * ‖ι (w : V)‖ ^ 2 := hC2.2 q (w : V)
  have h2 : lam₀ * ‖ι (w : V)‖ ^ 2 ≤ lam * ‖ι (w : V)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
  linarith [show μ₀ * ‖(w : V)‖ * ‖(w : V)‖ = μ₀ * ‖(w : V)‖ ^ 2 by ring]

/-- The Galerkin stationary resolvent `R_λ^W(q) ℓ ∈ W` on a complete subspace `W ≤ V`. -/
@[expose] def galerkinResolvent (W : Submodule ℝ V) [CompleteSpace W]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam : ℝ}
    (hcoercW : ∀ q, IsCoercive (shiftedFormSub W a ι lam q))
    (q : Q) (ℓ : StrongDual ℝ V) : V :=
  ((hcoercW q).solutionOfFunctional (ℓ.comp W.subtypeL) : W)

theorem galerkinResolvent_mem (W : Submodule ℝ V) [CompleteSpace W]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam : ℝ}
    (hcoercW : ∀ q, IsCoercive (shiftedFormSub W a ι lam q))
    (q : Q) (ℓ : StrongDual ℝ V) :
    galerkinResolvent W hcoercW q ℓ ∈ W :=
  Submodule.coe_mem _

section CompleteCea

variable [CompleteSpace V]

/-- Galerkin orthogonality: `a_λ(q; u(q) - u^W(q), w) = 0` for all `w ∈ W`. -/
theorem galerkin_orthogonality (W : Submodule ℝ V) [CompleteSpace W]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {lam : ℝ}
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q))
    (hcoercW : ∀ q, IsCoercive (shiftedFormSub W a ι lam q))
    (q : Q) (ℓ : StrongDual ℝ V) {w : V} (hw : w ∈ W) :
    shiftedForm a ι lam q
      (stationaryResolvent hcoerc q ℓ - galerkinResolvent W hcoercW q ℓ) w = 0 := by
  rw [map_sub, sub_apply, shiftedForm_stationaryResolvent_eq]
  have hwW : shiftedFormSub W a ι lam q
      ((hcoercW q).solutionOfFunctional (ℓ.comp W.subtypeL)) ⟨w, hw⟩ = ℓ w :=
    (hcoercW q).apply_solutionOfFunctional_eq (ℓ.comp W.subtypeL) ⟨w, hw⟩
  rw [shiftedFormSub_apply] at hwW
  change shiftedForm a ι lam q (galerkinResolvent W hcoercW q ℓ) w = ℓ w at hwW
  rw [hwW, sub_self]

/-- **Céa's Lemma**: quasi-optimality of the Galerkin stationary resolvent `u^W(q)` on `W`:
`‖u(q) - u^W(q)‖ ≤ (α_λ / μ₀) * ‖u(q) - v‖` for every `v ∈ W`. -/
theorem cea_lemma (W : Submodule ℝ V) [CompleteSpace W]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {α₀ lam₀ μ₀ lam : ℝ}
    (hC1 : FormBoundedC1 a α₀) (hC2 : FormCoerciveC2 a ι lam₀ μ₀) (hlam : max lam₀ 0 ≤ lam)
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q))
    (hcoercW : ∀ q, IsCoercive (shiftedFormSub W a ι lam q))
    (q : Q) (ℓ : StrongDual ℝ V) {v : V} (hv : v ∈ W) :
    ‖stationaryResolvent hcoerc q ℓ - galerkinResolvent W hcoercW q ℓ‖ ≤
      ((max α₀ 0 + lam * ‖ι‖ ^ 2) / μ₀) * ‖stationaryResolvent hcoerc q ℓ - v‖ := by
  have hμ : 0 < μ₀ := hC2.1
  have hlam0 : 0 ≤ lam := (le_max_right _ _).trans hlam
  have hlam' : lam₀ ≤ lam := (le_max_left _ _).trans hlam
  set u := stationaryResolvent hcoerc q ℓ
  set uW := galerkinResolvent W hcoercW q ℓ
  set e := u - uW
  set α_lam := max α₀ 0 + lam * ‖ι‖ ^ 2
  rcases eq_or_ne e 0 with he0 | he0
  · rw [he0, norm_zero]
    positivity
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he0
    have hcoerc_e : μ₀ * ‖e‖ ^ 2 ≤ shiftedForm a ι lam q e e := by
      rw [shiftedForm_apply, real_inner_self_eq_norm_sq]
      linarith [hC2.2 q e, mul_le_mul_of_nonneg_right hlam' (sq_nonneg ‖ι e‖)]
    have horth : shiftedForm a ι lam q e (uW - v) = 0 :=
      galerkin_orthogonality W hcoerc hcoercW q ℓ
        (W.sub_mem (galerkinResolvent_mem W hcoercW q ℓ) hv)
    have hsplit : shiftedForm a ι lam q e e = shiftedForm a ι lam q e (u - v) := by
      have heq : e = (u - v) - (uW - v) := by simp [e]
      calc shiftedForm a ι lam q e e
          = shiftedForm a ι lam q e ((u - v) - (uW - v)) := by nth_rw 2 [heq]
        _ = shiftedForm a ι lam q e (u - v) - shiftedForm a ι lam q e (uW - v) := map_sub _ _ _
        _ = shiftedForm a ι lam q e (u - v) := by rw [horth, sub_zero]
    have hbdd : shiftedForm a ι lam q e (u - v) ≤ α_lam * ‖e‖ * ‖u - v‖ :=
      (le_abs_self _).trans (shiftedForm_bounded hC1 hlam0 q e (u - v))
    have hmul : μ₀ * ‖e‖ * ‖e‖ ≤ (α_lam * ‖u - v‖) * ‖e‖ := by
      calc μ₀ * ‖e‖ * ‖e‖ = μ₀ * ‖e‖ ^ 2 := by ring
        _ ≤ shiftedForm a ι lam q e (u - v) := hsplit ▸ hcoerc_e
        _ ≤ α_lam * ‖e‖ * ‖u - v‖ := hbdd
        _ = (α_lam * ‖u - v‖) * ‖e‖ := by ring
    have hdiv : μ₀ * ‖e‖ ≤ α_lam * ‖u - v‖ := le_of_mul_le_mul_right hmul he_pos
    calc ‖e‖ = μ₀⁻¹ * (μ₀ * ‖e‖) := by field_simp [hμ.ne']
      _ ≤ μ₀⁻¹ * (α_lam * ‖u - v‖) := by gcongr
      _ = (α_lam / μ₀) * ‖u - v‖ := by ring

/-- **Uniform-in-`q` Galerkin resolvent convergence on compact `Q`** (`main.tex:645`): under
**C1–C4** and continuity of `q ↦ ℓ q`, `sup_{q ∈ Q} ‖u^N(q) - u(q)‖ → 0` as `N → ∞`. -/
theorem tendstoUniformly_galerkinResolvent [MetricSpace Q] [CompactSpace Q]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H} {α₀ lam₀ μ₀ lam : ℝ}
    (hC1 : FormBoundedC1 a α₀) (hC2 : FormCoerciveC2 a ι lam₀ μ₀)
    (hC3 : FormLipschitzC3 a) (hlam : max lam₀ 0 ≤ lam)
    (V_sub : ℕ → Submodule ℝ V) [∀ N, FiniteDimensional ℝ (V_sub N)]
    (hC4 : GalerkinApproxC4 V_sub)
    (hcoerc : ∀ q, IsCoercive (shiftedForm a ι lam q))
    (hcoercW : ∀ N q, IsCoercive (shiftedFormSub (V_sub N) a ι lam q))
    {ℓ : Q → StrongDual ℝ V} (hℓ : Continuous ℓ) :
    TendstoUniformly
      (fun N q ↦ galerkinResolvent (V_sub N) (hcoercW N) q (ℓ q))
      (fun q ↦ stationaryResolvent hcoerc q (ℓ q)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hμ : 0 < μ₀ := hC2.1
  have hlam0 : 0 ≤ lam := (le_max_right _ _).trans hlam
  have hlam' : lam₀ ≤ lam := (le_max_left _ _).trans hlam
  set α_lam := max α₀ 0 + lam * ‖ι‖ ^ 2
  have hα_nn : 0 ≤ α_lam := by positivity
  set C := (α_lam + 1) / μ₀
  have hC_pos : 0 < C := by positivity
  have hα_div_le : α_lam / μ₀ ≤ C := by dsimp [C]; gcongr; linarith
  set u : Q → V := fun q ↦ stationaryResolvent hcoerc q (ℓ q)
  have hu_cont : Continuous u :=
    continuous_stationaryResolvent_apply hC2 hC3 hlam' hcoerc hℓ
  have hu_ucont : UniformContinuous u := CompactSpace.uniformContinuous_of_continuous hu_cont
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuous_iff.mp hu_ucont (ε / (2 * C)) (by positivity)
  obtain ⟨S, hS_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun q₀ : Q ↦ Metric.ball q₀ δ) (fun _ ↦ Metric.isOpen_ball)
    (fun q _ ↦ Set.mem_iUnion.2 ⟨q, Metric.mem_ball_self hδ⟩)
  have hnet_approx : ∀ q₀ : Q, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ v ∈ V_sub N, ‖u q₀ - v‖ < ε / (2 * C) := by
    intro q₀
    obtain ⟨xN, hxN_mem, hxN_lim⟩ := (galerkinApproxC4_iff_norm V_sub).mp hC4 (u q₀)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hxN_lim (ε / (2 * C)) (by positivity)
    refine ⟨N₀, fun N hN ↦ ⟨xN N, hxN_mem N, ?_⟩⟩
    simpa [Real.dist_eq] using hN₀ N hN
  choose N₀ hN₀ using hnet_approx
  rw [eventually_atTop]
  refine ⟨S.sup N₀, fun N hN q ↦ ?_⟩
  have hq_mem : q ∈ ⋃ q₀ ∈ S, Metric.ball q₀ δ := hS_cover (Set.mem_univ q)
  simp only [Set.mem_iUnion, exists_prop] at hq_mem
  rcases hq_mem with ⟨q₀, hq₀S, hq_ball⟩
  have hN_ge : N₀ q₀ ≤ N := (Finset.le_sup hq₀S).trans hN
  obtain ⟨v, hv_mem, hv_bound⟩ := hN₀ q₀ N hN_ge
  rw [dist_eq_norm]
  have hcea := cea_lemma (V_sub N) hC1 hC2 hlam hcoerc (hcoercW N) q (ℓ q) hv_mem
  have htri : ‖u q - v‖ < ε / C := by
    have hsub : u q - v = (u q - u q₀) + (u q₀ - v) := (sub_add_sub_cancel _ _ _).symm
    calc ‖u q - v‖ = ‖(u q - u q₀) + (u q₀ - v)‖ := by rw [hsub]
      _ ≤ ‖u q - u q₀‖ + ‖u q₀ - v‖ := norm_add_le _ _
      _ < ε / (2 * C) + ε / (2 * C) := by
          refine add_lt_add ?_ hv_bound
          simpa [dist_eq_norm] using hδ_bound hq_ball
      _ = ε / C := by field_simp [hC_pos.ne']; ring
  calc ‖u q - galerkinResolvent (V_sub N) (hcoercW N) q (ℓ q)‖
      ≤ (α_lam / μ₀) * ‖u q - v‖ := hcea
    _ ≤ C * ‖u q - v‖ := mul_le_mul_of_nonneg_right hα_div_le (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left htri hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end CompleteCea

end LaxMilgramAndCea

section GalerkinDiscreteTime

variable {Q V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Finite-dimensional Galerkin operator `A^N(q) : W →L[ℝ] W` satisfying
`⟪A^N(q) w₁, w₂⟫_W = -a(q; w₁, w₂)` (`main.tex:635-637`). -/
@[expose] def galerkinOperatorA (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (q : Q) : W →L[ℝ] W :=
  ((InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (((ContinuousLinearMap.compL ℝ W V ℝ).flip W.subtypeL).comp
      ((-a q).comp W.subtypeL))

@[simp]
theorem inner_galerkinOperatorA_eq (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ) (q : Q) (w₁ w₂ : W) :
    ⟪(galerkinOperatorA W a q w₁ : V), (w₂ : V)⟫_ℝ = -a q (w₁ : V) (w₂ : V) := by
  rw [← Submodule.coe_inner]
  simp [galerkinOperatorA, InnerProductSpace.toDual_symm_apply]

/-- Parameter Lipschitz bound `‖A^N(q₁) - A^N(q₂)‖ ≤ dist q₁ q₂` under **C3**. -/
theorem norm_galerkinOperatorA_sub_le [PseudoMetricSpace Q]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} (hC3 : FormLipschitzC3 a) (q₁ q₂ : Q) :
    ‖galerkinOperatorA W a q₁ - galerkinOperatorA W a q₂‖ ≤ dist q₁ q₂ := by
  refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun w₁ ↦ ?_
  set d := (galerkinOperatorA W a q₁ - galerkinOperatorA W a q₂) w₁
  rcases eq_or_ne d 0 with hd0 | hd0
  · rw [hd0, norm_zero]
    positivity
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    have hinner : ⟪d, d⟫_ℝ = a q₂ (w₁ : V) (d : V) - a q₁ (w₁ : V) (d : V) := by
      simp only [d, sub_apply, inner_sub_left, Submodule.coe_inner, inner_galerkinOperatorA_eq]
      ring
    have hmul : ‖d‖ * ‖d‖ ≤ (dist q₁ q₂ * ‖w₁‖) * ‖d‖ := by
      calc ‖d‖ * ‖d‖ = ⟪d, d⟫_ℝ := (real_inner_self_eq_norm_mul_norm d).symm
        _ = a q₂ (w₁ : V) (d : V) - a q₁ (w₁ : V) (d : V) := hinner
        _ ≤ |a q₂ (w₁ : V) (d : V) - a q₁ (w₁ : V) (d : V)| := le_abs_self _
        _ ≤ dist q₂ q₁ * ‖(w₁ : V)‖ * ‖(d : V)‖ := hC3 q₂ q₁ (w₁ : V) (d : V)
        _ = (dist q₁ q₂ * ‖w₁‖) * ‖d‖ := by
            rw [dist_comm, Submodule.norm_coe, Submodule.norm_coe]
    exact le_of_mul_le_mul_right hmul hd_pos

/-- Continuity of `q ↦ A^N(q)` on `Q` under **C3**. -/
theorem continuous_galerkinOperatorA [PseudoMetricSpace Q]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} (hC3 : FormLipschitzC3 a) :
    Continuous (galerkinOperatorA W a) := by
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  exact ⟨ε, hε, fun q hq ↦ by
    rw [dist_eq_norm]
    exact (norm_galerkinOperatorA_sub_le W hC3 q q₀).trans_lt hq⟩

/-- Natural extension `π^N : V^* →L[ℝ] W` of projection onto `W` by duality (`main.tex:638`):
`⟪π^N f, w⟫_W = ⟨f, w⟩_{V^*,V}` for all `w ∈ W`. -/
@[expose] def galerkinDualProj (W : Submodule ℝ V) [FiniteDimensional ℝ W] :
    StrongDual ℝ V →L[ℝ] W :=
  ((InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (((ContinuousLinearMap.compL ℝ W V ℝ).flip W.subtypeL))

@[simp]
theorem inner_galerkinDualProj_eq (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (f : StrongDual ℝ V) (w : W) :
    ⟪(galerkinDualProj W f : V), (w : V)⟫_ℝ = f (w : V) := by
  rw [← Submodule.coe_inner]
  simp [galerkinDualProj, InnerProductSpace.toDual_symm_apply]

/-- Orthogonal projection `π^N : H →L[ℝ] W` from `H` onto `ι(W)` (`main.tex:638, 643`). -/
@[expose] def galerkinProjH [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (ι : V →L[ℝ] H) (hinj : Function.Injective ι) : H →L[ℝ] W :=
  let WH := ((ι : V →ₗ[ℝ] H).domRestrict W).range
  let e : W ≃ₗ[ℝ] WH :=
    LinearEquiv.ofInjective ((ι : V →ₗ[ℝ] H).domRestrict W) fun w₁ w₂ h ↦
      Subtype.ext (hinj (by simpa using h))
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp WH.orthogonalProjectionOnto

/-- Orthogonality property of `galerkinProjH` (`main.tex:638, 643`):
`⟪h - ι (π^N h), ι w⟫_H = 0` for every `w ∈ W`. -/
theorem galerkinProjH_inner_eq_zero [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (ι : V →L[ℝ] H) (hinj : Function.Injective ι) (h : H) (w : W) :
    ⟪h - ι (galerkinProjH W ι hinj h), ι (w : V)⟫_ℝ = 0 := by
  let f := (ι : V →ₗ[ℝ] H).domRestrict W
  let WH := f.range
  have hf_inj : Function.Injective f := fun w₁ w₂ hw ↦ Subtype.ext (hinj (by simpa [f] using hw))
  let e : W ≃ₗ[ℝ] WH := LinearEquiv.ofInjective f hf_inj
  have he_apply : ∀ w' : W, (e w' : H) = ι (w' : V) := fun _ ↦ rfl
  have hproj : ι (galerkinProjH W ι hinj h : V) = WH.starProjection h := by
    have hgal : galerkinProjH W ι hinj h = e.symm (WH.orthogonalProjectionOnto h) := rfl
    calc ι (galerkinProjH W ι hinj h : V)
        = (e (galerkinProjH W ι hinj h) : H) := (he_apply _).symm
      _ = (e (e.symm (WH.orthogonalProjectionOnto h)) : H) := by rw [hgal]
      _ = (WH.orthogonalProjectionOnto h : H) := congr_arg Subtype.val (e.apply_symm_apply _)
      _ = WH.starProjection h := rfl
  rw [hproj]
  exact WH.starProjection_inner_eq_zero h (ι (w : V)) ⟨w, rfl⟩

/-- Finite-dimensional Galerkin input operator `B^N(q) = π^N B(q) : ℝ^ν →L[ℝ] W`
(`main.tex:638`). -/
@[expose] def galerkinOperatorB {ν : ℕ} (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (B : Q → (Fin ν → ℝ) →L[ℝ] StrongDual ℝ V) (q : Q) : (Fin ν → ℝ) →L[ℝ] W :=
  (galerkinDualProj W).comp (B q)

/-- Continuity of `q ↦ B^N(q)` when `q ↦ B(q)` is continuous. -/
theorem continuous_galerkinOperatorB [TopologicalSpace Q] {ν : ℕ}
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    {B : Q → (Fin ν → ℝ) →L[ℝ] StrongDual ℝ V} (hB : Continuous B) :
    Continuous (galerkinOperatorB W B) :=
  ((ContinuousLinearMap.compL ℝ (Fin ν → ℝ) (StrongDual ℝ V) W)
    (galerkinDualProj W)).continuous.comp hB

/-- Finite-dimensional Galerkin output operator `C^N(q) = C(q)|_W : W →L[ℝ] ℝ`
(`main.tex:638`). -/
@[expose] def galerkinOperatorC (W : Submodule ℝ V)
    (C : Q → V →L[ℝ] ℝ) (q : Q) : W →L[ℝ] ℝ :=
  (C q).comp W.subtypeL

/-- Continuity of `q ↦ C^N(q)` when `q ↦ C(q)` is continuous. -/
theorem continuous_galerkinOperatorC [TopologicalSpace Q] (W : Submodule ℝ V)
    {C : Q → V →L[ℝ] ℝ} (hC : Continuous C) :
    Continuous (galerkinOperatorC W C) :=
  ((ContinuousLinearMap.compL ℝ W V ℝ).flip W.subtypeL).continuous.comp hC

/-- Discrete-time state transition operator `Â^N(q) = exp(τ A^N(q))` (`main.tex:632, 638`). -/
@[expose] def discreteOpA {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W →L[ℝ] W) (τ : ℝ) : W →L[ℝ] W :=
  NormedSpace.exp (τ • A)

/-- Discrete-time zero-order hold input operator `B̂^N(q) = ∫₀^τ exp(s A^N(q)) B^N(q) ds`
(`main.tex:632, 638`). -/
@[expose] def discreteOpB {W : Type*} {ν : ℕ}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W →L[ℝ] W) (B : (Fin ν → ℝ) →L[ℝ] W) (τ : ℝ) : (Fin ν → ℝ) →L[ℝ] W :=
  (∫ s in (0 : ℝ)..τ, NormedSpace.exp (s • A)).comp B

@[simp]
theorem discreteOpB_apply {W : Type*} {ν : ℕ}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (A : W →L[ℝ] W) (B : (Fin ν → ℝ) →L[ℝ] W) (τ : ℝ) (u : Fin ν → ℝ) :
    discreteOpB A B τ u = ∫ s in (0 : ℝ)..τ, NormedSpace.exp (s • A) (B u) := by
  have : NormedAlgebra ℚ (W →L[ℝ] W) := NormedAlgebra.restrictScalars ℚ ℝ (W →L[ℝ] W)
  have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  rw [discreteOpB, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 τ) (B u)]

/-- Continuity of `q ↦ Â(q)` when `q ↦ A(q)` is continuous. -/
theorem continuous_discreteOpA [TopologicalSpace Q] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {A : Q → W →L[ℝ] W} (hA : Continuous A) (τ : ℝ) :
    Continuous (fun q ↦ discreteOpA (A q) τ) := by
  have : NormedAlgebra ℚ (W →L[ℝ] W) := NormedAlgebra.restrictScalars ℚ ℝ (W →L[ℝ] W)
  exact NormedSpace.exp_continuous.comp (hA.const_smul τ)

/-- Continuity of `q ↦ B̂(q) u` when `q ↦ A(q)` and `q ↦ B(q)` are continuous. -/
theorem continuous_discreteOpB_apply [TopologicalSpace Q] {W : Type*} {ν : ℕ}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {A : Q → W →L[ℝ] W} {B : Q → (Fin ν → ℝ) →L[ℝ] W}
    (hA : Continuous A) (hB : Continuous B) (τ : ℝ) (u : Fin ν → ℝ) :
    Continuous (fun q ↦ discreteOpB (A q) (B q) τ u) := by
  have : NormedAlgebra ℚ (W →L[ℝ] W) := NormedAlgebra.restrictScalars ℚ ℝ (W →L[ℝ] W)
  simp_rw [discreteOpB_apply]
  have hjoint : Continuous (fun p : Q × ℝ ↦ NormedSpace.exp (p.2 • A p.1) (B p.1 u)) := by
    have hexp : Continuous (fun p : Q × ℝ ↦ NormedSpace.exp (p.2 • A p.1)) :=
      NormedSpace.exp_continuous.comp (continuous_snd.smul (hA.comp continuous_fst))
    have hBu : Continuous (fun p : Q × ℝ ↦ B p.1 u) :=
      (hB.comp continuous_fst).clm_apply continuous_const
    exact hexp.clm_apply hBu
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 τ

/-- One-step linear discrete-time transition `x_{k+1} = Â(q) x_k + B̂(q) u_k` (`\label{eq.21}`). -/
@[expose] def linearDiscreteStep {W : Type*} {ν : ℕ}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : Q → W →L[ℝ] W) (B : Q → (Fin ν → ℝ) →L[ℝ] W) (τ : ℝ)
    (_k : ℕ) (x : W) (u : Fin ν → ℝ) (q : Q) : W :=
  discreteOpA (A q) τ x + discreteOpB (A q) (B q) τ u

/-- Closed-form discrete-time convolution expansion of `discreteState` (`\label{eq.21}`):
`x_k(q) = Â(q)^k x₀ + ∑_{j=0}^{k-1} Â(q)^{k-1-j} B̂(q) u_j`. -/
theorem discreteState_linearDiscreteStep_eq {W : Type*} {ν : ℕ}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : Q → W →L[ℝ] W) (B : Q → (Fin ν → ℝ) →L[ℝ] W) (τ : ℝ)
    (x₀ : W) (u : ℕ → Fin ν → ℝ) (q : Q) (k : ℕ) :
    discreteState (linearDiscreteStep A B τ) x₀ u q k =
      ((discreteOpA (A q) τ) ^ k) x₀ +
        ∑ j ∈ Finset.range k,
          ((discreteOpA (A q) τ) ^ (k - 1 - j)) (discreteOpB (A q) (B q) τ (u j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [discreteState_succ, linearDiscreteStep, ih, map_add,
      ← mul_apply_eq_comp, ← pow_succ', Finset.sum_range_succ, add_assoc]
    congr 1
    rw [map_sum]
    have hsum : ∑ x ∈ Finset.range k,
        (discreteOpA (A q) τ) (((discreteOpA (A q) τ) ^ (k - 1 - x))
          (discreteOpB (A q) (B q) τ (u x))) =
        ∑ x ∈ Finset.range k,
          ((discreteOpA (A q) τ) ^ (k - x)) (discreteOpB (A q) (B q) τ (u x)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      rw [← mul_apply_eq_comp, ← pow_succ']
      congr 2
      omega
    have hlast : k - k = 0 := Nat.sub_self k
    simp only [Nat.add_sub_cancel, hsum, hlast, pow_zero, one_apply_eq_self]

/-- Continuity of `q ↦ discreteState (linearDiscreteStep A B τ) x₀ u q k` for each `k : ℕ`. -/
theorem continuous_discreteState_linearDiscreteStep [TopologicalSpace Q] {W : Type*} {ν : ℕ}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {A : Q → W →L[ℝ] W} {B : Q → (Fin ν → ℝ) →L[ℝ] W}
    (hA : Continuous A) (hB : Continuous B) (τ : ℝ)
    (x₀ : W) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    Continuous (fun q ↦ discreteState (linearDiscreteStep A B τ) x₀ u q k) := by
  induction k with
  | zero => simpa using continuous_const
  | succ k ih =>
    simp only [discreteState_succ, linearDiscreteStep]
    exact ((continuous_discreteOpA hA τ).clm_apply ih).add
      (continuous_discreteOpB_apply hA hB τ (u k))

/-- Galerkin discrete-time scalar output `y^N_{k,i}(q) = C^N(q) x^N_{k,i}(q)`
(`\label{eq.21}`–`\label{eq.22}`). -/
@[expose] def galerkinDiscreteOutput {ν : ℕ} (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (a : Q → V →L[ℝ] V →L[ℝ] ℝ)
    (B : Q → (Fin ν → ℝ) →L[ℝ] StrongDual ℝ V)
    (C : Q → V →L[ℝ] ℝ) (τ : ℝ)
    (x₀ : W) (u : ℕ → Fin ν → ℝ) (k : ℕ) (q : Q) : ℝ :=
  discreteOutput
    (linearDiscreteStep (galerkinOperatorA W a) (galerkinOperatorB W B) τ)
    (fun _ x _ _ q' ↦ galerkinOperatorC W C q' x)
    x₀ u k q

/-- Continuity of `q ↦ y^N_{k,i}(q)` on `Q` under **C3** and continuity of `B, C`
(`main.tex:648`). -/
theorem continuous_galerkinDiscreteOutput [PseudoMetricSpace Q] {ν : ℕ}
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} (hC3 : FormLipschitzC3 a)
    {B : Q → (Fin ν → ℝ) →L[ℝ] StrongDual ℝ V} (hB : Continuous B)
    {C : Q → V →L[ℝ] ℝ} (hC : Continuous C) (τ : ℝ)
    (x₀ : W) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    Continuous (galerkinDiscreteOutput W a B C τ x₀ u k) := by
  have hcont : Continuous (fun q ↦ galerkinOperatorC W C q
      (discreteState (linearDiscreteStep (galerkinOperatorA W a) (galerkinOperatorB W B) τ)
        x₀ u q k)) :=
    (continuous_galerkinOperatorC W hC).clm_apply
      (continuous_discreteState_linearDiscreteStep
        (continuous_galerkinOperatorA W hC3)
        (continuous_galerkinOperatorB W hB) τ x₀ u k)
  have heq : galerkinDiscreteOutput W a B C τ x₀ u k = fun q ↦ galerkinOperatorC W C q
      (discreteState (linearDiscreteStep (galerkinOperatorA W a) (galerkinOperatorB W B) τ)
        x₀ u q k) := by
    ext q
    simp [galerkinDiscreteOutput]
  rw [heq]
  exact hcont

end GalerkinDiscreteTime

section PropositionsB1B3

variable {Q : Type*}

/-- Continuity of `P ↦ expectedOutput f P` on `LevyProkhorov (ProbabilityMeasure Q)` for every
continuous `f : Q → ℝ` on compact `Q`. -/
theorem continuous_expectedOutput [PseudoMetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    {f : Q → ℝ} (hf : Continuous f) :
    Continuous (expectedOutput f) := by
  have h1 : Continuous (fun μ : ProbabilityMeasure Q ↦ ∫ q, (⟨f, hf⟩ : C(Q, ℝ)) q ∂μ) :=
    ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(Q, ℝ))
  exact h1.comp LevyProkhorov.continuous_toMeasure_probabilityMeasure

/-- Weak convergence of expected outputs: if `ρ(P_M, P) → 0` on compact `Q` and `f : Q → ℝ` is
continuous, then `\bar{f}(P_M) → \bar{f}(P)`. -/
theorem tendsto_expectedOutput_of_dist_tendsto [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {f : Q → ℝ} (hf : Continuous f)
    {P_M : ℕ → LevyProkhorov (ProbabilityMeasure Q)} {P : LevyProkhorov (ProbabilityMeasure Q)}
    (hP : Tendsto (fun M ↦ dist (P_M M) P) atTop (𝓝 0)) :
    Tendsto (fun M ↦ expectedOutput f (P_M M)) atTop (𝓝 (expectedOutput f P)) := by
  have hP_nhds : Tendsto P_M atTop (𝓝 P) := tendsto_iff_dist_tendsto_zero.2 hP
  exact (continuous_expectedOutput hf).continuousAt.tendsto.comp hP_nhds

/-- **Proposition 5.1 (Verification of B1)** (`main.tex:647-649`): for compact `Q`, if
`q ↦ y^N_{k,i}(q)` is continuous for each `N, k, i`, then `P ↦ J^N_{n,m}(y; P)` is continuous
on `LevyProkhorov (ProbabilityMeasure Q)`. -/
theorem satisfies_B1 [PseudoMetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    {m n : ℕ} (yData : Fin m → Fin n → ℝ)
    (yN : Fin n → Fin m → ℕ → Q → ℝ)
    (hyN_cont : ∀ N k i, Continuous (yN k i N)) (N : ℕ) :
    Continuous (uniformGridLoss yData (fun i k P ↦ expectedOutput (yN k i N) P)) := by
  have heq : uniformGridLoss yData (fun i k P ↦ expectedOutput (yN k i N) P) =
      fun P ↦ ∑ i : Fin m, ∑ k : Fin n, (yData i k - expectedOutput (yN k i N) P) ^ 2 := by
    ext P
    simp [uniformGridLoss_apply]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  exact (continuous_const.sub (continuous_expectedOutput (hyN_cont N k i))).pow 2

/-- Sequential corollary of **Proposition 5.1** (`main.tex:647-649`): if `ρ(P_M, P) → 0`, then
`J^N_{n,m}(y; P_M) → J^N_{n,m}(y; P)` as `M → ∞`. -/
theorem tendsto_uniformGridLoss_of_dist_tendsto [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {m n : ℕ} (yData : Fin m → Fin n → ℝ)
    (yN : Fin n → Fin m → ℕ → Q → ℝ)
    (hyN_cont : ∀ N k i, Continuous (yN k i N)) (N : ℕ)
    {P_M : ℕ → LevyProkhorov (ProbabilityMeasure Q)} {P : LevyProkhorov (ProbabilityMeasure Q)}
    (hP : Tendsto (fun M ↦ dist (P_M M) P) atTop (𝓝 0)) :
    Tendsto
      (fun M ↦ uniformGridLoss yData (fun i k P' ↦ expectedOutput (yN k i N) P') (P_M M))
      atTop
      (𝓝 (uniformGridLoss yData (fun i k P' ↦ expectedOutput (yN k i N) P') P)) := by
  have hP_nhds : Tendsto P_M atTop (𝓝 P) := tendsto_iff_dist_tendsto_zero.2 hP
  exact (satisfies_B1 yData yN hyN_cont N).continuousAt.tendsto.comp hP_nhds

private lemma integrable_of_continuous_compact [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    {f : Q → ℝ} (hf : Continuous f) (P : LevyProkhorov (ProbabilityMeasure Q)) :
    Integrable f (P.toMeasure : Measure Q) :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable _

private lemma abs_expectedOutput_le [MeasurableSpace Q]
    {f : Q → ℝ} (P : LevyProkhorov (ProbabilityMeasure Q)) {c : ℝ} (hc : ∀ q, |f q| ≤ c) :
    |expectedOutput f P| ≤ c := by
  simp only [expectedOutput_apply]
  calc |∫ q, f q ∂(P.toMeasure : Measure Q)|
      ≤ ∫ q, |f q| ∂(P.toMeasure : Measure Q) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := f) (μ := (P.toMeasure : Measure Q))
    _ ≤ ∫ _q, c ∂(P.toMeasure : Measure Q) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const c) (Filter.Eventually.of_forall hc)
    _ = c := by simp

private lemma abs_expectedOutput_sub_le [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    {f g : Q → ℝ} (hf : Continuous f) (hg : Continuous g)
    (P : LevyProkhorov (ProbabilityMeasure Q)) {c : ℝ} (hc : ∀ q, |f q - g q| ≤ c) :
    |expectedOutput f P - expectedOutput g P| ≤ c := by
  have hfi := integrable_of_continuous_compact hf P
  have hgi := integrable_of_continuous_compact hg P
  simp only [expectedOutput_apply]
  rw [← integral_sub hfi hgi]
  calc |∫ q, (f q - g q) ∂(P.toMeasure : Measure Q)|
      ≤ ∫ q, |f q - g q| ∂(P.toMeasure : Measure Q) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := fun q ↦ f q - g q)
            (μ := (P.toMeasure : Measure Q))
    _ ≤ ∫ _q, c ∂(P.toMeasure : Measure Q) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const c) (Filter.Eventually.of_forall hc)
    _ = c := by simp

/-- **Proposition 5.2 (Verification of B2)** (`main.tex:650-660`): for compact `Q`, if `y^N → y`
uniformly on `Q` as `N → ∞`, `y` and each `y^N` are continuous, and `ρ(P_M, P) → 0`, then
`\bar{y}^{N_r}(P_{M_r}) → \bar{y}(P)` as `r → ∞` whenever `N_r → ∞` and `M_r → ∞`. -/
theorem satisfies_B2 [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {yN : ℕ → Q → ℝ} {y : Q → ℝ}
    (hyN_cont : ∀ N, Continuous (yN N))
    (hy_unif : TendstoUniformly yN y atTop)
    (hy_cont : Continuous y)
    {P_M : ℕ → LevyProkhorov (ProbabilityMeasure Q)} {P : LevyProkhorov (ProbabilityMeasure Q)}
    (hP : Tendsto (fun M ↦ dist (P_M M) P) atTop (𝓝 0))
    {N_seq M_seq : ℕ → ℕ}
    (hN_seq : Tendsto N_seq atTop atTop) (hM_seq : Tendsto M_seq atTop atTop) :
    Tendsto (fun r ↦ expectedOutput (yN (N_seq r)) (P_M (M_seq r))) atTop
      (𝓝 (expectedOutput y P)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hy_unif (ε / 2) (half_pos hε))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hN_seq.eventually (eventually_ge_atTop N₀))
  have hweak : Tendsto (fun r ↦ expectedOutput y (P_M (M_seq r))) atTop
      (𝓝 (expectedOutput y P)) :=
    (tendsto_expectedOutput_of_dist_tendsto hy_cont hP).comp hM_seq
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hweak (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, fun r hr ↦ ?_⟩
  have h1 : |expectedOutput (yN (N_seq r)) (P_M (M_seq r)) -
      expectedOutput y (P_M (M_seq r))| ≤ ε / 2 := by
    refine abs_expectedOutput_sub_le (hyN_cont (N_seq r)) hy_cont (P_M (M_seq r)) fun q ↦ ?_
    have hlt := hN₀ (N_seq r) (hR₁ r ((le_max_left R₁ R₂).trans hr)) q
    rw [dist_comm, Real.dist_eq] at hlt
    exact hlt.le
  have h2 : |expectedOutput y (P_M (M_seq r)) - expectedOutput y P| < ε / 2 := by
    simpa [Real.dist_eq] using hR₂ r ((le_max_right R₁ R₂).trans hr)
  rw [Real.dist_eq]
  calc |expectedOutput (yN (N_seq r)) (P_M (M_seq r)) - expectedOutput y P|
      ≤ |expectedOutput (yN (N_seq r)) (P_M (M_seq r)) - expectedOutput y (P_M (M_seq r))| +
          |expectedOutput y (P_M (M_seq r)) - expectedOutput y P| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
    _ = ε := add_halves ε

private lemma exists_uniform_bound_of_tendstoUniformly [MetricSpace Q] [CompactSpace Q]
    {fN : ℕ → Q → ℝ} {f : Q → ℝ}
    (hfN_cont : ∀ N, Continuous (fN N))
    (hf_unif : TendstoUniformly fN f atTop)
    (hf_cont : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ q : Q, |f q| ≤ C) ∧ (∀ (N : ℕ) (q : Q), |fN N q| ≤ C) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hf_bound : ∀ q : Q, |f q| ≤ max M₀ 0 := by
    intro q
    have hq : |f q| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ q (Set.mem_univ q)
    exact hq.trans (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hf_unif 1 zero_lt_one)
  have htail : ∀ N ≥ N₀, ∀ q : Q, |fN N q| ≤ max M₀ 0 + 1 := by
    intro N hN q
    have hdiff : |fN N q - f q| ≤ 1 := by
      have hlt := hN₀ N hN q
      rw [dist_comm, Real.dist_eq] at hlt
      exact hlt.le
    calc |fN N q| = |(fN N q - f q) + f q| := by ring_nf
      _ ≤ |fN N q - f q| + |f q| := abs_add_le _ _
      _ ≤ 1 + max M₀ 0 := add_le_add hdiff (hf_bound q)
      _ = max M₀ 0 + 1 := add_comm _ _
  have hhead_ex : ∀ N : ℕ, ∃ MN : ℝ, 0 ≤ MN ∧ ∀ q : Q, |fN N q| ≤ MN := by
    intro N
    obtain ⟨MN, hMN⟩ := isCompact_univ.exists_bound_of_continuousOn (hfN_cont N).continuousOn
    refine ⟨max MN 0, le_max_right _ _, fun q ↦ ?_⟩
    have hq : |fN N q| ≤ MN := by simpa [Real.norm_eq_abs] using hMN q (Set.mem_univ q)
    exact hq.trans (le_max_left _ _)
  choose MN hMN_nn hMN_bound using hhead_ex
  set C_head : ℝ := (Finset.range N₀).fold max 0 MN
  have hC_head_nn : 0 ≤ C_head := by
    by_cases hN₀_zero : N₀ = 0
    · simp [C_head, hN₀_zero]
    · have h0 : MN 0 ≤ C_head :=
        (Finset.le_fold_max (MN 0)).2
          (Or.inr ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero hN₀_zero), le_rfl⟩)
      exact (hMN_nn 0).trans h0
  set B := max (max M₀ 0 + 1) C_head
  refine ⟨B, by positivity, ?_, ?_⟩
  · intro q
    exact (hf_bound q).trans ((by linarith : max M₀ 0 ≤ max M₀ 0 + 1).trans (le_max_left _ _))
  · intro N q
    by_cases hN : N₀ ≤ N
    · exact (htail N hN q).trans (le_max_left _ _)
    · push Not at hN
      have hle : MN N ≤ C_head :=
        (Finset.le_fold_max (MN N)).2 (Or.inr ⟨N, Finset.mem_range.2 hN, le_rfl⟩)
      exact (hMN_bound N q).trans (hle.trans (le_max_right _ _))

/-- **Proposition 5.3 (Verification of B3)** (`main.tex:662`): for compact `Q`, if `y_{k,i}` and
`y^N_{k,i}` are continuous on `Q` and `y^N_{k,i} → y_{k,i}` uniformly on `Q` as `N → ∞`, then
`\bar{y}_{k,i}(P)` and `\bar{y}^N_{k,i}(P)` are uniformly bounded across all `N`, `P`, `k`, `i`. -/
theorem satisfies_B3 [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q]
    {m n : ℕ}
    (yN : Fin n → Fin m → ℕ → Q → ℝ)
    (y : Fin n → Fin m → Q → ℝ)
    (hyN_cont : ∀ N k i, Continuous (yN k i N))
    (hy_unif : ∀ k i, TendstoUniformly (yN k i) (y k i) atTop)
    (hy_cont : ∀ k i, Continuous (y k i)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : LevyProkhorov (ProbabilityMeasure Q)) (N : ℕ) (k : Fin n) (i : Fin m),
        |expectedOutput (y k i) P| ≤ C ∧ |expectedOutput (yN k i N) P| ≤ C := by
  have hpair : ∀ p : Fin n × Fin m,
      ∃ Cp : ℝ, 0 ≤ Cp ∧ (∀ q : Q, |y p.1 p.2 q| ≤ Cp) ∧
        (∀ (N : ℕ) (q : Q), |yN p.1 p.2 N q| ≤ Cp) := fun p ↦
    exists_uniform_bound_of_tendstoUniformly (fun N ↦ hyN_cont N p.1 p.2)
      (hy_unif p.1 p.2) (hy_cont p.1 p.2)
  choose Cp hCp_nn hCp_y hCp_yN using hpair
  set C : ℝ := (Finset.univ : Finset (Fin n × Fin m)).fold max 0 Cp
  have hCp_le : ∀ (k : Fin n) (i : Fin m), Cp (k, i) ≤ C := fun k i ↦
    (Finset.le_fold_max (Cp (k, i))).2 (Or.inr ⟨(k, i), Finset.mem_univ (k, i), le_rfl⟩)
  have hC_nn : 0 ≤ C := by
    by_cases hnm : Nonempty (Fin n × Fin m)
    · rcases hnm with ⟨p⟩
      exact (hCp_nn p).trans
        ((Finset.le_fold_max (Cp p)).2 (Or.inr ⟨p, Finset.mem_univ p, le_rfl⟩))
    · have hempty : (Finset.univ : Finset (Fin n × Fin m)) = ∅ :=
        Finset.univ_eq_empty_iff.2 (not_nonempty_iff.mp hnm)
      simp [C, hempty]
  refine ⟨C, hC_nn, fun P N k i ↦ ⟨?_, ?_⟩⟩
  · exact abs_expectedOutput_le P fun q ↦ (hCp_y (k, i) q).trans (hCp_le k i)
  · exact abs_expectedOutput_le P fun q ↦ (hCp_yN (k, i) N q).trans (hCp_le k i)

/-- **Section 5 Synthesis Theorem** (`main.tex:645-663`): given a Gelfand triple `V ↪ H ↪ V^*`,
a compact metric parameter space `(Q, d)`, forms `a(q; ·, ·)` satisfying **C3**,
finite-dimensional Galerkin subspaces `V^N`, and continuous operators `B(q)` and `C(q)`, the
Galerkin discrete-time outputs `y^N_{k,i}(q)` from `x^N_{0,i} = π^N x_{0,i}` verify **B1**,
and whenever they converge uniformly on `Q` to the continuous-system outputs `y_{k,i}(q)`, they
also verify **B2** and **B3**. -/
theorem parabolic_galerkin_satisfies_B1_B2_B3
    {V H : Type*}
    [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} (hinj : Function.Injective ι)
    {a : Q → V →L[ℝ] V →L[ℝ] ℝ} (hC3 : FormLipschitzC3 a)
    (V_sub : ℕ → Submodule ℝ V) [∀ N, FiniteDimensional ℝ (V_sub N)]
    {ν m n : ℕ}
    {B : Q → (Fin ν → ℝ) →L[ℝ] StrongDual ℝ V} (hB : Continuous B)
    {C : Q → V →L[ℝ] ℝ} (hC : Continuous C) (τ : ℝ)
    (x₀ : Fin m → H) (u : Fin m → ℕ → Fin ν → ℝ)
    (yData : Fin m → Fin n → ℝ)
    (y : Fin n → Fin m → Q → ℝ)
    (hy_cont : ∀ k i, Continuous (y k i))
    (hy_unif : ∀ k i, TendstoUniformly
      (fun N q ↦ galerkinDiscreteOutput (V_sub N) a B C τ
        (galerkinProjH (V_sub N) ι hinj (x₀ i)) (u i) k.val q)
      (y k i) atTop) :
    let yN : Fin n → Fin m → ℕ → Q → ℝ :=
      fun k i N q ↦ galerkinDiscreteOutput (V_sub N) a B C τ
        (galerkinProjH (V_sub N) ι hinj (x₀ i)) (u i) k.val q
    (∀ N, Continuous (uniformGridLoss yData (fun i k P ↦ expectedOutput (yN k i N) P))) ∧
    (∀ (k : Fin n) (i : Fin m)
      (P_M : ℕ → LevyProkhorov (ProbabilityMeasure Q))
      (P : LevyProkhorov (ProbabilityMeasure Q)),
      Tendsto (fun M ↦ dist (P_M M) P) atTop (𝓝 0) →
      ∀ (N_seq M_seq : ℕ → ℕ),
        Tendsto N_seq atTop atTop → Tendsto M_seq atTop atTop →
        Tendsto (fun r ↦ expectedOutput (yN k i (N_seq r)) (P_M (M_seq r))) atTop
          (𝓝 (expectedOutput (y k i) P))) ∧
    (∃ C_bdd : ℝ, 0 ≤ C_bdd ∧
      ∀ (P : LevyProkhorov (ProbabilityMeasure Q)) (N : ℕ) (k : Fin n) (i : Fin m),
        |expectedOutput (y k i) P| ≤ C_bdd ∧ |expectedOutput (yN k i N) P| ≤ C_bdd) := by
  intro yN
  have hyN_cont : ∀ N k i, Continuous (yN k i N) := fun N k i ↦
    continuous_galerkinDiscreteOutput (V_sub N) hC3 hB hC τ
      (galerkinProjH (V_sub N) ι hinj (x₀ i)) (u i) k.val
  refine ⟨fun N ↦ satisfies_B1 yData yN hyN_cont N, ?_, ?_⟩
  · intro k i P_M P hP N_seq M_seq hN_seq hM_seq
    exact satisfies_B2 (fun N ↦ hyN_cont N k i) (hy_unif k i) (hy_cont k i) hP hN_seq hM_seq
  · exact satisfies_B3 yN y hyN_cont hy_unif hy_cont

end PropositionsB1B3

end Papers.arxiv_2304_11806
