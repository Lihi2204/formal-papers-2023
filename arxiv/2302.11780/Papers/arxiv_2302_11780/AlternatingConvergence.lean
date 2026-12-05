module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Gao, Yunfei Qu, Chunfeng Cui, Deren
   Han, "Improving the generalization via coupled tensor norm regularization", arXiv:2302.11780
   (v1), https://arxiv.org/abs/2302.11780v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2302_11780.DeepNeuralNetwork
public import Papers.arxiv_2302_11780.LogisticRegression

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import PaperLib.Optimization.VariationalAnalysis.SeparableKL
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Alternating Minimization Kurdyka–Łojasiewicz Convergence and Inexact Descent

This module formalizes the global finite-length Kurdyka–Łojasiewicz (`KŁ`) convergence analysis
of the quadratic-penalty alternating minimization algorithm for coupled-norm regularized deep
neural networks (Theorem 3.4, `(app3.1)`), the approximate gradient-like descent framework and
inexact subproblem criteria (Remark 3.1), automatic iterate boundedness of the auxiliary features,
and a concrete multi-class cross-entropy sinusoidal network witness from Subsection 3.2 of
Ying Gao, Yunfei Qu, Chunfeng Cui, and Deren Han, *"Improving the generalization via coupled
tensor norm regularization"*, `arXiv:2302.11780v1`. All declarations in this module are proved in
Lean with standard Lean axioms.

## Main declarations

- **Continuity and subsequence limit property**:
  `continuous_dnnPenaltyObj`, `tendsto_dnnPenaltyObj_subseq`, `limsup_dnnPenaltyObj_le`.
- **Approximate gradient-like descent sequences and Remark 3.1**:
  `IsApproxGradLikeDescentSeq`, `isApproxGradLikeDescentSeq_def`,
  `isApproxGradLikeDescentSeq_iff`, `isApproxGradLikeDescentSeq_of_isDnnAltMinSeq`,
  `isApproxGradLikeDescentSeq_of_inexact_criteria`, `approxGradLikeDescentSeq_stationarity`.
- **Automatic auxiliary iterate boundedness**:
  `isBounded_range_xi_of_isBounded_range_theta`.
- **Inexact and exact KŁ finite-length global convergence (Theorem 3.4 & Remark 3.1)**:
  `inexact_dnnAltMin_kl_convergence`, `inexact_dnnAltMin_kl_convergence_of_weighted_summable`,
  `dnnAltMin_kl_convergence_on`, `dnnAltMin_kl_convergence`.
- **Non-degenerate intended-domain witness**:
  `exists_dnnAltMin_kl_convergence_witness`.

## Source correspondence

- **Subsection 3.2, Continuity & Subsequence Limit (, `Manuscript.tex` lines
  654–658)**: `continuous_dnnPenaltyObj`, `tendsto_dnnPenaltyObj_subseq`,
  `limsup_dnnPenaltyObj_le`.
- **Subsection 3.2, Theorem 3.4 (, `Manuscript.tex` lines 604–673)**:
  `IsApproxGradLikeDescentSeq`, `isApproxGradLikeDescentSeq_of_isDnnAltMinSeq`,
  `approxGradLikeDescentSeq_stationarity`, `isBounded_range_xi_of_isBounded_range_theta`,
  `dnnAltMin_kl_convergence_on`, `dnnAltMin_kl_convergence`,
  `exists_dnnAltMin_kl_convergence_witness`.
- **Subsection 3.2, Remark 3.1 (`Manuscript.tex` lines 741–749)**:
  `isApproxGradLikeDescentSeq_of_inexact_criteria`, `inexact_dnnAltMin_kl_convergence`,
  `inexact_dnnAltMin_kl_convergence_of_weighted_summable`.

## Formalization Notes

- **Subsection 3.2, Theorem 3.4 (`arXiv:2302.11780v1`, `Manuscript.tex`, line 605)**:
  Theorem 3.4 omits boundedness of the parameter iterates $\{\theta^k\}_{k \ge 0}$ from its
  hypotheses, although line 609 of the proof invokes a *bounded* approximate gradient-like descent
  sequence (`Bornology.IsBounded (Set.range θ)` automatically implies boundedness of `Set.range ξ`
  via `isBounded_range_xi_of_isBounded_range_theta`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11780

open Filter Matrix Set Topology
open scoped ContDiff InnerProductSpace NNReal Matrix.Norms.Frobenius

/-! ### 1. Continuity and Subsequence Limit Property -/

section Continuity

private lemma continuous_of_locally_lipschitz {Θ E : Type*} [PseudoMetricSpace Θ]
    [PseudoMetricSpace E] {f : Θ → E}
    (hf : ∀ θ : Θ, ∃ (K : ℝ≥0) (V : Set Θ), V ∈ 𝓝 θ ∧ LipschitzOnWith K f V) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun θ ↦
    let ⟨_, _, hV, hlip⟩ := hf θ
    hlip.continuousOn.continuousAt hV

/-- Continuity of the unconstrained quadratic-penalty splitting objective
`dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu` on `WithLp 2 (Θ × Matrix n c ℝ)` whenever `ℓ` and `f` are
continuous. -/
theorem continuous_dnnPenaltyObj {Θ n m c : Type*} [SeminormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} (X₁ : Matrix n m ℝ) {f : Θ → Matrix n c ℝ} (lam mu : ℝ)
    (hℓ : Continuous ℓ) (hf : Continuous f) :
    Continuous (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) := by
  have heq : dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu = fun u : WithLp 2 (Θ × Matrix n c ℝ) ↦
      ℓ (f u.fst) + lam * concatNuclearFun X₁ u.snd + (mu / 2) * ‖f u.fst - u.snd‖ ^ 2 :=
    funext (dnnPenaltyObj_def (ℓ ∘ f) X₁ f lam mu)
  rw [heq]
  have hf_fst : Continuous (fun u : WithLp 2 (Θ × Matrix n c ℝ) ↦ f u.fst) :=
    hf.comp (WithLp.fstL 2 ℝ Θ (Matrix n c ℝ)).continuous
  have hsnd : Continuous (fun u : WithLp 2 (Θ × Matrix n c ℝ) ↦ u.snd) :=
    (WithLp.sndL 2 ℝ Θ (Matrix n c ℝ)).continuous
  exact ((hℓ.comp hf_fst).add (continuous_const.mul ((continuous_concatNuclearFun X₁).comp hsnd)))
    |>.add (continuous_const.mul (((hf_fst.sub hsnd).norm).pow 2))

/-- Subsequence continuity of `dnnPenaltyObj`: along any convergent subsequence
`WithLp.toLp 2 (θ (σ j), ξ (σ j)) → u_bar`, the objective values converge to
`dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu u_bar`. -/
theorem tendsto_dnnPenaltyObj_subseq {Θ n m c : Type*} [SeminormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} (X₁ : Matrix n m ℝ) {f : Θ → Matrix n c ℝ} (lam mu : ℝ)
    (hℓ : Continuous ℓ) (hf : Continuous f)
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} {u_bar : WithLp 2 (Θ × Matrix n c ℝ)} {σ : ℕ → ℕ}
    (hlim : Tendsto (fun j ↦ WithLp.toLp 2 (θ (σ j), ξ (σ j))) atTop (𝓝 u_bar)) :
    Tendsto (fun j ↦ dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ (σ j), ξ (σ j))))
      atTop (𝓝 (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu u_bar)) :=
  ((continuous_dnnPenaltyObj X₁ lam mu hℓ hf).tendsto u_bar).comp hlim

/-- Subsequence `limsup` inequality for `dnnPenaltyObj` in `EReal`: along any convergent
subsequence `WithLp.toLp 2 (θ (σ j), ξ (σ j)) → u_bar`,
`limsup (fun j ↦ (dnnPenaltyObj ... : EReal)) atTop ≤ (dnnPenaltyObj ... u_bar : EReal)`. -/
theorem limsup_dnnPenaltyObj_le {Θ n m c : Type*} [SeminormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} (X₁ : Matrix n m ℝ) {f : Θ → Matrix n c ℝ} (lam mu : ℝ)
    (hℓ : Continuous ℓ) (hf : Continuous f)
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} {u_bar : WithLp 2 (Θ × Matrix n c ℝ)} {σ : ℕ → ℕ}
    (hlim : Tendsto (fun j ↦ WithLp.toLp 2 (θ (σ j), ξ (σ j))) atTop (𝓝 u_bar)) :
    Filter.limsup
        (fun j ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ (σ j), ξ (σ j))) : EReal))
        atTop ≤ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu u_bar : EReal) :=
  (((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
    (tendsto_dnnPenaltyObj_subseq X₁ lam mu hℓ hf hlim)).limsup_eq).le

end Continuity

/-! ### 2. Approximate Gradient-Like Descent Sequences and Remark 3.1 -/

section ApproxGradLikeDescent

/-- Approximate gradient-like descent sequence predicate for a joint objective
`ℒ : WithLp 2 (Θ × Matrix n c ℝ) → ℝ`, penalty parameter `mu`, Jacobian bound `ρ`, iterate pair
`(θ, ξ)`, and nonnegative summable error sequences `e₁, e₂`. -/
def IsApproxGradLikeDescentSeq {Θ n c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype c] (ℒ : WithLp 2 (Θ × Matrix n c ℝ) → ℝ) (mu ρ : ℝ)
    (θ : ℕ → Θ) (ξ : ℕ → Matrix n c ℝ) (e₁ e₂ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ e₁ k) ∧ (∀ k : ℕ, 0 ≤ e₂ k) ∧ Summable e₁ ∧ Summable e₂ ∧
    (∀ k : ℕ, (mu / 2) * ‖ξ k - ξ (k + 1)‖ ^ 2 - (e₁ k) ^ 2 ≤
      ℒ (WithLp.toLp 2 (θ k, ξ k)) - ℒ (WithLp.toLp 2 (θ (k + 1), ξ (k + 1)))) ∧
    (∀ k : ℕ, ∃ W ∈ VariationalAnalysis.limitingSubdiff (fun w ↦ (ℒ w : EReal))
      (WithLp.toLp 2 (θ (k + 1), ξ (k + 1))),
      ‖W‖ - e₂ k ≤ |mu| * ρ * ‖ξ k - ξ (k + 1)‖) ∧
    (∀ (u_bar : WithLp 2 (Θ × Matrix n c ℝ)) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (fun j ↦ WithLp.toLp 2 (θ (σ j), ξ (σ j))) atTop (𝓝 u_bar) →
      Tendsto (fun j ↦ ℒ (WithLp.toLp 2 (θ (σ j), ξ (σ j)))) atTop (𝓝 (ℒ u_bar)))

/-- Definitional expansion of `IsApproxGradLikeDescentSeq`. -/
theorem isApproxGradLikeDescentSeq_def {Θ n c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype c] (ℒ : WithLp 2 (Θ × Matrix n c ℝ) → ℝ) (mu ρ : ℝ)
    (θ : ℕ → Θ) (ξ : ℕ → Matrix n c ℝ) (e₁ e₂ : ℕ → ℝ) :
    IsApproxGradLikeDescentSeq ℒ mu ρ θ ξ e₁ e₂ =
      ((∀ k : ℕ, 0 ≤ e₁ k) ∧ (∀ k : ℕ, 0 ≤ e₂ k) ∧ Summable e₁ ∧ Summable e₂ ∧
        (∀ k : ℕ, (mu / 2) * ‖ξ k - ξ (k + 1)‖ ^ 2 - (e₁ k) ^ 2 ≤
          ℒ (WithLp.toLp 2 (θ k, ξ k)) - ℒ (WithLp.toLp 2 (θ (k + 1), ξ (k + 1)))) ∧
        (∀ k : ℕ, ∃ W ∈ VariationalAnalysis.limitingSubdiff (fun w ↦ (ℒ w : EReal))
          (WithLp.toLp 2 (θ (k + 1), ξ (k + 1))),
          ‖W‖ - e₂ k ≤ |mu| * ρ * ‖ξ k - ξ (k + 1)‖) ∧
        (∀ (u_bar : WithLp 2 (Θ × Matrix n c ℝ)) (σ : ℕ → ℕ), StrictMono σ →
          Tendsto (fun j ↦ WithLp.toLp 2 (θ (σ j), ξ (σ j))) atTop (𝓝 u_bar) →
          Tendsto (fun j ↦ ℒ (WithLp.toLp 2 (θ (σ j), ξ (σ j)))) atTop (𝓝 (ℒ u_bar)))) :=
  rfl

/-- Logical characterization of `IsApproxGradLikeDescentSeq`. -/
@[simp, grind =]
theorem isApproxGradLikeDescentSeq_iff {Θ n c : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype n] [Fintype c] {ℒ : WithLp 2 (Θ × Matrix n c ℝ) → ℝ} {mu ρ : ℝ}
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} {e₁ e₂ : ℕ → ℝ} :
    IsApproxGradLikeDescentSeq ℒ mu ρ θ ξ e₁ e₂ ↔
      (∀ k : ℕ, 0 ≤ e₁ k) ∧ (∀ k : ℕ, 0 ≤ e₂ k) ∧ Summable e₁ ∧ Summable e₂ ∧
        (∀ k : ℕ, (mu / 2) * ‖ξ k - ξ (k + 1)‖ ^ 2 - (e₁ k) ^ 2 ≤
          ℒ (WithLp.toLp 2 (θ k, ξ k)) - ℒ (WithLp.toLp 2 (θ (k + 1), ξ (k + 1)))) ∧
        (∀ k : ℕ, ∃ W ∈ VariationalAnalysis.limitingSubdiff (fun w ↦ (ℒ w : EReal))
          (WithLp.toLp 2 (θ (k + 1), ξ (k + 1))),
          ‖W‖ - e₂ k ≤ |mu| * ρ * ‖ξ k - ξ (k + 1)‖) ∧
        (∀ (u_bar : WithLp 2 (Θ × Matrix n c ℝ)) (σ : ℕ → ℕ), StrictMono σ →
          Tendsto (fun j ↦ WithLp.toLp 2 (θ (σ j), ξ (σ j))) atTop (𝓝 u_bar) →
          Tendsto (fun j ↦ ℒ (WithLp.toLp 2 (θ (σ j), ξ (σ j)))) atTop (𝓝 (ℒ u_bar))) :=
  Iff.rfl

/-- Every exact alternating-minimization sequence `IsDnnAltMinSeq` under `SatisfiesDnnAssumptionsOn`
is an approximate gradient-like descent sequence with zero errors `e₁ = 0` and `e₂ = 0`. -/
theorem isApproxGradLikeDescentSeq_of_isDnnAltMinSeq {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ}
    {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ} {U : Set (WithLp 2 (Θ × Matrix n c ℝ))}
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ}
    (hass : SatisfiesDnnAssumptionsOn ℓ X₁ f lam mu ρ U) (hlam : 0 ≤ lam)
    (hseq : IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ)
    (hu_mem : ∀ k : ℕ, WithLp.toLp 2 (θ (k + 1), ξ (k + 1)) ∈ U) :
    IsApproxGradLikeDescentSeq (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) mu ρ θ ξ 0 0 := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, summable_zero, summable_zero, fun k ↦ ?_, fun k ↦ ?_,
    fun _ _ _ hlim ↦ tendsto_dnnPenaltyObj_subseq X₁ lam mu hass.1.continuous
      (continuous_of_locally_lipschitz hass.2.2.2.1) hlim⟩
  · have hdec := dnnAltMin_sufficient_decrease hlam hseq k
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    linarith
  · obtain ⟨W, hW_mem, hW_norm⟩ := dnnAltMin_subgradient_bound hass hseq (hu_mem k)
    exact ⟨W, hW_mem, by simpa only [Pi.zero_apply, sub_zero] using hW_norm⟩

/-- Inexact subproblem descent and relative-subgradient criteria: if `ℓ` is `C^1`, `f` is locally
Lipschitz, and the perturbed sufficient-decrease and subgradient-error inequalities hold with
nonnegative summable error sequences `e₁` and `e₂`, then `(θ, ξ)` forms an approximate
gradient-like descent sequence for `dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu`. -/
theorem isApproxGradLikeDescentSeq_of_inexact_criteria {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} (X₁ : Matrix n m ℝ) {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ}
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} {e₁ e₂ : ℕ → ℝ} (hℓ : ContDiff ℝ 1 ℓ)
    (hf : ∀ θ₀ : Θ, ∃ (K : ℝ≥0) (V : Set Θ), V ∈ 𝓝 θ₀ ∧ LipschitzOnWith K f V)
    (he₁_nn : ∀ k : ℕ, 0 ≤ e₁ k) (he₂_nn : ∀ k : ℕ, 0 ≤ e₂ k)
    (he₁_sum : Summable e₁) (he₂_sum : Summable e₂)
    (hdesc : ∀ k : ℕ, (mu / 2) * ‖ξ k - ξ (k + 1)‖ ^ 2 - (e₁ k) ^ 2 ≤
      dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ k, ξ k)) -
        dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ (k + 1), ξ (k + 1))))
    (hsubg : ∀ k : ℕ, ∃ W ∈ VariationalAnalysis.limitingSubdiff
      (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal))
      (WithLp.toLp 2 (θ (k + 1), ξ (k + 1))), ‖W‖ - e₂ k ≤ |mu| * ρ * ‖ξ k - ξ (k + 1)‖) :
    IsApproxGradLikeDescentSeq (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) mu ρ θ ξ e₁ e₂ :=
  ⟨he₁_nn, he₂_nn, he₁_sum, he₂_sum, hdesc, hsubg,
    fun _ _ _ hlim ↦ tendsto_dnnPenaltyObj_subseq X₁ lam mu hℓ.continuous
      (continuous_of_locally_lipschitz hf) hlim⟩

private lemma summable_sq_of_summable {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k) (he_sum : Summable e) :
    Summable (fun k ↦ (e k) ^ 2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (he_sum.tendsto_atTop_zero.eventually (Iic_mem_nhds zero_lt_one))
  rw [← summable_nat_add_iff N]
  refine ((summable_nat_add_iff N).2 he_sum).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  nlinarith [he_nn (k + N), hN (k + N) (Nat.le_add_left N k)]

private lemma le_init_add_tsum_of_approx_descent {A e₁ : ℕ → ℝ} (he₁_nn : ∀ k, 0 ≤ e₁ k)
    (he₁_sum : Summable e₁) (hstep : ∀ k : ℕ, A (k + 1) ≤ A k + (e₁ k) ^ 2) (k : ℕ) :
    A k ≤ A 0 + ∑' j : ℕ, (e₁ j) ^ 2 := by
  have hfin : A k ≤ A 0 + ∑ j ∈ Finset.range k, (e₁ j) ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; linarith [hstep k]
  exact hfin.trans (add_le_add_right
    ((summable_sq_of_summable he₁_nn he₁_sum).sum_le_tsum (Finset.range k) fun _ _ ↦ sq_nonneg _) _)

private lemma exists_subseq_of_mapClusterPt_joint {Θ n c : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Finite n] [Finite c]
    {z : ℕ → WithLp 2 (Θ × Matrix n c ℝ)} {u_star : WithLp 2 (Θ × Matrix n c ℝ)}
    (hcl : MapClusterPt u_star atTop z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (z ∘ σ) atTop (𝓝 u_star) := by
  cases nonempty_fintype n; cases nonempty_fintype c
  let J := LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ Θ) (matrixFrobEquiv n c)
  have hJ_cl : MapClusterPt (J u_star) atTop (J ∘ z) := by
    rw [MapClusterPt] at hcl ⊢
    exact (hcl.map J.continuous.continuousAt tendsto_map).mono (by rw [Filter.map_map])
  obtain ⟨σ, hσ_mono, hσ_lim⟩ := hJ_cl.tendsto_subseq
  exact ⟨σ, hσ_mono, ((J.symm.continuous.tendsto (J u_star)).comp hσ_lim).congr fun j ↦ by
    simp [Function.comp_apply]⟩

/-- Asymptotic stationarity of every approximate gradient-like descent sequence whose objective
values are bounded below: the squared step norms `‖ξ k - ξ (k + 1)‖ ^ 2` are summable,
`‖ξ k - ξ (k + 1)‖ → 0`, and every cluster point of `(θ k, ξ k)` is a Mordukhovich critical point
of `ℒ`. -/
theorem approxGradLikeDescentSeq_stationarity {Θ n c : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype n] [Fintype c]
    {ℒ : WithLp 2 (Θ × Matrix n c ℝ) → ℝ} {mu ρ : ℝ} {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ}
    {e₁ e₂ : ℕ → ℝ} (hseq : IsApproxGradLikeDescentSeq ℒ mu ρ θ ξ e₁ e₂) (hmu : 0 < mu)
    (hbdd : BddBelow (ℒ '' Set.range (fun k ↦ WithLp.toLp 2 (θ k, ξ k)))) :
    Summable (fun k ↦ ‖ξ k - ξ (k + 1)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖ξ k - ξ (k + 1)‖) atTop (𝓝 0) ∧
      ∀ u_star : WithLp 2 (Θ × Matrix n c ℝ),
        MapClusterPt u_star atTop (fun k ↦ WithLp.toLp 2 (θ k, ξ k)) →
        (0 : WithLp 2 (Θ × Matrix n c ℝ) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun w ↦ (ℒ w : EReal)) u_star := by
  rcases hseq with ⟨he₁_nn, _, he₁_sum, he₂_sum, hdesc, hsubg, hcont_sub⟩
  rcases hbdd with ⟨L_inf, hL_inf⟩
  let z : ℕ → WithLp 2 (Θ × Matrix n c ℝ) := fun k ↦ WithLp.toLp 2 (θ k, ξ k)
  have he₁_sq : Summable (fun k ↦ (e₁ k) ^ 2) := summable_sq_of_summable he₁_nn he₁_sum
  have hsum_scaled : Summable (fun k ↦ (mu / 2) * ‖ξ k - ξ (k + 1)‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ℒ (z 0) - L_inf + ∑' k, (e₁ k) ^ 2)
      (fun _ ↦ mul_nonneg (half_pos hmu).le (sq_nonneg _)) fun N ↦ ?_
    have htel : ∑ k ∈ Finset.range N, (ℒ (z k) - ℒ (z (k + 1))) = ℒ (z 0) - ℒ (z N) := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have h1 : ∑ k ∈ Finset.range N, (mu / 2) * ‖ξ k - ξ (k + 1)‖ ^ 2 ≤
        (∑ k ∈ Finset.range N, (ℒ (z k) - ℒ (z (k + 1)))) + ∑ k ∈ Finset.range N, (e₁ k) ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ ↦ by linarith [hdesc k]
    linarith [hL_inf ⟨z N, ⟨N, rfl⟩, rfl⟩,
      he₁_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _]
  have hsum_sq : Summable (fun k ↦ ‖ξ k - ξ (k + 1)‖ ^ 2) :=
    (hsum_scaled.mul_left (2 / mu)).congr fun _ ↦ by field_simp [hmu.ne']
  have hstep_zero : Tendsto (fun k ↦ ‖ξ k - ξ (k + 1)‖) atTop (𝓝 0) :=
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hsum_sq.tendsto_atTop_zero).congr
      fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  refine ⟨hsum_sq, hstep_zero, fun u_star hcl ↦ ?_⟩
  obtain ⟨σ, hσ_mono, hσ_lim⟩ := exists_subseq_of_mapClusterPt_joint hcl
  choose m hm using fun j : ℕ ↦ Nat.exists_eq_succ_of_ne_zero
    ((Nat.zero_le (σ 0)).trans_lt (hσ_mono (Nat.succ_pos j))).ne'
  choose W hW_mem hW_bd using hsubg
  have hm_atTop : Tendsto m atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ by
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ_mono.tendsto_atTop (N + 1)
    refine ⟨J, fun j hj ↦ ?_⟩
    have hge := hJ (j + 1) (hj.trans (Nat.le_succ j))
    rw [hm j] at hge; omega
  have hrhs : Tendsto (fun j ↦ |mu| * ρ * ‖ξ (m j) - ξ (m j + 1)‖ + e₂ (m j)) atTop (𝓝 0) := by
    simpa using ((hstep_zero.comp hm_atTop).const_mul (|mu| * ρ)).add
      (he₂_sum.tendsto_atTop_zero.comp hm_atTop)
  have hW_norm_zero : Tendsto (fun j ↦ ‖W (m j)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by linarith [hW_bd (m j)]) hrhs
  have hW_zero := tendsto_zero_iff_norm_tendsto_zero.mpr hW_norm_zero
  have hz_sub : Tendsto (fun j ↦ z (m j + 1)) atTop (𝓝 u_star) :=
    (hσ_lim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [z, Function.comp_apply, hm j]
  let σ' : ℕ → ℕ := fun j ↦ σ (j + 1)
  have hσ'_mono : StrictMono σ' := fun _ _ hab ↦ hσ_mono (Nat.add_lt_add_right hab 1)
  have hval_lim : Tendsto (fun j ↦ ((ℒ (z (m j + 1)) : EReal)).toReal) atTop
      (𝓝 ((ℒ u_star : EReal)).toReal) := by
    simpa [EReal.toReal_coe] using
      (hcont_sub u_star σ' hσ'_mono (hσ_lim.comp (tendsto_add_atTop_nat 1))).congr
        fun j ↦ by simp [z, σ', hm j]
  exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (fun j ↦ hW_mem (m j)) hz_sub hval_lim hW_zero

end ApproxGradLikeDescent

/-! ### 3. Automatic Boundedness of Auxiliary Iterates from Bounded Parameters -/

section Boundedness

/-- In finite dimensions, boundedness of the network parameter iterates `Set.range θ` together with
perturbed sufficient decrease automatically forces boundedness of the auxiliary feature iterates
`Set.range ξ` and of the joint iterates `Set.range (fun k ↦ WithLp.toLp 2 (θ k, ξ k))`. -/
theorem isBounded_range_xi_of_isBounded_range_theta {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {ℓ : Matrix n c ℝ → ℝ} (X₁ : Matrix n m ℝ)
    {f : Θ → Matrix n c ℝ} {lam mu : ℝ} {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} {e₁ : ℕ → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hℓ : Continuous ℓ) (hf : Continuous f)
    (hθ_bdd : Bornology.IsBounded (Set.range θ))
    (he₁_nn : ∀ k : ℕ, 0 ≤ e₁ k) (he₁_sum : Summable e₁)
    (hdesc : ∀ k : ℕ, (mu / 2) * ‖ξ k - ξ (k + 1)‖ ^ 2 - (e₁ k) ^ 2 ≤
      dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ k, ξ k)) -
        dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu (WithLp.toLp 2 (θ (k + 1), ξ (k + 1)))) :
    Bornology.IsBounded (Set.range ξ) ∧
      Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (θ k, ξ k))) := by
  let ℒ := dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu
  let C_top : ℝ := ℒ (WithLp.toLp 2 (θ 0, ξ 0)) + ∑' j : ℕ, (e₁ j) ^ 2
  have hℒ_le : ∀ k : ℕ, ℒ (WithLp.toLp 2 (θ k, ξ k)) ≤ C_top :=
    le_init_add_tsum_of_approx_descent he₁_nn he₁_sum fun k ↦ by
      linarith [hdesc k, mul_nonneg (half_pos hmu).le (sq_nonneg ‖ξ k - ξ (k + 1)‖)]
  have hK_comp : IsCompact (closure (Set.range θ)) := hθ_bdd.isCompact_closure
  have hK_ne : (closure (Set.range θ)).Nonempty := ⟨θ 0, subset_closure ⟨0, rfl⟩⟩
  obtain ⟨θ_min, _, hθ_min⟩ := hK_comp.exists_isMinOn hK_ne (hℓ.comp hf).continuousOn
  obtain ⟨θ_max, _, hθ_max⟩ := hK_comp.exists_isMaxOn hK_ne hf.norm.continuousOn
  let M_quad : ℝ := max 0 ((2 / mu) * (C_top - ℓ (f θ_min)))
  let R_ξ : ℝ := ‖f θ_max‖ + Real.sqrt M_quad
  have hξ_norm : ∀ k : ℕ, ‖ξ k‖ ≤ R_ξ := fun k ↦ by
    have hk_mem : θ k ∈ closure (Set.range θ) := subset_closure ⟨k, rfl⟩
    have hℓ_lb : ℓ (f θ_min) ≤ ℓ (f (θ k)) := hθ_min hk_mem
    have hf_ub : ‖f (θ k)‖ ≤ ‖f θ_max‖ := hθ_max hk_mem
    have hval_k : ℓ (f (θ k)) + lam * concatNuclearFun X₁ (ξ k) +
        (mu / 2) * ‖f (θ k) - ξ k‖ ^ 2 ≤ C_top := hℒ_le k
    have hquad_le : (mu / 2) * ‖f (θ k) - ξ k‖ ^ 2 ≤ C_top - ℓ (f θ_min) := by
      linarith [mul_nonneg hlam (concatNuclearFun_nonneg X₁ (ξ k))]
    have hsq_le : ‖f (θ k) - ξ k‖ ^ 2 ≤ M_quad := by
      have hmul := mul_le_mul_of_nonneg_left hquad_le (div_pos zero_lt_two hmu).le
      have hcancel : (2 / mu) * ((mu / 2) * ‖f (θ k) - ξ k‖ ^ 2) = ‖f (θ k) - ξ k‖ ^ 2 := by
        field_simp [hmu.ne']
      exact (hcancel ▸ hmul).trans (le_max_right 0 _)
    have hdiff_le : ‖f (θ k) - ξ k‖ ≤ Real.sqrt M_quad := by
      rw [← Real.sqrt_sq (norm_nonneg (f (θ k) - ξ k))]
      exact Real.sqrt_le_sqrt hsq_le
    have htri : ‖ξ k‖ ≤ ‖f (θ k)‖ + ‖f (θ k) - ξ k‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (f (θ k)) (f (θ k) - ξ k)
    dsimp [R_ξ]; linarith
  have hξ_bdd : Bornology.IsBounded (Set.range ξ) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R_ξ, ?_⟩
    rintro _ ⟨k, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hξ_norm k
  obtain ⟨R_θ, hR_θ⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Θ)).mp hθ_bdd
  refine ⟨hξ_bdd, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|R_θ| + |R_ξ|, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hθk : ‖θ k‖ ≤ |R_θ| :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_θ ⟨k, rfl⟩ : ‖θ k‖ ≤ R_θ).trans
      (le_abs_self R_θ)
  have hξk : ‖ξ k‖ ≤ |R_ξ| := (hξ_norm k).trans (le_abs_self R_ξ)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖θ k‖ ^ 2 + ‖ξ k‖ ^ 2 ≤ (|R_θ| + |R_ξ|) ^ 2
  nlinarith [norm_nonneg (θ k), norm_nonneg (ξ k)]

end Boundedness

/-! ### 4. Inexact and Exact KŁ Finite-Length Global Convergence (Theorem 3.4 & Remark 3.1) -/

section KLConvergence

/-- Inexact Kurdyka–Łojasiewicz finite-length global convergence: under the subdifferential
Kurdyka–Łojasiewicz property of `dnnPenaltyObj`, `C^1` loss `ℓ`, locally Lipschitz network `f`,
bounded parameter iterates `Set.range θ`, and an approximate gradient-like descent sequence
`(θ, ξ)` whose descent error `e₁` satisfies `Summable (fun k ↦ k * (e₁ k ^ 2)^(1 - 1/q))` for some
`q > 1`, the auxiliary sequence `ξ` has finite length `Summable (fun k ↦ ‖ξ (k+1) - ξ k‖)` and
converges globally to some `ξ_star`, parameter cluster points exist, and every parameter cluster
point `θ_star` pairs with `ξ_star` to form a Mordukhovich critical point of `dnnPenaltyObj`. -/
theorem inexact_dnnAltMin_kl_convergence {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ}
    {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ} {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} {e₁ e₂ : ℕ → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hρ : 0 < ρ) (hℓ : ContDiff ℝ 1 ℓ)
    (hf : ∀ θ₀ : Θ, ∃ (K : ℝ≥0) (V : Set Θ), V ∈ 𝓝 θ₀ ∧ LipschitzOnWith K f V)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)))
    (hseq : IsApproxGradLikeDescentSeq (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) mu ρ θ ξ e₁ e₂)
    (hθ_bdd : Bornology.IsBounded (Set.range θ))
    (he₁_wsum : ∃ q > (1 : ℝ), Summable (fun k : ℕ ↦ (k : ℝ) * ((e₁ k) ^ 2) ^ (1 - 1 / q))) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : Matrix n c ℝ, Tendsto ξ atTop (𝓝 ξ_star) ∧
        (∃ θ_star : Θ, MapClusterPt θ_star atTop θ) ∧
        ∀ θ_star : Θ, MapClusterPt θ_star atTop θ →
          (0 : WithLp 2 (Θ × Matrix n c ℝ) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff
              (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal))
              (WithLp.toLp 2 (θ_star, ξ_star)) := by
  rcases he₁_wsum with ⟨q, hq, hwsum⟩
  have hℒ_cont : Continuous (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) :=
    continuous_dnnPenaltyObj X₁ lam mu hℓ.continuous (continuous_of_locally_lipschitz hf)
  obtain ⟨hξ_bdd, hjoint_bdd⟩ := isBounded_range_xi_of_isBounded_range_theta X₁ hlam hmu
    hℓ.continuous (continuous_of_locally_lipschitz hf) hθ_bdd hseq.1 hseq.2.2.1 hseq.2.2.2.2.1
  let em := matrixFrobEquiv n c
  let e_swap : (EuclideanSpace ℝ (n × c) × Θ) ≃L[ℝ] WithLp 2 (Θ × Matrix n c ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (n × c)) Θ).trans
      (((WithLp.prodContinuousLinearEquiv 2 ℝ Θ (EuclideanSpace ℝ (n × c))).symm).trans
        (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ Θ) em.symm).toContinuousLinearEquiv)
  have he_swap_apply : ∀ (v : EuclideanSpace ℝ (n × c)) (θ₀ : Θ),
      e_swap (v, θ₀) = WithLp.toLp 2 (θ₀, em.symm v) := fun _ _ ↦ rfl
  have he_swap_norm : ∀ p : EuclideanSpace ℝ (n × c) × Θ, ‖e_swap p‖ ≤ 2 * ‖p‖ := fun p ↦ by
    rw [he_swap_apply]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.2‖ ^ 2 + ‖em.symm p.1‖ ^ 2 ≤ (2 * ‖p‖) ^ 2
    rw [em.symm.norm_map]
    nlinarith [norm_fst_le p, norm_snd_le p, norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]
  let E : (EuclideanSpace ℝ (n × c) × Θ) → EReal :=
    (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)) ∘ e_swap
  have hE_kl : VariationalAnalysis.IsSubdiffKLFun E :=
    (VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv e_swap).mpr hkl
  let L_swap : (EuclideanSpace ℝ (n × c) × Θ) →L[ℝ] WithLp 2 (Θ × Matrix n c ℝ) := e_swap
  let b : ℝ := 2 * (|mu| * ρ)
  let μ_seq : ℕ → ℝ := fun k ↦ 2 * e₂ k
  let zE : ℕ → EuclideanSpace ℝ (n × c) := fun k ↦ em (ξ k)
  obtain ⟨R_ξ, hR_ξ⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Matrix n c ℝ)).mp hξ_bdd
  obtain ⟨R_θ, hR_θ⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Θ)).mp hθ_bdd
  have hprod_bdd : Bornology.IsBounded (Set.range (fun k ↦ (zE (k + 1), θ (k + 1)))) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max R_ξ R_θ, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max
      (by rw [em.norm_map]; simpa [Metric.mem_closedBall, dist_zero_right] using hR_ξ ⟨k + 1, rfl⟩)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_θ ⟨k + 1, rfl⟩)
  have hnorm_zE : ∀ k, ‖zE (k + 1) - zE k‖ = ‖ξ k - ξ (k + 1)‖ := fun k ↦ by
    dsimp [zE]; rw [← map_sub, em.norm_map, norm_sub_rev]
  have he_pt : ∀ k, e_swap (zE k, θ k) = WithLp.toLp 2 (θ k, ξ k) := fun k ↦ by
    rw [he_swap_apply, LinearIsometryEquiv.symm_apply_apply]
  have hH1 : ∀ k ≥ 1, E (zE (k + 1), θ (k + 1)) +
      (((mu / 2) * ‖zE (k + 1) - zE k‖ ^ 2 : ℝ) : EReal) ≤
      E (zE k, θ (k - 1 + 1)) + (((e₁ k) ^ 2 : ℝ) : EReal) := fun k hk ↦ by
    rw [Nat.sub_add_cancel hk]
    dsimp only [E, Function.comp_apply]
    rw [he_pt (k + 1), he_pt k, hnorm_zE k, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hseq.2.2.2.2.1 k]
  have hH2 : ∀ k : ℕ, ∃ ζ ∈ VariationalAnalysis.limitingSubdiff E (zE (k + 1), θ (k + 1)),
      ‖ζ‖ ≤ b * ‖zE (k + 1) - zE k‖ + μ_seq k := fun k ↦ by
    obtain ⟨W, hW_mem, hW_bd⟩ := hseq.2.2.2.2.2.1 k
    let ζ := W.comp L_swap
    have hζ_mem : ζ ∈ VariationalAnalysis.limitingSubdiff E (zE (k + 1), θ (k + 1)) :=
      (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e_swap).mpr
        ((he_pt (k + 1)).symm ▸ hW_mem)
    have hζ_2W : ‖ζ‖ ≤ 2 * ‖W‖ :=
      ζ.opNorm_le_bound (mul_nonneg zero_le_two (norm_nonneg W)) fun p ↦
        (W.le_opNorm (e_swap p)).trans <|
          (mul_le_mul_of_nonneg_left (he_swap_norm p) (norm_nonneg W)).trans_eq (by ring)
    refine ⟨ζ, hζ_mem, ?_⟩
    rw [hnorm_zE k]; dsimp [b, μ_seq]; linarith
  have hH3 : ∀ (p : EuclideanSpace ℝ (n × c) × Θ) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (fun j ↦ (zE (σ j + 1), θ (σ j + 1))) atTop (𝓝 p) →
      E p ≠ ⊤ ∧ Tendsto (fun j ↦ (E (zE (σ j + 1), θ (σ j + 1))).toReal) atTop
        (𝓝 (E p).toReal) := fun p _ _ hlim ↦
    ⟨EReal.coe_ne_top _, (((hℒ_cont.comp e_swap.continuous).tendsto p).comp hlim).congr
      fun _ ↦ by simp [E, Function.comp_apply, EReal.toReal_coe]⟩
  obtain ⟨hsumm_E, zE_star, hzE_lim⟩ :=
    VariationalAnalysis.summable_norm_sub_and_tendsto_of_inexact_kl_descent
      (E := E) (z := zE) (u := fun k ↦ θ (k + 1)) (ν := fun k ↦ (e₁ k) ^ 2) (μ := μ_seq)
      (a := mu / 2) (b := b) (q := q) (fun _ ↦ EReal.coe_ne_bot _) hE_kl (half_pos hmu)
      (mul_pos zero_lt_two (mul_pos (abs_pos.mpr hmu.ne') hρ)) hq (fun _ ↦ sq_nonneg _)
      (fun k ↦ mul_nonneg zero_le_two (hseq.2.1 k)) (hseq.2.2.2.1.mul_left 2) hwsum hprod_bdd
      (fun _ ↦ EReal.coe_ne_top _) hH1 hH2 hH3
  have hsumm : Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) :=
    hsumm_E.congr fun _ ↦ by dsimp [zE]; rw [← map_sub, em.norm_map]
  let ξ_star : Matrix n c ℝ := em.symm zE_star
  have hξ_lim : Tendsto ξ atTop (𝓝 ξ_star) :=
    ((em.symm.continuous.tendsto zE_star).comp hzE_lim).congr fun _ ↦ by simp [zE]
  let J := LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ Θ) em
  have hℒ_bdd_below : BddBelow (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu ''
      Set.range (fun k ↦ WithLp.toLp 2 (θ k, ξ k))) := by
    obtain ⟨R_J, hR_J⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (Θ × Matrix n c ℝ))).mp hjoint_bdd
    have hJ_bdd : Bornology.IsBounded (Set.range (fun k ↦ J (WithLp.toLp 2 (θ k, ξ k)))) :=
      (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R_J, by
        rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, J.norm_map]
        simpa [Metric.mem_closedBall, dist_zero_right] using hR_J ⟨k, rfl⟩⟩
    refine (hJ_bdd.isCompact_closure.image (hℒ_cont.comp J.symm.continuous)).bddBelow.mono ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨J (WithLp.toLp 2 (θ k, ξ k)), subset_closure ⟨k, rfl⟩, by simp [Function.comp_apply]⟩
  have hstat := (approxGradLikeDescentSeq_stationarity hseq hmu hℒ_bdd_below).2.2
  obtain ⟨θ₀_star, hθ₀_star⟩ := PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hθ_bdd
  refine ⟨hsumm, ξ_star, hξ_lim, ⟨θ₀_star, hθ₀_star⟩, fun θ_star hθ_cl ↦ ?_⟩
  obtain ⟨σ, hσ_mono, hσ_θ⟩ :=
    (PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq (z := θ) (x := θ_star)).mp hθ_cl
  have hc : Continuous (fun p : Θ × Matrix n c ℝ ↦ WithLp.toLp 2 p) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Θ (Matrix n c ℝ)).symm.continuous
  have hjoint_sub : Tendsto (fun j ↦ WithLp.toLp 2 (θ (σ j), ξ (σ j))) atTop
      (𝓝 (WithLp.toLp 2 (θ_star, ξ_star))) :=
    (hc.tendsto (θ_star, ξ_star)).comp (hσ_θ.prodMk_nhds (hξ_lim.comp hσ_mono.tendsto_atTop))
  exact hstat _ (hjoint_sub.mapClusterPt.of_comp hσ_mono.tendsto_atTop)

/-- Inexact Kurdyka–Łojasiewicz finite-length global convergence under `∑ k * e₁ k < ∞`:
convenient `q = 2` specialization of `inexact_dnnAltMin_kl_convergence` when
`Summable (fun k ↦ k * e₁ k)` holds. -/
theorem inexact_dnnAltMin_kl_convergence_of_weighted_summable {Θ n m c : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ} {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ}
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} {e₁ e₂ : ℕ → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hρ : 0 < ρ) (hℓ : ContDiff ℝ 1 ℓ)
    (hf : ∀ θ₀ : Θ, ∃ (K : ℝ≥0) (V : Set Θ), V ∈ 𝓝 θ₀ ∧ LipschitzOnWith K f V)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal)))
    (hseq : IsApproxGradLikeDescentSeq (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu) mu ρ θ ξ e₁ e₂)
    (hθ_bdd : Bornology.IsBounded (Set.range θ))
    (he₁_wsum : Summable (fun k : ℕ ↦ (k : ℝ) * e₁ k)) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : Matrix n c ℝ, Tendsto ξ atTop (𝓝 ξ_star) ∧
        (∃ θ_star : Θ, MapClusterPt θ_star atTop θ) ∧
        ∀ θ_star : Θ, MapClusterPt θ_star atTop θ →
          (0 : WithLp 2 (Θ × Matrix n c ℝ) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff
              (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal))
              (WithLp.toLp 2 (θ_star, ξ_star)) := by
  refine inexact_dnnAltMin_kl_convergence hlam hmu hρ hℓ hf hkl hseq hθ_bdd
    ⟨2, by norm_num, he₁_wsum.congr fun k ↦ ?_⟩
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq (hseq.1 k)]

/-- Alternating-minimization finite-length global convergence on a regularity region `U`: under
`SatisfiesDnnAssumptionsOn ℓ X₁ f lam mu ρ U`, `0 ≤ lam`, `0 < mu`, an alternating-minimization
sequence `IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ` remaining in `U` for `k + 1`, and bounded parameter
iterates `Bornology.IsBounded (Set.range θ)`, `{ξ^k}` has finite length and converges globally to
some `ξ_star`, parameter cluster points exist, and every parameter cluster point `θ_star` satisfies
`0 ∈ limitingSubdiff ℒ (θ_star, ξ_star)`. -/
theorem dnnAltMin_kl_convergence_on {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ}
    {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ} {U : Set (WithLp 2 (Θ × Matrix n c ℝ))}
    {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ} (hass : SatisfiesDnnAssumptionsOn ℓ X₁ f lam mu ρ U)
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hseq : IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ)
    (hu_mem : ∀ k : ℕ, WithLp.toLp 2 (θ (k + 1), ξ (k + 1)) ∈ U)
    (hθ_bdd : Bornology.IsBounded (Set.range θ)) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : Matrix n c ℝ, Tendsto ξ atTop (𝓝 ξ_star) ∧
        (∃ θ_star : Θ, MapClusterPt θ_star atTop θ) ∧
        ∀ θ_star : Θ, MapClusterPt θ_star atTop θ →
          (0 : WithLp 2 (Θ × Matrix n c ℝ) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff
              (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal))
              (WithLp.toLp 2 (θ_star, ξ_star)) :=
  inexact_dnnAltMin_kl_convergence_of_weighted_summable hlam hmu hass.2.2.2.2.1 hass.1
    hass.2.2.2.1 hass.2.2.1 (isApproxGradLikeDescentSeq_of_isDnnAltMinSeq hass hlam hseq hu_mem)
    hθ_bdd (by simp)

/-- Global alternating-minimization finite-length Kurdyka–Łojasiewicz convergence: under global
`SatisfiesDnnAssumptions ℓ X₁ f lam mu ρ`, `0 ≤ lam`, `0 < mu`, an alternating-minimization
sequence `IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ`, and bounded parameter iterates
`Bornology.IsBounded (Set.range θ)`, `{ξ^k}` has finite length and converges globally to `ξ_star`,
parameter cluster points exist, and every parameter cluster point `θ_star` yields a critical point
`(θ_star, ξ_star)` of `dnnPenaltyObj`. -/
theorem dnnAltMin_kl_convergence {Θ n m c : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype c] [DecidableEq c] {ℓ : Matrix n c ℝ → ℝ} {X₁ : Matrix n m ℝ}
    {f : Θ → Matrix n c ℝ} {lam mu ρ : ℝ} {θ : ℕ → Θ} {ξ : ℕ → Matrix n c ℝ}
    (hass : SatisfiesDnnAssumptions ℓ X₁ f lam mu ρ) (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hseq : IsDnnAltMinSeq ℓ X₁ f lam mu θ ξ) (hθ_bdd : Bornology.IsBounded (Set.range θ)) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : Matrix n c ℝ, Tendsto ξ atTop (𝓝 ξ_star) ∧
        (∃ θ_star : Θ, MapClusterPt θ_star atTop θ) ∧
        ∀ θ_star : Θ, MapClusterPt θ_star atTop θ →
          (0 : WithLp 2 (Θ × Matrix n c ℝ) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff
              (fun w ↦ (dnnPenaltyObj (ℓ ∘ f) X₁ f lam mu w : EReal))
              (WithLp.toLp 2 (θ_star, ξ_star)) :=
  dnnAltMin_kl_convergence_on (by rwa [satisfiesDnnAssumptions_def] at hass) hlam hmu hseq
    (fun _ ↦ mem_univ _) hθ_bdd

end KLConvergence

/-! ### 5. Non-Degenerate Intended-Domain Sinusoidal Cross-Entropy DNN Witness -/

section Witness

noncomputable section

private def entryProjCLM (n c : Type*) (i : n) (j : c) :
    Matrix n c ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma analyticAt_sqrt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : AnalyticAt ℝ g x) (hpos : 0 < g x) :
    AnalyticAt ℝ (fun z ↦ Real.sqrt (g z)) x := by
  have hev : (fun z ↦ Real.sqrt (g z)) =ᶠ[𝓝 x] fun z ↦ Real.exp ((1 / 2 : ℝ) * Real.log (g z)) := by
    filter_upwards [hg.continuousAt.eventually (Ioi_mem_nhds hpos)] with z hz
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz, mul_comm]
  exact ((analyticAt_const.mul (AnalyticAt.comp (analyticAt_log hpos) hg)).rexp').congr hev.symm

private lemma trace_psdSqrt_fin_two {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosSemidef) :
    (psdSqrt P).trace = Real.sqrt (P.trace + 2 * Real.sqrt P.det) := by
  let S := psdSqrt P
  have hS_psd : S.PosSemidef := posSemidef_psdSqrt P
  have hS_sq : S * S = P := psdSqrt_mul_self hP
  have hdet_eq : S.det = Real.sqrt P.det :=
    (sq_eq_sq₀ hS_psd.det_nonneg (Real.sqrt_nonneg _)).mp
      (by rw [sq, ← Matrix.det_mul, hS_sq, Real.sq_sqrt hP.det_nonneg])
  have htr_sq : S.trace ^ 2 = (S * S).trace + 2 * S.det := by
    rw [Matrix.trace_fin_two S, Matrix.trace_fin_two (S * S), Matrix.det_fin_two S]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hS_sq, hdet_eq] at htr_sq
  exact (sq_eq_sq₀ hS_psd.trace_nonneg (Real.sqrt_nonneg _)).mp
    (htr_sq.trans (Real.sq_sqrt (by linarith [sq_nonneg S.trace])).symm)

private lemma det_one_add_mul_transpose_fin_two (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Z * Zᵀ).det = 1 + (Z 0 0 ^ 2 + Z 0 1 ^ 2 + Z 1 0 ^ 2 + Z 1 1 ^ 2) +
      (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0) ^ 2 := by
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h01, h10]; ring

private lemma trace_one_add_mul_transpose_fin_two (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Z * Zᵀ).trace = 2 + Z 0 0 ^ 2 + Z 0 1 ^ 2 + Z 1 0 ^ 2 + Z 1 1 ^ 2 := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte]; ring

private lemma concatNuclearFun_one_fin_two_eq (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    concatNuclearFun (c := Fin 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) Z =
      Real.sqrt ((1 + Z * Zᵀ).trace + 2 * Real.sqrt (1 + Z * Zᵀ).det) := by
  have hP_psd : (1 + Z * Zᵀ).PosSemidef := Matrix.PosDef.one.posSemidef.add
    (by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.posSemidef_self_mul_conjTranspose Z)
  rw [concatNuclearFun_def, nuclearNorm_eq_trace_psdSqrt_mul_transpose, fromCols_mul_transpose,
    Matrix.transpose_one, Matrix.mul_one, trace_psdSqrt_fin_two hP_psd]

private lemma analyticOnNhd_concatNuclearFun_one_fin_two :
    AnalyticOnNhd ℝ (concatNuclearFun (c := Fin 2) (1 : Matrix (Fin 2) (Fin 2) ℝ)) Set.univ := by
  intro ξ _
  rw [funext concatNuclearFun_one_fin_two_eq]
  have hp (i j : Fin 2) := (entryProjCLM (Fin 2) (Fin 2) i j).analyticAt ξ
  have hdet_an : AnalyticAt ℝ (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 + Z * Zᵀ).det) ξ := by
    rw [funext det_one_add_mul_transpose_fin_two]
    exact (analyticAt_const.add (((((hp 0 0).pow 2).add ((hp 0 1).pow 2)).add
      ((hp 1 0).pow 2)).add ((hp 1 1).pow 2))).add
      ((((hp 0 0).mul (hp 1 1)).sub ((hp 0 1).mul (hp 1 0))).pow 2)
  have htr_an : AnalyticAt ℝ (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 + Z * Zᵀ).trace) ξ := by
    rw [funext trace_one_add_mul_transpose_fin_two]
    exact (((analyticAt_const.add ((hp 0 0).pow 2)).add ((hp 0 1).pow 2)).add
      ((hp 1 0).pow 2)).add ((hp 1 1).pow 2)
  have hdet_pos : 0 < (1 + ξ * ξᵀ).det := by rw [det_one_add_mul_transpose_fin_two ξ]; positivity
  have hout_pos : 0 < (1 + ξ * ξᵀ).trace + 2 * Real.sqrt (1 + ξ * ξᵀ).det := by
    have htr_pos : 0 < (1 + ξ * ξᵀ).trace := by
      rw [trace_one_add_mul_transpose_fin_two ξ]; positivity
    linarith [Real.sqrt_nonneg (1 + ξ * ξᵀ).det]
  exact analyticAt_sqrt_comp
    (htr_an.add (analyticAt_const.mul (analyticAt_sqrt_comp hdet_an hdet_pos))) hout_pos

private def sinEucNet (θ : EuclideanSpace ℝ (Fin 2 × Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Real.sin (θ.ofLp (i, j))

private lemma analyticOnNhd_sinEucNet : AnalyticOnNhd ℝ sinEucNet Set.univ := by
  intro θ _
  have hsum : sinEucNet = fun w : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
      Real.sin (EuclideanSpace.proj (0, 0) w) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
      Real.sin (EuclideanSpace.proj (0, 1) w) • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ) +
      Real.sin (EuclideanSpace.proj (1, 0) w) • Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ) +
      Real.sin (EuclideanSpace.proj (1, 1) w) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) := by
    ext w i j; fin_cases i <;> fin_cases j <;> simp [sinEucNet, Matrix.single]
  rw [hsum]
  have hs (i j : Fin 2) := (AnalyticAt.comp Real.analyticAt_sin
    ((EuclideanSpace.proj (i, j)).analyticAt θ)).smul
    (analyticAt_const (v := Matrix.single i j (1 : ℝ)))
  exact (((hs 0 0).add (hs 0 1)).add (hs 1 0)).add (hs 1 1)

private lemma lipschitzWith_sinEucNet : LipschitzWith 1 sinEucNet := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro θ₁ θ₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.frobeniusBilin_apply, Matrix.sub_apply, sinEucNet, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h1 := Real.lipschitzWith_sin.dist_le_mul (θ₁.ofLp (i, j)) (θ₂.ofLp (i, j))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, sq_abs] at hsq
  have h2 : ‖(θ₁ - θ₂).ofLp (i, j)‖ ^ 2 = (θ₁.ofLp (i, j) - θ₂.ofLp (i, j)) ^ 2 := by
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  linarith [sq (Real.sin (θ₁.ofLp (i, j)) - Real.sin (θ₂.ofLp (i, j)))]

private lemma exists_in_Icc_neg_pi_pi_sin_eq (x : ℝ) :
    ∃ y ∈ Set.Icc (-Real.pi) Real.pi, Real.sin y = Real.sin x := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  let n : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  let y : ℝ := x - (n : ℝ) * (2 * Real.pi)
  have hlb := (le_div_iff₀ h2pi).mp (Int.floor_le ((x + Real.pi) / (2 * Real.pi)))
  have hub := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi)))
  exact ⟨y, ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩, Real.sin_sub_int_mul_two_pi x n⟩

private lemma exists_isMinOn_dnnThetaSubproblem_sinEucNet
    (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ) (hℓ : Continuous ℓ) (mu : ℝ)
    (ξ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ θ_star : EuclideanSpace ℝ (Fin 2 × Fin 2), ‖θ_star‖ ≤ 2 * Real.pi ∧
      IsMinOn (dnnThetaSubproblem (ℓ ∘ sinEucNet) sinEucNet mu ξ) Set.univ θ_star := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) (2 * Real.pi)
  have hf_cont : Continuous sinEucNet := lipschitzWith_sinEucNet.continuous
  have hobj_cont : Continuous (dnnThetaSubproblem (ℓ ∘ sinEucNet) sinEucNet mu ξ) := by
    rw [funext (dnnThetaSubproblem_def (ℓ ∘ sinEucNet) sinEucNet mu ξ)]
    exact (hℓ.comp hf_cont).add (continuous_const.mul (((hf_cont.sub continuous_const).norm).pow 2))
  obtain ⟨θ_star, hθ_in, hmin_B⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) (2 * Real.pi)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by linarith [Real.pi_pos])⟩ hobj_cont.continuousOn
  refine ⟨θ_star, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hθ_in, fun θ _ ↦ ?_⟩
  choose g hg_mem hg_sin using fun p : Fin 2 × Fin 2 ↦ exists_in_Icc_neg_pi_pi_sin_eq (θ.ofLp p)
  let θ_red : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 g
  have hred_mem : θ_red ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith [Real.pi_pos])).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hsq_p (p : Fin 2 × Fin 2) : g p ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs (g p), ← sq_abs Real.pi]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_le.mpr (hg_mem p)).trans (le_abs_self Real.pi)) 2
    nlinarith [hsq_p (0, 0), hsq_p (0, 1), hsq_p (1, 0), hsq_p (1, 1)]
  have hsin_eq : sinEucNet θ_red = sinEucNet θ := Matrix.ext fun i j ↦ hg_sin (i, j)
  exact (hmin_B hred_mem).trans_eq (by simp [dnnThetaSubproblem_def, hsin_eq])

private lemma not_isMinOn_thetaSubproblem_zero_of_sin_eq_zero
    {θ₁ : EuclideanSpace ℝ (Fin 2 × Fin 2)} (hf0 : sinEucNet θ₁ = 0) :
    ¬ IsMinOn (dnnThetaSubproblem (crossEntropyMatrixLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) ∘
        sinEucNet) sinEucNet 1 0) Set.univ θ₁ := by
  intro hmin
  let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
  let e₀₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 (Pi.single (0, 0) (1 : ℝ))
  have he_00 : e₀₀.ofLp (0, 0) = 1 := by simp [e₀₀]
  have he_01 : e₀₀.ofLp (0, 1) = 0 := by simp [e₀₀]
  have he_10 : e₀₀.ofLp (1, 0) = 0 := by simp [e₀₀]
  have he_11 : e₀₀.ofLp (1, 1) = 0 := by simp [e₀₀]
  let ψ : ℝ → ℝ := fun t ↦
    dnnThetaSubproblem (crossEntropyMatrixLoss Y ∘ sinEucNet) sinEucNet 1 0 (t • e₀₀)
  have hψ_formula (t : ℝ) : ψ t = (1 / 2 : ℝ) * (-Real.sin t +
      Real.log (Real.exp (Real.sin t) + 1) + Real.log 2 + Real.sin t ^ 2) := by
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    have hnorm : ‖sinEucNet (t • e₀₀) - (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = Real.sin t ^ 2 := by
      rw [sub_zero, ← Matrix.frobeniusBilin_self_eq_norm_sq]
      simp only [Matrix.frobeniusBilin_apply, Fin.sum_univ_two, sinEucNet, Matrix.of_apply,
        PiLp.smul_apply, smul_eq_mul, he_00, he_01, he_10, he_11, mul_one, mul_zero, Real.sin_zero]
      ring
    have hce : crossEntropyMatrixLoss Y (sinEucNet (t • e₀₀)) =
        (1 / 2 : ℝ) * (-Real.sin t + Real.log (Real.exp (Real.sin t) + 1) + Real.log 2) := by
      simp only [crossEntropyMatrixLoss_def, crossEntropySampleLoss_def, Finset.logSumExp_def,
        Y, Fintype.card_fin, Fin.sum_univ_two, sinEucNet, Matrix.of_apply, Matrix.one_apply,
        PiLp.smul_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, h01, h10, he_00, he_01, he_10, he_11,
        mul_one, mul_zero, Real.sin_zero, Real.exp_zero]; norm_num
    dsimp only [ψ]; rw [dnnThetaSubproblem_def, Function.comp_apply, hnorm, hce]; ring
  have hψ0 : ψ 0 = dnnThetaSubproblem (crossEntropyMatrixLoss Y ∘ sinEucNet) sinEucNet 1 0 θ₁ := by
    have hf_s0 : sinEucNet ((0 : ℝ) • e₀₀) = 0 := Matrix.ext fun _ _ ↦ by simp [sinEucNet]
    dsimp only [ψ]
    rw [dnnThetaSubproblem_def, dnnThetaSubproblem_def, Function.comp_apply, Function.comp_apply,
      hf_s0, hf0]
  have hψ_min : IsLocalMin ψ 0 := Eventually.of_forall fun t ↦ hψ0.trans_le (hmin (mem_univ _))
  have hsin0 : HasDerivAt Real.sin 1 0 := by simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hexp : HasDerivAt (fun t ↦ Real.exp (Real.sin t) + 1) 1 0 := by
    simpa [Real.sin_zero, Real.exp_zero] using
      ((Real.hasDerivAt_exp (Real.sin 0)).comp 0 hsin0).add_const (1 : ℝ)
  have hlog : HasDerivAt (fun t ↦ Real.log (Real.exp (Real.sin t) + 1)) ((1 + 1)⁻¹ : ℝ) 0 := by
    have hc := (Real.hasDerivAt_log (by rw [Real.sin_zero, Real.exp_zero]; norm_num)).comp 0 hexp
    rwa [Real.sin_zero, Real.exp_zero, mul_one] at hc
  have hsq : HasDerivAt (fun t ↦ Real.sin t * Real.sin t) 0 0 := by
    convert HasDerivAt.mul (c := Real.sin) (d := Real.sin) hsin0 hsin0 using 1
    simp [Real.sin_zero]
  have hψ_deriv : HasDerivAt ψ (-1 / 4 : ℝ) 0 := by
    have h1 := HasDerivAt.add (f := fun t ↦ -Real.sin t)
      (g := fun t ↦ Real.log (Real.exp (Real.sin t) + 1)) hsin0.neg hlog
    have h3 := HasDerivAt.add (f := fun t ↦ -Real.sin t + Real.log (Real.exp (Real.sin t) + 1) +
      Real.log 2) (g := fun t ↦ Real.sin t * Real.sin t) (h1.add_const (Real.log 2)) hsq
    have hfn : ψ = fun t ↦ (1 / 2 : ℝ) * (-Real.sin t + Real.log (Real.exp (Real.sin t) + 1) +
        Real.log 2 + Real.sin t * Real.sin t) := funext fun t ↦ by rw [hψ_formula t, sq]
    rw [hfn]; convert h3.const_mul (1 / 2 : ℝ) using 1; norm_num
  have hzero : (-1 / 4 : ℝ) = 0 := hψ_min.hasDerivAt_eq_zero hψ_deriv
  norm_num at hzero

private lemma not_isMinOn_xiSubproblem_zero {Z : Matrix (Fin 2) (Fin 2) ℝ} (hZ : Z ≠ 0) :
    ¬ IsMinOn (dnnXiSubproblem (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 Z) Set.univ 0 := by
  intro hmin
  have hZ_pos : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZ)
  let s : ℝ := Z 0 0 ^ 2 + Z 0 1 ^ 2 + Z 1 0 ^ 2 + Z 1 1 ^ 2
  let d : ℝ := (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0) ^ 2
  let χ : ℝ → ℝ := fun t ↦ dnnXiSubproblem (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 Z (t • Z)
  have hχ_eq (t : ℝ) : χ t =
      Real.sqrt ((2 + t ^ 2 * s) + 2 * Real.sqrt (1 + t ^ 2 * s + t ^ 4 * d)) +
        (1 / 2 : ℝ) * ((1 - t) ^ 2 * ‖Z‖ ^ 2) := by
    have htr : (1 + (t • Z) * (t • Z)ᵀ).trace = 2 + t ^ 2 * s := by
      rw [trace_one_add_mul_transpose_fin_two]; simp only [Matrix.smul_apply, smul_eq_mul, s]; ring
    have hdet : (1 + (t • Z) * (t • Z)ᵀ).det = 1 + t ^ 2 * s + t ^ 4 * d := by
      rw [det_one_add_mul_transpose_fin_two]; simp only [Matrix.smul_apply, smul_eq_mul, s, d]; ring
    have hnorm : ‖Z - t • Z‖ ^ 2 = (1 - t) ^ 2 * ‖Z‖ ^ 2 := by
      rw [show Z - t • Z = (1 - t) • Z by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    dsimp only [χ]
    rw [dnnXiSubproblem_def, one_mul, concatNuclearFun_one_fin_two_eq, htr, hdet, hnorm]
  have hχ_min : IsLocalMin χ 0 := Eventually.of_forall fun t ↦
    (show χ 0 = dnnXiSubproblem 1 1 1 Z 0 by simp [χ]).trans_le (hmin (mem_univ (t • Z)))
  have hid0 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have ht2 : HasDerivAt (fun t : ℝ ↦ t * t) 0 0 := by
    convert HasDerivAt.mul (c := fun t : ℝ ↦ t) (d := fun t : ℝ ↦ t) hid0 hid0 using 1; norm_num
  have ht4 : HasDerivAt (fun t : ℝ ↦ (t * t) * (t * t)) 0 0 := by
    convert HasDerivAt.mul (c := fun t : ℝ ↦ t * t) (d := fun t : ℝ ↦ t * t) ht2 ht2 using 1
    norm_num
  have hdet_d : HasDerivAt (fun t : ℝ ↦ 1 + (t * t) * s + ((t * t) * (t * t)) * d) 0 0 := by
    convert HasDerivAt.add (f := fun t : ℝ ↦ 1 + (t * t) * s)
      (g := fun t : ℝ ↦ ((t * t) * (t * t)) * d) ((ht2.mul_const s).const_add 1)
      (ht4.mul_const d) using 1; ring
  have hsqrt1 : HasDerivAt
      (fun t : ℝ ↦ Real.sqrt (1 + (t * t) * s + ((t * t) * (t * t)) * d)) 0 0 := by
    convert hdet_d.sqrt (by norm_num) using 1; norm_num
  have houter_in : HasDerivAt (fun t : ℝ ↦ (2 + (t * t) * s) +
      2 * Real.sqrt (1 + (t * t) * s + ((t * t) * (t * t)) * d)) 0 0 := by
    convert HasDerivAt.add (f := fun t : ℝ ↦ 2 + (t * t) * s)
      (g := fun t : ℝ ↦ 2 * Real.sqrt (1 + (t * t) * s + ((t * t) * (t * t)) * d))
      ((ht2.mul_const s).const_add 2) (hsqrt1.const_mul 2) using 1; ring
  have hnuc_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((2 + (t * t) * s) +
      2 * Real.sqrt (1 + (t * t) * s + ((t * t) * (t * t)) * d))) 0 0 := by
    convert houter_in.sqrt (by norm_num) using 1; norm_num
  have h1mt : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
    convert HasDerivAt.sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
      (hasDerivAt_const 0 1) hid0 using 1; norm_num
  have hquad_d : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (((1 - t) * (1 - t)) * ‖Z‖ ^ 2))
      (-(‖Z‖ ^ 2)) 0 := by
    convert (((HasDerivAt.mul (c := fun t : ℝ ↦ 1 - t) (d := fun t : ℝ ↦ 1 - t)
      h1mt h1mt).mul_const (‖Z‖ ^ 2)).const_mul (1 / 2 : ℝ)) using 1; ring
  have hχ_deriv : HasDerivAt χ (-(‖Z‖ ^ 2)) 0 := by
    have hfn : χ = fun t ↦ Real.sqrt ((2 + (t * t) * s) +
        2 * Real.sqrt (1 + (t * t) * s + ((t * t) * (t * t)) * d)) +
        (1 / 2 : ℝ) * (((1 - t) * (1 - t)) * ‖Z‖ ^ 2) := funext fun t ↦ by rw [hχ_eq t]; ring_nf
    rw [hfn]
    convert HasDerivAt.add
      (f := fun t : ℝ ↦ Real.sqrt ((2 + (t * t) * s) +
        2 * Real.sqrt (1 + (t * t) * s + ((t * t) * (t * t)) * d)))
      (g := fun t : ℝ ↦ (1 / 2 : ℝ) * (((1 - t) * (1 - t)) * ‖Z‖ ^ 2)) hnuc_d hquad_d using 1; ring
  linarith [hχ_min.hasDerivAt_eq_zero hχ_deriv]

/-- Non-degenerate intended-domain witness for `dnnAltMin_kl_convergence`: on `2 × 2`
sample/feature/class matrices (`n = Fin 2`, `m = Fin 2`, `c = Fin 2`) with parameter space
`Θ = EuclideanSpace ℝ (Fin 2 × Fin 2)`, one-hot multi-class cross-entropy loss
`crossEntropyMatrixLoss Y` (`Y = 1`), full-rank data unfolding `X₁ = 1`, `lam = 1`, `mu = 1`, and
nonlinear sinusoidal feature network `f(θ)_{i,j} = sin(θ_{i,j})`, all global hypotheses
`SatisfiesDnnAssumptions` hold, an exact bounded alternating-minimization sequence `(θ, ξ)`
initialized at `(0, 0)` exists, the first iterate moves nontrivially (`ξ 1 ≠ 0`), `{ξ^k}` has
finite length, and every limit point `(θ_star, ξ_star)` is critical for `dnnPenaltyObj`. -/
theorem exists_dnnAltMin_kl_convergence_witness :
    ∃ (Y : Matrix (Fin 2) (Fin 2) ℝ) (X₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (f : EuclideanSpace ℝ (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (θ : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2)) (ξ : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i : Fin 2, IsOneHot (Y i)) ∧
      SatisfiesDnnAssumptions (crossEntropyMatrixLoss Y) X₁ f 1 1 1 ∧
      IsDnnAltMinSeq (crossEntropyMatrixLoss Y) X₁ f 1 1 θ ξ ∧
      θ 0 = 0 ∧ ξ 0 = 0 ∧ ξ 1 ≠ 0 ∧
      Bornology.IsBounded (Set.range θ) ∧
      Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : Matrix (Fin 2) (Fin 2) ℝ, Tendsto ξ atTop (𝓝 ξ_star) ∧
        ∃ θ_star : EuclideanSpace ℝ (Fin 2 × Fin 2), MapClusterPt θ_star atTop θ ∧
          (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2 × Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff
              (fun w ↦ (dnnPenaltyObj (crossEntropyMatrixLoss Y ∘ f) X₁ f 1 1 w : EReal))
              (WithLp.toLp 2 (θ_star, ξ_star)) := by
  let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let f := sinEucNet
  have hY_onehot : ∀ i : Fin 2, IsOneHot (Y i) := fun i ↦
    ⟨i, funext fun j ↦ by simp [Y, Matrix.one_apply, Pi.single_apply, eq_comm]⟩
  have hass : SatisfiesDnnAssumptions (crossEntropyMatrixLoss Y) X₁ f 1 1 1 :=
    satisfiesDnnAssumptions_of_analyticOnNhd (analyticOnNhd_crossEntropyMatrixLoss Y)
      analyticOnNhd_concatNuclearFun_one_fin_two analyticOnNhd_sinEucNet lipschitzWith_sinEucNet
      zero_lt_one (by norm_num)
  choose θ_step hθ_step_norm hθ_step_min using fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦
    exists_isMinOn_dnnThetaSubproblem_sinEucNet (crossEntropyMatrixLoss Y) hass.1.continuous 1 Z
  let iter : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2) × Matrix (Fin 2) (Fin 2) ℝ :=
    Nat.rec (0, 0) fun _ p ↦ (θ_step p.2, dnnXiExactUpdate X₁ 1 1 (f (θ_step p.2)))
  let θ : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2) := fun k ↦ (iter k).1
  let ξ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ (iter k).2
  have hseq : IsDnnAltMinSeq (crossEntropyMatrixLoss Y) X₁ f 1 1 θ ξ :=
    isDnnAltMinSeq_of_isMinOn rfl (fun k ↦ hθ_step_min (ξ k))
      (fun k ↦ isMinOn_dnnXiExactUpdate X₁ zero_le_one zero_lt_one (f (θ (k + 1))))
  have hθ_bdd : Bornology.IsBounded (Set.range θ) :=
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2 * Real.pi, by
      rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
      cases k with
      | zero =>
        change ‖(0 : EuclideanSpace ℝ (Fin 2 × Fin 2))‖ ≤ 2 * Real.pi
        rw [norm_zero]; linarith [Real.pi_pos]
      | succ k => exact hθ_step_norm (ξ k)⟩
  have hf_θ1_ne : f (θ 1) ≠ 0 := fun hf0 ↦
    not_isMinOn_thetaSubproblem_zero_of_sin_eq_zero hf0 (hθ_step_min 0)
  have hξ1_ne : ξ 1 ≠ 0 := fun hξ1_0 ↦
    not_isMinOn_xiSubproblem_zero hf_θ1_ne (hξ1_0 ▸ hseq.2.2.2 0)
  obtain ⟨hsumm, ξ_star, hξ_lim, ⟨θ_star, hθ_cl⟩, hcrit⟩ :=
    dnnAltMin_kl_convergence hass zero_le_one zero_lt_one hseq hθ_bdd
  exact ⟨Y, X₁, f, θ, ξ, hY_onehot, hass, hseq, rfl, rfl, hξ1_ne, hθ_bdd, hsumm,
    ξ_star, hξ_lim, θ_star, hθ_cl, hcrit θ_star hθ_cl⟩

end

end Witness

end Papers.arxiv_2302_11780
