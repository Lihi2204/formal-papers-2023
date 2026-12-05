module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_00629.CMDP
public import Papers.arxiv_2306_00629.ConvexAnalysis
public import Papers.arxiv_2306_00629.FeasibleGeometry

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Lagrangian Duality for Regularized Constrained MDPs

Formalization of Section 3.2 (`\eqref{eq:cmdp_occ_dual}`) and Appendix B.3–B.4 from
Schlaginhaufen and Kamgarpour, "Identifiability and
Generalizability in Constrained Inverse Reinforcement Learning" (`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.cmdpLagrangian`, `Papers.arxiv_2306_00629.cmdpDualFun`,
  `Papers.arxiv_2306_00629.cmdpLagrangian_eq_cmdpObj_add`: CMDP Lagrangian, dual objective
  $g(\boldsymbol{\xi})$, and reward-shift identity `\eqref{eq:cmdp_occ_dual}`.
- `Papers.arxiv_2306_00629.cmdpObj_le_cmdpLagrangian`,
  `Papers.arxiv_2306_00629.cmdpObj_le_cmdpDualFun`: weak duality on $\mathcal{F}$.
- `Papers.arxiv_2306_00629.prop_strong_duality_unregularized`,
  `Papers.arxiv_2306_00629.prop_strong_duality`,
  `Papers.arxiv_2306_00629.prop_strong_duality_on`: strong duality via Fenchel–Rockafellar under
  `HasStrictSlater`, saddle-point and complementary slackness conditions, weak inclusion for convex
  $f$, and full equivalence under strict convexity.
- `Papers.arxiv_2306_00629.running_example`: Appendix B.4.
- `Papers.arxiv_2306_00629.exists_relint_nonempty_strong_duality_fails`: counterexample showing
  literal $\mathbf{relint}\,\mathcal{F} \neq \emptyset$ fails to imply dual attainment or
  unconstrained equivalence even under strict convexity on $\mathbb{R}_+^{nm}$.

## Source correspondence

- Section 3.2: `cmdpLagrangian`, `cmdpDualFun`, `cmdpLagrangian_eq_cmdpObj_add`,
  `cmdpObj_le_cmdpLagrangian`, `cmdpObj_le_cmdpDualFun`, `prop_strong_duality_unregularized`,
  `prop_strong_duality`, `prop_strong_duality_on`.
- Appendix B.3–B.4: `prop_strong_duality_unregularized`, `prop_strong_duality`, `running_example`.

## Formalization Notes

- Assumption 3.2 (`\label{ass:slater}`, Section 3.2): literal $\mathbf{relint}\,\mathcal{F} \neq
  \emptyset$ reduces to $\mathcal{F} \neq \emptyset$ and does not guarantee dual attainment or
  unconstrained equivalence even when $f$ is continuous and strictly convex on $\mathbb{R}_+^{nm}$
  (`exists_relint_nonempty_strong_duality_fails`); `HasStrictSlater` supplies the needed condition.
- Appendix B.4: the text reports the dual optimal value at
  $\xi^* = 1$ as $1/2$, whereas $g(1) = 1 - 1/4 = 3/4 = \mathbf{r}^\top \boldsymbol{\mu}^*$
  (`running_example`).
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace Metric Set TauCeti
open scoped BigOperators InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Lagrangian, Dual Function, and Weak Duality -/

section LagrangianAndWeakDuality

variable {S A K : Type*}

/-- Lagrangian $L(\boldsymbol{\mu}, \boldsymbol{\xi}) = \langle \mathbf{r}, \boldsymbol{\mu}
\rangle - f(\boldsymbol{\mu}) + \boldsymbol{\xi}^\top(\mathbf{b} - \mathbf{\Psi}^\top
\boldsymbol{\mu})$ of the regularized CMDP. -/
def cmdpLagrangian [Fintype S] [Fintype A] [Fintype K]
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r μ : EuclideanSpace ℝ (S × A)) (ξ : K → ℝ) : ℝ :=
  cmdpObj f μ r + ∑ k : K, ξ k * (b k - ⟪Ψ k, μ⟫_ℝ)

/-- Definitional unfolding of `cmdpLagrangian`. -/
lemma cmdpLagrangian_def [Fintype S] [Fintype A] [Fintype K]
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r μ : EuclideanSpace ℝ (S × A)) (ξ : K → ℝ) :
    cmdpLagrangian Ψ b f r μ ξ = cmdpObj f μ r + ∑ k : K, ξ k * (b k - ⟪Ψ k, μ⟫_ℝ) := rfl

/-- Evaluation formula for `cmdpLagrangian`. -/
@[simp, grind =] lemma cmdpLagrangian_apply [Fintype S] [Fintype A] [Fintype K]
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r μ : EuclideanSpace ℝ (S × A)) (ξ : K → ℝ) :
    cmdpLagrangian Ψ b f r μ ξ = ⟪r, μ⟫_ℝ - f μ + ∑ k : K, ξ k * (b k - ⟪Ψ k, μ⟫_ℝ) := rfl

/-- Lagrangian dual function $g(\boldsymbol{\xi}) = \sup_{\boldsymbol{\mu} \in \mathcal{M}}
L(\boldsymbol{\mu}, \boldsymbol{\xi})$. -/
def cmdpDualFun [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r : EuclideanSpace ℝ (S × A)) (ξ : K → ℝ) : ℝ :=
  sSup ((fun μ ↦ cmdpLagrangian Ψ b f r μ ξ) '' bellmanFlowSet P ν₀ γ)

/-- Definitional unfolding of `cmdpDualFun`. -/
lemma cmdpDualFun_def [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r : EuclideanSpace ℝ (S × A)) (ξ : K → ℝ) :
    cmdpDualFun P ν₀ γ Ψ b f r ξ =
      sSup ((fun μ ↦ cmdpLagrangian Ψ b f r μ ξ) '' bellmanFlowSet P ν₀ γ) := rfl

/-- Rewrites `cmdpLagrangian` via the modified reward
$\mathbf{r} - \mathbf{\Psi}\boldsymbol{\xi}$ and $\boldsymbol{\xi}^\top \mathbf{b}$. -/
theorem cmdpLagrangian_eq_cmdpObj_add [Fintype S] [Fintype A] [Fintype K]
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r μ : EuclideanSpace ℝ (S × A)) (ξ : K → ℝ) :
    cmdpLagrangian Ψ b f r μ ξ =
      cmdpObj f μ (r - ∑ k : K, ξ k • Ψ k) + ∑ k : K, ξ k * b k := by
  simp only [cmdpLagrangian_apply, cmdpObj_apply, inner_sub_left, sum_inner,
    real_inner_smul_left, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Continuity of $\boldsymbol{\mu} \mapsto L(\boldsymbol{\mu}, \boldsymbol{\xi})$ on
$\mathcal{M}$ when $f$ is continuous on $\mathcal{M}$. -/
lemma continuousOn_cmdpLagrangian [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : ContinuousOn f (bellmanFlowSet P ν₀ γ))
    (r : EuclideanSpace ℝ (S × A)) (ξ : K → ℝ) :
    ContinuousOn (fun μ ↦ cmdpLagrangian Ψ b f r μ ξ) (bellmanFlowSet P ν₀ γ) := by
  simp_rw [cmdpLagrangian_eq_cmdpObj_add, cmdpObj_apply]
  exact ((continuous_const.inner continuous_id).continuousOn.sub hf).add continuousOn_const

/-- For $\gamma < 1$ and $f$ continuous on $\mathcal{M}$, the Lagrangian image on $\mathcal{M}$
is bounded above. -/
lemma bddAbove_image_cmdpLagrangian [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : ContinuousOn f (bellmanFlowSet P ν₀ γ))
    (r : EuclideanSpace ℝ (S × A)) (ξ : K → ℝ) :
    BddAbove ((fun μ ↦ cmdpLagrangian Ψ b f r μ ξ) '' bellmanFlowSet P ν₀ γ) :=
  ((isCompact_bellmanFlowSet P ν₀ hγ₁).image_of_continuousOn
    (continuousOn_cmdpLagrangian P ν₀ γ Ψ b hf r ξ)).bddAbove

/-- For $\boldsymbol{\mu} \in \mathcal{M}$, $L(\boldsymbol{\mu}, \boldsymbol{\xi}) \le
g(\boldsymbol{\xi})$ under upper boundedness. -/
lemma cmdpLagrangian_le_cmdpDualFun [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (r : EuclideanSpace ℝ (S × A))
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ bellmanFlowSet P ν₀ γ) (ξ : K → ℝ)
    (hbdd : BddAbove ((fun ν ↦ cmdpLagrangian Ψ b f r ν ξ) '' bellmanFlowSet P ν₀ γ)) :
    cmdpLagrangian Ψ b f r μ ξ ≤ cmdpDualFun P ν₀ γ Ψ b f r ξ :=
  le_csSup hbdd ⟨μ, hμ, rfl⟩

/-- **Weak duality (Lagrangian form)**: for $\boldsymbol{\mu} \in \mathcal{F}$ and
$\boldsymbol{\xi} \ge \mathbf{0}$, $J(\boldsymbol{\mu}, \mathbf{r}) \le
L(\boldsymbol{\mu}, \boldsymbol{\xi})$. -/
theorem cmdpObj_le_cmdpLagrangian [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (r : EuclideanSpace ℝ (S × A))
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    {ξ : K → ℝ} (hξ : ∀ k, 0 ≤ ξ k) :
    cmdpObj f μ r ≤ cmdpLagrangian Ψ b f r μ ξ := by
  rw [cmdpLagrangian_def]
  exact le_add_of_nonneg_right <|
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hξ k) (sub_nonneg.2 (hμ.2 k))

/-- **Weak duality (dual function form under boundedness)**: for $\boldsymbol{\mu} \in \mathcal{F}$
and $\boldsymbol{\xi} \ge \mathbf{0}$, $J(\boldsymbol{\mu}, \mathbf{r}) \le g(\boldsymbol{\xi})$. -/
theorem cmdpObj_le_cmdpDualFun_of_bddAbove [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (r : EuclideanSpace ℝ (S × A))
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    {ξ : K → ℝ} (hξ : ∀ k, 0 ≤ ξ k)
    (hbdd : BddAbove ((fun ν ↦ cmdpLagrangian Ψ b f r ν ξ) '' bellmanFlowSet P ν₀ γ)) :
    cmdpObj f μ r ≤ cmdpDualFun P ν₀ γ Ψ b f r ξ :=
  (cmdpObj_le_cmdpLagrangian P ν₀ γ Ψ b f r hμ hξ).trans
    (cmdpLagrangian_le_cmdpDualFun P ν₀ γ Ψ b f r hμ.1 ξ hbdd)

/-- **Weak duality (dual function form)**: for $\gamma < 1$, continuous $f$ on $\mathcal{M}$,
$\boldsymbol{\mu} \in \mathcal{F}$, and $\boldsymbol{\xi} \ge \mathbf{0}$,
$J(\boldsymbol{\mu}, \mathbf{r}) \le g(\boldsymbol{\xi})$. -/
theorem cmdpObj_le_cmdpDualFun [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : ContinuousOn f (bellmanFlowSet P ν₀ γ))
    (r : EuclideanSpace ℝ (S × A)) {μ : EuclideanSpace ℝ (S × A)}
    (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b) {ξ : K → ℝ} (hξ : ∀ k, 0 ≤ ξ k) :
    cmdpObj f μ r ≤ cmdpDualFun P ν₀ γ Ψ b f r ξ :=
  cmdpObj_le_cmdpDualFun_of_bddAbove P ν₀ γ Ψ b f r hμ hξ
    (bddAbove_image_cmdpLagrangian P ν₀ hγ₁ Ψ b hf r ξ)

end LagrangianAndWeakDuality

/-! ### Strong Duality via Fenchel–Rockafellar Duality -/

section StrongDuality

variable {S A K : Type*}

private def costEvalCLM [Fintype S] [Fintype A] [Fintype K]
    (Ψ : K → EuclideanSpace ℝ (S × A)) :
    EuclideanSpace ℝ (S × A) →L[ℝ] EuclideanSpace ℝ K :=
  let L : EuclideanSpace ℝ (S × A) →ₗ[ℝ] EuclideanSpace ℝ K :=
    { toFun := fun μ ↦ toEuclid (fun k ↦ ⟪Ψ k, μ⟫_ℝ)
      map_add' := fun _ _ ↦ by ext; simp [inner_add_right]
      map_smul' := fun _ _ ↦ by ext; simp [real_inner_smul_right] }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

private lemma adjoint_costEvalCLM_eq [Fintype S] [Fintype A] [Fintype K]
    (Ψ : K → EuclideanSpace ℝ (S × A)) (y : EuclideanSpace ℝ K) :
    ContinuousLinearMap.adjoint (costEvalCLM Ψ) y = ∑ k : K, y k • Ψ k := by
  refine ext_inner_left ℝ fun μ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪toEuclid (fun k ↦ ⟪Ψ k, μ⟫_ℝ), y⟫_ℝ = ⟪μ, ∑ k : K, y k • Ψ k⟫_ℝ
  rw [inner_euclid_eq_sum, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [toEuclid_apply, real_inner_smul_right, real_inner_comm (Ψ k) μ, mul_comm]

private lemma fenchelConjugate_primal_eq [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_cont : ContinuousOn f (bellmanFlowSet P ν₀ γ))
    (hne : (bellmanFlowSet P ν₀ γ).Nonempty) (r : EuclideanSpace ℝ (S × A))
    (y : EuclideanSpace ℝ K) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (S × A)))
        (erealExt (bellmanFlowSet P ν₀ γ) (fun μ ↦ f μ - ⟪r, μ⟫_ℝ))
        (ContinuousLinearMap.adjoint (costEvalCLM Ψ) y) =
      ((cmdpDualFun P ν₀ γ Ψ b f r (fun k ↦ (-y) k) - ∑ k : K, (-y) k * b k : ℝ) : EReal) := by
  let ξ : K → ℝ := fun k ↦ (-y) k
  obtain ⟨μm, hμm, hmax⟩ := (isCompact_bellmanFlowSet P ν₀ hγ₁).exists_isMaxOn hne
    (continuousOn_cmdpLagrangian P ν₀ γ Ψ b hf_cont r ξ)
  have hsup : cmdpDualFun P ν₀ γ Ψ b f r ξ = cmdpLagrangian Ψ b f r μm ξ := by
    rw [cmdpDualFun_def]
    exact IsGreatest.csSup_eq ⟨⟨μm, hμm, rfl⟩, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ hmax hμ⟩
  have hval : ∀ μ, ⟪μ, ContinuousLinearMap.adjoint (costEvalCLM Ψ) y⟫_ℝ - (f μ - ⟪r, μ⟫_ℝ) =
      cmdpLagrangian Ψ b f r μ ξ - ∑ k : K, ξ k * b k := fun μ ↦ by
    have hinner : ⟪μ, ContinuousLinearMap.adjoint (costEvalCLM Ψ) y⟫_ℝ =
        -⟪∑ k : K, ξ k • Ψ k, μ⟫_ℝ := by
      rw [adjoint_costEvalCLM_eq, inner_sum, sum_inner, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm (Ψ k) μ]
        dsimp only [ξ]; rw [PiLp.neg_apply, neg_mul, neg_neg]
    rw [hinner, cmdpLagrangian_eq_cmdpObj_add, cmdpObj_apply, inner_sub_left]; ring
  refine le_antisymm (fenchelConjugate_le _ fun μ ↦ ?_) ?_
  · simp only [innerₗ_apply_apply]
    by_cases hμ : μ ∈ bellmanFlowSet P ν₀ γ
    · rw [erealExt_of_mem _ hμ, ← EReal.coe_sub, EReal.coe_le_coe_iff, hval, hsup]
      exact sub_le_sub_right (hmax hμ) _
    · rw [erealExt_of_notMem _ hμ, EReal.sub_top]; exact bot_le
  · have hle := sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (S × A)))
      (erealExt (bellmanFlowSet P ν₀ γ) (fun μ ↦ f μ - ⟪r, μ⟫_ℝ)) μm
      (ContinuousLinearMap.adjoint (costEvalCLM Ψ) y)
    rwa [innerₗ_apply_apply, erealExt_of_mem _ hμm, ← EReal.coe_sub, hval, ← hsup] at hle

private lemma fenchelConjugate_costCone_of_nonneg [Fintype K]
    (b : K → ℝ) {y : EuclideanSpace ℝ K} (hy : ∀ k, 0 ≤ (-y) k) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ K))
        (erealIndicator {w : EuclideanSpace ℝ K | ∀ k, w k ≤ b k}) (-y) =
      ((∑ k : K, (-y) k * b k : ℝ) : EReal) := by
  let C : Set (EuclideanSpace ℝ K) := {w | ∀ k, w k ≤ b k}
  have hwb : toEuclid b ∈ C := fun k ↦ by simp
  refine le_antisymm (fenchelConjugate_le _ fun w ↦ ?_) ?_
  · simp only [innerₗ_apply_apply]
    by_cases hw : w ∈ C
    · rw [erealIndicator_of_mem hw, sub_zero, EReal.coe_le_coe_iff, inner_euclid_eq_sum]
      exact Finset.sum_le_sum fun k _ ↦
        (mul_comm (w k) _).symm ▸ mul_le_mul_of_nonneg_left (hw k) (hy k)
    · rw [erealIndicator_of_notMem hw, EReal.sub_top]; exact bot_le
  · have hle := sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ K))
      (erealIndicator C) (toEuclid b) (-y)
    simp only [innerₗ_apply_apply, erealIndicator_of_mem hwb, sub_zero, inner_euclid_eq_sum] at hle
    rwa [Finset.sum_congr rfl fun k _ ↦ by rw [toEuclid_apply, mul_comm]] at hle

private lemma fenchelConjugate_costCone_eq_top [Fintype K]
    (b : K → ℝ) {y : EuclideanSpace ℝ K} (hnot : ¬ ∀ k, 0 ≤ (-y) k) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ K))
        (erealIndicator {w : EuclideanSpace ℝ K | ∀ k, w k ≤ b k}) (-y) = ⊤ := by
  classical
  push Not at hnot; obtain ⟨k₀, hk₀⟩ := hnot
  let C : Set (EuclideanSpace ℝ K) := {w | ∀ k, w k ≤ b k}
  rw [EReal.eq_top_iff_forall_lt]; intro R
  have hneg : 0 < y k₀ := by simpa [PiLp.neg_apply] using hk₀
  let t : ℝ := max 0 ((R - ∑ k : K, (-y) k * b k + 1) / y k₀)
  let w : EuclideanSpace ℝ K := toEuclid (fun k ↦ if k = k₀ then b k₀ - t else b k)
  have hw : w ∈ C := fun k ↦ by
    simp only [w, toEuclid_apply]
    split_ifs with hk; exacts [hk ▸ sub_le_self _ (le_max_left _ _), le_rfl]
  have hip : R < ⟪w, -y⟫_ℝ := by
    rw [inner_euclid_eq_sum]
    have hterm : ∀ k : K, w k * (-y) k =
        (-y) k * b k + (if k = k₀ then t * y k₀ else 0) := fun k ↦ by
      simp only [w, toEuclid_apply, PiLp.neg_apply]
      split_ifs with hk; exacts [by subst hk; ring, by ring]
    have hsplit : ∑ k : K, w k * (-y) k = (∑ k : K, (-y) k * b k) + t * y k₀ := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hmul : R - ∑ k : K, (-y) k * b k + 1 ≤ t * y k₀ :=
      mul_comm t (y k₀) ▸ (div_le_iff₀' hneg).1 (le_max_right _ _)
    linarith
  have hsub := sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ K)) (erealIndicator C) w (-y)
  simp only [innerₗ_apply_apply, erealIndicator_of_mem hw, sub_zero] at hsub
  exact (EReal.coe_lt_coe_iff.2 hip).trans_le hsub

/-- Saddle-point, complementary slackness, and unconstrained-MDP inclusion for any primal-dual pair
with zero duality gap. -/
theorem saddlePoint_and_unconstrained_of_duality [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_cont : ContinuousOn f (bellmanFlowSet P ν₀ γ))
    (r : EuclideanSpace ℝ (S × A)) {μOpt : EuclideanSpace ℝ (S × A)}
    (hμOpt : μOpt ∈ rlSet P ν₀ γ Ψ b f r) {ξOpt : K → ℝ} (hξOpt : ∀ k, 0 ≤ ξOpt k)
    (hgap : cmdpDualFun P ν₀ γ Ψ b f r ξOpt = cmdpObj f μOpt r) :
    (∀ k, ξOpt k * (b k - ⟪Ψ k, μOpt⟫_ℝ) = 0) ∧
      (∀ μ ∈ bellmanFlowSet P ν₀ γ,
        cmdpLagrangian Ψ b f r μ ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξOpt) ∧
      (∀ ξ : K → ℝ, (∀ k, 0 ≤ ξ k) →
        cmdpLagrangian Ψ b f r μOpt ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξ) ∧
      μOpt ∈ unconstrainedRLSet P ν₀ γ f (r - ∑ k : K, ξOpt k • Ψ k) := by
  have hbdd := bddAbove_image_cmdpLagrangian P ν₀ hγ₁ Ψ b hf_cont r ξOpt
  have hlag_eq : cmdpLagrangian Ψ b f r μOpt ξOpt = cmdpObj f μOpt r := le_antisymm
    (hgap ▸ cmdpLagrangian_le_cmdpDualFun P ν₀ γ Ψ b f r hμOpt.1.1 ξOpt hbdd)
    (cmdpObj_le_cmdpLagrangian P ν₀ γ Ψ b f r hμOpt.1 hξOpt)
  have hcs : ∀ k, ξOpt k * (b k - ⟪Ψ k, μOpt⟫_ℝ) = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hξOpt j) (sub_nonneg.2 (hμOpt.1.2 j))).1
      (by rw [cmdpLagrangian_def] at hlag_eq; linarith) k (Finset.mem_univ k)
  have hsaddle₁ : ∀ μ ∈ bellmanFlowSet P ν₀ γ,
      cmdpLagrangian Ψ b f r μ ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξOpt := fun μ hμ ↦ by
    rw [hlag_eq, ← hgap]; exact cmdpLagrangian_le_cmdpDualFun P ν₀ γ Ψ b f r hμ ξOpt hbdd
  refine ⟨hcs, hsaddle₁,
    fun ξ hξ ↦ hlag_eq ▸ cmdpObj_le_cmdpLagrangian P ν₀ γ Ψ b f r hμOpt.1 hξ, ?_⟩
  rw [mem_unconstrainedRLSet_iff]; refine ⟨hμOpt.1.1, fun μ hμ ↦ ?_⟩
  have hle := hsaddle₁ μ hμ
  rw [cmdpLagrangian_eq_cmdpObj_add, cmdpLagrangian_eq_cmdpObj_add] at hle; linarith

/-- **Strong duality (convex non-strictly-convex version)**: under `HasStrictSlater`, $\gamma < 1$,
and convex continuous $f$ on $\mathcal{M}$, strong duality holds, a dual optimum
$\boldsymbol{\xi}^* \ge \mathbf{0}$ is attained, every primal optimal $\boldsymbol{\mu}^*$ forms
a saddle point with $\boldsymbol{\xi}^*$ satisfying complementary slackness, and
$\mathsf{RL}_{\mathcal{F}}(\mathbf{r}) \subseteq \mathsf{RL}_{\mathcal{M}}(\mathbf{r} -
\mathbf{\Psi}\boldsymbol{\xi}^*)$. -/
theorem prop_strong_duality_unregularized [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_conv : ConvexOn ℝ (bellmanFlowSet P ν₀ γ) f)
    (hf_cont : ContinuousOn f (bellmanFlowSet P ν₀ γ))
    (hs : HasStrictSlater P ν₀ γ Ψ b) (r : EuclideanSpace ℝ (S × A)) :
    ∃ ξOpt : K → ℝ, (∀ k, 0 ≤ ξOpt k) ∧
      IsMinOn (cmdpDualFun P ν₀ γ Ψ b f r) {ξ | ∀ k, 0 ≤ ξ k} ξOpt ∧
      (rlSet P ν₀ γ Ψ b f r).Nonempty ∧
      (∀ μOpt ∈ rlSet P ν₀ γ Ψ b f r,
        cmdpDualFun P ν₀ γ Ψ b f r ξOpt = cmdpObj f μOpt r ∧
        (∀ k, ξOpt k * (b k - ⟪Ψ k, μOpt⟫_ℝ) = 0) ∧
        (∀ μ ∈ bellmanFlowSet P ν₀ γ,
          cmdpLagrangian Ψ b f r μ ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξOpt) ∧
        (∀ ξ : K → ℝ, (∀ k, 0 ≤ ξ k) →
          cmdpLagrangian Ψ b f r μOpt ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξ)) ∧
      rlSet P ν₀ γ Ψ b f r ⊆ unconstrainedRLSet P ν₀ γ f (r - ∑ k : K, ξOpt k • Ψ k) := by
  obtain ⟨μ₀, hμ₀F, hμ₀_opt⟩ := nonempty_rlSet_of_continuousOn P ν₀ hγ₁ Ψ b
    (hf_cont.mono (feasibleSet_subset_bellmanFlowSet P ν₀ γ Ψ b)) hs.nonempty r
  let C : Set (EuclideanSpace ℝ K) := {w | ∀ k, w k ≤ b k}
  let T := costEvalCLM Ψ
  let f₁ := erealExt (bellmanFlowSet P ν₀ γ) (fun μ ↦ f μ - ⟪r, μ⟫_ℝ)
  let g := erealIndicator C
  have hf₁_epi : Convex ℝ {p : EuclideanSpace ℝ (S × A) × ℝ | f₁ p.1 ≤ p.2} := by
    rw [convex_epigraph_erealExt_iff]
    refine ⟨convex_bellmanFlowSet P ν₀ γ, fun x hx y hy a c ha hc hac ↦ ?_⟩
    have hcx := hf_conv.2 hx hy ha hc hac
    dsimp only; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul] at hcx ⊢; linarith
  have hg_epi : Convex ℝ {q : EuclideanSpace ℝ K × ℝ | g q.1 ≤ q.2} := by
    rw [convex_epigraph_erealIndicator_iff]
    intro w₁ hw₁ w₂ hw₂ a c ha hc hac k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hw₁ k) ha)
      (mul_le_mul_of_nonneg_left (hw₂ k) hc)).trans_eq (by rw [← add_mul, hac, one_mul])
  have hqual : ∃ x₀ : EuclideanSpace ℝ (S × A), f₁ x₀ ≠ ⊤ ∧ g (T x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (T x₀), g w ≤ M := by
    obtain ⟨x₀, hx₀, _, hslack⟩ := hs
    have hT : ∀ k : K, (T x₀) k < b k := fun k ↦ by simpa [T, costEvalCLM] using hslack k
    have hev : ∀ᶠ w in 𝓝 (T x₀), ∀ k : K, w k ≤ b k := Filter.eventually_all.2 fun k ↦
      ((PiLp.continuous_apply 2 _ k).continuousAt.eventually (gt_mem_nhds (hT k))).mono
        fun _ h ↦ h.le
    exact ⟨x₀, by dsimp only [f₁]; rw [erealExt_of_mem _ hx₀.1]; exact EReal.coe_ne_top _,
      by simp [g, C, fun k ↦ (hT k).le], 0, hev.mono fun w hw ↦ by simp [g, C, hw]⟩
  have hinf_eq : (⨅ μ : EuclideanSpace ℝ (S × A), (f₁ μ + g (T μ))) =
      ((-cmdpObj f μ₀ r : ℝ) : EReal) := by
    refine le_antisymm ((iInf_le _ μ₀).trans_eq ?_) (le_iInf fun μ ↦ ?_)
    · have hTμ₀ : T μ₀ ∈ C := fun k ↦ by simpa [T, costEvalCLM] using hμ₀F.2 k
      simp only [f₁, g, erealExt_of_mem _ hμ₀F.1, erealIndicator_of_mem hTμ₀,
        add_zero, cmdpObj_apply]; congr 1; ring
    · by_cases hμM : μ ∈ bellmanFlowSet P ν₀ γ
      · by_cases hμC : T μ ∈ C
        · have hopt := hμ₀_opt ⟨hμM, fun k ↦ by simpa [T, costEvalCLM] using hμC k⟩
          dsimp only [Set.mem_ofPred_eq] at hopt
          simp only [f₁, g, erealExt_of_mem _ hμM, erealIndicator_of_mem hμC, add_zero,
            EReal.coe_le_coe_iff, cmdpObj_apply] at hopt ⊢; linarith
        · dsimp only [g]; rw [erealIndicator_of_notMem hμC,
            EReal.add_top_of_ne_bot (erealExt_ne_bot _ _ μ)]; exact le_top
      · dsimp only [f₁]; rw [erealExt_of_notMem _ hμM,
          EReal.top_add_of_ne_bot (erealIndicator_ne_bot _ _)]; exact le_top
  obtain ⟨_, ⟨y, _, hyg, hgap⟩, hgreat⟩ := fenchel_rockafellar_duality_innerₗ T hf₁_epi hg_epi
    (erealExt_ne_bot _ _) (erealIndicator_ne_bot _) hqual (hinf_eq ▸ EReal.coe_ne_bot _)
  have hM_ne : (bellmanFlowSet P ν₀ γ).Nonempty := ⟨μ₀, hμ₀F.1⟩
  have hξOpt_nn : ∀ k, 0 ≤ (-y) k := fun k ↦ by
    by_contra hnot; exact hyg (fenchelConjugate_costCone_eq_top b fun h ↦ hnot (h k))
  let ξOpt : K → ℝ := fun k ↦ (-y) k
  have hdual_eq : ∀ z : EuclideanSpace ℝ K, (∀ k, 0 ≤ (-z) k) →
      -fenchelConjugate (innerₗ (EuclideanSpace ℝ (S × A))) f₁
          (ContinuousLinearMap.adjoint T z) -
        fenchelConjugate (innerₗ (EuclideanSpace ℝ K)) g (-z) =
      ((-cmdpDualFun P ν₀ γ Ψ b f r (fun k ↦ (-z) k) : ℝ) : EReal) := fun z hz ↦ by
    dsimp only [f₁, g, C, T]
    rw [fenchelConjugate_primal_eq P ν₀ hγ₁ Ψ b hf_cont hM_ne r z,
      fenchelConjugate_costCone_of_nonneg b hz, ← EReal.coe_neg, ← EReal.coe_sub]
    congr 1; ring
  have hgap_val : cmdpDualFun P ν₀ γ Ψ b f r ξOpt = cmdpObj f μ₀ r := by
    rw [hinf_eq, hdual_eq y hξOpt_nn, EReal.coe_eq_coe_iff] at hgap; linarith
  have hmin : IsMinOn (cmdpDualFun P ν₀ γ Ψ b f r) {ξ | ∀ k, 0 ≤ ξ k} ξOpt := fun ξ hξ ↦ by
    let w : EuclideanSpace ℝ K := toEuclid (fun k ↦ -ξ k)
    have hnw : ∀ k, (-w) k = ξ k := fun k ↦ by simp [w]
    have hnw_nn : ∀ k, 0 ≤ (-w) k := fun k ↦ (hnw k).symm ▸ hξ k
    have hle := hgreat.2 ⟨w, ⟨
      (fenchelConjugate_primal_eq P ν₀ hγ₁ Ψ b hf_cont hM_ne r w).symm ▸ EReal.coe_ne_top _,
      (fenchelConjugate_costCone_of_nonneg b hnw_nn).symm ▸ EReal.coe_ne_top _⟩, rfl⟩
    dsimp only at hle; rw [hinf_eq, hdual_eq w hnw_nn, EReal.coe_le_coe_iff] at hle
    have hfun : (fun k ↦ (-w) k) = ξ := funext hnw
    dsimp only [Set.mem_ofPred_eq]; linarith [congrArg (cmdpDualFun P ν₀ γ Ψ b f r) hfun]
  refine ⟨ξOpt, hξOpt_nn, hmin, ⟨μ₀, hμ₀F, hμ₀_opt⟩, fun μOpt hμOpt ↦ ?_, fun μOpt hμOpt ↦ ?_⟩
  · have hgap_μ := hgap_val.trans (le_antisymm (hμ₀_opt hμOpt.1) (hμOpt.2 hμ₀F)).symm
    have h :=
      saddlePoint_and_unconstrained_of_duality P ν₀ hγ₁ Ψ b hf_cont r hμOpt hξOpt_nn hgap_μ
    exact ⟨hgap_μ, h.1, h.2.1, h.2.2.1⟩
  · have hgap_μ := hgap_val.trans (le_antisymm (hμ₀_opt hμOpt.1) (hμOpt.2 hμ₀F)).symm
    exact (saddlePoint_and_unconstrained_of_duality
      P ν₀ hγ₁ Ψ b hf_cont r hμOpt hξOpt_nn hgap_μ).2.2.2

/-- **Strong duality**: under `HasStrictSlater`, $\gamma < 1$, and strict convexity and
continuity of $f$ on $\mathcal{M}$, the dual optimum is attained at some
$\boldsymbol{\xi}^* \ge \mathbf{0}$, $(\boldsymbol{\mu}^*, \boldsymbol{\xi}^*)$ is a saddle
point with complementary slackness, and $\mathsf{RL}_{\mathcal{F}}(\mathbf{r}) =
\mathsf{RL}_{\mathcal{M}}(\mathbf{r} - \mathbf{\Psi}\boldsymbol{\xi}^*)$. -/
theorem prop_strong_duality [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_sc : StrictConvexOn ℝ (bellmanFlowSet P ν₀ γ) f)
    (hf_cont : ContinuousOn f (bellmanFlowSet P ν₀ γ))
    (hs : HasStrictSlater P ν₀ γ Ψ b) (r : EuclideanSpace ℝ (S × A)) :
    ∃ ξOpt : K → ℝ, (∀ k, 0 ≤ ξOpt k) ∧
      IsMinOn (cmdpDualFun P ν₀ γ Ψ b f r) {ξ | ∀ k, 0 ≤ ξ k} ξOpt ∧
      (∃ μOpt : EuclideanSpace ℝ (S × A),
        rlSet P ν₀ γ Ψ b f r = {μOpt} ∧
        cmdpDualFun P ν₀ γ Ψ b f r ξOpt = cmdpObj f μOpt r ∧
        (∀ k, ξOpt k * (b k - ⟪Ψ k, μOpt⟫_ℝ) = 0) ∧
        (∀ μ ∈ bellmanFlowSet P ν₀ γ,
          cmdpLagrangian Ψ b f r μ ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξOpt) ∧
        (∀ ξ : K → ℝ, (∀ k, 0 ≤ ξ k) →
          cmdpLagrangian Ψ b f r μOpt ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξ)) ∧
      rlSet P ν₀ γ Ψ b f r = unconstrainedRLSet P ν₀ γ f (r - ∑ k : K, ξOpt k • Ψ k) := by
  obtain ⟨ξOpt, hξOpt, hmin, ⟨μOpt, hμOpt⟩, hμ_all, hsub⟩ :=
    prop_strong_duality_unregularized P ν₀ hγ₁ Ψ b hf_sc.convexOn hf_cont hs r
  have hunconstr_sub :
      (unconstrainedRLSet P ν₀ γ f (r - ∑ k : K, ξOpt k • Ψ k)).Subsingleton :=
    subsingleton_rlSet_of_strictConvexOn P ν₀ γ _ _
      ((feasibleSet_empty_eq_bellmanFlowSet P ν₀ γ).symm ▸ hf_sc) _
  have hrl_eq : rlSet P ν₀ γ Ψ b f r = {μOpt} := by
    ext μ
    exact ⟨fun hμ ↦ hunconstr_sub (hsub hμ) (hsub hμOpt), fun hμ ↦ mem_singleton_iff.1 hμ ▸ hμOpt⟩
  obtain ⟨hgap, hcs, hs1, hs2⟩ := hμ_all μOpt hμOpt
  exact ⟨ξOpt, hξOpt, hmin, ⟨μOpt, hrl_eq, hgap, hcs, hs1, hs2⟩,
    Subset.antisymm hsub fun μ hμ ↦ (hunconstr_sub hμ (hsub hμOpt)) ▸ hμOpt⟩

/-- Strong duality on a superset $\mathcal{X} \supseteq \Delta_{\mathcal{S} \times \mathcal{A}}$:
if $f$ is continuous and strictly convex on $\mathcal{X} \supseteq \Delta_{\mathcal{S} \times
\mathcal{A}}$, `prop_strong_duality` applies verbatim. -/
theorem prop_strong_duality_on [Fintype S] [Fintype A] [Fintype K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} (hPX : probSimplex (S × A) ⊆ X)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_sc : StrictConvexOn ℝ X f) (hf_cont : ContinuousOn f X)
    (hs : HasStrictSlater P ν₀ γ Ψ b) (r : EuclideanSpace ℝ (S × A)) :
    ∃ ξOpt : K → ℝ, (∀ k, 0 ≤ ξOpt k) ∧
      IsMinOn (cmdpDualFun P ν₀ γ Ψ b f r) {ξ | ∀ k, 0 ≤ ξ k} ξOpt ∧
      (∃ μOpt : EuclideanSpace ℝ (S × A),
        rlSet P ν₀ γ Ψ b f r = {μOpt} ∧
        cmdpDualFun P ν₀ γ Ψ b f r ξOpt = cmdpObj f μOpt r ∧
        (∀ k, ξOpt k * (b k - ⟪Ψ k, μOpt⟫_ℝ) = 0) ∧
        (∀ μ ∈ bellmanFlowSet P ν₀ γ,
          cmdpLagrangian Ψ b f r μ ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξOpt) ∧
        (∀ ξ : K → ℝ, (∀ k, 0 ≤ ξ k) →
          cmdpLagrangian Ψ b f r μOpt ξOpt ≤ cmdpLagrangian Ψ b f r μOpt ξ)) ∧
      rlSet P ν₀ γ Ψ b f r = unconstrainedRLSet P ν₀ γ f (r - ∑ k : K, ξOpt k • Ψ k) :=
  let hMX : bellmanFlowSet P ν₀ γ ⊆ X := (bellmanFlowSet_subset_probSimplex P ν₀ hγ₁).trans hPX
  prop_strong_duality P ν₀ hγ₁ Ψ b
    (hf_sc.subset hMX (convex_bellmanFlowSet P ν₀ γ)) (hf_cont.mono hMX) hs r

end StrongDuality

/-! ### Running Example (Appendix B.4) and Relative-Interior Slater Counterexample -/

section Counterexamples

private lemma unit_bellmanFlowSet_eq_probSimplex {γ : ℝ} (hγ₁ : γ < 1) :
    bellmanFlowSet (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) γ =
      probSimplex (Unit × Fin 2) := by
  ext μ; rw [mem_bellmanFlowSet_iff, mem_probSimplex_iff]; refine and_congr_right fun _ ↦ ?_
  have hflow : ⟪flowCol (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) γ (), μ⟫_ℝ =
      (1 - γ) * ∑ sa : Unit × Fin 2, μ sa := by
    rw [inner_flowCol_eq, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, PMF.pure_apply,
      ↓reduceIte, ENNReal.toReal_one, mul_one]; ring
  refine ⟨fun h ↦ mul_left_cancel₀ (sub_ne_zero.2 hγ₁.ne') ?_,
    fun hsum _ ↦ by rw [hflow, hsum, mul_one]; simp⟩
  have h0 := h (); rw [hflow] at h0
  simpa only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one] using
    h0.trans (mul_one _).symm

private lemma mem_unit_probSimplex_iff (μ : EuclideanSpace ℝ (Unit × Fin 2)) :
    μ ∈ probSimplex (Unit × Fin 2) ↔
      0 ≤ μ ((), 0) ∧ 0 ≤ μ ((), 1) ∧ μ ((), 0) + μ ((), 1) = 1 := by
  rw [mem_probSimplex_iff, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
    Fin.isValue]
  exact ⟨fun ⟨hnn, hsum⟩ ↦ ⟨hnn ((), 0), hnn ((), 1), hsum⟩,
    fun ⟨h0, h1, hsum⟩ ↦ ⟨fun ⟨⟨⟩, a⟩ ↦ by fin_cases a <;> assumption, hsum⟩⟩

private lemma running_example_dualFun (ξ : Unit → ℝ) :
    cmdpDualFun (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) (1 / 2)
        (fun _ ↦ basisVec ((), (1 : Fin 2))) (fun _ ↦ 3 / 4) (fun _ ↦ 0)
        (basisVec ((), (1 : Fin 2))) ξ =
      if ξ () ≤ 1 then 1 - ξ () / 4 else 3 * ξ () / 4 := by
  have hM := unit_bellmanFlowSet_eq_probSimplex (by norm_num : (1 / 2 : ℝ) < 1)
  have hlag : ∀ μ : EuclideanSpace ℝ (Unit × Fin 2),
      cmdpLagrangian (fun _ ↦ basisVec ((), (1 : Fin 2))) (fun _ ↦ 3 / 4) (fun _ ↦ 0)
        (basisVec ((), (1 : Fin 2))) μ ξ = (1 - ξ ()) * μ ((), 1) + 3 * ξ () / 4 := fun μ ↦ by
    simp only [cmdpLagrangian_apply, inner_basisVec_left, sub_zero,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]; ring
  have hbasis : ∀ a : Fin 2, basisVec ((), a) ∈
      bellmanFlowSet (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) (1 / 2) :=
    fun a ↦ by rw [hM, mem_unit_probSimplex_iff]; fin_cases a <;> simp [basisVec_apply]
  rw [cmdpDualFun_def]; split_ifs with hξ
  · refine IsGreatest.csSup_eq ⟨⟨basisVec ((), 1), hbasis 1, by
      dsimp only; rw [hlag]; simp only [basisVec_apply, ↓reduceIte]; ring⟩, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩; rw [hM, mem_unit_probSimplex_iff] at hμ; dsimp only; rw [hlag]; nlinarith
  · refine IsGreatest.csSup_eq ⟨⟨basisVec ((), 0), hbasis 0, by
      dsimp only; rw [hlag]; simp [basisVec_apply]⟩, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩; rw [hM, mem_unit_probSimplex_iff] at hμ; dsimp only; rw [hlag]; nlinarith

/-- **Unregularized CMDP running example**: unregularized 1-state 2-action CMDP with $f = 0$,
$\mathbf{r} = (0, 1)$, $\mathbf{\Psi} = (0, 1)$, $b = 3/4$, and unique primal optimum
$\boldsymbol{\mu}^* = (1/4, 3/4)$, explicit dual function $g(\xi) = \mathbf{1}_{\xi \le 1}(1 -
\xi/4) + \mathbf{1}_{\xi > 1}(3\xi/4)$, unique dual optimum $\xi^* = 1$ with optimal value $3/4$,
and strict inclusion $\mathsf{RL}_{\mathcal{F}}(\mathbf{r}) \subset
\mathsf{RL}_{\mathcal{M}}(\mathbf{r} - \mathbf{\Psi}\xi^*) = \mathcal{M}$. -/
theorem running_example :
    let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
    let ν₀ : PMF Unit := PMF.pure ()
    let γ : ℝ := 1 / 2
    let Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2) := fun _ ↦ basisVec ((), (1 : Fin 2))
    let b : Unit → ℝ := fun _ ↦ 3 / 4
    let f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ := fun _ ↦ 0
    let r : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), (1 : Fin 2))
    let μOpt : EuclideanSpace ℝ (Unit × Fin 2) :=
      (1 / 4 : ℝ) • basisVec ((), (0 : Fin 2)) + (3 / 4 : ℝ) • basisVec ((), (1 : Fin 2))
    let ξOpt : Unit → ℝ := fun _ ↦ 1
    HasStrictSlater P ν₀ γ Ψ b ∧
    bellmanFlowSet P ν₀ γ = probSimplex (Unit × Fin 2) ∧
    rlSet P ν₀ γ Ψ b f r = {μOpt} ∧
    cmdpObj f μOpt r = 3 / 4 ∧
    (∀ ξ : Unit → ℝ,
      cmdpDualFun P ν₀ γ Ψ b f r ξ =
        if ξ () ≤ 1 then 1 - ξ () / 4 else 3 * ξ () / 4) ∧
    (∀ ξ : Unit → ℝ, (∀ k, 0 ≤ ξ k) →
      (IsMinOn (cmdpDualFun P ν₀ γ Ψ b f r) {ξ' | ∀ k, 0 ≤ ξ' k} ξ ↔ ξ = ξOpt)) ∧
    cmdpDualFun P ν₀ γ Ψ b f r ξOpt = 3 / 4 ∧
    r - ∑ k : Unit, ξOpt k • Ψ k = 0 ∧
    unconstrainedRLSet P ν₀ γ f (r - ∑ k : Unit, ξOpt k • Ψ k) = bellmanFlowSet P ν₀ γ ∧
    rlSet P ν₀ γ Ψ b f r ⊂
      unconstrainedRLSet P ν₀ γ f (r - ∑ k : Unit, ξOpt k • Ψ k) := by
  intro P ν₀ γ Ψ b f r μOpt ξOpt
  have hM := unit_bellmanFlowSet_eq_probSimplex (by norm_num : γ < 1)
  let μs : EuclideanSpace ℝ (Unit × Fin 2) :=
    (1 / 2 : ℝ) • basisVec ((), (0 : Fin 2)) + (1 / 2 : ℝ) • basisVec ((), (1 : Fin 2))
  have hμs : μs ((), (0 : Fin 2)) = 1 / 2 ∧ μs ((), (1 : Fin 2)) = 1 / 2 := by
    simp [μs, basisVec_apply]
  have hslater : HasStrictSlater P ν₀ γ Ψ b := by
    have hsl : ∀ k : Unit, ⟪Ψ k, μs⟫_ℝ < b k := fun _ ↦ by
      simp only [Ψ, b, inner_basisVec_left, hμs.2]; norm_num
    refine ⟨μs, ⟨hM ▸ (mem_unit_probSimplex_iff μs).2 ⟨by linarith, by linarith, by linarith⟩,
      fun k ↦ (hsl k).le⟩, fun ⟨⟨⟩, a⟩ ↦ ?_, hsl⟩
    fin_cases a <;> [change 0 < μs ((), 0); change 0 < μs ((), 1)] <;> linarith
  have hμOpt : μOpt ((), (0 : Fin 2)) = 1 / 4 ∧ μOpt ((), (1 : Fin 2)) = 3 / 4 := by
    simp [μOpt, basisVec_apply]
  have hμOpt_mem : μOpt ∈ feasibleSet P ν₀ γ Ψ b :=
    ⟨hM ▸ (mem_unit_probSimplex_iff μOpt).2 ⟨by linarith, by linarith, by linarith⟩,
      fun _ ↦ by simp only [Ψ, b, inner_basisVec_left, hμOpt.2]; rfl⟩
  have hμOpt_obj : cmdpObj f μOpt r = 3 / 4 := by simp [cmdpObj_apply, f, r, hμOpt.2]
  have hrl_eq : rlSet P ν₀ γ Ψ b f r = {μOpt} := by
    ext μ; rw [mem_rlSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨hμF, hmax⟩ ↦ ?_, ?_⟩
    · have hle := hmax _ hμOpt_mem; have hμ_prob := hμF.1
      rw [hM, mem_unit_probSimplex_iff] at hμ_prob
      have hμ_cost : μ ((), (1 : Fin 2)) ≤ 3 / 4 := by
        simpa [Ψ, b, inner_basisVec_left] using hμF.2 ()
      have hμ_obj : cmdpObj f μ r = μ ((), (1 : Fin 2)) := by simp [cmdpObj_apply, f, r]
      ext ⟨⟨⟩, a⟩; fin_cases a <;>
        [change μ ((), 0) = μOpt ((), 0); change μ ((), 1) = μOpt ((), 1)] <;> linarith
    · rintro rfl; refine ⟨hμOpt_mem, fun ν hν ↦ ?_⟩
      have hν_cost : ν ((), (1 : Fin 2)) ≤ 3 / 4 := by
        simpa [Ψ, b, inner_basisVec_left] using hν.2 ()
      rw [hμOpt_obj]; simpa [cmdpObj_apply, f, r] using hν_cost
  have hdual := running_example_dualFun
  have hmin_iff : ∀ ξ : Unit → ℝ, (∀ k, 0 ≤ ξ k) →
      (IsMinOn (cmdpDualFun P ν₀ γ Ψ b f r) {ξ' | ∀ k, 0 ≤ ξ' k} ξ ↔ ξ = ξOpt) := fun ξ _ ↦ by
    refine ⟨fun hmin ↦ ?_, fun h ξ' hξ' ↦ ?_⟩
    · have hle := hmin (fun _ ↦ zero_le_one : ∀ k, 0 ≤ ξOpt k)
      dsimp only [Set.mem_ofPred_eq] at hle; rw [hdual ξ, hdual ξOpt] at hle
      ext ⟨⟩; dsimp only [ξOpt] at hle; split_ifs at hle <;> linarith
    · subst h; dsimp only [Set.mem_ofPred_eq]; rw [hdual ξOpt, hdual ξ']
      dsimp only [ξOpt]; split_ifs <;> linarith [hξ' ()]
  have hdual_val : cmdpDualFun P ν₀ γ Ψ b f r ξOpt = 3 / 4 := by
    rw [hdual ξOpt]; dsimp only [ξOpt]; norm_num
  have hr_mod : r - ∑ k : Unit, ξOpt k • Ψ k = 0 := by simp [r, Ψ, ξOpt]
  have hunconstr_eq : unconstrainedRLSet P ν₀ γ f (r - ∑ k : Unit, ξOpt k • Ψ k) =
      bellmanFlowSet P ν₀ γ := by
    rw [hr_mod]; ext μ; simp [mem_unconstrainedRLSet_iff, cmdpObj_apply, f]
  have hssub :
      rlSet P ν₀ γ Ψ b f r ⊂ unconstrainedRLSet P ν₀ γ f (r - ∑ k : Unit, ξOpt k • Ψ k) := by
    rw [hrl_eq, hunconstr_eq, hM]
    refine ssubset_iff_subset_ne.2 ⟨fun μ hμ ↦ (mem_singleton_iff.1 hμ) ▸ (hM ▸ hμOpt_mem.1),
      fun heq ↦ ?_⟩
    have he1 := congrArg (fun ν : EuclideanSpace ℝ (Unit × Fin 2) ↦ ν ((), (1 : Fin 2)))
      (mem_singleton_iff.1 (heq ▸ (mem_unit_probSimplex_iff (basisVec ((), 1))).2
        (by simp [basisVec_apply])))
    simp [basisVec_apply] at he1; linarith
  exact ⟨hslater, hM, hrl_eq, hμOpt_obj, hdual, hmin_iff, hdual_val, hr_mod, hunconstr_eq, hssub⟩

private lemma sq_sub_one_strictConvexOn :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ (x - 1) ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : (a + b) * (a * (x - 1) ^ 2 + b * (y - 1) ^ 2) -
      (a * x + b * y - (a + b)) ^ 2 = a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at hid
  nlinarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))]

private lemma two_sq_sub_sqrt_strictConvexOn :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun y : ℝ ↦ 2 * y ^ 2 - Real.sqrt (max 0 y)) := by
  refine ⟨convex_Ici 0, fun y₁ hy₁ y₂ hy₂ hy a b ha hb hab ↦ ?_⟩
  simp only [mem_Ici, smul_eq_mul] at hy₁ hy₂ ⊢
  rw [max_eq_right hy₁, max_eq_right hy₂,
    max_eq_right (add_nonneg (mul_nonneg ha.le hy₁) (mul_nonneg hb.le hy₂))]
  have hquad : 2 * (a * y₁ + b * y₂) ^ 2 < a * (2 * y₁ ^ 2) + b * (2 * y₂ ^ 2) := by
    have hid : (a + b) * (a * (2 * y₁ ^ 2) + b * (2 * y₂ ^ 2)) - 2 * (a * y₁ + b * y₂) ^ 2 =
        2 * a * b * (y₁ - y₂) ^ 2 := by ring
    rw [hab, one_mul] at hid
    linarith [mul_pos (mul_pos (mul_pos two_pos ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hy))]
  have hsqrt_le : a * Real.sqrt y₁ + b * Real.sqrt y₂ ≤ Real.sqrt (a * y₁ + b * y₂) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hid : (a * Real.sqrt y₁ + b * Real.sqrt y₂) ^ 2 =
        (a + b) * (a * Real.sqrt y₁ ^ 2 + b * Real.sqrt y₂ ^ 2) -
          a * b * (Real.sqrt y₁ - Real.sqrt y₂) ^ 2 := by ring
    rw [hid, hab, one_mul, Real.sq_sqrt hy₁, Real.sq_sqrt hy₂]
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (Real.sqrt y₁ - Real.sqrt y₂))]
  linarith

private lemma counterexample_f_strictConvexOn :
    StrictConvexOn ℝ (nonnegOrthant (Unit × Fin 2))
      (fun μ : EuclideanSpace ℝ (Unit × Fin 2) ↦
        (μ ((), 0) - 1) ^ 2 + 2 * (μ ((), 1)) ^ 2 - Real.sqrt (max 0 (μ ((), 1)))) := by
  refine ⟨convex_nonnegOrthant, fun μ₁ hμ₁ μ₂ hμ₂ hne a b ha hb hab ↦ ?_⟩
  have h1 := sq_sub_one_strictConvexOn; have h2 := two_sq_sub_sqrt_strictConvexOn
  have hle1 := h1.convexOn.2 (hμ₁ ((), 0)) (hμ₂ ((), 0)) ha.le hb.le hab
  have hle2 := h2.convexOn.2 (hμ₁ ((), 1)) (hμ₂ ((), 1)) ha.le hb.le hab
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hle1 hle2 ⊢
  by_cases h0 : μ₁ ((), (0 : Fin 2)) = μ₂ ((), (0 : Fin 2))
  · have hlt2 := h2.2 (hμ₁ ((), 1)) (hμ₂ ((), 1))
      (fun h1eq ↦ hne <| by ext ⟨⟨⟩, i⟩; fin_cases i <;> assumption) ha hb hab
    simp only [smul_eq_mul] at hlt2; linarith
  · have hlt1 := h1.2 (hμ₁ ((), 0)) (hμ₂ ((), 0)) h0 ha hb hab
    simp only [smul_eq_mul] at hlt1; linarith

private lemma counterexample_witness_pos (ξ : Unit → ℝ) (hξ : ∀ k, 0 ≤ ξ k) :
    ∃ μt ∈ bellmanFlowSet (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) (1 / 2),
      0 < cmdpObj
        (fun μ : EuclideanSpace ℝ (Unit × Fin 2) ↦
          (μ ((), 0) - 1) ^ 2 + 2 * (μ ((), 1)) ^ 2 - Real.sqrt (max 0 (μ ((), 1))))
        μt (0 - ∑ k : Unit, ξ k • basisVec ((), (1 : Fin 2))) := by
  let c : ℝ := ξ (); have hc : 0 ≤ c := hξ (); have hc3 : 0 < c + 3 := by linarith
  let t : ℝ := 1 / (4 * (c + 3) ^ 2)
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 := by dsimp only [t]; rw [div_lt_one (by positivity)]; nlinarith
  let μt : EuclideanSpace ℝ (Unit × Fin 2) :=
    (1 - t) • basisVec ((), (0 : Fin 2)) + t • basisVec ((), (1 : Fin 2))
  have hμt : μt ((), (0 : Fin 2)) = 1 - t ∧ μt ((), (1 : Fin 2)) = t := by
    simp [μt, basisVec_apply]
  have hobj : cmdpObj (fun μ : EuclideanSpace ℝ (Unit × Fin 2) ↦
        (μ ((), 0) - 1) ^ 2 + 2 * (μ ((), 1)) ^ 2 - Real.sqrt (max 0 (μ ((), 1))))
      μt (0 - ∑ k : Unit, ξ k • basisVec ((), (1 : Fin 2))) =
      Real.sqrt t - 3 * t ^ 2 - c * t := by
    rw [cmdpObj_apply, zero_sub, inner_neg_left, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, real_inner_smul_left, inner_basisVec_left, hμt.1, hμt.2,
      max_eq_right ht_pos.le]
    change -(ξ () * t) - (((1 - t - 1) ^ 2 + 2 * t ^ 2) - Real.sqrt t) = _; dsimp only [c]; ring
  have hsqrt_t : Real.sqrt t = 1 / (2 * (c + 3)) := by
    rw [show t = (1 / (2 * (c + 3))) ^ 2 by dsimp only [t]; field_simp [hc3.ne']; ring,
      Real.sqrt_sq (by positivity)]
  have h3t2 : 3 * t ^ 2 ≤ 3 * t := by nlinarith
  have hdiff : Real.sqrt t - (c + 3) * t = 1 / (4 * (c + 3)) := by
    rw [hsqrt_t]; dsimp only [t]; field_simp [hc3.ne']; ring
  refine ⟨μt, ?_, by rw [hobj]; linarith [show (0 : ℝ) < 1 / (4 * (c + 3)) by positivity]⟩
  rw [unit_bellmanFlowSet_eq_probSimplex (by norm_num), mem_unit_probSimplex_iff, hμt.1, hμt.2]
  exact ⟨by linarith, ht_pos.le, by ring⟩

/-- **Counterexample showing nonempty relative interior does not imply strong duality**: there
exists a CMDP with $\gamma = 1/2$, closed convex $\mathcal{X} =
\mathbb{R}_+^{\mathcal{S} \times \mathcal{A}} \supseteq \Delta_{\mathcal{S} \times \mathcal{A}}$,
continuous strictly convex $f$ on $\mathcal{X}$, and nonempty $\mathbf{relint}\,\mathcal{F}$, for
which neither a dual optimum $\boldsymbol{\xi}^* \ge \mathbf{0}$ exists nor
$\mathsf{RL}_{\mathcal{F}}(\mathbf{r}) = \mathsf{RL}_{\mathcal{M}}(\mathbf{r} -
\mathbf{\Psi}\boldsymbol{\xi})$ holds for any $\boldsymbol{\xi} \ge \mathbf{0}$. -/
theorem exists_relint_nonempty_strong_duality_fails :
    ∃ (P : Unit → Fin 2 → PMF Unit) (ν₀ : PMF Unit) (γ : ℝ)
      (Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2)) (b : Unit → ℝ)
      (X : Set (EuclideanSpace ℝ (Unit × Fin 2))) (f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ)
      (r : EuclideanSpace ℝ (Unit × Fin 2)),
      0 < γ ∧ γ < 1 ∧ IsClosed X ∧ Convex ℝ X ∧ probSimplex (Unit × Fin 2) ⊆ X ∧
        ContinuousOn f X ∧ StrictConvexOn ℝ X f ∧
        (relint (feasibleSet P ν₀ γ Ψ b)).Nonempty ∧
        (¬ ∃ ξ : Unit → ℝ, (∀ k, 0 ≤ ξ k) ∧
          IsMinOn (cmdpDualFun P ν₀ γ Ψ b f r) {ξ' | ∀ k, 0 ≤ ξ' k} ξ) ∧
        (¬ ∃ ξ : Unit → ℝ, (∀ k, 0 ≤ ξ k) ∧
          rlSet P ν₀ γ Ψ b f r = unconstrainedRLSet P ν₀ γ f (r - ∑ k : Unit, ξ k • Ψ k)) := by
  let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
  let ν₀ : PMF Unit := PMF.pure ()
  let γ : ℝ := 1 / 2
  let Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2) := fun _ ↦ basisVec ((), (1 : Fin 2))
  let b : Unit → ℝ := fun _ ↦ 0
  let X : Set (EuclideanSpace ℝ (Unit × Fin 2)) := nonnegOrthant (Unit × Fin 2)
  let f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ := fun μ ↦
    (μ ((), 0) - 1) ^ 2 + 2 * (μ ((), 1)) ^ 2 - Real.sqrt (max 0 (μ ((), 1)))
  let r : EuclideanSpace ℝ (Unit × Fin 2) := 0
  have hM := unit_bellmanFlowSet_eq_probSimplex (by norm_num : γ < 1)
  let μ₀ : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), (0 : Fin 2))
  have hμ₀_F : μ₀ ∈ feasibleSet P ν₀ γ Ψ b :=
    ⟨hM ▸ (mem_unit_probSimplex_iff μ₀).2 (by simp [μ₀, basisVec_apply]),
      fun _ ↦ by simp [μ₀, Ψ, b, basisVec_apply]⟩
  have hμ₀_obj : ∀ ξ : Unit → ℝ, cmdpObj f μ₀ (r - ∑ k : Unit, ξ k • Ψ k) = 0 := fun ξ ↦ by
    simp [cmdpObj_apply, f, r, μ₀, Ψ, real_inner_smul_left, basisVec_apply]
  have hμ₀_rl : μ₀ ∈ rlSet P ν₀ γ Ψ b f r := ⟨hμ₀_F, fun ν hν ↦ by
    have hνM := hν.1; rw [hM, mem_unit_probSimplex_iff] at hνM
    have hν1 : ν ((), (1 : Fin 2)) = 0 := le_antisymm
      (by simpa [Ψ, b, inner_basisVec_left] using hν.2 ()) hνM.2.1
    have hν0 : ν ((), (0 : Fin 2)) = 1 := by linarith
    dsimp only [Set.mem_ofPred_eq]; simp [cmdpObj_apply, f, r, μ₀, basisVec_apply, hν0, hν1]⟩
  have hf_cont : Continuous f :=
    (((PiLp.continuous_apply 2 _ ((), 0)).sub continuous_const).pow 2).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ ((), 1)).pow 2)) |>.sub
      (Real.continuous_sqrt.comp (continuous_const.max (PiLp.continuous_apply 2 _ ((), 1))))
  refine ⟨P, ν₀, γ, Ψ, b, X, f, r, by norm_num, by norm_num,
    isClosed_nonnegOrthant, convex_nonnegOrthant, probSimplex_subset_nonnegOrthant,
    hf_cont.continuousOn, counterexample_f_strictConvexOn,
    (relint_nonempty_iff_nonempty (convex_feasibleSet P ν₀ γ Ψ b)).2 ⟨μ₀, hμ₀_F⟩, ?_, ?_⟩
  · rintro ⟨ξ, hξ, hmin⟩
    obtain ⟨μt, hμt_M, hpos_obj⟩ := counterexample_witness_pos ξ hξ
    have hlag_pos : 0 < cmdpDualFun P ν₀ γ Ψ b f r ξ := hpos_obj.trans_le <|
      (by rw [cmdpLagrangian_eq_cmdpObj_add]; simp [b] :
        cmdpObj f μt (r - ∑ k : Unit, ξ k • Ψ k) = cmdpLagrangian Ψ b f r μt ξ).symm ▸
      cmdpLagrangian_le_cmdpDualFun P ν₀ γ Ψ b f r hμt_M ξ
        (bddAbove_image_cmdpLagrangian P ν₀ (by norm_num : γ < 1) Ψ b hf_cont.continuousOn r ξ)
    let d : ℝ := cmdpDualFun P ν₀ γ Ψ b f r ξ; let M : ℝ := 1 / (2 * d)
    have hM_pos : 0 < M := by positivity
    let ξ' : Unit → ℝ := fun _ ↦ M
    have hdual_le : cmdpDualFun P ν₀ γ Ψ b f r ξ' ≤ d / 2 := by
      rw [cmdpDualFun_def]; refine csSup_le ⟨_, μ₀, hμ₀_F.1, rfl⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩; rw [hM, mem_unit_probSimplex_iff] at hμ
      let u : ℝ := μ ((), 1)
      have hu0 : 0 ≤ u := hμ.2.1; have hμ0 : μ ((), 0) = 1 - u := by linarith [hμ.2.2]
      have hlag_formula : cmdpLagrangian Ψ b f r μ ξ' = Real.sqrt u - 3 * u ^ 2 - M * u := by
        rw [cmdpLagrangian_apply, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        dsimp only [r, f, ξ', b, Ψ]
        rw [inner_zero_left, zero_sub, inner_basisVec_left, hμ0, max_eq_right hu0]; ring
      have hid : Real.sqrt u - M * u = d / 2 - M * (Real.sqrt u - 1 / (2 * M)) ^ 2 := by
        have hd_eq : 1 / (4 * M) = d / 2 := by dsimp only [M]; field_simp [hlag_pos.ne']; ring
        rw [← hd_eq, sub_sq, Real.sq_sqrt hu0]; field_simp [hM_pos.ne']; ring
      nlinarith [mul_nonneg hM_pos.le (sq_nonneg (Real.sqrt u - 1 / (2 * M))), sq_nonneg u]
    have hmin_le := hmin (fun _ ↦ hM_pos.le)
    change d ≤ cmdpDualFun P ν₀ γ Ψ b f r ξ' at hmin_le; linarith
  · rintro ⟨ξ, hξ, heq⟩
    obtain ⟨μt, hμt_M, hpos_obj⟩ := counterexample_witness_pos ξ hξ
    have hmem : μ₀ ∈ unconstrainedRLSet P ν₀ γ f (r - ∑ k : Unit, ξ k • Ψ k) := heq ▸ hμ₀_rl
    rw [mem_unconstrainedRLSet_iff] at hmem
    have hle := hmem.2 _ hμt_M; rw [hμ₀_obj ξ] at hle; linarith

end Counterexamples

end Papers.arxiv_2306_00629
end
