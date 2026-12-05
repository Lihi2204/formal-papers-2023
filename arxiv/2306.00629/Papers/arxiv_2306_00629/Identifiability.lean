module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_00629.Entropy
public import Papers.arxiv_2306_00629.FeasibleGeometry

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constrained IRL Consistency, Identifiability, and State-Action-State Rewards

Formalization of Section 4.1 (`\label{ass:realizability}`,
`\eqref{eq:cirl_occ_exact}`), Section 4.2, and Appendix C.2–C.4 (including the conjugate
remark and state-action-state reward identifiability `\label{app:cor:sas_rewards}`) from
Schlaginhaufen and Kamgarpour, *"Identifiability and Generalizability in Constrained Inverse
Reinforcement Learning"* (`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.irlGapObj`, `Papers.arxiv_2306_00629.irlSet`,
  `Papers.arxiv_2306_00629.unrestrictedIRLSet`,
  `Papers.arxiv_2306_00629.unconstrainedIRLSet`,
  `Papers.arxiv_2306_00629.unrestrictedUnconstrainedIRLSet`: min-max IRL gap objective and
  constrained/unconstrained IRL solution maps (`\eqref{eq:cirl_occ_exact}`).
- `Papers.arxiv_2306_00629.mem_irlSet_iff_mem_rlSet`,
  `Papers.arxiv_2306_00629.irlSet_eq_unrestrictedIRLSet_inter`,
  `Papers.arxiv_2306_00629.rlSet_eq_singleton_of_mem_irlSet`,
  `Papers.arxiv_2306_00629.iUnion_rlSet_irlSet_eq_singleton`: consistency of constrained IRL
  (Proposition 4.2) and its intersection and unique-recovery
  consequences (Corollary 4.3).
- `Papers.arxiv_2306_00629.mem_rlSet_iff_mem_subdiffOn_add_normalCone`,
  `Papers.arxiv_2306_00629.mem_rlSet_iff_mem_subdiffOn_add_normalCone_of_nonnegOrthant`,
  `Papers.arxiv_2306_00629.mem_rlSet_iff_firstOrder_of_subdiffOn_eq_singleton`,
  `Papers.arxiv_2306_00629.unrestrictedIRLSet_eq_subdiffOn_add`,
  `Papers.arxiv_2306_00629.unrestrictedIRLSet_eq_subdifferential_add_erealIndicator`,
  `Papers.arxiv_2306_00629.rlSet_eq_subdifferential_fenchelConjugate`: reward identifiability
  via Moreau–Rockafellar subdifferential calculus (Theorem 4.5, Remark 4.6, Corollary 4.7, and the
  Appendix C.3 conjugate remark).
- `Papers.arxiv_2306_00629.rlSet_subset_relint_bellmanFlowSet`,
  `Papers.arxiv_2306_00629.unrestrictedIRLSet_eq_singleton_gradient_add`,
  `Papers.arxiv_2306_00629.rlSet_entropyReg_subset_relint`,
  `Papers.arxiv_2306_00629.unrestrictedIRLSet_entropyReg_eq`,
  `Papers.arxiv_2306_00629.rlSet_relEntropyReg_subset_relint`,
  `Papers.arxiv_2306_00629.unrestrictedIRLSet_relEntropyReg_eq`: essential-smoothness
  identifiability (Corollary 4.10) and its Shannon and relative entropy specializations.
- `Papers.arxiv_2306_00629.sasRewardOp`, `Papers.arxiv_2306_00629.sasDiagEmbed`,
  `Papers.arxiv_2306_00629.finrank_ker_sasRewardOp`,
  `Papers.arxiv_2306_00629.mem_rlSet_sasRewardOp_iff`: state-action-state reward reduction
  (Appendix C.4).

## Source correspondence

- Section 4.1 & Appendix C.2 (`\eqref{eq:cirl_occ_exact}`): `irlGapObj` through
  `iUnion_rlSet_irlSet_eq_singleton`.
- Section 4.2 & Appendix C.3 (`\label{thm:identifiability}`, Appendix C.3 Remark):
  `mem_rlSet_iff_mem_subdiffOn_add_normalCone` through `rlSet_eq_subdifferential_fenchelConjugate`.
- Section 4.2 & Appendix C.5:
  `rlSet_subset_relint_bellmanFlowSet` through `unrestrictedIRLSet_relEntropyReg_eq`.
- Appendix C.4: `sasRewardOp` through `mem_rlSet_sasRewardOp_iff`.

## Formalization Notes

- Appendix C.4: the surjective expectation map
  $\mathbf{A} : \mathbb{R}^{n^2 m} \to \mathbb{R}^{nm}$ has kernel dimension
  $n^2 m - nm = nm(n - 1)$ (`finrank_ker_sasRewardOp`), rather than $n(nm - 1)$ as written in the
  preprint (the two formulas disagree whenever $n \ge 2$ and $m \ge 2$).
- Section 4.2: as in Assumption 3.2, the literal
  nonempty relative-interior condition $\mathbf{relint}\,\mathcal{F} \neq \emptyset$ does not rule
  out boundary-only feasible sets or unreachable states; the theorems here use the repaired
  qualification $(\mathcal{F} \cap \mathbf{int}\,\mathcal{X}) \neq \emptyset$ and
  `HasStrictSlater`.
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace Metric Set TauCeti
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Section 4.1: Min-Max IRL Formulation and Consistency -/

section MinMaxConsistency

variable {S A K : Type*}

/-- Inner supremum $\sup_{\boldsymbol{\mu} \in \mathcal{F}} (\langle \mathbf{r},
\boldsymbol{\mu} - \boldsymbol{\mu}^E \rangle - f(\boldsymbol{\mu}))$ of the min-max IRL
objective. -/
def irlGapObj [Fintype S] [Fintype A] (F : Set (EuclideanSpace ℝ (S × A)))
    (f : EuclideanSpace ℝ (S × A) → ℝ) (μE r : EuclideanSpace ℝ (S × A)) : ℝ :=
  sSup ((fun μ ↦ ⟪r, μ - μE⟫_ℝ - f μ) '' F)

/-- Definitional unfolding of `irlGapObj`. -/
lemma irlGapObj_def [Fintype S] [Fintype A] (F : Set (EuclideanSpace ℝ (S × A)))
    (f : EuclideanSpace ℝ (S × A) → ℝ) (μE r : EuclideanSpace ℝ (S × A)) :
    irlGapObj F f μE r = sSup ((fun μ ↦ ⟪r, μ - μE⟫_ℝ - f μ) '' F) := rfl

/-- Constrained IRL solution map
$\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}(\boldsymbol{\mu}^E) =
\arg\min_{\mathbf{r} \in \mathcal{R}} \sup_{\boldsymbol{\mu} \in \mathcal{F}}
(\langle \mathbf{r}, \boldsymbol{\mu} - \boldsymbol{\mu}^E \rangle - f(\boldsymbol{\mu}))$. -/
def irlSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (R : Set (EuclideanSpace ℝ (S × A))) (μE : EuclideanSpace ℝ (S × A)) :
    Set (EuclideanSpace ℝ (S × A)) :=
  {r ∈ R | IsMinOn (irlGapObj (feasibleSet P ν₀ γ Ψ b) f μE) R r}

/-- Definitional unfolding of `irlSet`. -/
lemma irlSet_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (R : Set (EuclideanSpace ℝ (S × A))) (μE : EuclideanSpace ℝ (S × A)) :
    irlSet P ν₀ γ Ψ b f R μE =
      {r ∈ R | IsMinOn (irlGapObj (feasibleSet P ν₀ γ Ψ b) f μE) R r} := rfl

/-- Membership characterization of `irlSet`. -/
@[simp, grind =] lemma mem_irlSet_iff [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (R : Set (EuclideanSpace ℝ (S × A))) (μE r : EuclideanSpace ℝ (S × A)) :
    r ∈ irlSet P ν₀ γ Ψ b f R μE ↔
      r ∈ R ∧ IsMinOn (irlGapObj (feasibleSet P ν₀ γ Ψ b) f μE) R r := Iff.rfl

/-- Unrestricted constrained IRL solution map
$\mathsf{IRL}_{\mathcal{F}}(\boldsymbol{\mu}^E) =
\mathsf{IRL}_{\mathbb{R}^{nm}, \mathcal{F}}(\boldsymbol{\mu}^E)$. -/
def unrestrictedIRLSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (μE : EuclideanSpace ℝ (S × A)) : Set (EuclideanSpace ℝ (S × A)) :=
  irlSet P ν₀ γ Ψ b f Set.univ μE

/-- Definitional unfolding of `unrestrictedIRLSet`. -/
lemma unrestrictedIRLSet_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (μE : EuclideanSpace ℝ (S × A)) :
    unrestrictedIRLSet P ν₀ γ Ψ b f μE = irlSet P ν₀ γ Ψ b f Set.univ μE := rfl

/-- Membership characterization of `unrestrictedIRLSet`. -/
@[simp, grind =] lemma mem_unrestrictedIRLSet_iff [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (μE r : EuclideanSpace ℝ (S × A)) :
    r ∈ unrestrictedIRLSet P ν₀ γ Ψ b f μE ↔
      IsMinOn (irlGapObj (feasibleSet P ν₀ γ Ψ b) f μE) Set.univ r := by
  simp [unrestrictedIRLSet_def]

/-- Unconstrained IRL solution map
$\mathsf{IRL}_{\mathcal{R}, \mathcal{M}}(\boldsymbol{\mu}^E)$ over the Bellman occupancy
polytope $\mathcal{M}$. -/
def unconstrainedIRLSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (R : Set (EuclideanSpace ℝ (S × A)))
    (μE : EuclideanSpace ℝ (S × A)) : Set (EuclideanSpace ℝ (S × A)) :=
  irlSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim f R μE

/-- Definitional unfolding of `unconstrainedIRLSet`. -/
lemma unconstrainedIRLSet_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (R : Set (EuclideanSpace ℝ (S × A)))
    (μE : EuclideanSpace ℝ (S × A)) :
    unconstrainedIRLSet P ν₀ γ f R μE =
      irlSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim f R μE := rfl

/-- Membership characterization of `unconstrainedIRLSet`. -/
@[simp, grind =] lemma mem_unconstrainedIRLSet_iff [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (R : Set (EuclideanSpace ℝ (S × A))) (μE r : EuclideanSpace ℝ (S × A)) :
    r ∈ unconstrainedIRLSet P ν₀ γ f R μE ↔
      r ∈ R ∧ IsMinOn (irlGapObj (bellmanFlowSet P ν₀ γ) f μE) R r := by
  simp [unconstrainedIRLSet_def]

/-- Unrestricted unconstrained IRL solution map
$\mathsf{IRL}_{\mathcal{M}}(\boldsymbol{\mu}^E) =
\mathsf{IRL}_{\mathbb{R}^{nm}, \mathcal{M}}(\boldsymbol{\mu}^E)$. -/
def unrestrictedUnconstrainedIRLSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ) (μE : EuclideanSpace ℝ (S × A)) :
    Set (EuclideanSpace ℝ (S × A)) :=
  unrestrictedIRLSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim f μE

/-- Definitional unfolding of `unrestrictedUnconstrainedIRLSet`. -/
lemma unrestrictedUnconstrainedIRLSet_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ) (μE : EuclideanSpace ℝ (S × A)) :
    unrestrictedUnconstrainedIRLSet P ν₀ γ f μE =
      unrestrictedIRLSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim f μE :=
  rfl

/-- Membership characterization of `unrestrictedUnconstrainedIRLSet`. -/
@[simp, grind =] lemma mem_unrestrictedUnconstrainedIRLSet_iff [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (μE r : EuclideanSpace ℝ (S × A)) :
    r ∈ unrestrictedUnconstrainedIRLSet P ν₀ γ f μE ↔
      IsMinOn (irlGapObj (bellmanFlowSet P ν₀ γ) f μE) Set.univ r := by
  simp [unrestrictedUnconstrainedIRLSet_def]

/-- Compactness of $\mathcal{F}$ (for $\gamma < 1$) and continuity of $f$ on $\mathcal{F}$ imply
that the image defining `irlGapObj` is bounded above. -/
lemma bddAbove_irlGapObj_image [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (μE r : EuclideanSpace ℝ (S × A)) :
    BddAbove ((fun μ ↦ ⟪r, μ - μE⟫_ℝ - f μ) '' feasibleSet P ν₀ γ Ψ b) := by
  have hcont : ContinuousOn (fun μ ↦ ⟪r, μ - μE⟫_ℝ - f μ) (feasibleSet P ν₀ γ Ψ b) :=
    (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn.sub hf
  exact ((isCompact_feasibleSet P ν₀ hγ₁ Ψ b).image_of_continuousOn hcont).bddAbove

/-- Universal lower bound $-f(\boldsymbol{\mu}^E) \le \sup_{\boldsymbol{\mu} \in \mathcal{F}}
(\langle \mathbf{r}, \boldsymbol{\mu} - \boldsymbol{\mu}^E \rangle - f(\boldsymbol{\mu}))$
whenever $\boldsymbol{\mu}^E \in \mathcal{F}$ and the image is bounded above. -/
lemma neg_le_irlGapObj_of_mem [Fintype S] [Fintype A] {F : Set (EuclideanSpace ℝ (S × A))}
    {f : EuclideanSpace ℝ (S × A) → ℝ} {μE r : EuclideanSpace ℝ (S × A)}
    (hμE : μE ∈ F) (hbdd : BddAbove ((fun μ ↦ ⟪r, μ - μE⟫_ℝ - f μ) '' F)) :
    -f μE ≤ irlGapObj F f μE r :=
  le_csSup hbdd ⟨μE, hμE, by simp⟩

/-- The lower bound $-f(\boldsymbol{\mu}^E)$ of `irlGapObj` is attained at $\mathbf{r}$ if and
only if $\boldsymbol{\mu}^E \in \mathsf{RL}_{\mathcal{F}}(\mathbf{r})$. -/
lemma irlGapObj_eq_neg_iff_mem_rlSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    {μE : EuclideanSpace ℝ (S × A)} (hμE : μE ∈ feasibleSet P ν₀ γ Ψ b)
    (r : EuclideanSpace ℝ (S × A)) :
    irlGapObj (feasibleSet P ν₀ γ Ψ b) f μE r = -f μE ↔ μE ∈ rlSet P ν₀ γ Ψ b f r := by
  have hbdd := bddAbove_irlGapObj_image P ν₀ hγ₁ Ψ b hf μE r
  constructor
  · intro heq
    refine ⟨hμE, fun ν hν ↦ ?_⟩
    have hle : ⟪r, ν - μE⟫_ℝ - f ν ≤ -f μE := heq ▸ le_csSup hbdd ⟨ν, hν, rfl⟩
    rw [inner_sub_right] at hle
    change ⟪r, ν⟫_ℝ - f ν ≤ ⟪r, μE⟫_ℝ - f μE
    linarith
  · intro hrl
    refine le_antisymm ?_ (neg_le_irlGapObj_of_mem hμE hbdd)
    refine csSup_le ⟨-f μE, μE, hμE, by simp⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    have hmax : ⟪r, ν⟫_ℝ - f ν ≤ ⟪r, μE⟫_ℝ - f μE := hrl.2 hν
    change ⟪r, ν - μE⟫_ℝ - f ν ≤ -f μE
    rw [inner_sub_right]
    linarith

/-- Under realizability ($\exists \mathbf{r}^E \in \mathcal{R},\; \boldsymbol{\mu}^E \in
\mathsf{RL}_{\mathcal{F}}(\mathbf{r}^E)$), the minimizers of the min-max IRL problem are
precisely the rewards in $\mathcal{R}$ for which $\boldsymbol{\mu}^E$ is optimal in the
constrained RL problem. -/
theorem mem_irlSet_iff_mem_rlSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    {R : Set (EuclideanSpace ℝ (S × A))} {μE : EuclideanSpace ℝ (S × A)}
    (hreal : ∃ rE ∈ R, μE ∈ rlSet P ν₀ γ Ψ b f rE) (r : EuclideanSpace ℝ (S × A)) :
    r ∈ irlSet P ν₀ γ Ψ b f R μE ↔ r ∈ R ∧ μE ∈ rlSet P ν₀ γ Ψ b f r := by
  obtain ⟨rE, hrE_R, hμE_rl⟩ := hreal
  have hμE : μE ∈ feasibleSet P ν₀ γ Ψ b := hμE_rl.1
  have hvalE : irlGapObj (feasibleSet P ν₀ γ Ψ b) f μE rE = -f μE :=
    (irlGapObj_eq_neg_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf hμE rE).2 hμE_rl
  constructor
  · rintro ⟨hrR, hmin⟩
    refine ⟨hrR, (irlGapObj_eq_neg_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf hμE r).1 ?_⟩
    exact le_antisymm (hvalE ▸ hmin hrE_R)
      (neg_le_irlGapObj_of_mem hμE (bddAbove_irlGapObj_image P ν₀ hγ₁ Ψ b hf μE r))
  · rintro ⟨hrR, hrl⟩
    refine ⟨hrR, fun r' _ ↦ ?_⟩
    change irlGapObj (feasibleSet P ν₀ γ Ψ b) f μE r ≤ irlGapObj (feasibleSet P ν₀ γ Ψ b) f μE r'
    rw [(irlGapObj_eq_neg_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf hμE r).2 hrl]
    exact neg_le_irlGapObj_of_mem hμE (bddAbove_irlGapObj_image P ν₀ hγ₁ Ψ b hf μE r')

/-- Under realizability in $\mathcal{R}$, $\mathsf{IRL}_{\mathcal{R},
\mathcal{F}}(\boldsymbol{\mu}^E) = \mathsf{IRL}_{\mathcal{F}}(\boldsymbol{\mu}^E) \cap
\mathcal{R}$. -/
theorem irlSet_eq_unrestrictedIRLSet_inter [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    {R : Set (EuclideanSpace ℝ (S × A))} {μE : EuclideanSpace ℝ (S × A)}
    (hreal : ∃ rE ∈ R, μE ∈ rlSet P ν₀ γ Ψ b f rE) :
    irlSet P ν₀ γ Ψ b f R μE = unrestrictedIRLSet P ν₀ γ Ψ b f μE ∩ R := by
  have ⟨rE, _, hμE_rl⟩ := hreal
  have hreal_univ : ∃ r' ∈ (Set.univ : Set (EuclideanSpace ℝ (S × A))),
      μE ∈ rlSet P ν₀ γ Ψ b f r' := ⟨rE, trivial, hμE_rl⟩
  ext r
  rw [Set.mem_inter_iff, unrestrictedIRLSet_def,
    mem_irlSet_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf hreal,
    mem_irlSet_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf hreal_univ]
  simp [and_comm]

/-- Under realizability and strict convexity of $f$ on $\mathcal{F}$ (for instance whenever $f$
is strictly convex on $\mathcal{M}$), every IRL solution $\mathbf{r} \in
\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}(\boldsymbol{\mu}^E)$ uniquely recovers the expert
occupancy measure $\mathsf{RL}_{\mathcal{F}}(\mathbf{r}) = \{\boldsymbol{\mu}^E\}$. -/
theorem rlSet_eq_singleton_of_mem_irlSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (hf_sc : StrictConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    {R : Set (EuclideanSpace ℝ (S × A))} {μE : EuclideanSpace ℝ (S × A)}
    (hreal : ∃ rE ∈ R, μE ∈ rlSet P ν₀ γ Ψ b f rE)
    {r : EuclideanSpace ℝ (S × A)} (hr : r ∈ irlSet P ν₀ γ Ψ b f R μE) :
    rlSet P ν₀ γ Ψ b f r = {μE} :=
  (subsingleton_rlSet_of_strictConvexOn P ν₀ γ Ψ b hf_sc r).eq_singleton_of_mem
    ((mem_irlSet_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf_cont hreal r).1 hr).2

/-- Under realizability and strict convexity of $f$ on $\mathcal{F}$, $(\mathsf{RL}_{\mathcal{F}}
\circ \mathsf{IRL}_{\mathcal{R}, \mathcal{F}})(\boldsymbol{\mu}^E) = \{\boldsymbol{\mu}^E\}$.
-/
theorem iUnion_rlSet_irlSet_eq_singleton [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (hf_sc : StrictConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    {R : Set (EuclideanSpace ℝ (S × A))} {μE : EuclideanSpace ℝ (S × A)}
    (hreal : ∃ rE ∈ R, μE ∈ rlSet P ν₀ γ Ψ b f rE) :
    (⋃ r ∈ irlSet P ν₀ γ Ψ b f R μE, rlSet P ν₀ γ Ψ b f r) = {μE} := by
  obtain ⟨rE, hrE_R, hμE_rl⟩ := hreal
  have hrE_irl : rE ∈ irlSet P ν₀ γ Ψ b f R μE :=
    (mem_irlSet_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf_cont ⟨rE, hrE_R, hμE_rl⟩ rE).2 ⟨hrE_R, hμE_rl⟩
  ext μ
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr, hμ⟩
    have hsing := rlSet_eq_singleton_of_mem_irlSet P ν₀ hγ₁ Ψ b hf_cont hf_sc
      ⟨rE, hrE_R, hμE_rl⟩ hr
    rw [hsing, Set.mem_singleton_iff] at hμ
    exact hμ
  · rintro rfl
    exact ⟨rE, hrE_irl, hμE_rl⟩

end MinMaxConsistency

/-! ### Section 4.2 & Appendix C.3, C.5: Identifiability and Essential Smoothness -/

section Identifiability

variable {S A K : Type*}

private lemma mem_rlSet_iff_mem_subdiffOn_feasibleSet [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (r μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ rlSet P ν₀ γ Ψ b f r ↔ r ∈ subdiffOn (feasibleSet P ν₀ γ Ψ b) f μ := by
  rw [mem_rlSet_iff, mem_subdiffOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ν _ ↦ ?_
  simp only [cmdpObj_apply, inner_sub_right]
  constructor <;> intro h <;> linarith

private lemma erealExt_feasibleSet_eq_add [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} (f : EuclideanSpace ℝ (S × A) → ℝ)
    (hFX : feasibleSet P ν₀ γ Ψ b ⊆ X) :
    erealExt (feasibleSet P ν₀ γ Ψ b) f =
      erealExt X f + erealIndicator (feasibleSet P ν₀ γ Ψ b) := by
  ext z
  by_cases hz : z ∈ feasibleSet P ν₀ γ Ψ b
  · simp [hz, hFX hz]
  · simp [Pi.add_apply, hz, EReal.add_top_of_ne_bot (erealExt_ne_bot X f z)]

/-- For any convex regularizer $f$ on $\mathcal{X} \supseteq \mathcal{F}$ satisfying the
polyhedral qualification $\mathcal{F} \cap \mathbf{relint}\,\mathcal{X} \neq \emptyset$ and any
$\boldsymbol{\mu} \in \mathcal{F}$, $\boldsymbol{\mu} \in \mathsf{RL}_{\mathcal{F}}(\mathbf{r})$
if and only if $\mathbf{r} \in \partial_{\mathcal{X}} f(\boldsymbol{\mu}) + \mathcal{U} +
\mathcal{C}(\boldsymbol{\mu}) + \mathcal{E}(\boldsymbol{\mu})$. -/
theorem mem_rlSet_iff_mem_subdiffOn_add_normalCone [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf : ConvexOn ℝ X f) (hFX : feasibleSet P ν₀ γ Ψ b ⊆ X)
    (hqual : (feasibleSet P ν₀ γ Ψ b ∩ relint X).Nonempty)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    (r : EuclideanSpace ℝ (S × A)) :
    μ ∈ rlSet P ν₀ γ Ψ b f r ↔
      r ∈ subdiffOn X f μ +
        ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
          activeCostCone Ψ b μ + activeNonnegCone μ) := by
  rw [mem_rlSet_iff_mem_subdiffOn_feasibleSet,
    subdiffOn_add_normalCone_eq_subdiffOn P ν₀ γ Ψ b hf hFX hqual hμ,
    normalCone_feasibleSet_eq P ν₀ γ Ψ b hμ]

/-- Specialization of identifiability to $\mathcal{X} = \mathbb{R}_+^{nm}$ directly under
`HasStrictSlater`. -/
theorem mem_rlSet_iff_mem_subdiffOn_add_normalCone_of_nonnegOrthant [Fintype S] [Fintype A]
    [Finite K] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A))
    (b : K → ℝ) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf : ConvexOn ℝ (nonnegOrthant (S × A)) f) (hs : HasStrictSlater P ν₀ γ Ψ b)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    (r : EuclideanSpace ℝ (S × A)) :
    μ ∈ rlSet P ν₀ γ Ψ b f r ↔
      r ∈ subdiffOn (nonnegOrthant (S × A)) f μ +
        ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
          activeCostCone Ψ b μ + activeNonnegCone μ) := by
  obtain ⟨μ₀, hμ₀, hpos₀, _⟩ := hs
  have hqual : (feasibleSet P ν₀ γ Ψ b ∩ relint (nonnegOrthant (S × A))).Nonempty :=
    ⟨μ₀, hμ₀, interior_subset_relint ((mem_interior_nonnegOrthant_iff μ₀).2 hpos₀)⟩
  exact mem_rlSet_iff_mem_subdiffOn_add_normalCone P ν₀ γ Ψ b hf (fun _ hx ↦ hx.1.1) hqual hμ r

/-- When $\partial_{\mathcal{X}} f(\boldsymbol{\mu}) = \{\mathbf{g}\}$, subdifferential
identifiability reduces to the first-order optimality condition $\langle \mathbf{r} - \mathbf{g},
\boldsymbol{\mu}' - \boldsymbol{\mu} \rangle \le 0$ for all $\boldsymbol{\mu}' \in
\mathcal{F}$. -/
theorem mem_rlSet_iff_firstOrder_of_subdiffOn_eq_singleton [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf : ConvexOn ℝ X f) (hFX : feasibleSet P ν₀ γ Ψ b ⊆ X)
    (hqual : (feasibleSet P ν₀ γ Ψ b ∩ relint X).Nonempty)
    {μ g : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    (hg : subdiffOn X f μ = {g}) (r : EuclideanSpace ℝ (S × A)) :
    μ ∈ rlSet P ν₀ γ Ψ b f r ↔
      ∀ μ' ∈ feasibleSet P ν₀ γ Ψ b, ⟪r - g, μ' - μ⟫_ℝ ≤ 0 := by
  rw [mem_rlSet_iff_mem_subdiffOn_feasibleSet,
    subdiffOn_add_normalCone_eq_subdiffOn P ν₀ γ Ψ b hf hFX hqual hμ, hg, Set.mem_add]
  constructor
  · rintro ⟨a, ha, n, hn, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    rw [mem_normalCone_iff] at hn
    simpa only [add_sub_cancel_left] using hn
  · intro hfo
    exact ⟨g, Set.mem_singleton g, r - g, hfo, add_sub_cancel g r⟩

/-- Under realizability and polyhedral qualification $\mathcal{F} \cap \mathbf{relint}\,\mathcal{X}
\neq \emptyset$, the unrestricted constrained IRL solution set is
$\mathsf{IRL}_{\mathcal{F}}(\boldsymbol{\mu}^E) = \partial_{\mathcal{X}} f(\boldsymbol{\mu}^E) +
\mathcal{U} + \mathcal{C}(\boldsymbol{\mu}^E) + \mathcal{E}(\boldsymbol{\mu}^E)$. -/
theorem unrestrictedIRLSet_eq_subdiffOn_add [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_conv : ConvexOn ℝ X f) (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (hFX : feasibleSet P ν₀ γ Ψ b ⊆ X) (hqual : (feasibleSet P ν₀ γ Ψ b ∩ relint X).Nonempty)
    {μE : EuclideanSpace ℝ (S × A)} (hreal : ∃ rE, μE ∈ rlSet P ν₀ γ Ψ b f rE) :
    unrestrictedIRLSet P ν₀ γ Ψ b f μE =
      subdiffOn X f μE +
        ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
          activeCostCone Ψ b μE + activeNonnegCone μE) := by
  obtain ⟨rE, hrE⟩ := hreal
  ext r
  rw [unrestrictedIRLSet_def,
    mem_irlSet_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf_cont ⟨rE, trivial, hrE⟩]
  simp only [Set.mem_univ, true_and]
  exact mem_rlSet_iff_mem_subdiffOn_add_normalCone P ν₀ γ Ψ b hf_conv hFX hqual hrE.1 r

/-- Under realizability, the unrestricted IRL solution set equals the subdifferential
$\partial g_{\mathcal{F}}(\boldsymbol{\mu}^E)$ of $g_{\mathcal{F}} = \bar{f} +
\delta_{\mathcal{F}}$. -/
theorem unrestrictedIRLSet_eq_subdifferential_add_erealIndicator [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b)) (hFX : feasibleSet P ν₀ γ Ψ b ⊆ X)
    {μE : EuclideanSpace ℝ (S × A)} (hreal : ∃ rE, μE ∈ rlSet P ν₀ γ Ψ b f rE) :
    unrestrictedIRLSet P ν₀ γ Ψ b f μE =
      subdifferential (innerₗ (EuclideanSpace ℝ (S × A)))
        (erealExt X f + erealIndicator (feasibleSet P ν₀ γ Ψ b)) μE := by
  obtain ⟨rE, hrE⟩ := hreal
  ext r
  rw [unrestrictedIRLSet_def,
    mem_irlSet_iff_mem_rlSet P ν₀ hγ₁ Ψ b hf_cont ⟨rE, trivial, hrE⟩]
  simp only [Set.mem_univ, true_and]
  rw [mem_rlSet_iff_mem_subdiffOn_feasibleSet, subdiffOn_eq_subdifferential_erealExt,
    erealExt_feasibleSet_eq_add P ν₀ γ Ψ b f hFX]

/-- For convex continuous $f$ on $\mathcal{X} \supseteq \mathcal{F}$, the closed proper convex
function $g_{\mathcal{F}} = \bar{f} + \delta_{\mathcal{F}}$ satisfies
$\mathsf{RL}_{\mathcal{F}}(\mathbf{r}) = \partial g_{\mathcal{F}}^*(\mathbf{r})$. -/
theorem rlSet_eq_subdifferential_fenchelConjugate [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_conv : ConvexOn ℝ X f) (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (hFX : feasibleSet P ν₀ γ Ψ b ⊆ X) (r : EuclideanSpace ℝ (S × A)) :
    rlSet P ν₀ γ Ψ b f r =
      subdifferential (innerₗ (EuclideanSpace ℝ (S × A)))
        (fenchelConjugate (innerₗ (EuclideanSpace ℝ (S × A)))
          (erealExt X f + erealIndicator (feasibleSet P ν₀ γ Ψ b))) r := by
  have heq := erealExt_feasibleSet_eq_add P ν₀ γ Ψ b f hFX
  have hconv_epi : Convex ℝ
      {p : EuclideanSpace ℝ (S × A) × ℝ | erealExt (feasibleSet P ν₀ γ Ψ b) f p.1 ≤ p.2} :=
    convex_epigraph_erealExt_iff.2 (hf_conv.subset hFX (convex_feasibleSet P ν₀ γ Ψ b))
  have hlsc : LowerSemicontinuous (erealExt (feasibleSet P ν₀ γ Ψ b) f) :=
    lowerSemicontinuous_erealExt_of_continuousOn (isClosed_feasibleSet P ν₀ γ Ψ b) hf_cont
  ext μ
  rw [mem_rlSet_iff_mem_subdiffOn_feasibleSet, subdiffOn_eq_subdifferential_erealExt, ← heq]
  exact fenchelYoung_biconjugate_subdifferential_iff hconv_epi hlsc
    (erealExt_ne_bot (feasibleSet P ν₀ γ Ψ b) f) μ r

/-- For a convex, essentially smooth regularizer $f$ on $\mathcal{X} \supseteq \mathcal{M}$ with
$\mathcal{F} \cap \mathbf{int}\,\mathcal{X} \neq \emptyset$, every optimal occupancy measure lies
in $\mathbf{relint}\,\mathcal{M}$: $\mathsf{RL}_{\mathcal{F}}(\mathbf{r}) \subseteq
\mathbf{relint}\,\mathcal{M}$. -/
theorem rlSet_subset_relint_bellmanFlowSet [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf : ConvexOn ℝ X f) (hMX : bellmanFlowSet P ν₀ γ ⊆ X)
    (hqual : (feasibleSet P ν₀ γ Ψ b ∩ interior X).Nonempty)
    (hes : EssentialSmoothOn P ν₀ γ X f) (r : EuclideanSpace ℝ (S × A)) :
    rlSet P ν₀ γ Ψ b f r ⊆ relint (bellmanFlowSet P ν₀ γ) := by
  obtain ⟨μ₀, hμ₀F, hμ₀_int⟩ := hqual
  have hFX : feasibleSet P ν₀ γ Ψ b ⊆ X := (feasibleSet_subset_bellmanFlowSet P ν₀ γ Ψ b).trans hMX
  have hqual_rel : (feasibleSet P ν₀ γ Ψ b ∩ relint X).Nonempty :=
    ⟨μ₀, hμ₀F, interior_subset_relint hμ₀_int⟩
  intro μ hμ_rl
  by_contra hnot
  have hμ_bd : μ ∈ relbd (bellmanFlowSet P ν₀ γ) := by
    rw [relbd_eq_sdiff_relint (isClosed_bellmanFlowSet P ν₀ γ)]
    exact ⟨hμ_rl.1.1, hnot⟩
  have hemp : subdiffOn X f μ = ∅ :=
    subdiffOn_eq_empty_of_tendsto_norm_gradient hf.1 hf hes.1 hμ₀_int (hFX hμ_rl.1)
      fun seq hseq htend ↦ hes.2 seq μ hseq hμ_bd htend
  have hr_mem :=
    (mem_rlSet_iff_mem_subdiffOn_add_normalCone P ν₀ γ Ψ b hf hFX hqual_rel hμ_rl.1 r).1 hμ_rl
  rw [hemp, Set.empty_add] at hr_mem
  exact hr_mem

/-- Under `HasStrictSlater`, realizability, $\mathcal{F} \cap \mathbf{int}\,\mathcal{X} \neq
\emptyset$, and essential smoothness, the active nonnegativity cone vanishes and the unrestricted
constrained IRL solution set simplifies to
$\mathsf{IRL}_{\mathcal{F}}(\boldsymbol{\mu}^E) = \{\nabla f(\boldsymbol{\mu}^E)\} + \mathcal{U} +
\mathcal{C}(\boldsymbol{\mu}^E)$. -/
theorem unrestrictedIRLSet_eq_singleton_gradient_add [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_conv : ConvexOn ℝ X f) (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (hMX : bellmanFlowSet P ν₀ γ ⊆ X)
    (hqual : (feasibleSet P ν₀ γ Ψ b ∩ interior X).Nonempty)
    (hs : HasStrictSlater P ν₀ γ Ψ b) (hes : EssentialSmoothOn P ν₀ γ X f)
    {μE : EuclideanSpace ℝ (S × A)} (hreal : ∃ rE, μE ∈ rlSet P ν₀ γ Ψ b f rE) :
    unrestrictedIRLSet P ν₀ γ Ψ b f μE =
      {gradient f μE} +
        ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
          activeCostCone Ψ b μE) := by
  obtain ⟨rE, hrE⟩ := hreal
  obtain ⟨μ₀, hμ₀F, hμ₀_int⟩ := hqual
  have hFX : feasibleSet P ν₀ γ Ψ b ⊆ X := (feasibleSet_subset_bellmanFlowSet P ν₀ γ Ψ b).trans hMX
  have hqual_rel : (feasibleSet P ν₀ γ Ψ b ∩ relint X).Nonempty :=
    ⟨μ₀, hμ₀F, interior_subset_relint hμ₀_int⟩
  have hμE_relM : μE ∈ relint (bellmanFlowSet P ν₀ γ) :=
    rlSet_subset_relint_bellmanFlowSet P ν₀ γ Ψ b hf_conv hMX ⟨μ₀, hμ₀F, hμ₀_int⟩ hes rE hrE
  have hμE_int : μE ∈ interior X :=
    relint_subset_interior_of_inter_interior_nonempty hf_conv.1 hMX ⟨μ₀, hμ₀F.1, hμ₀_int⟩ hμE_relM
  have hdiff : DifferentiableAt ℝ f μE :=
    (hes.1 μE hμE_int).differentiableAt (isOpen_interior.mem_nhds hμE_int)
  have hsub : subdiffOn X f μE = {gradient f μE} :=
    subdiffOn_eq_singleton_gradient hf_conv hμE_int hdiff
  have hpos : ∀ sa, 0 < μE sa :=
    ((mem_relint_bellmanFlowSet_iff_pos hs.exists_pos_bellmanFlowSet μE).1 hμE_relM).2
  have hE0 : activeNonnegCone μE = {0} := activeNonnegCone_eq_singleton_zero hpos
  rw [unrestrictedIRLSet_eq_subdiffOn_add P ν₀ hγ₁ Ψ b hf_conv hf_cont hFX hqual_rel ⟨rE, hrE⟩,
    hsub, hE0]
  simp only [Set.add_singleton, add_zero, Set.image_id']

/-- Shannon entropy specialization: under `HasStrictSlater`, every entropy-regularized optimal
occupancy measure lies in $\mathbf{relint}\,\mathcal{M}$. -/
theorem rlSet_entropyReg_subset_relint [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {β : ℝ} (hβ : 0 < β)
    (hs : HasStrictSlater P ν₀ γ Ψ b) (r : EuclideanSpace ℝ (S × A)) :
    rlSet P ν₀ γ Ψ b (entropyReg β) r ⊆ relint (bellmanFlowSet P ν₀ γ) := by
  obtain ⟨μ₀, hμ₀, hpos₀, _⟩ := hs
  exact rlSet_subset_relint_bellmanFlowSet P ν₀ γ Ψ b (convexOn_entropyReg_nonnegOrthant hβ.le)
    (fun _ hμ ↦ hμ.1) ⟨μ₀, hμ₀, (mem_interior_nonnegOrthant_iff μ₀).2 hpos₀⟩
    (essentialSmoothOn_entropyReg P ν₀ hγ₀ hγ₁ hβ ⟨μ₀, hμ₀.1, hpos₀⟩) r

/-- Shannon entropy IRL characterization: under `HasStrictSlater` and realizability,
$\mathsf{IRL}_{\mathcal{F}}(\boldsymbol{\mu}^E) =
\{\beta \log \boldsymbol{\pi}^{\boldsymbol{\mu}^E}\} + \mathcal{U} +
\mathcal{C}(\boldsymbol{\mu}^E)$. -/
theorem unrestrictedIRLSet_entropyReg_eq [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {β : ℝ} (hβ : 0 < β)
    (hs : HasStrictSlater P ν₀ γ Ψ b) {μE : EuclideanSpace ℝ (S × A)}
    (hreal : ∃ rE, μE ∈ rlSet P ν₀ γ Ψ b (entropyReg β) rE) :
    unrestrictedIRLSet P ν₀ γ Ψ b (entropyReg β) μE =
      {toEuclid fun sa : S × A ↦ β * Real.log (condActionDist μE sa.1 sa.2)} +
        ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
          activeCostCone Ψ b μE) := by
  have ⟨μ₀, hμ₀, hpos₀, _⟩ := hs
  obtain ⟨rE, hrE⟩ := hreal
  have hqual : (feasibleSet P ν₀ γ Ψ b ∩ interior (nonnegOrthant (S × A))).Nonempty :=
    ⟨μ₀, hμ₀, (mem_interior_nonnegOrthant_iff μ₀).2 hpos₀⟩
  have hμE_rel := rlSet_entropyReg_subset_relint P ν₀ hγ₀ hγ₁ Ψ b hβ hs rE hrE
  have hμE_int : μE ∈ interior (nonnegOrthant (S × A)) :=
    (mem_interior_nonnegOrthant_iff μE).2
      ((mem_relint_bellmanFlowSet_iff_pos hs.exists_pos_bellmanFlowSet μE).1 hμE_rel).2
  rw [unrestrictedIRLSet_eq_singleton_gradient_add P ν₀ hγ₁ Ψ b
      (convexOn_entropyReg_nonnegOrthant hβ.le)
      ((continuousOn_entropyReg_nonnegOrthant β).mono fun _ hx ↦ hx.1.1)
      (fun _ hμ ↦ hμ.1) hqual hs
      (essentialSmoothOn_entropyReg P ν₀ hγ₀ hγ₁ hβ hs.exists_pos_bellmanFlowSet) ⟨rE, hrE⟩,
    (hasGradientAt_entropyReg β hμE_int).gradient]

/-- Relative entropy specialization: under `HasStrictSlater` and $\boldsymbol{\pi}_0 > \mathbf{0}$,
every relative-entropy-regularized optimal occupancy measure lies in
$\mathbf{relint}\,\mathcal{M}$. -/
theorem rlSet_relEntropyReg_subset_relint [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {β : ℝ} (hβ : 0 < β)
    {π₀ : S → PMF A} (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal)
    (hs : HasStrictSlater P ν₀ γ Ψ b) (r : EuclideanSpace ℝ (S × A)) :
    rlSet P ν₀ γ Ψ b (relEntropyReg β π₀) r ⊆ relint (bellmanFlowSet P ν₀ γ) := by
  obtain ⟨μ₀, hμ₀, hpos₀, _⟩ := hs
  exact rlSet_subset_relint_bellmanFlowSet P ν₀ γ Ψ b
    (convexOn_relEntropyReg_nonnegOrthant hβ.le hπ₀) (fun _ hμ ↦ hμ.1)
    ⟨μ₀, hμ₀, (mem_interior_nonnegOrthant_iff μ₀).2 hpos₀⟩
    (essentialSmoothOn_relEntropyReg P ν₀ hγ₀ hγ₁ hβ hπ₀ ⟨μ₀, hμ₀.1, hpos₀⟩) r

/-- Relative entropy IRL characterization: under `HasStrictSlater`,
$\boldsymbol{\pi}_0 > \mathbf{0}$, and realizability,
$\mathsf{IRL}_{\mathcal{F}}(\boldsymbol{\mu}^E) =
\{\beta \log(\boldsymbol{\pi}^{\boldsymbol{\mu}^E} / \boldsymbol{\pi}_0)\} + \mathcal{U} +
\mathcal{C}(\boldsymbol{\mu}^E)$. -/
theorem unrestrictedIRLSet_relEntropyReg_eq [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {β : ℝ} (hβ : 0 < β)
    {π₀ : S → PMF A} (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal)
    (hs : HasStrictSlater P ν₀ γ Ψ b) {μE : EuclideanSpace ℝ (S × A)}
    (hreal : ∃ rE, μE ∈ rlSet P ν₀ γ Ψ b (relEntropyReg β π₀) rE) :
    unrestrictedIRLSet P ν₀ γ Ψ b (relEntropyReg β π₀) μE =
      {toEuclid fun sa : S × A ↦
          β * Real.log (condActionDist μE sa.1 sa.2 / (π₀ sa.1 sa.2).toReal)} +
        ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
          activeCostCone Ψ b μE) := by
  have ⟨μ₀, hμ₀, hpos₀, _⟩ := hs
  obtain ⟨rE, hrE⟩ := hreal
  have hqual : (feasibleSet P ν₀ γ Ψ b ∩ interior (nonnegOrthant (S × A))).Nonempty :=
    ⟨μ₀, hμ₀, (mem_interior_nonnegOrthant_iff μ₀).2 hpos₀⟩
  have hμE_rel := rlSet_relEntropyReg_subset_relint P ν₀ hγ₀ hγ₁ Ψ b hβ hπ₀ hs rE hrE
  have hμE_int : μE ∈ interior (nonnegOrthant (S × A)) :=
    (mem_interior_nonnegOrthant_iff μE).2
      ((mem_relint_bellmanFlowSet_iff_pos hs.exists_pos_bellmanFlowSet μE).1 hμE_rel).2
  rw [unrestrictedIRLSet_eq_singleton_gradient_add P ν₀ hγ₁ Ψ b
      (convexOn_relEntropyReg_nonnegOrthant hβ.le hπ₀)
      ((continuousOn_relEntropyReg_nonnegOrthant β hπ₀).mono fun _ hx ↦ hx.1.1)
      (fun _ hμ ↦ hμ.1) hqual hs
      (essentialSmoothOn_relEntropyReg P ν₀ hγ₀ hγ₁ hβ hπ₀ hs.exists_pos_bellmanFlowSet)
      ⟨rE, hrE⟩,
    (hasGradientAt_relEntropyReg β hπ₀ hμE_int).gradient]

end Identifiability

/-! ### Appendix C.4: State-Action-State Rewards -/

section StateActionStateRewards

variable {S A K : Type*}

/-- Linear expectation operator $\mathbf{A} : \mathbb{R}^{n^2 m} \to \mathbb{R}^{nm}$ mapping a
state-action-state reward $\bar{\mathbf{r}}(s, a, s')$ to the state-action reward
$(\mathbf{A}\bar{\mathbf{r}})(s, a) = \mathbb{E}_{s' \sim \mathbf{P}(\cdot \mid s, a)}
[\bar{\mathbf{r}}(s, a, s')]$. -/
def sasRewardOp [Fintype S] (P : S → A → PMF S) :
    EuclideanSpace ℝ (S × A × S) →ₗ[ℝ] EuclideanSpace ℝ (S × A) where
  toFun rBar := toEuclid fun sa : S × A ↦ ∑ s' : S, (P sa.1 sa.2 s').toReal * rBar (sa.1, sa.2, s')
  map_add' r₁ r₂ := by
    ext ⟨s, a⟩
    simp only [toEuclid_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c rBar := by
    ext ⟨s, a⟩
    simp only [toEuclid_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    ring

/-- Definitional unfolding of `sasRewardOp`. -/
lemma sasRewardOp_def [Fintype S] (P : S → A → PMF S)
    (rBar : EuclideanSpace ℝ (S × A × S)) :
    sasRewardOp P rBar =
      toEuclid fun sa : S × A ↦ ∑ s' : S, (P sa.1 sa.2 s').toReal * rBar (sa.1, sa.2, s') := rfl

/-- Coordinate evaluation of `sasRewardOp`. -/
@[simp, grind =] lemma sasRewardOp_apply [Fintype S] (P : S → A → PMF S)
    (rBar : EuclideanSpace ℝ (S × A × S)) (sa : S × A) :
    sasRewardOp P rBar sa = ∑ s' : S, (P sa.1 sa.2 s').toReal * rBar (sa.1, sa.2, s') := rfl

/-- Diagonal embedding $\mathbf{r} \mapsto [\mathbf{r}, \dots, \mathbf{r}]^\top$ from
state-action rewards $\mathbb{R}^{nm}$ into state-action-state rewards $\mathbb{R}^{n^2 m}$. -/
def sasDiagEmbed : EuclideanSpace ℝ (S × A) →ₗ[ℝ] EuclideanSpace ℝ (S × A × S) where
  toFun r := toEuclid fun sas : S × A × S ↦ r (sas.1, sas.2.1)
  map_add' r₁ r₂ := by
    ext ⟨s, a, s'⟩
    simp
  map_smul' c r := by
    ext ⟨s, a, s'⟩
    simp

/-- Definitional unfolding of `sasDiagEmbed`. -/
lemma sasDiagEmbed_def (r : EuclideanSpace ℝ (S × A)) :
    sasDiagEmbed r = toEuclid fun sas : S × A × S ↦ r (sas.1, sas.2.1) := rfl

/-- Coordinate evaluation of `sasDiagEmbed`. -/
@[simp, grind =] lemma sasDiagEmbed_apply (r : EuclideanSpace ℝ (S × A)) (sas : S × A × S) :
    sasDiagEmbed r sas = r (sas.1, sas.2.1) := rfl

/-- Right-inverse identity $\mathbf{A}[\mathbf{r}, \dots, \mathbf{r}]^\top = \mathbf{r}$ for
every transition kernel $\mathbf{P}$. -/
@[simp] lemma sasRewardOp_comp_sasDiagEmbed [Fintype S] (P : S → A → PMF S)
    (r : EuclideanSpace ℝ (S × A)) :
    sasRewardOp P (sasDiagEmbed r) = r := by
  ext ⟨s, a⟩
  simp only [sasRewardOp_apply, sasDiagEmbed_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
    one_mul]

/-- Surjectivity of $\mathbf{A} : \mathbb{R}^{n^2 m} \to \mathbb{R}^{nm}$. -/
theorem surjective_sasRewardOp [Fintype S] (P : S → A → PMF S) :
    Function.Surjective (sasRewardOp P) :=
  fun r ↦ ⟨sasDiagEmbed r, sasRewardOp_comp_sasDiagEmbed P r⟩

/-- **Exact kernel dimension of $\mathbf{A}$**: $\dim(\ker \mathbf{A}) = nm(n - 1)$ for finite
state-action sets of sizes $n = |\mathcal{S}|$ and $m = |\mathcal{A}|$. -/
theorem finrank_ker_sasRewardOp [Fintype S] [Fintype A] (P : S → A → PMF S) :
    Module.finrank ℝ (LinearMap.ker (sasRewardOp P)) =
      Fintype.card S * Fintype.card A * (Fintype.card S - 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (sasRewardOp P)
  have hrange : LinearMap.range (sasRewardOp P) = ⊤ :=
    LinearMap.range_eq_top.2 (surjective_sasRewardOp P)
  rw [hrange, finrank_top, finrank_euclideanSpace, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod] at hrn
  generalize Fintype.card S = n at hrn ⊢
  cases n with
  | zero =>
    simp only [zero_mul, zero_add, zero_tsub] at hrn ⊢
    exact hrn
  | succ n =>
    simp only [Nat.add_one_sub_one]
    have hmul : (n + 1) * (Fintype.card A * (n + 1)) =
        (n + 1) * Fintype.card A + (n + 1) * Fintype.card A * n := by ring
    omega

private lemma sasRewardOp_mem_iff [Fintype S] (P : S → A → PMF S)
    (T : Set (EuclideanSpace ℝ (S × A))) (rBar : EuclideanSpace ℝ (S × A × S)) :
    sasRewardOp P rBar ∈ T ↔
      rBar ∈ sasDiagEmbed '' T + (LinearMap.ker (sasRewardOp P) : Set _) := by
  rw [Set.mem_add]
  constructor
  · intro hT
    refine ⟨sasDiagEmbed (sasRewardOp P rBar), ⟨sasRewardOp P rBar, hT, rfl⟩,
      rBar - sasDiagEmbed (sasRewardOp P rBar), ?_, add_sub_cancel _ _⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sasRewardOp_comp_sasDiagEmbed, sub_self]
  · rintro ⟨_, ⟨r, hr, rfl⟩, k, hk, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hk
    rw [map_add, sasRewardOp_comp_sasDiagEmbed, hk, add_zero]
    exact hr

/-- **Identifiability for state-action-state rewards**: $\boldsymbol{\mu} \in
\mathsf{RL}_{\mathcal{F}}(\mathbf{A}\bar{\mathbf{r}})$ if and only if
$\bar{\mathbf{r}} \in \mathrm{diag}(\partial_{\mathcal{X}} f(\boldsymbol{\mu}) + \mathcal{U} +
\mathcal{C}(\boldsymbol{\mu}) + \mathcal{E}(\boldsymbol{\mu})) + \ker \mathbf{A}$. -/
theorem mem_rlSet_sasRewardOp_iff [Fintype S] [Fintype A] [Finite K]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {X : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf : ConvexOn ℝ X f) (hFX : feasibleSet P ν₀ γ Ψ b ⊆ X)
    (hqual : (feasibleSet P ν₀ γ Ψ b ∩ relint X).Nonempty)
    {μ : EuclideanSpace ℝ (S × A)} (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    (rBar : EuclideanSpace ℝ (S × A × S)) :
    μ ∈ rlSet P ν₀ γ Ψ b f (sasRewardOp P rBar) ↔
      rBar ∈ sasDiagEmbed ''
          (subdiffOn X f μ +
            ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (S × A))) +
              activeCostCone Ψ b μ + activeNonnegCone μ)) +
        (LinearMap.ker (sasRewardOp P) : Set (EuclideanSpace ℝ (S × A × S))) := by
  rw [mem_rlSet_iff_mem_subdiffOn_add_normalCone P ν₀ γ Ψ b hf hFX hqual hμ, sasRewardOp_mem_iff]

end StateActionStateRewards

end Papers.arxiv_2306_00629
end
