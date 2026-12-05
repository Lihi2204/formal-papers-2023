module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Xu, Jialin Zheng, Guannan Qu, "A
   Scalable Network-Aware Multi-Agent Reinforcement Learning Framework for Decentralized
   Inverter-based Voltage Control", arXiv:2312.04371 (v1), https://arxiv.org/abs/2312.04371v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04371.GibbsKLDivergence
public import Papers.arxiv_2312_04371.ExponentialDecay

/-!
# Actor-Training Rationale and Appendix Perturbation Analysis

This module formalizes the theoretical justification for decentralized actor training in the
Scalable Network-Aware (SNA) multi-agent reinforcement learning framework and the complete Appendix
perturbation analysis under standard Lean axioms.

Specifically, we formalize:
1. **Critic-aggregation potentials and residual decompositions**: the centralized training with
   decentralized execution (CTDE) global-average critic potential $f$ (`ctdeCriticPotential`,
   matching `avgGlobalQ` under single-agent action updates), the intermediate $\kappa$-hop
   exact-critic potential $\overline{f}$ (`neighborExactPotential`), the SNA $\kappa$-hop
   truncated-critic potential $\hat{f}$ (`snaCriticPotential`, matching normalized
   `neighborCriticSum`), the remote-agent residual $\Delta\overline{f} = f - \overline{f}$
   (`remoteCriticDiff`), the local truncation residual $\Delta\hat{f} = \overline{f} - \hat{f}$
   (`truncCriticDiff`), and $2\kappa$-hop locality of SNA actor updates.
2. **Remote-action and truncation oscillation bounds**: pairwise and guarded supremum-minus-infimum
   oscillation bounds on $\Delta\overline{f}$ under `HasExponentialDecay` and on $\Delta\hat{f}$
   under $\kappa$-hop critic truncation error $c \rho^{\kappa+1}$ (including `truncatedQ`).
3. **CTDE vs. SNA Kullback-Leibler divergence bounds (Proposition 2 and Appendix)**: pointwise and
   replay-buffer expected Boltzmann-Gibbs KL-divergence objectives (`ctdePointKL`, `snaPointKL`,
   `ctdeExpectedKL`, `snaExpectedKL`, `ctdeJointExpectedKL`, `snaJointExpectedKL`), the two-step
   telescopic log-partition integral bounds, and both the tight
   $(1 + |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$ and uniform $2 c \rho^{\kappa+1}$ KL
   approximation theorems — stated both for general truncated critics `qTrunc` and directly for
   expectation-truncated critics `truncatedQ` under `HasExponentialDecay`.

Bounded auto-integrability specializations on finite base measures, temperature-scaled soft actor
objective corollaries, critic input-dimension scalability, and end-to-end 6-DG voltage-control MDP
instantiations are formalized in `Papers.arxiv_2312_04371.VoltageControlBenchmark`.

## Main declarations

- `Papers.arxiv_2312_04371.ctdeCriticPotential`,
  `Papers.arxiv_2312_04371.neighborExactPotential`,
  `Papers.arxiv_2312_04371.snaCriticPotential`,
  `Papers.arxiv_2312_04371.remoteCriticDiff`,
  `Papers.arxiv_2312_04371.truncCriticDiff`
- `Papers.arxiv_2312_04371.remoteCriticDiff_sub_le`,
  `Papers.arxiv_2312_04371.ciSup_sub_ciInf_remoteCriticDiff_le`,
  `Papers.arxiv_2312_04371.ciSup_sub_ciInf_remoteCriticDiff_le_of_hasExponentialDecay`,
  `Papers.arxiv_2312_04371.truncCriticDiff_sub_le`,
  `Papers.arxiv_2312_04371.ciSup_sub_ciInf_truncCriticDiff_le`,
  `Papers.arxiv_2312_04371.ciSup_sub_ciInf_truncCriticDiff_truncatedQ_le`
- `Papers.arxiv_2312_04371.ctdePointKL`, `Papers.arxiv_2312_04371.snaPointKL`,
  `Papers.arxiv_2312_04371.ctdeExpectedKL`, `Papers.arxiv_2312_04371.snaExpectedKL`,
  `Papers.arxiv_2312_04371.ctdeJointExpectedKL`, `Papers.arxiv_2312_04371.snaJointExpectedKL`
- `Papers.arxiv_2312_04371.ctdePointKL_sub_snaPointKL_eq`,
  `Papers.arxiv_2312_04371.abs_integral_log_ctde_neighborExact_le`,
  `Papers.arxiv_2312_04371.abs_integral_log_neighborExact_sna_le`,
  `Papers.arxiv_2312_04371.abs_ctdePointKL_sub_snaPointKL_le_tight`,
  `Papers.arxiv_2312_04371.abs_ctdePointKL_sub_snaPointKL_le`
- `Papers.arxiv_2312_04371.abs_ctdeExpectedKL_sub_snaExpectedKL_le`,
  `Papers.arxiv_2312_04371.abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le`,
  `Papers.arxiv_2312_04371.abs_ctdeExpectedKL_sub_snaExpectedKL_truncatedQ_le`,
  `Papers.arxiv_2312_04371.abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le`

## Source correspondence

Corresponds to Section IV-C (`main.tex` lines 362--405) and the Appendix (`main.tex` lines
506--595) of Han Xu, Jialin Zheng, and Guannan Qu, *A Scalable Network-Aware Multi-Agent
Reinforcement Learning Framework for Decentralized Inverter-based Voltage Control*,
`arXiv:2312.04371v1`:
- Section IV-C, Eqs. (14)--(16): `ctdePointKL`, `snaPointKL`, `ctdeExpectedKL`, `snaExpectedKL`,
  `ctdeJointExpectedKL`, `snaJointExpectedKL`.
- Section IV-C, Proposition 2 (, lines 400--403,
  where `\ref{Exponential Decay Property}` in line 402 refers to Eq. (5)
   as confirmed in Appendix line 537):
  `abs_ctdeExpectedKL_sub_snaExpectedKL_le`, `abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le`,
  `abs_ctdeExpectedKL_sub_snaExpectedKL_truncatedQ_le`,
  `abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le`.
- Appendix, Eqs. (17)--(25): `ctdeCriticPotential`, `neighborExactPotential`,
  `snaCriticPotential`, `remoteCriticDiff`, `truncCriticDiff`,
  `ctdeCriticPotential_sub_neighborExactPotential`,
  `neighborExactPotential_sub_snaCriticPotential`, `remoteCriticDiff_sub_le`,
  `ciSup_sub_ciInf_remoteCriticDiff_le`, `truncCriticDiff_sub_le`,
  `ciSup_sub_ciInf_truncCriticDiff_le`, `ctdePointKL_sub_snaPointKL_eq`,
  `abs_integral_log_ctde_neighborExact_le`, `abs_integral_log_neighborExact_sna_le`,
  `abs_ctdePointKL_sub_snaPointKL_le_tight`, `abs_ctdePointKL_sub_snaPointKL_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_04371

/-! ### 1. Critic-Aggregation Potentials and Residual Decompositions -/

section CriticPotentials

variable {ι : Type*} [Fintype ι] {O A : ι → Type*}

/-- Global-average critic potential $f(\mathbf{o}, \mathbf{a}_i, \mathbf{a}_{-i}) =
\frac{1}{N} \sum_{j \in \iota} Q_j(\mathbf{o}, \mathrm{updateCoord}\,\mathbf{a}\,i\,\mathbf{a}_i)$
guiding agent `i`'s actor update under centralized training (CTDE). -/
noncomputable def ctdeCriticPotential (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) : ℝ :=
  (∑ j : ι, qInd j o (updateCoord a i ai)) / (Fintype.card ι : ℝ)

theorem ctdeCriticPotential_def (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    ctdeCriticPotential qInd o a i ai =
      (∑ j : ι, qInd j o (updateCoord a i ai)) / (Fintype.card ι : ℝ) := by rfl

/-- `ctdeCriticPotential` coincides with the global averaged Q-function `avgGlobalQ` evaluated at
the single-agent updated action profile `updateCoord a i ai`. -/
theorem ctdeCriticPotential_eq_avgGlobalQ (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    ctdeCriticPotential qInd o a i ai = avgGlobalQ qInd o (updateCoord a i ai) := by
  rw [ctdeCriticPotential_def, avgGlobalQ_def]

@[simp, grind =] theorem ctdeCriticPotential_updateCoord_self
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    (ai₀ ai : A i) : ctdeCriticPotential qInd o (updateCoord a i ai₀) i ai =
      ctdeCriticPotential qInd o a i ai := by simp [ctdeCriticPotential_def]

/-- Intermediate $\kappa$-hop exact-critic potential $\overline{f}(\mathbf{o}, \mathbf{a}_i,
\mathbf{a}_{-i}) = \frac{1}{N} \sum_{j \in \mathcal{N}_i^\kappa} Q_j(\mathbf{o},
\mathrm{updateCoord}\,\mathbf{a}\,i\,\mathbf{a}_i)$ summing exact individual critics over
agent `i`'s $\kappa$-hop neighborhood. -/
noncomputable def neighborExactPotential (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) : ℝ :=
  (∑ j ∈ hopNeighborhood G i κ, qInd j o (updateCoord a i ai)) / (Fintype.card ι : ℝ)

theorem neighborExactPotential_def (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    neighborExactPotential G κ qInd o a i ai =
      (∑ j ∈ hopNeighborhood G i κ, qInd j o (updateCoord a i ai)) / (Fintype.card ι : ℝ) := by
  rfl

@[simp, grind =] theorem neighborExactPotential_updateCoord_self (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    (ai₀ ai : A i) : neighborExactPotential G κ qInd o (updateCoord a i ai₀) i ai =
      neighborExactPotential G κ qInd o a i ai := by simp [neighborExactPotential_def]

@[simp] theorem neighborExactPotential_zero (G : SimpleGraph ι)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    neighborExactPotential G 0 qInd o a i ai =
      qInd i o (updateCoord a i ai) / (Fintype.card ι : ℝ) := by
  simp [neighborExactPotential_def]

/-- SNA $\kappa$-hop truncated-critic potential $\hat{f}(\mathbf{o}, \mathbf{a}_i, \mathbf{a}_{-i})
= \frac{1}{N} \sum_{j \in \mathcal{N}_i^\kappa} \hat{Q}_j(\mathbf{o}_{\mathcal{N}_j^\kappa},
(\mathrm{updateCoord}\,\mathbf{a}\,i\,\mathbf{a}_i)_{\mathcal{N}_j^\kappa})$ guiding agent `i`'s
decentralized actor using only neighboring $\kappa$-hop truncated critics. -/
noncomputable def snaCriticPotential (G : SimpleGraph ι) (κ : ℕ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) : ℝ :=
  (∑ j ∈ hopNeighborhood G i κ,
    qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))) /
      (Fintype.card ι : ℝ)

theorem snaCriticPotential_def (G : SimpleGraph ι) (κ : ℕ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    snaCriticPotential G κ qTrunc o a i ai =
      (∑ j ∈ hopNeighborhood G i κ,
        qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))) /
          (Fintype.card ι : ℝ) := by rfl

/-- `snaCriticPotential` equals $\frac{1}{N}$ times `neighborCriticSum` evaluated at the
single-agent updated action profile `updateCoord a i ai`. -/
theorem snaCriticPotential_eq_neighborCriticSum_div (G : SimpleGraph ι) (κ : ℕ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    snaCriticPotential G κ qTrunc o a i ai =
      neighborCriticSum G i κ qTrunc o (updateCoord a i ai) / (Fintype.card ι : ℝ) := by
  rw [snaCriticPotential_def, neighborCriticSum_def]

@[simp, grind =] theorem snaCriticPotential_updateCoord_self (G : SimpleGraph ι) (κ : ℕ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    (ai₀ ai : A i) : snaCriticPotential G κ qTrunc o (updateCoord a i ai₀) i ai =
      snaCriticPotential G κ qTrunc o a i ai := by simp [snaCriticPotential_def]

/-- For every $\kappa$-hop neighbor `j ∈ hopNeighborhood G i κ`, restricting `updateCoord a i ai`
to $\mathcal{N}_j^\kappa$ updates coordinate `⟨i, _⟩` inside `restrictHop G j κ a`, confirming that
neighbor `j`'s truncated critic evaluates $(\mathbf{a}_i, \mathbf{a}_{\mathcal{N}_j^\kappa
\setminus \{i\}})$. -/
theorem restrictHop_updateCoord_of_mem_hopNeighborhood {G : SimpleGraph ι} {i j : ι} {κ : ℕ}
    (hj : j ∈ hopNeighborhood G i κ) (a : ∀ m, A m) (ai : A i) :
    restrictHop G j κ (updateCoord a i ai) =
      updateCoord (restrictHop G j κ a) ⟨i, mem_hopNeighborhood_symm.mp hj⟩ ai := by
  rw [restrictHop_def, restrictHop_def,
    restrictSub_updateCoord_of_mem a (mem_hopNeighborhood_symm.mp hj) ai]

/-- Distributed $2\kappa$-hop locality of SNA actor guidance: `snaCriticPotential G κ qTrunc o a i`
depends solely on observations and baseline actions within graph distance $2\kappa$ of agent `i`. -/
theorem snaCriticPotential_congr_two_hop {G : SimpleGraph ι} {κ : ℕ}
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    {o o' : ∀ m, O m} {a a' : ∀ m, A m} {i : ι}
    (ho : restrictHop G i (κ + κ) o = restrictHop G i (κ + κ) o')
    (ha : restrictHop G i (κ + κ) a = restrictHop G i (κ + κ) a') (ai : A i) :
    snaCriticPotential G κ qTrunc o a i ai = snaCriticPotential G κ qTrunc o' a' i ai := by
  rw [snaCriticPotential_def, snaCriticPotential_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsub : hopNeighborhood G j κ ⊆ hopNeighborhood G i (κ + κ) :=
    fun _ hm ↦ mem_hopNeighborhood_add hj hm
  have ho_j : restrictHop G j κ o = restrictHop G j κ o' := by
    rw [← restrictSub₂_restrictHop hsub o, ← restrictSub₂_restrictHop hsub o', ho]
  have ha_j : restrictHop G j κ a = restrictHop G j κ a' := by
    rw [← restrictSub₂_restrictHop hsub a, ← restrictSub₂_restrictHop hsub a', ha]
  rw [ho_j, restrictHop_updateCoord_of_mem_hopNeighborhood hj a ai,
    restrictHop_updateCoord_of_mem_hopNeighborhood hj a' ai, ha_j]

/-- Remote-critic residual $\Delta\overline{f}(\mathbf{o}, \mathbf{a}_i, \mathbf{a}_{-i}) =
\frac{1}{N} \sum_{j \in \mathcal{N}_{-i}^\kappa} Q_j(\mathbf{o},
\mathrm{updateCoord}\,\mathbf{a}\,i\,\mathbf{a}_i)$ collecting critics outside
$\mathcal{N}_i^\kappa$. -/
noncomputable def remoteCriticDiff (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) : ℝ :=
  (∑ j ∈ hopComplement G i κ, qInd j o (updateCoord a i ai)) / (Fintype.card ι : ℝ)

theorem remoteCriticDiff_def (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    remoteCriticDiff G κ qInd o a i ai =
      (∑ j ∈ hopComplement G i κ, qInd j o (updateCoord a i ai)) / (Fintype.card ι : ℝ) := by
  rfl

@[simp, grind =] theorem remoteCriticDiff_updateCoord_self (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    (ai₀ ai : A i) : remoteCriticDiff G κ qInd o (updateCoord a i ai₀) i ai =
      remoteCriticDiff G κ qInd o a i ai := by simp [remoteCriticDiff_def]

/-- Exact complement decomposition $f - \overline{f} = \Delta\overline{f}$ splitting the global
CTDE critic sum into $\mathcal{N}_i^\kappa$ and $\mathcal{N}_{-i}^\kappa$. -/
theorem ctdeCriticPotential_sub_neighborExactPotential (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    ctdeCriticPotential qInd o a i ai - neighborExactPotential G κ qInd o a i ai =
      remoteCriticDiff G κ qInd o a i ai := by
  classical
  rw [ctdeCriticPotential_def, neighborExactPotential_def, remoteCriticDiff_def,
    ← hopNeighborhood_union_hopComplement G i κ,
    Finset.sum_union (disjoint_hopNeighborhood_hopComplement G i κ)]
  ring

theorem ctdeCriticPotential_eq_neighborExactPotential_add (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    ctdeCriticPotential qInd o a i ai =
      neighborExactPotential G κ qInd o a i ai + remoteCriticDiff G κ qInd o a i ai := by
  linarith [ctdeCriticPotential_sub_neighborExactPotential G κ qInd o a i ai]

/-- Local truncation residual $\Delta\hat{f}(\mathbf{o}, \mathbf{a}_i, \mathbf{a}_{-i}) =
\frac{1}{N} \sum_{j \in \mathcal{N}_i^\kappa} (Q_j - \hat{Q}_j)$ measuring the approximation error
of neighboring $\kappa$-hop truncated critics. -/
noncomputable def truncCriticDiff (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) : ℝ :=
  (∑ j ∈ hopNeighborhood G i κ, (qInd j o (updateCoord a i ai) -
    qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai)))) /
    (Fintype.card ι : ℝ)

theorem truncCriticDiff_def (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    truncCriticDiff G κ qInd qTrunc o a i ai = (∑ j ∈ hopNeighborhood G i κ,
      (qInd j o (updateCoord a i ai) -
        qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai)))) /
      (Fintype.card ι : ℝ) := by rfl

@[simp, grind =] theorem truncCriticDiff_updateCoord_self (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai₀ ai : A i) :
    truncCriticDiff G κ qInd qTrunc o (updateCoord a i ai₀) i ai =
      truncCriticDiff G κ qInd qTrunc o a i ai := by simp [truncCriticDiff_def]

/-- Exact neighborhood truncation identity $\overline{f} - \hat{f} = \Delta\hat{f}$. -/
theorem neighborExactPotential_sub_snaCriticPotential (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    neighborExactPotential G κ qInd o a i ai - snaCriticPotential G κ qTrunc o a i ai =
      truncCriticDiff G κ qInd qTrunc o a i ai := by
  rw [neighborExactPotential_def, snaCriticPotential_def, truncCriticDiff_def,
    Finset.sum_sub_distrib, sub_div]

theorem neighborExactPotential_eq_snaCriticPotential_add (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    neighborExactPotential G κ qInd o a i ai =
      snaCriticPotential G κ qTrunc o a i ai + truncCriticDiff G κ qInd qTrunc o a i ai := by
  linarith [neighborExactPotential_sub_snaCriticPotential G κ qInd qTrunc o a i ai]

/-- Two-step residual decomposition $f - \hat{f} = \Delta\overline{f} + \Delta\hat{f}$. -/
theorem ctdeCriticPotential_sub_snaCriticPotential (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    ctdeCriticPotential qInd o a i ai - snaCriticPotential G κ qTrunc o a i ai =
      remoteCriticDiff G κ qInd o a i ai + truncCriticDiff G κ qInd qTrunc o a i ai := by
  linarith [ctdeCriticPotential_sub_neighborExactPotential G κ qInd o a i ai,
    neighborExactPotential_sub_snaCriticPotential G κ qInd qTrunc o a i ai]

theorem abs_ctdeCriticPotential_le {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {o : ∀ m, O m} {a : ∀ m, A m} {i : ι} {ai : A i} {M : ℝ}
    (hM : ∀ j : ι, |qInd j o (updateCoord a i ai)| ≤ M) :
    |ctdeCriticPotential qInd o a i ai| ≤ M := by
  have : Nonempty ι := ⟨i⟩
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [ctdeCriticPotential_def, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |∑ j : ι, qInd j o (updateCoord a i ai)|
      ≤ ∑ j : ι, |qInd j o (updateCoord a i ai)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, M := Finset.sum_le_sum fun j _ ↦ hM j
    _ = M * Fintype.card ι := by simp [mul_comm]

theorem abs_snaCriticPotential_le {G : SimpleGraph ι} {κ : ℕ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ}
    {o : ∀ m, O m} {a : ∀ m, A m} {i : ι} {ai : A i} {M : ℝ}
    (hM : ∀ j ∈ hopNeighborhood G i κ,
      |qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))| ≤ M) :
    |snaCriticPotential G κ qTrunc o a i ai| ≤ M := by
  have : Nonempty ι := ⟨i⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM i (self_mem_hopNeighborhood G i κ))
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : ((hopNeighborhood G i κ).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast card_hopNeighborhood_le_card G i κ
  rw [snaCriticPotential_def, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |∑ j ∈ hopNeighborhood G i κ,
          qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))|
      ≤ ∑ j ∈ hopNeighborhood G i κ,
          |qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ hopNeighborhood G i κ, M := Finset.sum_le_sum hM
    _ = (hopNeighborhood G i κ).card * M := by simp
    _ ≤ (Fintype.card ι : ℝ) * M := mul_le_mul_of_nonneg_right hcard hM₀
    _ = M * Fintype.card ι := mul_comm _ _

section Measurability

variable [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)]

theorem measurable_ctdeCriticPotential_joint {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    (hq : ∀ j, Measurable (Function.uncurry (qInd j))) (i : ι) :
    Measurable (fun p : ((∀ m, O m) × (∀ m, A m)) × A i ↦
      ctdeCriticPotential qInd p.1.1 p.1.2 i p.2) := by
  have hupd : Measurable (fun p : ((∀ m, O m) × (∀ m, A m)) × A i ↦
      updateCoord p.1.2 i p.2) :=
    (measurable_updateCoord i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    (hq j).comp ((measurable_fst.comp measurable_fst).prodMk hupd)).div_const _

theorem measurable_ctdeCriticPotential_action {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    (hq : ∀ j, Measurable (Function.uncurry (qInd j)))
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) : Measurable (ctdeCriticPotential qInd o a i) :=
  (measurable_ctdeCriticPotential_joint hq i).comp
    ((measurable_const (a := (o, a))).prodMk measurable_id)

theorem measurable_snaCriticPotential_joint {G : SimpleGraph ι} {κ : ℕ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ}
    (hq : ∀ j, Measurable (Function.uncurry (qTrunc j))) (i : ι) :
    Measurable (fun p : ((∀ m, O m) × (∀ m, A m)) × A i ↦
      snaCriticPotential G κ qTrunc p.1.1 p.1.2 i p.2) := by
  have hupd : Measurable (fun p : ((∀ m, O m) × (∀ m, A m)) × A i ↦
      updateCoord p.1.2 i p.2) :=
    (measurable_updateCoord i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine (Finset.measurable_sum (hopNeighborhood G i κ) fun j _ ↦ ?_).div_const _
  exact (hq j).comp
    (((measurable_restrictHop G j κ).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_restrictHop G j κ).comp hupd))

theorem measurable_snaCriticPotential_action {G : SimpleGraph ι} {κ : ℕ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ}
    (hq : ∀ j, Measurable (Function.uncurry (qTrunc j)))
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) : Measurable (snaCriticPotential G κ qTrunc o a i) :=
  (measurable_snaCriticPotential_joint hq i).comp
    ((measurable_const (a := (o, a))).prodMk measurable_id)

end Measurability

end CriticPotentials

/-! ### 2. Oscillation Bounds on Remote and Truncation Critic Residuals -/

section OscillationBounds

private lemma bddAbove_range_of_sub_le {α : Type*} [Nonempty α] {d : α → ℝ} {K : ℝ}
    (hd : ∀ a a', d a - d a' ≤ K) : BddAbove (Set.range d) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; refine ⟨d a₀ + K, ?_⟩; rintro _ ⟨a, rfl⟩; linarith [hd a a₀]

private lemma bddBelow_range_of_sub_le {α : Type*} [Nonempty α] {d : α → ℝ} {K : ℝ}
    (hd : ∀ a a', d a - d a' ≤ K) : BddBelow (Set.range d) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; refine ⟨d a₀ - K, ?_⟩; rintro _ ⟨a, rfl⟩; linarith [hd a₀ a]

private lemma ciSup_sub_ciInf_le_of_sub_le {α : Type*} [Nonempty α] {d : α → ℝ} {K : ℝ}
    (hd : ∀ a a', d a - d a' ≤ K) : (⨆ a, d a) - (⨅ a, d a) ≤ K := by
  have hAbove : BddAbove (Set.range d) := bddAbove_range_of_sub_le hd
  have hBelow : BddBelow (Set.range d) := bddBelow_range_of_sub_le hd
  rw [sub_le_iff_le_add]; refine ciSup_le fun a ↦ ?_
  rw [← sub_le_iff_le_add']; exact le_ciInf fun a' ↦ by linarith [hd a a']

variable {ι : Type*} [Fintype ι] {O A : ι → Type*}

/-- Under the radius-$\kappa$ $(c, \rho)$-exponential decay bound on individual Q-functions, varying
agent `i`'s action `ai` changes any remote critic `j ∈ hopComplement G i κ` by at most
$c \rho^{\kappa+1}$. -/
theorem abs_qInd_updateCoord_sub_le_of_mem_hopComplement {G : SimpleGraph ι} {κ : ℕ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} {c ρ : ℝ}
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m)
      (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    {i j : ι} (hj : j ∈ hopComplement G i κ)
    (o : ∀ m, O m) (a : ∀ m, A m) (ai ai' : A i) :
    |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ c * ρ ^ (κ + 1) := by
  have ho : o = mergeHop G j κ (restrictHop G j κ o) (restrictHopComplement G j κ o) :=
    (mergeHop_restrict_self G j κ o).symm
  have ha₁ := updateCoord_eq_mergeHop_of_mem_hopComplement hj a ai
  have ha₂ := updateCoord_eq_mergeHop_of_mem_hopComplement hj a ai'
  rw [ho, ha₁, ha₂]
  exact hDecay j (restrictHop G j κ o) (restrictHopComplement G j κ o)
    (restrictHopComplement G j κ o) (restrictHop G j κ a)
    (restrictHopComplement G j κ (updateCoord a i ai))
    (restrictHopComplement G j κ (updateCoord a i ai'))

/-- Pairwise absolute oscillation bound on `remoteCriticDiff`: if every remote critic
`j ∈ hopComplement G i κ` varies by at most $B$ across agent `i`'s actions, then
$|\Delta\overline{f}(\mathbf{a}_i) - \Delta\overline{f}(\mathbf{a}_i')| \le
(1 - |\mathcal{N}_i^\kappa| / N) B$. -/
theorem abs_remoteCriticDiff_sub_le (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) {B : ℝ}
    (hRem : ∀ j ∈ hopComplement G i κ, ∀ ai ai' : A i,
      |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ B) (ai ai' : A i) :
    |remoteCriticDiff G κ qInd o a i ai - remoteCriticDiff G κ qInd o a i ai'| ≤
      (1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * B := by
  have : Nonempty ι := ⟨i⟩
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [← card_hopComplement_div_card G i κ, remoteCriticDiff_def, remoteCriticDiff_def, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNpos, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hNpos]
  calc |∑ j ∈ hopComplement G i κ,
          (qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai'))|
      ≤ ∑ j ∈ hopComplement G i κ,
          |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ hopComplement G i κ, B := Finset.sum_le_sum fun j hj ↦ hRem j hj ai ai'
    _ = ((hopComplement G i κ).card : ℝ) * B := by simp

/-- Pairwise remote-residual oscillation bound
$\Delta\overline{f}(\mathbf{a}_i) - \Delta\overline{f}(\mathbf{a}_i') \le
(1 - |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$ from remote action sensitivity. -/
theorem remoteCriticDiff_sub_le (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    {c ρ : ℝ} (hRem : ∀ j ∈ hopComplement G i κ, ∀ ai ai' : A i,
      |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ c * ρ ^ (κ + 1))
    (ai ai' : A i) :
    remoteCriticDiff G κ qInd o a i ai - remoteCriticDiff G κ qInd o a i ai' ≤
      (1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  (le_abs_self _).trans (abs_remoteCriticDiff_sub_le G κ qInd o a i hRem ai ai')

/-- Pairwise remote-residual oscillation bound derived directly from radius-$\kappa$
$(c, \rho)$-exponential decay of `qInd`. -/
theorem remoteCriticDiff_sub_le_of_decay (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    {c ρ : ℝ}
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m)
      (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (ai ai' : A i) :
    remoteCriticDiff G κ qInd o a i ai - remoteCriticDiff G κ qInd o a i ai' ≤
      (1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  remoteCriticDiff_sub_le G κ qInd o a i
    (fun _ hj ↦ abs_qInd_updateCoord_sub_le_of_mem_hopComplement hDecay hj o a) ai ai'

/-- Pairwise remote-residual oscillation bound derived directly from
`HasExponentialDecay G c ρ qInd`. -/
theorem remoteCriticDiff_sub_le_of_hasExponentialDecay {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (κ : ℕ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai ai' : A i) :
    remoteCriticDiff G κ qInd o a i ai - remoteCriticDiff G κ qInd o a i ai' ≤
      (1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  remoteCriticDiff_sub_le G κ qInd o a i
    (fun _ hj ↦ hdec.abs_updateCoord_sub_le_of_mem_hopComplement hj o a) ai ai'

theorem bddAbove_range_remoteCriticDiff (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    [Nonempty (A i)] {c ρ : ℝ} (hRem : ∀ j ∈ hopComplement G i κ, ∀ ai ai' : A i,
      |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ c * ρ ^ (κ + 1)) :
    BddAbove (Set.range (remoteCriticDiff G κ qInd o a i)) :=
  bddAbove_range_of_sub_le (remoteCriticDiff_sub_le G κ qInd o a i hRem)

theorem bddBelow_range_remoteCriticDiff (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    [Nonempty (A i)] {c ρ : ℝ} (hRem : ∀ j ∈ hopComplement G i κ, ∀ ai ai' : A i,
      |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ c * ρ ^ (κ + 1)) :
    BddBelow (Set.range (remoteCriticDiff G κ qInd o a i)) :=
  bddBelow_range_of_sub_le (remoteCriticDiff_sub_le G κ qInd o a i hRem)

/-- Supremum-minus-infimum remote-residual oscillation bound
$\sup_{\mathbf{a}_i} \Delta\overline{f} - \inf_{\mathbf{a}_i} \Delta\overline{f} \le
(1 - |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$ on any nonempty local action space `A i`. -/
theorem ciSup_sub_ciInf_remoteCriticDiff_le (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι)
    [Nonempty (A i)] {c ρ : ℝ} (hRem : ∀ j ∈ hopComplement G i κ, ∀ ai ai' : A i,
      |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ c * ρ ^ (κ + 1)) :
    (⨆ ai, remoteCriticDiff G κ qInd o a i ai) - (⨅ ai, remoteCriticDiff G κ qInd o a i ai) ≤
      (1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  ciSup_sub_ciInf_le_of_sub_le (remoteCriticDiff_sub_le G κ qInd o a i hRem)

/-- Supremum-minus-infimum remote-residual oscillation bound directly from `HasExponentialDecay`. -/
theorem ciSup_sub_ciInf_remoteCriticDiff_le_of_hasExponentialDecay {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (κ : ℕ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) [Nonempty (A i)] :
    (⨆ ai, remoteCriticDiff G κ qInd o a i ai) - (⨅ ai, remoteCriticDiff G κ qInd o a i ai) ≤
      (1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  ciSup_sub_ciInf_remoteCriticDiff_le G κ qInd o a i
    (fun _ hj ↦ hdec.abs_updateCoord_sub_le_of_mem_hopComplement hj o a)

/-- Uniform magnitude bound $|\Delta\hat{f}(\mathbf{a}_i)| \le (|\mathcal{N}_i^\kappa| / N) B$ when
each $\kappa$-hop neighbor critic has truncation error at most $B$. -/
theorem abs_truncCriticDiff_le (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) {B : ℝ}
    (hTrunc : ∀ j ∈ hopNeighborhood G i κ, ∀ ai : A i,
      |qInd j o (updateCoord a i ai) -
        qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))| ≤ B)
    (ai : A i) :
    |truncCriticDiff G κ qInd qTrunc o a i ai| ≤
      (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * B := by
  have : Nonempty ι := ⟨i⟩
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [truncCriticDiff_def, abs_div, abs_of_pos hNpos, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hNpos]
  calc |∑ j ∈ hopNeighborhood G i κ,
          (qInd j o (updateCoord a i ai) -
            qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai)))|
      ≤ ∑ j ∈ hopNeighborhood G i κ,
          |qInd j o (updateCoord a i ai) -
            qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ hopNeighborhood G i κ, B := Finset.sum_le_sum fun j hj ↦ hTrunc j hj ai
    _ = ((hopNeighborhood G i κ).card : ℝ) * B := by simp

/-- Pairwise absolute oscillation bound on `truncCriticDiff`: if each $\kappa$-hop neighbor critic
has truncation error at most $B$, then
$|\Delta\hat{f}(\mathbf{a}_i) - \Delta\hat{f}(\mathbf{a}_i')| \le
2 (|\mathcal{N}_i^\kappa| / N) B$. -/
theorem abs_truncCriticDiff_sub_le (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) {B : ℝ}
    (hTrunc : ∀ j ∈ hopNeighborhood G i κ, ∀ ai : A i,
      |qInd j o (updateCoord a i ai) -
        qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))| ≤ B)
    (ai ai' : A i) :
    |truncCriticDiff G κ qInd qTrunc o a i ai - truncCriticDiff G κ qInd qTrunc o a i ai'| ≤
      2 * (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * B := by
  calc |truncCriticDiff G κ qInd qTrunc o a i ai - truncCriticDiff G κ qInd qTrunc o a i ai'|
      ≤ |truncCriticDiff G κ qInd qTrunc o a i ai| +
          |truncCriticDiff G κ qInd qTrunc o a i ai'| := abs_sub _ _
    _ ≤ (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * B +
          (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * B :=
        add_le_add (abs_truncCriticDiff_le G κ qInd qTrunc o a i hTrunc ai)
          (abs_truncCriticDiff_le G κ qInd qTrunc o a i hTrunc ai')
    _ = 2 * (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * B := by ring

/-- Pairwise truncation-residual oscillation bound
$\Delta\hat{f}(\mathbf{a}_i) - \Delta\hat{f}(\mathbf{a}_i') \le
2 (|\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$. -/
theorem truncCriticDiff_sub_le (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) {c ρ : ℝ}
    (hTrunc : ∀ j ∈ hopNeighborhood G i κ, ∀ ai : A i,
      |qInd j o (updateCoord a i ai) -
        qTrunc j (restrictHop G j κ o) (restrictHop G j κ (updateCoord a i ai))| ≤ c * ρ ^ (κ + 1))
    (ai ai' : A i) :
    truncCriticDiff G κ qInd qTrunc o a i ai - truncCriticDiff G κ qInd qTrunc o a i ai' ≤
      2 * (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  (le_abs_self _).trans (abs_truncCriticDiff_sub_le G κ qInd qTrunc o a i hTrunc ai ai')

theorem bddAbove_range_truncCriticDiff (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) [Nonempty (A i)] {c ρ : ℝ}
    (hTrunc : ∀ j ∈ hopNeighborhood G i κ, ∀ ai : A i,
      |qInd j o (updateCoord a i ai) - qTrunc j (restrictHop G j κ o)
        (restrictHop G j κ (updateCoord a i ai))| ≤ c * ρ ^ (κ + 1)) :
    BddAbove (Set.range (truncCriticDiff G κ qInd qTrunc o a i)) :=
  bddAbove_range_of_sub_le (truncCriticDiff_sub_le G κ qInd qTrunc o a i hTrunc)

theorem bddBelow_range_truncCriticDiff (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) [Nonempty (A i)] {c ρ : ℝ}
    (hTrunc : ∀ j ∈ hopNeighborhood G i κ, ∀ ai : A i,
      |qInd j o (updateCoord a i ai) - qTrunc j (restrictHop G j κ o)
        (restrictHop G j κ (updateCoord a i ai))| ≤ c * ρ ^ (κ + 1)) :
    BddBelow (Set.range (truncCriticDiff G κ qInd qTrunc o a i)) :=
  bddBelow_range_of_sub_le (truncCriticDiff_sub_le G κ qInd qTrunc o a i hTrunc)

/-- Supremum-minus-infimum truncation-residual oscillation bound
$\sup_{\mathbf{a}_i} \Delta\hat{f} - \inf_{\mathbf{a}_i} \Delta\hat{f} \le
2 (|\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$ on any nonempty local action space `A i`. -/
theorem ciSup_sub_ciInf_truncCriticDiff_le (G : SimpleGraph ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) [Nonempty (A i)] {c ρ : ℝ}
    (hTrunc : ∀ j ∈ hopNeighborhood G i κ, ∀ ai : A i,
      |qInd j o (updateCoord a i ai) - qTrunc j (restrictHop G j κ o)
        (restrictHop G j κ (updateCoord a i ai))| ≤ c * ρ ^ (κ + 1)) :
    (⨆ ai, truncCriticDiff G κ qInd qTrunc o a i ai) -
        (⨅ ai, truncCriticDiff G κ qInd qTrunc o a i ai) ≤
      2 * (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  ciSup_sub_ciInf_le_of_sub_le (truncCriticDiff_sub_le G κ qInd qTrunc o a i hTrunc)

/-- Supremum-minus-infimum truncation-residual oscillation bound instantiated directly for
expectation-truncated critics `truncatedQ G j κ (μRem j κ) (qInd j)` under `HasExponentialDecay`. -/
theorem ciSup_sub_ciInf_truncCriticDiff_truncatedQ_le [∀ m, MeasurableSpace (O m)]
    [∀ m, MeasurableSpace (A m)] {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ κ : ℕ,
      Measure ((∀ m : hopComplement G j κ, O m) × (∀ m : hopComplement G j κ, A m)))
    [∀ j κ, IsProbabilityMeasure (μRem j κ)]
    (hq : ∀ j, Measurable (Function.uncurry (qInd j)))
    (κ : ℕ) (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) [Nonempty (A i)] :
    (⨆ ai, truncCriticDiff G κ qInd
        (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i ai) -
      (⨅ ai, truncCriticDiff G κ qInd
        (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i ai) ≤
      2 * (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  ciSup_sub_ciInf_truncCriticDiff_le G κ qInd _ o a i fun j _ ai ↦
    abs_sub_truncatedQ_restrictHop_le_of_measurable hdec μRem (hq j) κ o (updateCoord a i ai)

end OscillationBounds

/-! ### 3. CTDE vs. SNA KL-Divergence Objectives, Appendix Proof, and Proposition 2 -/

section ActorRationaleKL

/-- Since $|\mathcal{N}_i^\kappa| \le N$, the tight factor $1 + |\mathcal{N}_i^\kappa| / N$ never
exceeds $2$ for any nonnegative error bound $B \ge 0$. -/
theorem one_add_card_hopNeighborhood_div_mul_le {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) (i : ι) (κ : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * B ≤ 2 * B := by
  have : Nonempty ι := ⟨i⟩
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ) ≤ 1 :=
    (div_le_one hNpos).mpr (by exact_mod_cast card_hopNeighborhood_le_card G i κ)
  exact mul_le_mul_of_nonneg_right (by linarith) hB

variable {ι : Type*} [Fintype ι] {O A : ι → Type*}

/-- Pointwise CTDE actor Kullback-Leibler divergence
$D_{\mathrm{KL}}(\mu_i \Vert \frac{\exp(f(\mathbf{o}, \cdot, \mathbf{a}_{-i}))}{Z_\nu(f)}\nu)$
evaluating local policy distribution `μ_i` against the Boltzmann-Gibbs distribution of the global
CTDE critic potential. -/
noncomputable def ctdePointKL (i : ι) [MeasurableSpace (A i)] (ν μ_i : Measure (A i))
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) : ℝ :=
  gibbsKLReal ν μ_i (ctdeCriticPotential qInd o a i)

theorem ctdePointKL_def (i : ι) [MeasurableSpace (A i)] (ν μ_i : Measure (A i))
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) :
    ctdePointKL i ν μ_i qInd o a = gibbsKLReal ν μ_i (ctdeCriticPotential qInd o a i) := by rfl

theorem ctdePointKL_nonneg (i : ι) [MeasurableSpace (A i)] (ν μ_i : Measure (A i))
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) :
    0 ≤ ctdePointKL i ν μ_i qInd o a := gibbsKLReal_nonneg _ _ _

/-- Pointwise SNA actor Kullback-Leibler divergence
$D_{\mathrm{KL}}(\mu_i \Vert
\frac{\exp(\hat{f}(\mathbf{o}, \cdot, \mathbf{a}_{-i}))}{Z_\nu(\hat{f})}\nu)$ evaluating local
policy distribution `μ_i` against the Boltzmann-Gibbs distribution of the $\kappa$-hop truncated
neighbor-critic potential. -/
noncomputable def snaPointKL (G : SimpleGraph ι) (κ : ℕ) (i : ι) [MeasurableSpace (A i)]
    (ν μ_i : Measure (A i)) (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) : ℝ :=
  gibbsKLReal ν μ_i (snaCriticPotential G κ qTrunc o a i)

theorem snaPointKL_def (G : SimpleGraph ι) (κ : ℕ) (i : ι) [MeasurableSpace (A i)]
    (ν μ_i : Measure (A i)) (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) :
    snaPointKL G κ i ν μ_i qTrunc o a =
      gibbsKLReal ν μ_i (snaCriticPotential G κ qTrunc o a i) := by rfl

theorem snaPointKL_nonneg (G : SimpleGraph ι) (κ : ℕ) (i : ι) [MeasurableSpace (A i)]
    (ν μ_i : Measure (A i)) (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) (o : ∀ m, O m) (a : ∀ m, A m) :
    0 ≤ snaPointKL G κ i ν μ_i qTrunc o a := gibbsKLReal_nonneg _ _ _

/-- Replay-buffer expectation of `ctdePointKL` over global observations $\mathbf{o}_t \sim
\mathcal{D}$ for a fixed baseline action profile `a`. -/
noncomputable def ctdeExpectedKL [∀ m, MeasurableSpace (O m)] (i : ι) [MeasurableSpace (A i)]
    (𝒟 : Measure (∀ m, O m)) (ν : Measure (A i)) (π_i : O i → Measure (A i))
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (a : ∀ m, A m) : ℝ :=
  ∫ o, ctdePointKL i ν (π_i (o i)) qInd o a ∂𝒟

theorem ctdeExpectedKL_def [∀ m, MeasurableSpace (O m)] (i : ι) [MeasurableSpace (A i)]
    (𝒟 : Measure (∀ m, O m)) (ν : Measure (A i)) (π_i : O i → Measure (A i))
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (a : ∀ m, A m) :
    ctdeExpectedKL i 𝒟 ν π_i qInd a = ∫ o, ctdePointKL i ν (π_i (o i)) qInd o a ∂𝒟 := by rfl

theorem ctdeExpectedKL_eq_expectedGibbsKL [∀ m, MeasurableSpace (O m)] (i : ι)
    [MeasurableSpace (A i)] (𝒟 : Measure (∀ m, O m)) (ν : Measure (A i))
    (π_i : O i → Measure (A i)) (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) (a : ∀ m, A m) :
    ctdeExpectedKL i 𝒟 ν π_i qInd a =
      expectedGibbsKL 𝒟 ν (fun o ↦ π_i (o i)) (fun o ↦ ctdeCriticPotential qInd o a i) := by
  rw [ctdeExpectedKL_def, expectedGibbsKL_def]; rfl

/-- Replay-buffer expectation of `snaPointKL` over global observations $\mathbf{o}_t \sim
\mathcal{D}$ for a fixed baseline action profile `a`. -/
noncomputable def snaExpectedKL [∀ m, MeasurableSpace (O m)] (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] (𝒟 : Measure (∀ m, O m)) (ν : Measure (A i))
    (π_i : O i → Measure (A i)) (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) (a : ∀ m, A m) : ℝ :=
  ∫ o, snaPointKL G κ i ν (π_i (o i)) qTrunc o a ∂𝒟

theorem snaExpectedKL_def [∀ m, MeasurableSpace (O m)] (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] (𝒟 : Measure (∀ m, O m)) (ν : Measure (A i))
    (π_i : O i → Measure (A i)) (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) (a : ∀ m, A m) :
    snaExpectedKL G κ i 𝒟 ν π_i qTrunc a =
      ∫ o, snaPointKL G κ i ν (π_i (o i)) qTrunc o a ∂𝒟 := by rfl

theorem snaExpectedKL_eq_expectedGibbsKL [∀ m, MeasurableSpace (O m)] (G : SimpleGraph ι) (κ : ℕ)
    (i : ι) [MeasurableSpace (A i)] (𝒟 : Measure (∀ m, O m)) (ν : Measure (A i))
    (π_i : O i → Measure (A i)) (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) (a : ∀ m, A m) :
    snaExpectedKL G κ i 𝒟 ν π_i qTrunc a =
      expectedGibbsKL 𝒟 ν (fun o ↦ π_i (o i)) (fun o ↦ snaCriticPotential G κ qTrunc o a i) := by
  rw [snaExpectedKL_def, expectedGibbsKL_def]; rfl

/-- Joint replay-buffer and policy-sampled expectation of `ctdePointKL` over
$(\mathbf{o}_t, \mathbf{a}'_t) \sim \mathcal{D}$. -/
noncomputable def ctdeJointExpectedKL [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)]
    (i : ι) (𝒟 : Measure ((∀ m, O m) × (∀ m, A m))) (ν : Measure (A i))
    (π_i : O i → Measure (A i)) (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) : ℝ :=
  ∫ oa, ctdePointKL i ν (π_i (oa.1 i)) qInd oa.1 oa.2 ∂𝒟

theorem ctdeJointExpectedKL_def [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)]
    (i : ι) (𝒟 : Measure ((∀ m, O m) × (∀ m, A m))) (ν : Measure (A i))
    (π_i : O i → Measure (A i)) (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ) :
    ctdeJointExpectedKL i 𝒟 ν π_i qInd =
      ∫ oa, ctdePointKL i ν (π_i (oa.1 i)) qInd oa.1 oa.2 ∂𝒟 := by rfl

/-- Joint replay-buffer and policy-sampled expectation of `snaPointKL` over
$(\mathbf{o}_t, \mathbf{a}'_t) \sim \mathcal{D}$. -/
noncomputable def snaJointExpectedKL [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)]
    (G : SimpleGraph ι) (κ : ℕ) (i : ι) (𝒟 : Measure ((∀ m, O m) × (∀ m, A m)))
    (ν : Measure (A i)) (π_i : O i → Measure (A i))
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) : ℝ :=
  ∫ oa, snaPointKL G κ i ν (π_i (oa.1 i)) qTrunc oa.1 oa.2 ∂𝒟

theorem snaJointExpectedKL_def [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)]
    (G : SimpleGraph ι) (κ : ℕ) (i : ι) (𝒟 : Measure ((∀ m, O m) × (∀ m, A m)))
    (ν : Measure (A i)) (π_i : O i → Measure (A i))
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ) :
    snaJointExpectedKL G κ i 𝒟 ν π_i qTrunc =
      ∫ oa, snaPointKL G κ i ν (π_i (oa.1 i)) qTrunc oa.1 oa.2 ∂𝒟 := by rfl

/-- Telescopic decomposition of `ctdePointKL - snaPointKL` into two log-density ratio integrals
through the intermediate neighborhood-exact potential $\overline{f}$. -/
theorem ctdePointKL_sub_snaPointKL_eq (G : SimpleGraph ι) (κ : ℕ) (i : ι) [MeasurableSpace (A i)]
    {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i] [SigmaFinite ν] [NeZero ν]
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {o : ∀ m, O m} {a : ∀ m, A m}
    (hμν : μ_i ≪ ν) (hllr : Integrable (llr μ_i ν) μ_i)
    (hfμ : Integrable (ctdeCriticPotential qInd o a i) μ_i)
    (hfBarμ : Integrable (neighborExactPotential G κ qInd o a i) μ_i)
    (hfHatμ : Integrable (snaCriticPotential G κ qTrunc o a i) μ_i)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfBarν : Integrable (fun ai ↦ Real.exp (neighborExactPotential G κ qInd o a i ai)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν) :
    ctdePointKL i ν μ_i qInd o a - snaPointKL G κ i ν μ_i qTrunc o a =
      -(∫ ai, Real.log (Real.exp (remoteCriticDiff G κ qInd o a i ai) *
          partitionFunction ν (neighborExactPotential G κ qInd o a i) /
          partitionFunction ν (ctdeCriticPotential qInd o a i)) ∂μ_i) -
      ∫ ai, Real.log (Real.exp (truncCriticDiff G κ qInd qTrunc o a i ai) *
          partitionFunction ν (snaCriticPotential G κ qTrunc o a i) /
          partitionFunction ν (neighborExactPotential G κ qInd o a i)) ∂μ_i := by
  rw [ctdePointKL_def, snaPointKL_def,
    gibbsKLReal_sub_eq_neg_integral_two_step hμν hllr hfμ hfBarμ hfHatμ hfν hfBarν hfHatν]
  simp_rw [ctdeCriticPotential_sub_neighborExactPotential G κ qInd o a i,
    neighborExactPotential_sub_snaCriticPotential G κ qInd qTrunc o a i]

/-- First log-partition ratio integral bound:
$\left|\int \log\left(\frac{e^{\Delta\overline{f}} Z(\overline{f})}{Z(f)}\right) d\mu_i\right|
\le (1 - |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$. -/
theorem abs_integral_log_ctde_neighborExact_le (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i] [NeZero ν]
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} {o : ∀ m, O m} {a : ∀ m, A m} {c ρ : ℝ}
    (hfμ : Integrable (ctdeCriticPotential qInd o a i) μ_i)
    (hfBarμ : Integrable (neighborExactPotential G κ qInd o a i) μ_i)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfBarν : Integrable (fun ai ↦ Real.exp (neighborExactPotential G κ qInd o a i ai)) ν)
    (hRem : ∀ j ∈ hopComplement G i κ, ∀ ai ai' : A i,
      |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ c * ρ ^ (κ + 1)) :
    |∫ ai, Real.log (Real.exp (remoteCriticDiff G κ qInd o a i ai) *
        partitionFunction ν (neighborExactPotential G κ qInd o a i) /
        partitionFunction ν (ctdeCriticPotential qInd o a i)) ∂μ_i| ≤
      (1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) := by
  have : Nonempty (A i) := MeasureTheory.nonempty_of_isProbabilityMeasure μ_i
  have hBelow := bddBelow_range_remoteCriticDiff G κ qInd o a i hRem
  have hAbove := bddAbove_range_remoteCriticDiff G κ qInd o a i hRem
  have hMin : ∀ ai : A i, (⨅ a', remoteCriticDiff G κ qInd o a i a') ≤
      ctdeCriticPotential qInd o a i ai - neighborExactPotential G κ qInd o a i ai := fun ai ↦ by
    rw [ctdeCriticPotential_sub_neighborExactPotential]; exact ciInf_le hBelow ai
  have hMax : ∀ ai : A i,
      ctdeCriticPotential qInd o a i ai - neighborExactPotential G κ qInd o a i ai ≤
      (⨆ a', remoteCriticDiff G κ qInd o a i a') := fun ai ↦ by
    rw [ctdeCriticPotential_sub_neighborExactPotential]; exact le_ciSup hAbove ai
  have hInt := abs_integral_log_exp_sub_mul_partitionFunction_div_le hfμ hfBarμ hfν hfBarν hMin hMax
  simp_rw [ctdeCriticPotential_sub_neighborExactPotential G κ qInd o a i] at hInt
  exact hInt.trans (ciSup_sub_ciInf_remoteCriticDiff_le G κ qInd o a i hRem)

/-- Second log-partition ratio integral bound:
$\left|\int \log\left(\frac{e^{\Delta\hat{f}} Z(\hat{f})}{Z(\overline{f})}\right) d\mu_i\right|
\le 2 (|\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$. -/
theorem abs_integral_log_neighborExact_sna_le (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i] [NeZero ν]
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {o : ∀ m, O m} {a : ∀ m, A m} {c ρ : ℝ}
    (hfBarμ : Integrable (neighborExactPotential G κ qInd o a i) μ_i)
    (hfHatμ : Integrable (snaCriticPotential G κ qTrunc o a i) μ_i)
    (hfBarν : Integrable (fun ai ↦ Real.exp (neighborExactPotential G κ qInd o a i ai)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν)
    (hTrunc : ∀ j ∈ hopNeighborhood G i κ, ∀ ai : A i,
      |qInd j o (updateCoord a i ai) - qTrunc j (restrictHop G j κ o)
        (restrictHop G j κ (updateCoord a i ai))| ≤ c * ρ ^ (κ + 1)) :
    |∫ ai, Real.log (Real.exp (truncCriticDiff G κ qInd qTrunc o a i ai) *
        partitionFunction ν (snaCriticPotential G κ qTrunc o a i) /
        partitionFunction ν (neighborExactPotential G κ qInd o a i)) ∂μ_i| ≤
      2 * (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) := by
  let K : ℝ := (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1))
  have hAbs : ∀ ai : A i, |neighborExactPotential G κ qInd o a i ai -
      snaCriticPotential G κ qTrunc o a i ai| ≤ K := fun ai ↦ by
    rw [neighborExactPotential_sub_snaCriticPotential]
    exact abs_truncCriticDiff_le G κ qInd qTrunc o a i hTrunc ai
  have hInt := abs_integral_log_exp_sub_mul_partitionFunction_div_le hfBarμ hfHatμ hfBarν hfHatν
    (fun ai ↦ (abs_le.mp (hAbs ai)).1) (fun ai ↦ (abs_le.mp (hAbs ai)).2)
  simp_rw [neighborExactPotential_sub_snaCriticPotential G κ qInd qTrunc o a i] at hInt
  exact hInt.trans_eq (by simp only [K]; ring)

/-- Local tight pointwise KL perturbation bound: under remote action sensitivity and $\kappa$-hop
critic truncation error at `(o, a)`, $|\mathrm{ctdePointKL} - \mathrm{snaPointKL}| \le
(1 + |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$ without requiring integrability of
$\overline{f}$. -/
theorem abs_ctdePointKL_sub_snaPointKL_le_of_local (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i]
    [SigmaFinite ν] [NeZero ν] {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {o : ∀ m, O m} {a : ∀ m, A m} {c ρ : ℝ}
    (hμν : μ_i ≪ ν) (hllr : Integrable (llr μ_i ν) μ_i)
    (hfμ : Integrable (ctdeCriticPotential qInd o a i) μ_i)
    (hfHatμ : Integrable (snaCriticPotential G κ qTrunc o a i) μ_i)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν)
    (hRem : ∀ j ∈ hopComplement G i κ, ∀ ai ai' : A i,
      |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ j ∈ hopNeighborhood G i κ, ∀ ai : A i,
      |qInd j o (updateCoord a i ai) - qTrunc j (restrictHop G j κ o)
        (restrictHop G j κ (updateCoord a i ai))| ≤ c * ρ ^ (κ + 1)) :
    |ctdePointKL i ν μ_i qInd o a - snaPointKL G κ i ν μ_i qTrunc o a| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) := by
  have : Nonempty (A i) := MeasureTheory.nonempty_of_isProbabilityMeasure μ_i
  have hBelow := bddBelow_range_remoteCriticDiff G κ qInd o a i hRem
  have hAbove := bddAbove_range_remoteCriticDiff G κ qInd o a i hRem
  let K₂ : ℝ := (((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1))
  have hm1 : ∀ ai : A i, (⨅ a', remoteCriticDiff G κ qInd o a i a') ≤
      ctdeCriticPotential qInd o a i ai - neighborExactPotential G κ qInd o a i ai := fun ai ↦ by
    rw [ctdeCriticPotential_sub_neighborExactPotential]; exact ciInf_le hBelow ai
  have hM1 : ∀ ai : A i,
      ctdeCriticPotential qInd o a i ai - neighborExactPotential G κ qInd o a i ai ≤
      (⨆ a', remoteCriticDiff G κ qInd o a i a') := fun ai ↦ by
    rw [ctdeCriticPotential_sub_neighborExactPotential]; exact le_ciSup hAbove ai
  have hAbs2 : ∀ ai : A i, |neighborExactPotential G κ qInd o a i ai -
      snaCriticPotential G κ qTrunc o a i ai| ≤ K₂ := fun ai ↦ by
    rw [neighborExactPotential_sub_snaCriticPotential]
    exact abs_truncCriticDiff_le G κ qInd qTrunc o a i hTrunc ai
  rw [ctdePointKL_def, snaPointKL_def]
  refine (abs_gibbsKLReal_sub_le_of_intermediate (neighborExactPotential G κ qInd o a i)
    hμν hllr hfμ hfHatμ hfν hfHatν hm1 hM1
    (fun ai ↦ (abs_le.mp (hAbs2 ai)).1) (fun ai ↦ (abs_le.mp (hAbs2 ai)).2)).trans ?_
  have h1 := ciSup_sub_ciInf_remoteCriticDiff_le G κ qInd o a i hRem
  linarith [show (1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) *
      (c * ρ ^ (κ + 1)) + (K₂ - -K₂) =
    (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) by
    simp only [K₂]; ring]

/-- Tight pointwise KL perturbation bound under radius-$\kappa$ $(c, \rho)$-exponential decay and
$\kappa$-hop critic truncation error: $|\mathrm{ctdePointKL} - \mathrm{snaPointKL}| \le
(1 + |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$. -/
theorem abs_ctdePointKL_sub_snaPointKL_le_tight (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i]
    [SigmaFinite ν] [NeZero ν] {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {o : ∀ m, O m} {a : ∀ m, A m} {c ρ : ℝ}
    (hμν : μ_i ≪ ν) (hllr : Integrable (llr μ_i ν) μ_i)
    (hfμ : Integrable (ctdeCriticPotential qInd o a i) μ_i)
    (hfHatμ : Integrable (snaCriticPotential G κ qTrunc o a i) μ_i)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o' : ∀ m, O m) (a' : ∀ m, A m),
      |qInd j o' a' - qTrunc j (restrictHop G j κ o') (restrictHop G j κ a')| ≤ c * ρ ^ (κ + 1)) :
    |ctdePointKL i ν μ_i qInd o a - snaPointKL G κ i ν μ_i qTrunc o a| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  abs_ctdePointKL_sub_snaPointKL_le_of_local G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    (fun _ hj ↦ abs_qInd_updateCoord_sub_le_of_mem_hopComplement hDecay hj o a)
    (fun j _ ai ↦ hTrunc j o (updateCoord a i ai))

/-- Uniform pointwise KL perturbation bound
$|\mathrm{ctdePointKL} - \mathrm{snaPointKL}| \le 2 c \rho^{\kappa+1}$ under $(c, \rho)$-exponential
decay and $\kappa$-hop critic truncation error. -/
theorem abs_ctdePointKL_sub_snaPointKL_le (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i]
    [SigmaFinite ν] [NeZero ν] {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {o : ∀ m, O m} {a : ∀ m, A m} {c ρ : ℝ}
    (hμν : μ_i ≪ ν) (hllr : Integrable (llr μ_i ν) μ_i)
    (hfμ : Integrable (ctdeCriticPotential qInd o a i) μ_i)
    (hfHatμ : Integrable (snaCriticPotential G κ qTrunc o a i) μ_i)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o' : ∀ m, O m) (a' : ∀ m, A m),
      |qInd j o' a' - qTrunc j (restrictHop G j κ o') (restrictHop G j κ a')| ≤ c * ρ ^ (κ + 1)) :
    |ctdePointKL i ν μ_i qInd o a - snaPointKL G κ i ν μ_i qTrunc o a| ≤ 2 * c * ρ ^ (κ + 1) := by
  obtain ⟨ai₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μ_i
  have hB : 0 ≤ c * ρ ^ (κ + 1) := (abs_nonneg _).trans (hTrunc i o (updateCoord a i ai₀))
  exact (abs_ctdePointKL_sub_snaPointKL_le_tight G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    hDecay hTrunc).trans ((one_add_card_hopNeighborhood_div_mul_le G i κ hB).trans_eq (by ring))

/-- Tight expected KL approximation bound over any replay-buffer observation probability measure
`𝒟` (with fixed baseline action profile `a`): $|\mathrm{ctdeExpectedKL} - \mathrm{snaExpectedKL}|
\le (1 + |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$. -/
theorem abs_ctdeExpectedKL_sub_snaExpectedKL_le_tight [∀ m, MeasurableSpace (O m)]
    (G : SimpleGraph ι) (κ : ℕ) (i : ι) [MeasurableSpace (A i)]
    {𝒟 : Measure (∀ m, O m)} [IsProbabilityMeasure 𝒟] {ν : Measure (A i)} [SigmaFinite ν]
    [NeZero ν] {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)]
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {a : ∀ m, A m} {c ρ : ℝ}
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o, Integrable (snaCriticPotential G κ qTrunc o a i) (π_i (o i)))
    (hfν : ∀ o, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : ∀ o, Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν)
    (hIntCTDE : Integrable (fun o ↦ ctdePointKL i ν (π_i (o i)) qInd o a) 𝒟)
    (hIntSNA : Integrable (fun o ↦ snaPointKL G κ i ν (π_i (o i)) qTrunc o a) 𝒟)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o : ∀ m, O m) (a' : ∀ m, A m),
      |qInd j o a' - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a')| ≤ c * ρ ^ (κ + 1)) :
    |ctdeExpectedKL i 𝒟 ν π_i qInd a - snaExpectedKL G κ i 𝒟 ν π_i qTrunc a| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) := by
  rw [ctdeExpectedKL_def, snaExpectedKL_def]
  exact abs_integral_sub_integral_le hIntCTDE hIntSNA fun o ↦
    abs_ctdePointKL_sub_snaPointKL_le_tight G κ i (hμν (o i)) (hllr (o i)) (hfμ o) (hfHatμ o)
      (hfν o) (hfHatν o) hDecay hTrunc

/-- Rationale behind SNA actor training over any replay-buffer observation probability measure `𝒟`:
under $(c, \rho)$-exponential decay and $\kappa$-hop critic truncation error, the absolute
difference between the expected CTDE and SNA KL divergences is bounded by $2 c \rho^{\kappa+1}$. -/
theorem abs_ctdeExpectedKL_sub_snaExpectedKL_le [∀ m, MeasurableSpace (O m)]
    (G : SimpleGraph ι) (κ : ℕ) (i : ι) [MeasurableSpace (A i)]
    {𝒟 : Measure (∀ m, O m)} [IsProbabilityMeasure 𝒟] {ν : Measure (A i)} [SigmaFinite ν]
    [NeZero ν] {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)]
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {a : ∀ m, A m} {c ρ : ℝ}
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o, Integrable (snaCriticPotential G κ qTrunc o a i) (π_i (o i)))
    (hfν : ∀ o, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : ∀ o, Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν)
    (hIntCTDE : Integrable (fun o ↦ ctdePointKL i ν (π_i (o i)) qInd o a) 𝒟)
    (hIntSNA : Integrable (fun o ↦ snaPointKL G κ i ν (π_i (o i)) qTrunc o a) 𝒟)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o : ∀ m, O m) (a' : ∀ m, A m),
      |qInd j o a' - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a')| ≤ c * ρ ^ (κ + 1)) :
    |ctdeExpectedKL i 𝒟 ν π_i qInd a - snaExpectedKL G κ i 𝒟 ν π_i qTrunc a| ≤
      2 * c * ρ ^ (κ + 1) := by
  obtain ⟨o₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure 𝒟
  obtain ⟨ai₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (π_i (o₀ i))
  have hB : 0 ≤ c * ρ ^ (κ + 1) := (abs_nonneg _).trans (hTrunc i o₀ (updateCoord a i ai₀))
  exact (abs_ctdeExpectedKL_sub_snaExpectedKL_le_tight G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    hIntCTDE hIntSNA hDecay hTrunc).trans
    ((one_add_card_hopNeighborhood_div_mul_le G i κ hB).trans_eq (by ring))

/-- Tight expected KL approximation bound over any joint replay-buffer and policy-sampled
probability measure `𝒟 : Measure ((∀ m, O m) × (∀ m, A m))`:
$|\mathrm{ctdeJointExpectedKL} - \mathrm{snaJointExpectedKL}| \le
(1 + |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$. -/
theorem abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_tight
    [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)] (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [SigmaFinite ν] [NeZero ν]
    {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)]
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {c ρ : ℝ}
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o a, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o a, Integrable (snaCriticPotential G κ qTrunc o a i) (π_i (o i)))
    (hfν : ∀ o a, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : ∀ o a, Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν)
    (hIntCTDE : Integrable (fun oa ↦ ctdePointKL i ν (π_i (oa.1 i)) qInd oa.1 oa.2) 𝒟)
    (hIntSNA : Integrable (fun oa ↦ snaPointKL G κ i ν (π_i (oa.1 i)) qTrunc oa.1 oa.2) 𝒟)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o : ∀ m, O m) (a : ∀ m, A m),
      |qInd j o a - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a)| ≤ c * ρ ^ (κ + 1)) :
    |ctdeJointExpectedKL i 𝒟 ν π_i qInd - snaJointExpectedKL G κ i 𝒟 ν π_i qTrunc| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) := by
  rw [ctdeJointExpectedKL_def, snaJointExpectedKL_def]
  exact abs_integral_sub_integral_le hIntCTDE hIntSNA fun oa ↦
    abs_ctdePointKL_sub_snaPointKL_le_tight G κ i (hμν (oa.1 i)) (hllr (oa.1 i))
      (hfμ oa.1 oa.2) (hfHatμ oa.1 oa.2) (hfν oa.1 oa.2) (hfHatν oa.1 oa.2) hDecay hTrunc

/-- Rationale behind SNA actor training over any joint replay-buffer and policy-sampled
probability measure `𝒟 : Measure ((∀ m, O m) × (∀ m, A m))`:
$|\mathrm{ctdeJointExpectedKL} - \mathrm{snaJointExpectedKL}| \le 2 c \rho^{\kappa+1}$. -/
theorem abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le
    [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)] (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [SigmaFinite ν] [NeZero ν]
    {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)]
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {c ρ : ℝ}
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o a, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o a, Integrable (snaCriticPotential G κ qTrunc o a i) (π_i (o i)))
    (hfν : ∀ o a, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : ∀ o a, Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai)) ν)
    (hIntCTDE : Integrable (fun oa ↦ ctdePointKL i ν (π_i (oa.1 i)) qInd oa.1 oa.2) 𝒟)
    (hIntSNA : Integrable (fun oa ↦ snaPointKL G κ i ν (π_i (oa.1 i)) qTrunc oa.1 oa.2) 𝒟)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o : ∀ m, O m) (a : ∀ m, A m),
      |qInd j o a - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a)| ≤ c * ρ ^ (κ + 1)) :
    |ctdeJointExpectedKL i 𝒟 ν π_i qInd - snaJointExpectedKL G κ i 𝒟 ν π_i qTrunc| ≤
      2 * c * ρ ^ (κ + 1) := by
  obtain ⟨oa₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure 𝒟
  have hB : 0 ≤ c * ρ ^ (κ + 1) := (abs_nonneg _).trans (hTrunc i oa₀.1 oa₀.2)
  exact (abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_tight G κ i hμν hllr hfμ hfHatμ
    hfν hfHatν hIntCTDE hIntSNA hDecay hTrunc).trans
    ((one_add_card_hopNeighborhood_div_mul_le G i κ hB).trans_eq (by ring))

section TruncatedQSpecialization

variable [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)]

/-- Remote observation-action marginal induced on $\mathcal{N}_{-j}^\kappa$ by any joint
replay-buffer distribution `𝒟 : Measure ((∀ m, O m) × (∀ m, A m))`. -/
noncomputable def replayRemoteMarginal (G : SimpleGraph ι)
    (𝒟 : Measure ((∀ m, O m) × (∀ m, A m))) (j : ι) (κ : ℕ) :
    Measure ((∀ m : hopComplement G j κ, O m) × (∀ m : hopComplement G j κ, A m)) :=
  𝒟.map (Prod.map (restrictHopComplement G j κ) (restrictHopComplement G j κ))

theorem replayRemoteMarginal_def (G : SimpleGraph ι)
    (𝒟 : Measure ((∀ m, O m) × (∀ m, A m))) (j : ι) (κ : ℕ) :
    replayRemoteMarginal G 𝒟 j κ =
      𝒟.map (Prod.map (restrictHopComplement G j κ) (restrictHopComplement G j κ)) := by rfl

/-- Pushforward probability-measure instance for `replayRemoteMarginal G 𝒟 j κ` whenever `𝒟` is a
probability measure. -/
instance instIsProbabilityMeasureReplayRemoteMarginal (G : SimpleGraph ι)
    (𝒟 : Measure ((∀ m, O m) × (∀ m, A m))) [IsProbabilityMeasure 𝒟] (j : ι) (κ : ℕ) :
    IsProbabilityMeasure (replayRemoteMarginal G 𝒟 j κ) := by
  have hm : Measurable (Prod.map (restrictHopComplement G j κ : (∀ m, O m) → _)
      (restrictHopComplement G j κ : (∀ m, A m) → _)) :=
    (measurable_restrictHopComplement G j κ).prodMap (measurable_restrictHopComplement G j κ)
  exact ⟨by rw [replayRemoteMarginal_def, Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Tight pointwise KL perturbation bound instantiated directly for `HasExponentialDecay G c ρ qInd`
and expectation-truncated critics `truncatedQ G j κ (μRem j κ) (qInd j)`. -/
theorem abs_ctdePointKL_sub_snaPointKL_truncatedQ_le_tight
    {G : SimpleGraph ι} (κ : ℕ) (i : ι) {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i]
    [SigmaFinite ν] [NeZero ν] {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement G j r, O m) × (∀ m : hopComplement G j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hq : ∀ j, Measurable (Function.uncurry (qInd j)))
    {o : ∀ m, O m} {a : ∀ m, A m}
    (hμν : μ_i ≪ ν) (hllr : Integrable (llr μ_i ν) μ_i)
    (hfμ : Integrable (ctdeCriticPotential qInd o a i) μ_i)
    (hfHatμ : Integrable (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i) μ_i)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i ai)) ν) :
    |ctdePointKL i ν μ_i qInd o a -
        snaPointKL G κ i ν μ_i (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  abs_ctdePointKL_sub_snaPointKL_le_of_local G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    (fun _ hj ↦ hdec.abs_updateCoord_sub_le_of_mem_hopComplement hj o a)
    (fun j _ ai ↦
      abs_sub_truncatedQ_restrictHop_le_of_measurable hdec μRem (hq j) κ o (updateCoord a i ai))

/-- Uniform $2 c \rho^{\kappa+1}$ pointwise KL perturbation bound directly for
`HasExponentialDecay G c ρ qInd` and `truncatedQ G j κ (μRem j κ) (qInd j)`. -/
theorem abs_ctdePointKL_sub_snaPointKL_truncatedQ_le
    {G : SimpleGraph ι} (κ : ℕ) (i : ι) {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i]
    [SigmaFinite ν] [NeZero ν] {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement G j r, O m) × (∀ m : hopComplement G j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hq : ∀ j, Measurable (Function.uncurry (qInd j)))
    {o : ∀ m, O m} {a : ∀ m, A m}
    (hμν : μ_i ≪ ν) (hllr : Integrable (llr μ_i ν) μ_i)
    (hfμ : Integrable (ctdeCriticPotential qInd o a i) μ_i)
    (hfHatμ : Integrable (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i) μ_i)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i ai)) ν) :
    |ctdePointKL i ν μ_i qInd o a -
        snaPointKL G κ i ν μ_i (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a| ≤
      2 * c * ρ ^ (κ + 1) :=
  abs_ctdePointKL_sub_snaPointKL_le G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    (fun j ↦ hdec.abs_sub_le j κ)
    (fun j o' a' ↦ abs_sub_truncatedQ_restrictHop_le_of_measurable hdec μRem (hq j) κ o' a')

/-- Tight fixed-baseline observation replay-buffer KL approximation bound instantiated directly for
`HasExponentialDecay G c ρ qInd` and `truncatedQ G j κ (μRem j κ) (qInd j)`. -/
theorem abs_ctdeExpectedKL_sub_snaExpectedKL_truncatedQ_le_tight
    {G : SimpleGraph ι} (κ : ℕ) (i : ι) {𝒟 : Measure (∀ m, O m)} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [SigmaFinite ν] [NeZero ν]
    {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)] {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement G j r, O m) × (∀ m : hopComplement G j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hq : ∀ j, Measurable (Function.uncurry (qInd j))) {a : ∀ m, A m}
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o, Integrable (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i) (π_i (o i)))
    (hfν : ∀ o, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : ∀ o, Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i ai)) ν)
    (hIntCTDE : Integrable (fun o ↦ ctdePointKL i ν (π_i (o i)) qInd o a) 𝒟)
    (hIntSNA : Integrable (fun o ↦ snaPointKL G κ i ν (π_i (o i))
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a) 𝒟) :
    |ctdeExpectedKL i 𝒟 ν π_i qInd a -
        snaExpectedKL G κ i 𝒟 ν π_i (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) a| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  abs_ctdeExpectedKL_sub_snaExpectedKL_le_tight G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    hIntCTDE hIntSNA (fun j ↦ hdec.abs_sub_le j κ)
    (fun j o a' ↦ abs_sub_truncatedQ_restrictHop_le_of_measurable hdec μRem (hq j) κ o a')

/-- Uniform $2 c \rho^{\kappa+1}$ fixed-baseline observation replay-buffer KL approximation bound
instantiated directly for `HasExponentialDecay G c ρ qInd` and
`truncatedQ G j κ (μRem j κ) (qInd j)`. -/
theorem abs_ctdeExpectedKL_sub_snaExpectedKL_truncatedQ_le
    {G : SimpleGraph ι} (κ : ℕ) (i : ι) {𝒟 : Measure (∀ m, O m)} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [SigmaFinite ν] [NeZero ν]
    {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)] {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement G j r, O m) × (∀ m : hopComplement G j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hq : ∀ j, Measurable (Function.uncurry (qInd j))) {a : ∀ m, A m}
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o, Integrable (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i) (π_i (o i)))
    (hfν : ∀ o, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : ∀ o, Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i ai)) ν)
    (hIntCTDE : Integrable (fun o ↦ ctdePointKL i ν (π_i (o i)) qInd o a) 𝒟)
    (hIntSNA : Integrable (fun o ↦ snaPointKL G κ i ν (π_i (o i))
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a) 𝒟) :
    |ctdeExpectedKL i 𝒟 ν π_i qInd a -
        snaExpectedKL G κ i 𝒟 ν π_i (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) a| ≤
      2 * c * ρ ^ (κ + 1) :=
  abs_ctdeExpectedKL_sub_snaExpectedKL_le G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    hIntCTDE hIntSNA (fun j ↦ hdec.abs_sub_le j κ)
    (fun j o a' ↦ abs_sub_truncatedQ_restrictHop_le_of_measurable hdec μRem (hq j) κ o a')

/-- Tight joint replay-buffer KL approximation bound instantiated directly for
`HasExponentialDecay G c ρ qInd` and `truncatedQ G j κ (μRem j κ) (qInd j)`. -/
theorem abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le_tight
    {G : SimpleGraph ι} (κ : ℕ) (i : ι)
    {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [SigmaFinite ν] [NeZero ν]
    {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)] {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement G j r, O m) × (∀ m : hopComplement G j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hq : ∀ j, Measurable (Function.uncurry (qInd j)))
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o a, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o a, Integrable (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i) (π_i (o i)))
    (hfν : ∀ o a, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : ∀ o a, Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i ai)) ν)
    (hIntCTDE : Integrable (fun oa ↦ ctdePointKL i ν (π_i (oa.1 i)) qInd oa.1 oa.2) 𝒟)
    (hIntSNA : Integrable (fun oa ↦ snaPointKL G κ i ν (π_i (oa.1 i))
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) oa.1 oa.2) 𝒟) :
    |ctdeJointExpectedKL i 𝒟 ν π_i qInd -
        snaJointExpectedKL G κ i 𝒟 ν π_i (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j))| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_tight G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    hIntCTDE hIntSNA (fun j ↦ hdec.abs_sub_le j κ)
    (fun j o a ↦ abs_sub_truncatedQ_restrictHop_le_of_measurable hdec μRem (hq j) κ o a)

/-- Uniform $2 c \rho^{\kappa+1}$ joint replay-buffer KL approximation bound instantiated directly
for `HasExponentialDecay G c ρ qInd` and `truncatedQ G j κ (μRem j κ) (qInd j)`. -/
theorem abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le
    {G : SimpleGraph ι} (κ : ℕ) (i : ι)
    {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [SigmaFinite ν] [NeZero ν]
    {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)] {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement G j r, O m) × (∀ m : hopComplement G j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hq : ∀ j, Measurable (Function.uncurry (qInd j)))
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o a, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o a, Integrable (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i) (π_i (o i)))
    (hfν : ∀ o a, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai)) ν)
    (hfHatν : ∀ o a, Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a i ai)) ν)
    (hIntCTDE : Integrable (fun oa ↦ ctdePointKL i ν (π_i (oa.1 i)) qInd oa.1 oa.2) 𝒟)
    (hIntSNA : Integrable (fun oa ↦ snaPointKL G κ i ν (π_i (oa.1 i))
      (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) oa.1 oa.2) 𝒟) :
    |ctdeJointExpectedKL i 𝒟 ν π_i qInd -
        snaJointExpectedKL G κ i 𝒟 ν π_i (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j))| ≤
      2 * c * ρ ^ (κ + 1) :=
  abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le G κ i hμν hllr hfμ hfHatμ hfν hfHatν
    hIntCTDE hIntSNA (fun j ↦ hdec.abs_sub_le j κ)
    (fun j o a ↦ abs_sub_truncatedQ_restrictHop_le_of_measurable hdec μRem (hq j) κ o a)

end TruncatedQSpecialization

end ActorRationaleKL

end Papers.arxiv_2312_04371
