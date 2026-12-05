module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kalloniatis, Timothy
   McLennan-Smith, "Calibrating Coupling for Collaboration with Kuramoto", arXiv:2311.15228
   (v1), https://arxiv.org/abs/2311.15228v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Kuramoto.Continuum
public import PaperLib.Dynamics.Flow.Kuramoto.Network
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Network and Continuum Kuramoto Models for Organizational Collaboration

Formalization of Sections I and III of Kalloniatis and McLennan-Smith (`arXiv:2311.15228v1`),
establishing the network Kuramoto dynamics, degree-normalized couplings for peer-to-peer teams and
leader-subordinate star graphs, the complex mean-field order parameter reduction, and the three
intrinsic frequency distributions used to study organizational synchronization breakdown:

1. **Unweighted network Kuramoto dynamics and linear degree normalization**:
   `kuramotoModelRHS`, `linearCoupling`, complete-graph reduction
   (`kuramotoModelRHS_completeGraph_linearCoupling`), $N$-independence of per-vertex linear
   coupling weight (`sum_linearCoupling_completeGraph_indep`), and continuum critical coupling
   `kuramotoCriticalCoupling`.
2. **Quadratic degree normalization for teams and leaders**:
   `quadraticCoupling`, all-to-all team graph `teamGraph` ($K_N$) with coupling
   `teamCoupling` ($\sigma / (N - 1)^2$) and vector field `teamRHS`, and centralized leader star
   graph `leadGraph` with coupling `leadCoupling` ($\sigma / (N - 1)$) and vector field `leadRHS`.
3. **Complex order parameter and team mean-field reduction**:
   `teamOrderParamComplex`, `teamOrderParam`, `teamOrderPhase`, polar factorization
   `teamOrderParamComplex_eq_polar`, phase-shift invariance, and exact reduction of `teamRHS` to
   the global order parameter (`teamRHS_eq_orderParam`).
4. **Intrinsic frequency distributions**:
   deterministic grid spacing `gridFrequencies` on $[-\omega_{\max}, \omega_{\max}]$ with symmetry,
   zero sum, and range containment; centered uniform density `uniformFrequencyPDF`; and centered
   truncated Gaussian density `truncatedGaussianPDF` with evenness, unit-mass normalization, and
   central-density and critical-coupling comparison
   (`uniformFrequencyPDF_zero_lt_truncatedGaussianPDF_zero`).

## Main declarations

- `Papers.arxiv_2311_15228.kuramotoModelRHS`,
  `Papers.arxiv_2311_15228.linearCoupling`,
  `Papers.arxiv_2311_15228.sum_linearCoupling_completeGraph_indep`,
  `Papers.arxiv_2311_15228.kuramotoCriticalCoupling`.
- `Papers.arxiv_2311_15228.quadraticCoupling`,
  `Papers.arxiv_2311_15228.teamGraph`, `Papers.arxiv_2311_15228.leadGraph`,
  `Papers.arxiv_2311_15228.teamCoupling`, `Papers.arxiv_2311_15228.leadCoupling`,
  `Papers.arxiv_2311_15228.teamRHS`, `Papers.arxiv_2311_15228.leadRHS`.
- `Papers.arxiv_2311_15228.teamOrderParamComplex`,
  `Papers.arxiv_2311_15228.teamOrderParam`,
  `Papers.arxiv_2311_15228.teamOrderPhase`,
  `Papers.arxiv_2311_15228.teamRHS_eq_orderParam`.
- `Papers.arxiv_2311_15228.gridFrequencies`,
  `Papers.arxiv_2311_15228.uniformFrequencyPDF`,
  `Papers.arxiv_2311_15228.truncatedGaussianPDF`,
  `Papers.arxiv_2311_15228.uniformFrequencyPDF_zero_lt_truncatedGaussianPDF_zero`,
  `Papers.arxiv_2311_15228.benchmark_frequencyPDF_witness`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2311.15228v1`):
- Section I, Eq. (1): `kuramotoModelRHS`, `linearCoupling`,
  `kuramotoModelRHS_completeGraph_linearCoupling`, `sum_linearCoupling_completeGraph_indep`.
- Section I, Eq. (2): `kuramotoCriticalCoupling`.
- Section III, Eq. (3): `quadraticCoupling`.
- Section III, Eq. (4): `teamGraph`, `teamCoupling`, `quadraticCoupling_teamGraph_eq`, `teamRHS`.
- Section III, Eq. (5): `leadGraph`, `leadCoupling`, `quadraticCoupling_leadGraph_eq`, `leadRHS`.
- Section III, Eq. (6): `teamOrderParamComplex`, `teamOrderParam`, `teamOrderPhase`,
  `teamOrderParamComplex_eq_polar`, `teamRHS_eq_orderParam`.
- Section III & Figure 1 (frequency distributions on $[-\omega_{\max}, \omega_{\max}]$):
  `gridFrequencies`, `uniformFrequencyPDF`, `truncatedGaussianPDF`,
  `uniformFrequencyPDF_zero_lt_truncatedGaussianPDF_zero`, `benchmark_frequencyPDF_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15228

open PaperLib

/-! ### Unweighted network Kuramoto dynamics and linear degree normalization -/

section NetworkAndLinearCoupling

/-- Phase velocity $\dot{\theta}_i = \omega_i - \sum_{j=0}^{N-1} \sigma_{ij} A_{ij}
\sin(\theta_i - \theta_j)$ of oscillator $i$ in an $N$-node Kuramoto network on a finite simple
graph $G$ with adjacency matrix $A$, natural frequencies $\omega$, coupling matrix $\sigma$, and
phase vector $\theta$. -/
noncomputable def kuramotoModelRHS {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ω : Fin N → ℝ) (σ : Fin N → Fin N → ℝ) (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  Dynamics.kuramotoNetworkRHS G ω σ θ i

/-- Definitional unfolding of `kuramotoModelRHS` in terms of `Dynamics.kuramotoNetworkRHS`. -/
theorem kuramotoModelRHS_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ω : Fin N → ℝ) (σ : Fin N → Fin N → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    kuramotoModelRHS G ω σ θ i = Dynamics.kuramotoNetworkRHS G ω σ θ i :=
  rfl

/-- Explicit adjacency-matrix sum expansion of `kuramotoModelRHS`. -/
theorem kuramotoModelRHS_eq_adjMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ω : Fin N → ℝ) (σ : Fin N → Fin N → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    kuramotoModelRHS G ω σ θ i =
      ω i - ∑ j : Fin N, σ i j * G.adjMatrix ℝ i j * Real.sin (θ i - θ j) :=
  Dynamics.kuramotoNetworkRHS_def G ω σ θ i

/-- Uniform phase translations $\theta_j \mapsto \theta_j + c$ leave `kuramotoModelRHS`
invariant. -/
@[simp]
theorem kuramotoModelRHS_add_const {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ω : Fin N → ℝ) (σ : Fin N → Fin N → ℝ) (θ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    kuramotoModelRHS G ω σ (fun j ↦ θ j + c) i = kuramotoModelRHS G ω σ θ i :=
  Dynamics.kuramotoNetworkRHS_add_const G ω σ θ c i

/-- For symmetric coupling matrices ($\sigma_{ij} = \sigma_{ji}$), the sum of `kuramotoModelRHS`
across all $N$ oscillators equals the total natural frequency $\sum_{i=0}^{N-1} \omega_i$. -/
theorem sum_kuramotoModelRHS_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ω : Fin N → ℝ) (σ : Fin N → Fin N → ℝ) (hσ : ∀ i j, σ i j = σ j i) (θ : Fin N → ℝ) :
    ∑ i : Fin N, kuramotoModelRHS G ω σ θ i = ∑ i : Fin N, ω i :=
  Dynamics.sum_kuramotoNetworkRHS_eq G ω σ hσ θ

/-- Linear degree-normalized coupling $\sigma_{ij} = \sigma / d_i$ along edges $i \sim j$ of a
finite simple graph $G$, and $0$ otherwise. -/
noncomputable def linearCoupling {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ : ℝ) (i j : Fin N) : ℝ :=
  Dynamics.linearDegreeCoupling G σ i j

/-- Definitional unfolding of `linearCoupling` in terms of `Dynamics.linearDegreeCoupling`. -/
theorem linearCoupling_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ : ℝ) (i j : Fin N) :
    linearCoupling G σ i j = Dynamics.linearDegreeCoupling G σ i j :=
  rfl

/-- On the complete graph $K_N$ with $N \ge 2$, `linearCoupling` assigns $\sigma / (N - 1)$ to
every distinct pair $i \neq j$ and $0$ on the diagonal. -/
theorem linearCoupling_completeGraph_eq {N : ℕ} (hN : 2 ≤ N) (σ : ℝ) (i j : Fin N) :
    linearCoupling (⊤ : SimpleGraph (Fin N)) σ i j =
      if i ≠ j then σ / (N - 1 : ℝ) else 0 :=
  Dynamics.linearDegreeCoupling_completeGraph hN σ i j

/-- Evaluation of `kuramotoModelRHS` on the complete graph $K_N$ ($N \ge 2$) under linear
degree-normalized coupling. -/
theorem kuramotoModelRHS_completeGraph_linearCoupling {N : ℕ} (hN : 2 ≤ N)
    (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    kuramotoModelRHS (⊤ : SimpleGraph (Fin N)) ω
      (linearCoupling (⊤ : SimpleGraph (Fin N)) σ) θ i =
      ω i - (σ / (N - 1 : ℝ)) * ∑ j : Fin N, Real.sin (θ i - θ j) :=
  Dynamics.kuramotoNetworkRHS_completeGraph_linearDegree hN ω σ θ i

/-- Under linear degree normalization on the complete graph $K_N$ ($N \ge 2$), the total incident
coupling weight $\sum_{j=0}^{N-1} \sigma_{ij} A_{ij}$ at every vertex $i$ equals $\sigma$
independently of $N$. -/
theorem sum_linearCoupling_completeGraph_indep {N : ℕ} (hN : 2 ≤ N) (σ : ℝ) (i : Fin N) :
    ∑ j : Fin N, linearCoupling (⊤ : SimpleGraph (Fin N)) σ i j *
      (⊤ : SimpleGraph (Fin N)).adjMatrix ℝ i j = σ :=
  Dynamics.sum_linearDegreeCoupling_completeGraph hN σ i

/-- Continuum Kuramoto critical coupling $\sigma_c = 2 / (\pi g(0))$ for a symmetric unimodal
natural frequency distribution $g : \mathbb{R} \to \mathbb{R}$ centered at $0$. -/
noncomputable def kuramotoCriticalCoupling (g : ℝ → ℝ) : ℝ :=
  Dynamics.kuramotoCriticalCoupling g

/-- Definitional unfolding of `kuramotoCriticalCoupling` in terms of
`Dynamics.kuramotoCriticalCoupling`. -/
theorem kuramotoCriticalCoupling_def (g : ℝ → ℝ) :
    kuramotoCriticalCoupling g = Dynamics.kuramotoCriticalCoupling g :=
  rfl

/-- Explicit rational formula $\sigma_c = 2 / (\pi g(0))$ for `kuramotoCriticalCoupling`. -/
theorem kuramotoCriticalCoupling_eq_div (g : ℝ → ℝ) :
    kuramotoCriticalCoupling g = 2 / (Real.pi * g 0) :=
  Dynamics.kuramotoCriticalCoupling_def g

end NetworkAndLinearCoupling

/-! ### Quadratic degree normalization for teams and centralized leaders -/

section QuadraticCouplingAndGraphs

/-- Quadratic degree-normalized coupling $\sigma_{ij} = \sigma / (d_i d_j)$ along edges $i \sim j$
of a finite simple graph $G$, modeling dual cognitive dissipation at both the information-generating
and information-digesting nodes. -/
noncomputable def quadraticCoupling {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ : ℝ) (i j : Fin N) : ℝ :=
  Dynamics.quadraticDegreeCoupling G σ i j

/-- Definitional unfolding of `quadraticCoupling` in terms of
`Dynamics.quadraticDegreeCoupling`. -/
theorem quadraticCoupling_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ : ℝ) (i j : Fin N) :
    quadraticCoupling G σ i j = Dynamics.quadraticDegreeCoupling G σ i j :=
  rfl

/-- Symmetry of quadratic degree-normalized coupling: $\sigma_{ij} = \sigma_{ji}$. -/
theorem quadraticCoupling_symm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ : ℝ) (i j : Fin N) :
    quadraticCoupling G σ i j = quadraticCoupling G σ j i :=
  Dynamics.quadraticDegreeCoupling_symm G σ i j

/-- All-to-all peer collaboration graph $K_N$ on $N$ team members. -/
abbrev teamGraph (N : ℕ) : SimpleGraph (Fin N) := ⊤

/-- Definitional unfolding of `teamGraph`. -/
theorem teamGraph_def (N : ℕ) : teamGraph N = (⊤ : SimpleGraph (Fin N)) :=
  rfl

/-- Centralized leader-subordinate star graph on $N \ge 1$ members with vertex $0$ as the
central leader and vertices $1, \dots, N - 1$ as subordinates. -/
abbrev leadGraph (N : ℕ) [NeZero N] : SimpleGraph (Fin N) := SimpleGraph.starGraph 0

/-- Definitional unfolding of `leadGraph`. -/
theorem leadGraph_def (N : ℕ) [NeZero N] : leadGraph N = SimpleGraph.starGraph (0 : Fin N) :=
  rfl

/-- Team coupling matrix $\sigma^{\mathrm{Team}}_{ij} = \sigma / (N - 1)^2$ for distinct team
members $i \neq j$, and $0$ on the diagonal. -/
noncomputable def teamCoupling (N : ℕ) (σ : ℝ) (i j : Fin N) : ℝ :=
  if i ≠ j then σ / ((N - 1 : ℝ) ^ 2) else 0

/-- Definitional unfolding of `teamCoupling`. -/
theorem teamCoupling_def (N : ℕ) (σ : ℝ) (i j : Fin N) :
    teamCoupling N σ i j = if i ≠ j then σ / ((N - 1 : ℝ) ^ 2) else 0 :=
  rfl

/-- Symmetry of `teamCoupling`: $\sigma^{\mathrm{Team}}_{ij} = \sigma^{\mathrm{Team}}_{ji}$. -/
theorem teamCoupling_symm (N : ℕ) (σ : ℝ) (i j : Fin N) :
    teamCoupling N σ i j = teamCoupling N σ j i := by
  simp only [teamCoupling_def, ne_comm]

/-- For $N \ge 2$, quadratic degree-normalized coupling on `teamGraph N` equals
`teamCoupling N σ`. -/
theorem quadraticCoupling_teamGraph_eq {N : ℕ} (hN : 2 ≤ N) (σ : ℝ) (i j : Fin N) :
    quadraticCoupling (teamGraph N) σ i j = teamCoupling N σ i j := by
  rw [quadraticCoupling_def, teamCoupling_def]
  exact Dynamics.quadraticDegreeCoupling_completeGraph hN σ i j

/-- Leader-subordinate coupling matrix $\sigma^{\mathrm{Lead}}_{ij} = \sigma / (N - 1)$ along
edges of `leadGraph N`, and $0$ otherwise. -/
noncomputable def leadCoupling (N : ℕ) [NeZero N] (σ : ℝ) (i j : Fin N) : ℝ :=
  if (leadGraph N).Adj i j then σ / (N - 1 : ℝ) else 0

/-- Definitional unfolding of `leadCoupling`. -/
theorem leadCoupling_def (N : ℕ) [NeZero N] (σ : ℝ) (i j : Fin N) :
    leadCoupling N σ i j = if (leadGraph N).Adj i j then σ / (N - 1 : ℝ) else 0 :=
  rfl

/-- Symmetry of `leadCoupling`: $\sigma^{\mathrm{Lead}}_{ij} = \sigma^{\mathrm{Lead}}_{ji}$. -/
theorem leadCoupling_symm (N : ℕ) [NeZero N] (σ : ℝ) (i j : Fin N) :
    leadCoupling N σ i j = leadCoupling N σ j i := by
  simp only [leadCoupling_def, (leadGraph N).adj_comm i j]

/-- For $N \ge 2$, quadratic degree-normalized coupling on `leadGraph N` equals
`leadCoupling N σ`. -/
theorem quadraticCoupling_leadGraph_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) (σ : ℝ) (i j : Fin N) :
    quadraticCoupling (leadGraph N) σ i j = leadCoupling N σ i j := by
  rw [quadraticCoupling_def, leadCoupling_def]
  simpa only [Fintype.card_fin] using
    Dynamics.quadraticDegreeCoupling_starGraph (by simpa using hN) (0 : Fin N) σ i j

/-- Phase velocity $\dot{\theta}_i$ of member $i$ in an all-to-all peer team of size $N$ with
natural frequencies $\omega$ and coupling parameter $\sigma$. -/
noncomputable def teamRHS (N : ℕ) (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  kuramotoModelRHS (teamGraph N) ω (teamCoupling N σ) θ i

/-- Definitional unfolding of `teamRHS`. -/
theorem teamRHS_def (N : ℕ) (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    teamRHS N ω σ θ i = kuramotoModelRHS (teamGraph N) ω (teamCoupling N σ) θ i :=
  rfl

/-- Explicit sum representation $\omega_i - \frac{\sigma}{(N - 1)^2} \sum_{j=0}^{N-1}
\sin(\theta_i - \theta_j)$ of `teamRHS`. -/
theorem teamRHS_eq_sum (N : ℕ) (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    teamRHS N ω σ θ i =
      ω i - (σ / ((N - 1 : ℝ) ^ 2)) * ∑ j : Fin N, Real.sin (θ i - θ j) := by
  rw [teamRHS_def, kuramotoModelRHS_eq_adjMatrix, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [teamCoupling_def]
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Uniform phase translations $\theta_j \mapsto \theta_j + c$ leave `teamRHS` invariant. -/
@[simp]
theorem teamRHS_add_const (N : ℕ) (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    teamRHS N ω σ (fun j ↦ θ j + c) i = teamRHS N ω σ θ i :=
  kuramotoModelRHS_add_const (teamGraph N) ω (teamCoupling N σ) θ c i

/-- Total frequency conservation for `teamRHS`: $\sum_{i=0}^{N-1} \dot{\theta}_i =
\sum_{i=0}^{N-1} \omega_i$. -/
theorem sum_teamRHS_eq (N : ℕ) (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) :
    ∑ i : Fin N, teamRHS N ω σ θ i = ∑ i : Fin N, ω i :=
  sum_kuramotoModelRHS_eq (teamGraph N) ω (teamCoupling N σ) (teamCoupling_symm N σ) θ

/-- Phase velocity $\dot{\theta}_i$ of member $i$ in a leader-subordinate star organization of
size $N \ge 1$ with central leader $0$, natural frequencies $\omega$, and coupling $\sigma$. -/
noncomputable def leadRHS (N : ℕ) [NeZero N] (ω : Fin N → ℝ) (σ : ℝ)
    (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  kuramotoModelRHS (leadGraph N) ω (leadCoupling N σ) θ i

/-- Definitional unfolding of `leadRHS`. -/
theorem leadRHS_def (N : ℕ) [NeZero N] (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    leadRHS N ω σ θ i = kuramotoModelRHS (leadGraph N) ω (leadCoupling N σ) θ i :=
  rfl

/-- Phase velocity of the central leader ($i = 0$) in `leadRHS`:
$\dot{\theta}_0 = \omega_0 - \frac{\sigma}{N - 1} \sum_{j=0}^{N-1} \sin(\theta_0 - \theta_j)$. -/
theorem leadRHS_leader_eq (N : ℕ) [NeZero N] (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) :
    leadRHS N ω σ θ 0 =
      ω 0 - (σ / (N - 1 : ℝ)) * ∑ j : Fin N, Real.sin (θ 0 - θ j) := by
  rw [leadRHS_def, kuramotoModelRHS_eq_adjMatrix, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [leadCoupling_def]
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [Ne.symm hj]

/-- Phase velocity of a subordinate ($i \neq 0$) in `leadRHS`:
$\dot{\theta}_i = \omega_i - \frac{\sigma}{N - 1} \sin(\theta_i - \theta_0)$. -/
theorem leadRHS_subordinate_eq {N : ℕ} [NeZero N] (ω : Fin N → ℝ) (σ : ℝ)
    (θ : Fin N → ℝ) {i : Fin N} (hi : i ≠ 0) :
    leadRHS N ω σ θ i =
      ω i - (σ / (N - 1 : ℝ)) * Real.sin (θ i - θ 0) := by
  rw [leadRHS_def, kuramotoModelRHS_eq_adjMatrix]
  congr 1
  have hterm : ∀ j : Fin N,
      leadCoupling N σ i j * (leadGraph N).adjMatrix ℝ i j * Real.sin (θ i - θ j) =
        if j = 0 then (σ / (N - 1 : ℝ)) * Real.sin (θ i - θ 0) else 0 := by
    intro j
    rw [leadCoupling_def]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
    by_cases hj : j = 0
    · subst hj
      simp [hi]
    · simp [hi, hj]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
    Finset.sum_ite_eq' Finset.univ (0 : Fin N) (fun _ ↦ (σ / (N - 1 : ℝ)) * Real.sin (θ i - θ 0))]
  simp

/-- Uniform phase translations $\theta_j \mapsto \theta_j + c$ leave `leadRHS` invariant. -/
@[simp]
theorem leadRHS_add_const (N : ℕ) [NeZero N] (ω : Fin N → ℝ) (σ : ℝ)
    (θ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    leadRHS N ω σ (fun j ↦ θ j + c) i = leadRHS N ω σ θ i :=
  kuramotoModelRHS_add_const (leadGraph N) ω (leadCoupling N σ) θ c i

/-- Total frequency conservation for `leadRHS`: $\sum_{i=0}^{N-1} \dot{\theta}_i =
\sum_{i=0}^{N-1} \omega_i$. -/
theorem sum_leadRHS_eq (N : ℕ) [NeZero N] (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) :
    ∑ i : Fin N, leadRHS N ω σ θ i = ∑ i : Fin N, ω i :=
  sum_kuramotoModelRHS_eq (leadGraph N) ω (leadCoupling N σ) (leadCoupling_symm N σ) θ

end QuadraticCouplingAndGraphs

/-! ### Complex order parameter and team mean-field reduction -/

section OrderParameter

/-- Complex Kuramoto mean field $N^{-1} \sum_{j=0}^{N-1} e^{i \theta_j}$ of an $N$-oscillator
team phase configuration $\theta$. -/
noncomputable def teamOrderParamComplex (N : ℕ) (θ : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N θ

/-- Scalar Kuramoto order parameter $r = \left|N^{-1} \sum_{j=0}^{N-1} e^{i \theta_j}\right| \in
[0, 1]$ measuring team phase coherence. -/
noncomputable def teamOrderParam (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N θ

/-- Centroid phase $\psi = \arg\!\left(N^{-1} \sum_{j=0}^{N-1} e^{i \theta_j}\right)$ of the
overall team oscillator cluster. -/
noncomputable def teamOrderPhase (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  Complex.arg (teamOrderParamComplex N θ)

/-- Definitional unfolding of `teamOrderParamComplex` in terms of
`Dynamics.kuramotoMeanField`. -/
theorem teamOrderParamComplex_def (N : ℕ) (θ : Fin N → ℝ) :
    teamOrderParamComplex N θ = Dynamics.kuramotoMeanField N θ :=
  rfl

/-- Definitional unfolding of `teamOrderParam` in terms of `Dynamics.kuramotoOrderParam`. -/
theorem teamOrderParam_def (N : ℕ) (θ : Fin N → ℝ) :
    teamOrderParam N θ = Dynamics.kuramotoOrderParam N θ :=
  rfl

/-- Definitional unfolding of `teamOrderPhase`. -/
theorem teamOrderPhase_def (N : ℕ) (θ : Fin N → ℝ) :
    teamOrderPhase N θ = Complex.arg (teamOrderParamComplex N θ) :=
  rfl

/-- Polar representation $r e^{i \psi} = N^{-1} \sum_{j=0}^{N-1} e^{i \theta_j}$ relating
`teamOrderParam`, `teamOrderPhase`, and `teamOrderParamComplex`. -/
theorem teamOrderParamComplex_eq_polar (N : ℕ) (θ : Fin N → ℝ) :
    (teamOrderParam N θ : ℂ) * Complex.exp ((teamOrderPhase N θ : ℂ) * Complex.I) =
      teamOrderParamComplex N θ := by
  rw [teamOrderParam_def, Dynamics.kuramotoOrderParam_def, teamOrderPhase_def,
    ← teamOrderParamComplex_def]
  exact Complex.norm_mul_exp_arg_mul_I (teamOrderParamComplex N θ)

/-- Nonnegativity of `teamOrderParam`: $0 \le r(\theta)$. -/
theorem teamOrderParam_nonneg (N : ℕ) (θ : Fin N → ℝ) :
    0 ≤ teamOrderParam N θ :=
  Dynamics.kuramotoOrderParam_nonneg N θ

/-- Upper bound on `teamOrderParam`: $r(\theta) \le 1$. -/
theorem teamOrderParam_le_one (N : ℕ) (θ : Fin N → ℝ) :
    teamOrderParam N θ ≤ 1 :=
  Dynamics.kuramotoOrderParam_le_one N θ

/-- Invariance of `teamOrderParam` under uniform phase translations
$\theta_j \mapsto \theta_j + c$. -/
@[simp]
theorem teamOrderParam_add_const (N : ℕ) (θ : Fin N → ℝ) (c : ℝ) :
    teamOrderParam N (fun j ↦ θ j + c) = teamOrderParam N θ :=
  Dynamics.kuramotoOrderParam_add_const N θ c

/-- On any phase-synchronized configuration $\theta_j = c$ with $N > 0$, `teamOrderParam` equals
$1$. -/
@[simp]
theorem teamOrderParam_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    teamOrderParam N (fun _ ↦ c) = 1 :=
  Dynamics.kuramotoOrderParam_const hN c

/-- Mean-field reduction of the all-to-all team dynamics for $N \ge 2$:
$$
  \dot{\theta}_i = \omega_i -
    \frac{\sigma N}{(N - 1)^2} \, r(\theta) \sin(\theta_i - \psi(\theta)).
$$ -/
theorem teamRHS_eq_orderParam {N : ℕ} (hN : 2 ≤ N)
    (ω : Fin N → ℝ) (σ : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    teamRHS N ω σ θ i =
      ω i - (σ * (N : ℝ) / ((N - 1 : ℝ) ^ 2)) * teamOrderParam N θ *
        Real.sin (θ i - teamOrderPhase N θ) := by
  let K : ℝ := σ / ((N - 1 : ℝ) ^ 2)
  have hrhs :
      teamRHS N ω σ θ i =
        Dynamics.kuramotoNetworkRHS (⊤ : SimpleGraph (Fin N)) ω (fun _ _ ↦ K) θ i := by
    rw [teamRHS_def, kuramotoModelRHS_def, Dynamics.kuramotoNetworkRHS_def,
      Dynamics.kuramotoNetworkRHS_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [teamCoupling_def]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, K]
  rw [hrhs, Dynamics.kuramotoNetworkRHS_completeGraph_eq_orderParam hN ω K θ i,
    ← teamOrderParam_def, ← teamOrderParamComplex_def, ← teamOrderPhase_def]
  dsimp [K]
  ring

end OrderParameter

/-! ### Intrinsic frequency distributions -/

section FrequencyDistributions

open PaperLib

/-- Deterministic grid spacing of $N$ natural frequencies across $[-w_{\max}, w_{\max}]$:
$$
  \omega_i = -w_{\max} + \frac{2 w_{\max}}{N - 1} i \qquad (i = 0, \dots, N - 1).
$$ -/
noncomputable def gridFrequencies (N : ℕ) (wMax : ℝ) (i : Fin N) : ℝ :=
  -wMax + (2 * wMax / (N - 1 : ℝ)) * (i : ℝ)

/-- Definitional unfolding of `gridFrequencies`. -/
theorem gridFrequencies_def (N : ℕ) (wMax : ℝ) (i : Fin N) :
    gridFrequencies N wMax i = -wMax + (2 * wMax / (N - 1 : ℝ)) * (i : ℝ) :=
  rfl

/-- The initial grid frequency ($i = 0$) equals $-w_{\max}$. -/
theorem gridFrequencies_zero (N : ℕ) [NeZero N] (wMax : ℝ) :
    gridFrequencies N wMax 0 = -wMax := by
  simp [gridFrequencies_def]

/-- For $N \ge 2$, the final grid frequency ($i = N - 1$) equals $+w_{\max}$. -/
theorem gridFrequencies_last {N : ℕ} (hN : 2 ≤ N) (wMax : ℝ) :
    gridFrequencies N wMax ⟨N - 1, by omega⟩ = wMax := by
  rw [gridFrequencies_def]
  have hne : (N - 1 : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcast : ((⟨N - 1, by omega⟩ : Fin N) : ℝ) = (N - 1 : ℝ) := by
    simp [Nat.cast_sub (by omega : 1 ≤ N)]
  rw [hcast, div_mul_cancel₀ _ hne]
  ring

/-- Odd reflection symmetry of `gridFrequencies` about $0$ for $N \ge 2$: reversing index order
negates the frequency, $\omega_{N - 1 - i} = -\omega_i$. -/
theorem gridFrequencies_symm {N : ℕ} (hN : 2 ≤ N) (wMax : ℝ) (i : Fin N) :
    gridFrequencies N wMax ⟨N - 1 - i.1, by omega⟩ = -gridFrequencies N wMax i := by
  rw [gridFrequencies_def, gridFrequencies_def]
  have hne : (N - 1 : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcast : ((⟨N - 1 - i.1, by omega⟩ : Fin N) : ℝ) = (N - 1 : ℝ) - (i : ℝ) := by
    have hle : i.1 ≤ N - 1 := by omega
    simp [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ N)]
  rw [hcast, mul_sub, div_mul_cancel₀ _ hne]
  ring

/-- For $N \ge 2$, the $N$ grid frequencies sum to $0$: $\sum_{i=0}^{N-1} \omega_i = 0$. -/
theorem sum_gridFrequencies_eq_zero {N : ℕ} (hN : 2 ≤ N) (wMax : ℝ) :
    ∑ i : Fin N, gridFrequencies N wMax i = 0 := by
  let S : ℝ := ∑ i : Fin N, gridFrequencies N wMax i
  have hrev : S = -S := by
    calc
      S = ∑ i : Fin N, gridFrequencies N wMax (Fin.rev i) :=
        (Equiv.sum_comp Fin.revPerm (fun i ↦ gridFrequencies N wMax i)).symm
      _ = ∑ i : Fin N, -gridFrequencies N wMax i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : (Fin.rev i : Fin N) = ⟨N - 1 - i.1, by omega⟩ :=
          Fin.ext (by simp [Fin.rev]; omega)
        rw [hidx]
        exact gridFrequencies_symm hN wMax i
      _ = -∑ i : Fin N, gridFrequencies N wMax i :=
        Finset.sum_neg_distrib (fun i ↦ gridFrequencies N wMax i)
      _ = -S := rfl
  linarith

/-- For $N \ge 2$ and $w_{\max} \ge 0$, every grid frequency lies in $[-w_{\max}, w_{\max}]$. -/
theorem gridFrequencies_mem_Icc {N : ℕ} (hN : 2 ≤ N) {wMax : ℝ} (hw : 0 ≤ wMax)
    (i : Fin N) :
    gridFrequencies N wMax i ∈ Set.Icc (-wMax) wMax := by
  rw [gridFrequencies_def, Set.mem_Icc]
  have hpos : (0 : ℝ) < N - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hstep : 0 ≤ 2 * wMax / (N - 1 : ℝ) := by positivity
  have hi_nonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i.1
  have hi_le : (i : ℝ) ≤ N - 1 := by
    have h1 : i.1 ≤ N - 1 := by omega
    have h2 : (i.1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h2
  constructor
  · linarith [mul_nonneg hstep hi_nonneg]
  · have hmul : (2 * wMax / (N - 1 : ℝ)) * (i : ℝ) ≤
        (2 * wMax / (N - 1 : ℝ)) * (N - 1 : ℝ) :=
      mul_le_mul_of_nonneg_left hi_le hstep
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith

/-- Centered uniform natural frequency probability density $\mathcal{U}(-w_{\max}, w_{\max})$
taking the value $(2 w_{\max})^{-1}$ on $[-w_{\max}, w_{\max}]$ and $0$ outside. -/
noncomputable def uniformFrequencyPDF (wMax ω : ℝ) : ℝ :=
  Dynamics.uniformFreqDensity wMax ω

/-- Definitional unfolding of `uniformFrequencyPDF` in terms of `Dynamics.uniformFreqDensity`. -/
theorem uniformFrequencyPDF_def (wMax ω : ℝ) :
    uniformFrequencyPDF wMax ω = Dynamics.uniformFreqDensity wMax ω :=
  rfl

/-- Evenness of the centered uniform frequency density: $g_{\mathrm{unif}}(-\omega) =
g_{\mathrm{unif}}(\omega)$. -/
theorem even_uniformFrequencyPDF (wMax : ℝ) :
    Function.Even (uniformFrequencyPDF wMax) :=
  Dynamics.even_uniformFreqDensity wMax

/-- Central value $g_{\mathrm{unif}}(0) = (2 w_{\max})^{-1}$ for $w_{\max} \ge 0$. -/
theorem uniformFrequencyPDF_zero {wMax : ℝ} (hw : 0 ≤ wMax) :
    uniformFrequencyPDF wMax 0 = (2 * wMax)⁻¹ :=
  Dynamics.uniformFreqDensity_zero hw

/-- Nonnegativity of `uniformFrequencyPDF wMax` for $w_{\max} \ge 0$. -/
theorem uniformFrequencyPDF_nonneg {wMax : ℝ} (hw : 0 ≤ wMax) (ω : ℝ) :
    0 ≤ uniformFrequencyPDF wMax ω :=
  Dynamics.uniformFreqDensity_nonneg hw ω

/-- Unit-mass normalization $\int_{-\infty}^{\infty} g_{\mathrm{unif}}(\omega)\,d\omega = 1$ for
$w_{\max} > 0$. -/
theorem integral_uniformFrequencyPDF_eq_one {wMax : ℝ} (hw : 0 < wMax) :
    ∫ ω, uniformFrequencyPDF wMax ω = 1 :=
  Dynamics.integral_uniformFreqDensity_eq_one hw

/-- Continuum critical coupling $\sigma_c(g_{\mathrm{unif}}) = 4 w_{\max} / \pi$ for the
centered uniform frequency distribution on $[-w_{\max}, w_{\max}]$ ($w_{\max} > 0$). -/
theorem kuramotoCriticalCoupling_uniformFrequencyPDF {wMax : ℝ} (hw : 0 < wMax) :
    kuramotoCriticalCoupling (uniformFrequencyPDF wMax) = 4 * wMax / Real.pi :=
  Dynamics.kuramotoCriticalCoupling_uniformFreqDensity hw

/-- Centered truncated Gaussian natural frequency probability density
$t\mathcal{N}(0, s, -w_{\max}, w_{\max})$ supported on $[-w_{\max}, w_{\max}]$ with scale $s$. -/
noncomputable def truncatedGaussianPDF (s wMax ω : ℝ) : ℝ :=
  Dynamics.truncatedGaussianDensity s wMax ω

/-- Definitional unfolding of `truncatedGaussianPDF` in terms of
`Dynamics.truncatedGaussianDensity`. -/
theorem truncatedGaussianPDF_def (s wMax ω : ℝ) :
    truncatedGaussianPDF s wMax ω = Dynamics.truncatedGaussianDensity s wMax ω :=
  rfl

/-- Evenness of the centered truncated Gaussian frequency density: $g_{\mathrm{trunc}}(-\omega) =
g_{\mathrm{trunc}}(\omega)$. -/
theorem even_truncatedGaussianPDF (s wMax : ℝ) :
    Function.Even (truncatedGaussianPDF s wMax) :=
  Dynamics.even_truncatedGaussianDensity s wMax

/-- Central value $g_{\mathrm{trunc}}(0) = Z(s, w_{\max})^{-1}$ for $w_{\max} \ge 0$. -/
theorem truncatedGaussianPDF_zero (s : ℝ) {wMax : ℝ} (hw : 0 ≤ wMax) :
    truncatedGaussianPDF s wMax 0 = (Dynamics.truncatedGaussianNorm s wMax)⁻¹ :=
  Dynamics.truncatedGaussianDensity_zero s hw

/-- Nonnegativity of `truncatedGaussianPDF s wMax` for $w_{\max} > 0$. -/
theorem truncatedGaussianPDF_nonneg (s : ℝ) {wMax : ℝ} (hw : 0 < wMax) (ω : ℝ) :
    0 ≤ truncatedGaussianPDF s wMax ω :=
  Dynamics.truncatedGaussianDensity_nonneg s hw ω

/-- Unit-mass normalization $\int_{-\infty}^{\infty} g_{\mathrm{trunc}}(\omega)\,d\omega = 1$ for
$w_{\max} > 0$. -/
theorem integral_truncatedGaussianPDF_eq_one (s : ℝ) {wMax : ℝ} (hw : 0 < wMax) :
    ∫ ω, truncatedGaussianPDF s wMax ω = 1 :=
  Dynamics.integral_truncatedGaussianDensity_eq_one s hw

/-- Strict central-density comparison $g_{\mathrm{unif}}(0) < g_{\mathrm{trunc}}(0)$ for all
$s > 0$ and $w_{\max} > 0$. -/
theorem uniformFrequencyPDF_zero_lt_truncatedGaussianPDF_zero
    {s wMax : ℝ} (hs : 0 < s) (hw : 0 < wMax) :
    uniformFrequencyPDF wMax 0 < truncatedGaussianPDF s wMax 0 :=
  Dynamics.uniformFreqDensity_zero_lt_truncatedGaussianDensity_zero hs hw

/-- Strict continuum critical-coupling comparison
$\sigma_c(g_{\mathrm{trunc}}) < \sigma_c(g_{\mathrm{unif}})$ for all $s > 0$ and $w_{\max} > 0$. -/
theorem kuramotoCriticalCoupling_truncatedGaussianPDF_lt_uniform
    {s wMax : ℝ} (hs : 0 < s) (hw : 0 < wMax) :
    kuramotoCriticalCoupling (truncatedGaussianPDF s wMax) <
      kuramotoCriticalCoupling (uniformFrequencyPDF wMax) :=
  Dynamics.kuramotoCriticalCoupling_truncatedGaussian_lt_uniform hs hw

/-- Concrete benchmark verification at the parameter values $s = 3 / 4$ and $w_{\max} = 1$:
both $\mathcal{U}(-1, 1)$ and $t\mathcal{N}(0, 3 / 4, -1, 1)$ integrate to $1$, with
$g_{\mathrm{unif}}(0) = 1 / 2 < g_{\mathrm{trunc}}(0)$ and strictly lower continuum critical
coupling for the truncated Gaussian distribution. -/
theorem benchmark_frequencyPDF_witness :
    uniformFrequencyPDF 1 0 = 1 / 2 ∧
      (∫ ω, uniformFrequencyPDF 1 ω = 1) ∧
      (∫ ω, truncatedGaussianPDF (3 / 4) 1 ω = 1) ∧
      uniformFrequencyPDF 1 0 < truncatedGaussianPDF (3 / 4) 1 0 ∧
      kuramotoCriticalCoupling (truncatedGaussianPDF (3 / 4) 1) <
        kuramotoCriticalCoupling (uniformFrequencyPDF 1) := by
  refine ⟨?_, integral_uniformFrequencyPDF_eq_one zero_lt_one,
    integral_truncatedGaussianPDF_eq_one (3 / 4) zero_lt_one,
    uniformFrequencyPDF_zero_lt_truncatedGaussianPDF_zero (by norm_num) zero_lt_one,
    kuramotoCriticalCoupling_truncatedGaussianPDF_lt_uniform (by norm_num) zero_lt_one⟩
  rw [uniformFrequencyPDF_zero zero_le_one]
  norm_num

end FrequencyDistributions

end Papers.arxiv_2311_15228
