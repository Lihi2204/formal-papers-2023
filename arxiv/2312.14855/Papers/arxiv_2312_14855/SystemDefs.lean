module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_14855.Dynamics

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# General Definitions for Classical Hamiltonian Many-Particle Systems

This module formalizes Section 3 of Doyon–Hübner–Yoshimura (`arXiv:2312.14855v1`), establishing
the general definitions of classical many-particle systems on canonical phase spaces
$V_N \times V_N$ under standard Lean axioms:

1. Particle-relabelling symmetry, proximity graphs, cluster partitions $P_\varepsilon(\mathbf{x})$,
   ordered sub-vectors $(\mathbf{x}_I, \mathbf{p}_I)$, and effective interaction range
   $\ell_\varepsilon(\mathbf{x})$.
2. Functional independence, Liouville integrability, finite-range quasi-potentials, finite-range
   interactions, and finite-range Liouville integrable many-particle systems.
3. Distributional charge densities $q_a(\mathbf{x}, \mathbf{p}; x)$, currents
   $j_a(\mathbf{x}, \mathbf{p}; x)$, continuity equation, and continuum densities/currents
   $q_\theta, j_\theta$.
4. Elastic, factorised scattering, tracer dynamics, and finite-range tracer dynamics.
5. Standard $T\bar{T}$-deformations and generalised $T\bar{T}$-deformations.
6. Grand-canonical partition functions $Z_L$, finite-volume and infinite-volume specific free
   energies $f_L, f$, and the four Thermodynamic Bethe Ansatz (TBA) forms.

## Main declarations

- `permPhase`, `IsRelabellingInvariant`, `subVec`, `subPhase`
- `proximityGraph`, `clusterOf`, `clusterPartition`, `effectiveRange`
- `FunctionallyIndependent`, `IsLiouvilleIntegrable`, `HasFiniteRangePotentialAt`,
  `HasFiniteRangeInteractionAt`, `IsFiniteRangeLiouvilleIntegrable`
- `particleDensity`, `particleCurrent`, `IsConservedCurrent`, `continuumDensity`,
  `continuumCurrent`
- `AsymptoticScattering`, `HasElasticFactorisedScattering`, `IsTracerDynamics`,
  `IsFiniteRangeTracerDynamics`
- `ttbarBilinear`, `IsTTBarDeformation`, `genTTBarRHS`, `IsGenTTBarDeformation`
- `mbFreeEnergy`, `boxPhaseSet`, `boxPartitionFunction`, `ldaPartitionFunction`,
  `tracerLDAPartitionFunction`, `finiteVolFreeEnergy`
- `TakesTBAForm`, `TakesTracerTBAForm`, `TakesLocalTBAForm`, `TakesFiniteVolumeTBAForm`

## Source correspondence

- `main.tex`, Section 3 (`\ref{sectProperties}`, lines 489–858):
  `\eqref{relabelling}`, `Definition \ref{defilocal}` (`\eqref{condpotential}`, `\eqref{Qalocal}`),
  `\eqref{defqgeneral}`–`\eqref{cont}`, `Definition \ref{defiscattering}` (`\eqref{asymptotic}`,
  `\eqref{factorised}`), `Definition \ref{defifinitetracer}`, `\eqref{qtheta}`,
  `Definition \ref{defiTTbar}` (`\eqref{TTbarstandard}`), `Definition \ref{defigenTTbar}`
  (`\eqref{Hhat}`), and `Definitions \ref{defiTBA}`, `\ref{defiTBAtracer}`,
  `\ref{defiTBAlocal}`, `\ref{defiTBAfinite}` (`\eqref{eq:gge}`–`\eqref{eq:limkappa}`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Relabelling Symmetry, Cluster Partition $P_\varepsilon(\mathbf{x})$, and Sub-Vectors -/

/-- Simultaneous particle-relabelling action $(\mathbf{x}, \mathbf{p}) \mapsto
(\mathbf{x}_\sigma, \mathbf{p}_\sigma)$ of $\sigma \in S_N$ on phase space $V_N \times V_N$. -/
def permPhase {N : ℕ} (σ : Equiv.Perm (Fin N)) (z : V N × V N) : V N × V N :=
  (permV σ z.1, permV σ z.2)

lemma permPhase_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (z : V N × V N) :
    permPhase σ z = (permV σ z.1, permV σ z.2) := by rfl

@[simp] lemma permPhase_fst {N : ℕ} (σ : Equiv.Perm (Fin N)) (z : V N × V N) :
    (permPhase σ z).1 = permV σ z.1 := by rfl

@[simp] lemma permPhase_snd {N : ℕ} (σ : Equiv.Perm (Fin N)) (z : V N × V N) :
    (permPhase σ z).2 = permV σ z.2 := by rfl

@[simp] lemma permPhase_one {N : ℕ} (z : V N × V N) :
    permPhase (1 : Equiv.Perm (Fin N)) z = z := by
  ext <;> simp [permPhase_def]

/-- Particle-relabelling invariance $F(\mathbf{x}_\sigma, \mathbf{p}_\sigma) = F(\mathbf{x},
\mathbf{p})$ for all $\sigma \in S_N$. -/
def IsRelabellingInvariant {N : ℕ} (F : V N × V N → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (z : V N × V N), F (permPhase σ z) = F z

@[simp] lemma isRelabellingInvariant_iff {N : ℕ} {F : V N × V N → ℝ} :
    IsRelabellingInvariant F ↔
      ∀ (σ : Equiv.Perm (Fin N)) (z : V N × V N), F (permPhase σ z) = F z := by rfl

/-- Ordered sub-vector $\mathbf{x}_I = (x_{I(r)})_{r < |I|} \in V_{|I|}$ obtained by enumerating
$I \subseteq \mathrm{Fin}\ N$ in strictly increasing index order. -/
def subVec {N : ℕ} (I : Finset (Fin N)) (x : V N) : V I.card :=
  WithLp.toLp 2 fun r : Fin I.card ↦ x (I.orderEmbOfFin rfl r)

lemma subVec_def {N : ℕ} (I : Finset (Fin N)) (x : V N) :
    subVec I x = WithLp.toLp 2 fun r : Fin I.card ↦ x (I.orderEmbOfFin rfl r) := by rfl

@[simp] lemma subVec_apply {N : ℕ} (I : Finset (Fin N)) (x : V N) (r : Fin I.card) :
    subVec I x r = x (I.orderEmbOfFin rfl r) := by rfl

/-- Ordered phase-space restriction $(\mathbf{x}_I, \mathbf{p}_I) \in V_{|I|} \times V_{|I|}$. -/
def subPhase {N : ℕ} (I : Finset (Fin N)) (z : V N × V N) : V I.card × V I.card :=
  (subVec I z.1, subVec I z.2)

lemma subPhase_def {N : ℕ} (I : Finset (Fin N)) (z : V N × V N) :
    subPhase I z = (subVec I z.1, subVec I z.2) := by rfl

@[simp] lemma subPhase_fst {N : ℕ} (I : Finset (Fin N)) (z : V N × V N) :
    (subPhase I z).1 = subVec I z.1 := by rfl

@[simp] lemma subPhase_snd {N : ℕ} (I : Finset (Fin N)) (z : V N × V N) :
    (subPhase I z).2 = subVec I z.2 := by rfl

/-- Smoothness of ordered coordinate restriction $\mathbf{x} \mapsto \mathbf{x}_I$. -/
theorem contDiff_subVec {N : ℕ} (I : Finset (Fin N)) (k : ℕ∞) :
    ContDiff ℝ k (subVec I : V N → V I.card) :=
  (EuclideanSpace.equiv (Fin I.card) ℝ).symm.contDiff.comp <|
    contDiff_pi.2 fun r ↦
      ((EuclideanSpace.proj (I.orderEmbOfFin rfl r) : V N →L[ℝ] ℝ)).contDiff

/-- Smoothness of ordered phase-space restriction $(\mathbf{x}, \mathbf{p}) \mapsto
(\mathbf{x}_I, \mathbf{p}_I)$. -/
theorem contDiff_subPhase {N : ℕ} (I : Finset (Fin N)) (k : ℕ∞) :
    ContDiff ℝ k (subPhase I : V N × V N → V I.card × V I.card) :=
  ((contDiff_subVec I k).comp contDiff_fst).prodMk ((contDiff_subVec I k).comp contDiff_snd)

/-- The $\varepsilon$-proximity graph on $\mathrm{Fin}\ N$, joining $i \neq j$ when
$|x_i - x_j| \le \varepsilon$. -/
def proximityGraph {N : ℕ} (ε : ℝ) (x : V N) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ |x i - x j| ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] lemma proximityGraph_adj {N : ℕ} {ε : ℝ} {x : V N} {i j : Fin N} :
    (proximityGraph ε x).Adj i j ↔ i ≠ j ∧ |x i - x j| ≤ ε := by rfl

/-- The interacting cluster of particle $i \in \mathrm{Fin}\ N$ in configuration $\mathbf{x}$ at
interaction range $\varepsilon$. -/
def clusterOf {N : ℕ} (ε : ℝ) (x : V N) (i : Fin N) : Finset (Fin N) := by
  classical
  exact ((proximityGraph ε x).connectedComponentMk i).supp.toFinset

@[simp] lemma mem_clusterOf_iff {N : ℕ} {ε : ℝ} {x : V N} {i j : Fin N} :
    j ∈ clusterOf ε x i ↔ (proximityGraph ε x).Reachable i j := by
  classical
  simp only [clusterOf, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

lemma self_mem_clusterOf {N : ℕ} (ε : ℝ) (x : V N) (i : Fin N) : i ∈ clusterOf ε x i := by
  simp

lemma clusterOf_eq_of_mem {N : ℕ} {ε : ℝ} {x : V N} {i j : Fin N} (hj : j ∈ clusterOf ε x i) :
    clusterOf ε x j = clusterOf ε x i := by
  ext k
  simp only [mem_clusterOf_iff] at hj ⊢
  exact ⟨fun hjk ↦ hj.trans hjk, fun hik ↦ hj.symm.trans hik⟩

/-- The cluster partition $P_\varepsilon(\mathbf{x})$ of $\mathrm{Fin}\ N$ into connected
components of the $\varepsilon$-proximity graph. -/
def clusterPartition {N : ℕ} (ε : ℝ) (x : V N) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.image (clusterOf ε x)

@[simp] lemma mem_clusterPartition_iff {N : ℕ} {ε : ℝ} {x : V N} {I : Finset (Fin N)} :
    I ∈ clusterPartition ε x ↔ ∃ i : Fin N, clusterOf ε x i = I := by
  classical
  simp [clusterPartition]

/-- Every cluster in $P_\varepsilon(\mathbf{x})$ is nonempty. -/
theorem nonempty_of_mem_clusterPartition {N : ℕ} {ε : ℝ} {x : V N} {I : Finset (Fin N)}
    (hI : I ∈ clusterPartition ε x) : I.Nonempty := by
  rcases mem_clusterPartition_iff.1 hI with ⟨i, rfl⟩
  exact ⟨i, self_mem_clusterOf ε x i⟩

/-- Particles belonging to distinct clusters of $P_\varepsilon(\mathbf{x})$ are separated by
distance strictly greater than $\varepsilon$. -/
theorem lt_abs_sub_of_mem_clusterPartition_ne {N : ℕ} {ε : ℝ} {x : V N} {I J : Finset (Fin N)}
    (hI : I ∈ clusterPartition ε x) (hJ : J ∈ clusterPartition ε x) (hne : I ≠ J)
    {i : Fin N} (hi : i ∈ I) {j : Fin N} (hj : j ∈ J) :
    ε < |x i - x j| := by
  rcases mem_clusterPartition_iff.1 hI with ⟨i₀, rfl⟩
  rcases mem_clusterPartition_iff.1 hJ with ⟨j₀, rfl⟩
  by_contra hle
  push Not at hle
  have hij : i ≠ j := by
    rintro rfl
    exact hne (by rw [← clusterOf_eq_of_mem hi, ← clusterOf_eq_of_mem hj])
  have hadj : (proximityGraph ε x).Reachable i j := SimpleGraph.Adj.reachable ⟨hij, hle⟩
  have heq : clusterOf ε x i₀ = clusterOf ε x j₀ := by
    rw [← clusterOf_eq_of_mem hi, ← clusterOf_eq_of_mem hj]
    exact (clusterOf_eq_of_mem (mem_clusterOf_iff.2 hadj)).symm
  exact hne heq

/-- Distinct clusters in $P_\varepsilon(\mathbf{x})$ are pairwise disjoint. -/
theorem pairwise_disjoint_clusterPartition {N : ℕ} (ε : ℝ) (x : V N) :
    (clusterPartition ε x : Set (Finset (Fin N))).PairwiseDisjoint id := by
  intro I hI J hJ hne
  change Disjoint I J
  rw [Finset.disjoint_left]
  intro i hiI hiJ
  rcases mem_clusterPartition_iff.1 hI with ⟨i₀, rfl⟩
  rcases mem_clusterPartition_iff.1 hJ with ⟨j₀, rfl⟩
  exact hne (by rw [← clusterOf_eq_of_mem hiI, ← clusterOf_eq_of_mem hiJ])

/-- The clusters in $P_\varepsilon(\mathbf{x})$ cover $\mathrm{Fin}\ N$. -/
theorem biUnion_clusterPartition {N : ℕ} (ε : ℝ) (x : V N) :
    (clusterPartition ε x).biUnion id = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_biUnion, mem_clusterPartition_iff, id_eq, Finset.mem_univ, iff_true]
  exact ⟨clusterOf ε x i, ⟨i, rfl⟩, self_mem_clusterOf ε x i⟩

/-- Effective interaction range $\ell_\varepsilon(\mathbf{x}) = \max\{\varepsilon |I| :
I \in P_\varepsilon(\mathbf{x})\}$ (with value $0$ when $N = 0$). -/
def effectiveRange {N : ℕ} (ε : ℝ) (x : V N) : ℝ :=
  if h : (clusterPartition ε x).Nonempty then
    (clusterPartition ε x).sup' h (fun I ↦ ε * (I.card : ℝ))
  else 0

lemma effectiveRange_def {N : ℕ} (ε : ℝ) (x : V N) :
    effectiveRange ε x =
      if h : (clusterPartition ε x).Nonempty then
        (clusterPartition ε x).sup' h (fun I ↦ ε * (I.card : ℝ))
      else 0 := by rfl

lemma le_effectiveRange_of_mem {N : ℕ} {ε : ℝ} {x : V N} {I : Finset (Fin N)}
    (hI : I ∈ clusterPartition ε x) : ε * (I.card : ℝ) ≤ effectiveRange ε x := by
  unfold effectiveRange
  split_ifs with h
  · exact Finset.le_sup' (fun J : Finset (Fin N) ↦ ε * (J.card : ℝ)) hI
  · exact (h ⟨I, hI⟩).elim

/-- Non-negativity of $\ell_\varepsilon(\mathbf{x})$ for $\varepsilon \ge 0$. -/
theorem effectiveRange_nonneg {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x : V N) :
    0 ≤ effectiveRange ε x := by
  unfold effectiveRange
  split_ifs with h
  · rcases h with ⟨I, hI⟩
    exact (mul_nonneg hε (Nat.cast_nonneg _)).trans <|
      Finset.le_sup' (fun J : Finset (Fin N) ↦ ε * (J.card : ℝ)) hI
  · exact le_rfl

private lemma abs_sub_le_walk_length {N : ℕ} {ε : ℝ} {x : V N} {i j : Fin N}
    (w : (proximityGraph ε x).Walk i j) : |x i - x j| ≤ (w.length : ℝ) * ε := by
  induction w with
  | nil => simp
  | @cons u v z huv p ih =>
    have htri : |x u - x z| ≤ |x u - x v| + |x v - x z| := abs_sub_le (x u) (x v) (x z)
    have h1 : |x u - x v| ≤ ε := huv.2
    push_cast [SimpleGraph.Walk.length_cons]
    linarith

/-- Any two particles in the same cluster $I \in P_\varepsilon(\mathbf{x})$ satisfy
$|x_i - x_j| \le (|I| - 1)\varepsilon$. -/
theorem abs_sub_le_card_pred_mul_of_mem_clusterPartition {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x : V N}
    {I : Finset (Fin N)} (hI : I ∈ clusterPartition ε x) {i j : Fin N} (hi : i ∈ I) (hj : j ∈ I) :
    |x i - x j| ≤ ((I.card - 1 : ℕ) : ℝ) * ε := by
  classical
  rcases mem_clusterPartition_iff.1 hI with ⟨i₀, rfl⟩
  have hreach : (proximityGraph ε x).Reachable i j :=
    (mem_clusterOf_iff.1 hi).symm.trans (mem_clusterOf_iff.1 hj)
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hsub : p.1.support.toFinset ⊆ clusterOf ε x i₀ := by
    intro u hu
    rw [List.mem_toFinset] at hu
    exact mem_clusterOf_iff.2 ((mem_clusterOf_iff.1 hi).trans (p.1.takeUntil u hu).reachable)
  have hcard : p.1.support.toFinset.card ≤ (clusterOf ε x i₀).card := Finset.card_le_card hsub
  have hnodup : p.1.support.toFinset.card = p.1.length + 1 := by
    rw [List.toFinset_card_of_nodup p.2.support_nodup, SimpleGraph.Walk.length_support]
  have hlen : p.1.length ≤ (clusterOf ε x i₀).card - 1 := by omega
  exact (abs_sub_le_walk_length p.1).trans <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hε

/-- Any two particles in the same cluster $I \in P_\varepsilon(\mathbf{x})$ have distance at most
$\ell_\varepsilon(\mathbf{x})$. -/
theorem abs_sub_le_effectiveRange_of_mem_clusterPartition {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x : V N}
    {I : Finset (Fin N)} (hI : I ∈ clusterPartition ε x) {i j : Fin N} (hi : i ∈ I) (hj : j ∈ I) :
    |x i - x j| ≤ effectiveRange ε x := by
  have h1 := abs_sub_le_card_pred_mul_of_mem_clusterPartition hε hI hi hj
  have h2 : ((I.card - 1 : ℕ) : ℝ) * ε ≤ ε * (I.card : ℝ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le I.card 1) hε
  exact h1.trans (h2.trans (le_effectiveRange_of_mem hI))

/-! ### 2. Liouville Integrability and Finite-Range Interactions -/

/-- Functional independence of $N$ phase-space functions $Q_1, \ldots, Q_N$: their differentials
are linearly independent over $\mathbb{R}$ on a dense subset of $V_N \times V_N$. -/
def FunctionallyIndependent {N : ℕ} (Q : Fin N → V N × V N → ℝ) : Prop :=
  Dense {z : V N × V N | LinearIndependent ℝ (fun a : Fin N ↦ fderiv ℝ (Q a) z)}

lemma functionallyIndependent_def {N : ℕ} (Q : Fin N → V N × V N → ℝ) :
    FunctionallyIndependent Q =
      Dense {z : V N × V N | LinearIndependent ℝ (fun a : Fin N ↦ fderiv ℝ (Q a) z)} := by rfl

lemma functionallyIndependent_iff {N : ℕ} {Q : Fin N → V N × V N → ℝ} :
    FunctionallyIndependent Q ↔
      Dense {z : V N × V N | LinearIndependent ℝ (fun a : Fin N ↦ fderiv ℝ (Q a) z)} := by rfl

/-- Every member of a functionally independent tuple of phase-space functions is non-constant. -/
theorem not_const_of_functionallyIndependent {N : ℕ} {Q : Fin N → V N × V N → ℝ}
    (hQ : FunctionallyIndependent Q) (a : Fin N) : ¬ ∃ c : ℝ, ∀ z, Q a z = c := by
  rintro ⟨c, hc⟩
  obtain ⟨z, hz⟩ := hQ.nonempty
  have hf0 : fderiv ℝ (Q a) z = 0 := by
    rw [show Q a = fun _ ↦ c from funext hc]
    exact fderiv_const_apply c
  exact hz.ne_zero a hf0

/-- Liouville integrability of an $N$-particle Hamiltonian $H : V_N \times V_N \to \mathbb{R}$:
existence of $N$ differentiable, non-constant, functionally independent, pairwise
Poisson-commuting quantities $Q_1, \ldots, Q_N$ such that $H = \sum_a c_a Q_a$ for constants
$c_a$ not all zero. -/
def IsLiouvilleIntegrable {N : ℕ} (H : V N × V N → ℝ) : Prop :=
  ∃ (Q : Fin N → V N × V N → ℝ) (c : Fin N → ℝ),
    (∀ a, Differentiable ℝ (Q a)) ∧
    (∀ a, ¬ ∃ k : ℝ, ∀ z, Q a z = k) ∧
    FunctionallyIndependent Q ∧
    (∀ a b z, (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (Q a) (Q b) z = 0) ∧
    (∃ a, c a ≠ 0) ∧
    ∀ z, H z = ∑ a : Fin N, c a * Q a z

lemma isLiouvilleIntegrable_iff {N : ℕ} {H : V N × V N → ℝ} :
    IsLiouvilleIntegrable H ↔
      ∃ (Q : Fin N → V N × V N → ℝ) (c : Fin N → ℝ),
        (∀ a, Differentiable ℝ (Q a)) ∧
        (∀ a, ¬ ∃ k : ℝ, ∀ z, Q a z = k) ∧
        FunctionallyIndependent Q ∧
        (∀ a b z, (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (Q a) (Q b) z = 0) ∧
        (∃ a, c a ≠ 0) ∧
        ∀ z, H z = ∑ a : Fin N, c a * Q a z := by rfl

/-- Finite-range clustering condition for an $N$-particle quasi-potential $W$ at interaction range
$\varepsilon > 0$. -/
def HasFiniteRangePotentialAt {N : ℕ} (ε : ℝ) (W : V N × V N → ℝ) : Prop :=
  0 < ε ∧ ∃ Vloc : ∀ n : ℕ, V n × V n → ℝ,
    (∀ n, ContDiff ℝ 1 (Vloc n)) ∧
    (∀ z : V 1 × V 1, Vloc 1 z = 0) ∧
    ∀ z : V N × V N, W z = ∑ I ∈ clusterPartition ε z.1, Vloc I.card (subPhase I z)

lemma hasFiniteRangePotentialAt_iff {N : ℕ} {ε : ℝ} {W : V N × V N → ℝ} :
    HasFiniteRangePotentialAt ε W ↔
      0 < ε ∧ ∃ Vloc : ∀ n : ℕ, V n × V n → ℝ,
        (∀ n, ContDiff ℝ 1 (Vloc n)) ∧
        (∀ z : V 1 × V 1, Vloc 1 z = 0) ∧
        ∀ z : V N × V N, W z = ∑ I ∈ clusterPartition ε z.1, Vloc I.card (subPhase I z) := by rfl

/-- Finite-range interaction for a $C^1$ phase-space quantity $Q$ with respect to dispersion
relation $E \in C^1(\mathbb{R})$. -/
def HasFiniteRangeInteractionAt {N : ℕ} (ε : ℝ) (E : ℝ → ℝ) (Q : V N × V N → ℝ) : Prop :=
  ContDiff ℝ 1 E ∧ ContDiff ℝ 1 Q ∧
    ∃ W : V N × V N → ℝ, ContDiff ℝ 1 W ∧ HasFiniteRangePotentialAt ε W ∧
      ∀ z : V N × V N, Q z = (∑ i : Fin N, E (z.2 i)) + W z

lemma hasFiniteRangeInteractionAt_iff {N : ℕ} {ε : ℝ} {E : ℝ → ℝ} {Q : V N × V N → ℝ} :
    HasFiniteRangeInteractionAt ε E Q ↔
      ContDiff ℝ 1 E ∧ ContDiff ℝ 1 Q ∧
        ∃ W : V N × V N → ℝ, ContDiff ℝ 1 W ∧ HasFiniteRangePotentialAt ε W ∧
          ∀ z : V N × V N, Q z = (∑ i : Fin N, E (z.2 i)) + W z := by rfl

/-- Liouville integrability with finite-range interaction for a many-particle Hamiltonian sequence
$(H_N)_{N \in \mathbb{N}}$: every $H_N$ is $C^1$, relabelling-invariant, and Liouville integrable
for $N \ge 1$, with a single interaction range $\varepsilon > 0$, $N$-independent dispersions
$E_a \in C^1(\mathbb{R})$ ($a \ge 1$) whose free sums $\sum_{i=1}^N E_a(p_i)$ are functionally
independent, and $N$-independent cluster potentials $V_a^{(n)} \in C^1(\mathbb{R}^{2n})$
($V_a^{(1)} = 0$) forming conserved charges $Q_a$ in involution. -/
def IsFiniteRangeLiouvilleIntegrable (H : ∀ N : ℕ, V N × V N → ℝ) : Prop :=
  (∀ N : ℕ, ContDiff ℝ 1 (H N) ∧ IsRelabellingInvariant (H N)) ∧
  (∀ N : ℕ, 1 ≤ N → IsLiouvilleIntegrable (H N)) ∧
  ∃ (ε : ℝ) (E : ℕ → ℝ → ℝ) (Vloc : ℕ → ∀ n : ℕ, V n × V n → ℝ),
    0 < ε ∧
    (∀ a : ℕ, 1 ≤ a → ContDiff ℝ 1 (E a)) ∧
    (∀ N : ℕ, 1 ≤ N → FunctionallyIndependent (N := N)
      (fun r z ↦ ∑ i : Fin N, E (r.1 + 1) (z.2 i))) ∧
    (∀ a : ℕ, 1 ≤ a → ∀ n : ℕ, ContDiff ℝ 1 (Vloc a n) ∧ IsRelabellingInvariant (Vloc a n)) ∧
    (∀ a : ℕ, 1 ≤ a → ∀ z : V 1 × V 1, Vloc a 1 z = 0) ∧
    let Q (a N : ℕ) (z : V N × V N) : ℝ :=
      (∑ i : Fin N, E a (z.2 i)) + ∑ I ∈ clusterPartition ε z.1, Vloc a I.card (subPhase I z)
    (∀ N : ℕ, ∀ a : ℕ, 1 ≤ a → ContDiff ℝ 1 (Q a N)) ∧
    (∀ N : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ z : V N × V N,
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (Q a N) (Q b N) z = 0) ∧
    (∀ N : ℕ, ∀ a : ℕ, 1 ≤ a → ∀ z : V N × V N,
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (Q a N) (H N) z = 0)

lemma isFiniteRangeLiouvilleIntegrable_iff {H : ∀ N : ℕ, V N × V N → ℝ} :
    IsFiniteRangeLiouvilleIntegrable H ↔
      (∀ N : ℕ, ContDiff ℝ 1 (H N) ∧ IsRelabellingInvariant (H N)) ∧
      (∀ N : ℕ, 1 ≤ N → IsLiouvilleIntegrable (H N)) ∧
      ∃ (ε : ℝ) (E : ℕ → ℝ → ℝ) (Vloc : ℕ → ∀ n : ℕ, V n × V n → ℝ),
        0 < ε ∧
        (∀ a : ℕ, 1 ≤ a → ContDiff ℝ 1 (E a)) ∧
        (∀ N : ℕ, 1 ≤ N → FunctionallyIndependent (N := N)
          (fun r z ↦ ∑ i : Fin N, E (r.1 + 1) (z.2 i))) ∧
        (∀ a : ℕ, 1 ≤ a → ∀ n : ℕ, ContDiff ℝ 1 (Vloc a n) ∧ IsRelabellingInvariant (Vloc a n)) ∧
        (∀ a : ℕ, 1 ≤ a → ∀ z : V 1 × V 1, Vloc a 1 z = 0) ∧
        let Q (a N : ℕ) (z : V N × V N) : ℝ :=
          (∑ i : Fin N, E a (z.2 i)) + ∑ I ∈ clusterPartition ε z.1, Vloc a I.card (subPhase I z)
        (∀ N : ℕ, ∀ a : ℕ, 1 ≤ a → ContDiff ℝ 1 (Q a N)) ∧
        (∀ N : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ z : V N × V N,
          (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (Q a N) (Q b N) z = 0) ∧
        (∀ N : ℕ, ∀ a : ℕ, 1 ≤ a → ∀ z : V N × V N,
          (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (Q a N) (H N) z = 0) := by rfl

/-! ### 3. Conserved Densities and Currents -/

/-- Distributional charge density $q(\mathbf{x}, \mathbf{p}; x) = \sum_{i=1}^N \delta(x - x_i)
A_i(\mathbf{x}, \mathbf{p})$ paired against a Schwartz function $f \in \mathcal{S}(\mathbb{R},
\mathbb{R})$. -/
def particleDensity {N : ℕ} (A : Fin N → V N × V N → ℝ) (z : V N × V N)
    (f : SchwartzMap ℝ ℝ) : ℝ :=
  ∑ i : Fin N, A i z * f (z.1 i)

@[simp] lemma particleDensity_apply {N : ℕ} (A : Fin N → V N × V N → ℝ) (z : V N × V N)
    (f : SchwartzMap ℝ ℝ) :
    particleDensity A z f = ∑ i : Fin N, A i z * f (z.1 i) := by rfl

/-- Distributional current $j(\mathbf{x}, \mathbf{p}; x) = \sum_{i=1}^N \big(\dot{x}_i \delta(x -
x_i) A_i - \Theta(x - x_i) \dot{A}_i\big)$ paired against $f \in \mathcal{S}(\mathbb{R},
\mathbb{R})$. -/
def particleCurrent {N : ℕ} (H : V N × V N → ℝ) (A : Fin N → V N × V N → ℝ)
    (z : V N × V N) (f : SchwartzMap ℝ ℝ) : ℝ :=
  ∑ i : Fin N,
    (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) H z) * A i z *
        f (z.1 i) -
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (A i) H z) *
        ∫ x in Ici (z.1 i), f x)

@[simp] lemma particleCurrent_apply {N : ℕ} (H : V N × V N → ℝ) (A : Fin N → V N × V N → ℝ)
    (z : V N × V N) (f : SchwartzMap ℝ ℝ) :
    particleCurrent H A z f = ∑ i : Fin N,
      (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) H z) * A i z *
          f (z.1 i) -
        ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (A i) H z) *
          ∫ x in Ici (z.1 i), f x) := by rfl

/-- Distributional conservation law $\{q(\mathbf{x}, \mathbf{p}; x), H\} + \partial_x j(\mathbf{x},
\mathbf{p}; x) = 0$ integrated against every Schwartz test function $f \in \mathcal{S}(\mathbb{R},
\mathbb{R})$, where $\langle \partial_x j, f \rangle = - \langle j, f' \rangle$. -/
def IsConservedCurrent {N : ℕ} (H : V N × V N → ℝ)
    (q j : V N × V N → SchwartzMap ℝ ℝ → ℝ) : Prop :=
  ∀ (f : SchwartzMap ℝ ℝ) (z : V N × V N),
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ q w f) H z -
      j z (SchwartzMap.derivCLM ℝ ℝ f) = 0

@[simp] lemma isConservedCurrent_iff {N : ℕ} {H : V N × V N → ℝ}
    {q j : V N × V N → SchwartzMap ℝ ℝ → ℝ} :
    IsConservedCurrent H q j ↔
      ∀ (f : SchwartzMap ℝ ℝ) (z : V N × V N),
        (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ q w f) H z -
          j z (SchwartzMap.derivCLM ℝ ℝ f) = 0 := by rfl

/-- Continuum asymptotic-momentum density $q_\theta(\mathbf{x}, \mathbf{p}; x) = \sum_i
\delta(x - x_i) \delta(\theta - \theta_i(\mathbf{x}, \mathbf{p}))$ paired against a test function
$g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
def continuumDensity {N : ℕ} (θAsymp : V N × V N → V N) (z : V N × V N)
    (g : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i : Fin N, g (z.1 i, θAsymp z i)

@[simp] lemma continuumDensity_apply {N : ℕ} (θAsymp : V N × V N → V N) (z : V N × V N)
    (g : ℝ × ℝ → ℝ) :
    continuumDensity θAsymp z g = ∑ i : Fin N, g (z.1 i, θAsymp z i) := by rfl

/-- Continuum asymptotic-momentum current $j_\theta(\mathbf{x}, \mathbf{p}; x) = \sum_i
\dot{x}_i(\mathbf{x}, \mathbf{p}) \delta(x - x_i) \delta(\theta - \theta_i(\mathbf{x},
\mathbf{p}))$ paired against $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
def continuumCurrent {N : ℕ} (H : V N × V N → ℝ) (θAsymp : V N × V N → V N) (z : V N × V N)
    (g : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i : Fin N,
    ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) H z) *
      g (z.1 i, θAsymp z i)

@[simp] lemma continuumCurrent_apply {N : ℕ} (H : V N × V N → ℝ) (θAsymp : V N × V N → V N)
    (z : V N × V N) (g : ℝ × ℝ → ℝ) :
    continuumCurrent H θAsymp z g = ∑ i : Fin N,
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) H z) *
        g (z.1 i, θAsymp z i) := by rfl

/-! ### 4. Elastic, Factorised Scattering and Tracer Dynamics -/

/-- Asymptotic in/out scattering structure at fixed particle number $N$: a dense time-invariant
subset $\mathcal{S}' \subseteq V_N \times V_N$, Hamiltonian trajectories, incoming and outgoing
impact parameters $\mathbf{x}^\pm$, asymptotic momenta $\boldsymbol{\theta}$, and outgoing
permutation $\sigma^+$. -/
structure AsymptoticScattering (N : ℕ) (H : V N × V N → ℝ) (φ : ℝ × ℝ → ℝ) where
  /-- Dense invariant subspace $\mathcal{S}' \subseteq \mathbb{R}^{2N}$. -/
  S' : Set (V N × V N)
  /-- Density of $\mathcal{S}'$ in $\mathbb{R}^{2N}$. -/
  dense_S' : Dense S'
  /-- Trajectory map $z \mapsto (t \mapsto (\mathbf{x}(t), \mathbf{p}(t)))$. -/
  traj : V N × V N → ℝ → V N × V N
  /-- Incoming impact parameters $\mathbf{x}^-(z)$. -/
  xMinus : V N × V N → V N
  /-- Outgoing impact parameters $\mathbf{x}^+(z)$. -/
  xPlus : V N × V N → V N
  /-- Asymptotic momenta $\boldsymbol{\theta}(z)$ (with $\sigma^- = \mathbf{1}$). -/
  θAsymp : V N × V N → V N
  /-- Outgoing permutation $\sigma^+(z) \in S_N$. -/
  σPlus : V N × V N → Equiv.Perm (Fin N)
  /-- Initial-value, $\mathcal{S}'$-invariance, and Hamiltonian evolution properties on
  $\mathcal{S}'$. -/
  traj_evol : ∀ z ∈ S', traj z 0 = z ∧ (∀ t : ℝ, traj z t ∈ S') ∧
    ∀ t : ℝ, HasDerivAt (traj z)
      ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField H (traj z t)) t
  /-- Non-coinciding asymptotic momenta $\theta_i \neq \theta_j$ ($i \neq j$) on $\mathcal{S}'$. -/
  distinct_θ : ∀ z ∈ S', ∀ i j : Fin N, i ≠ j → θAsymp z i ≠ θAsymp z j
  /-- Incoming ($t \to -\infty$) linear asymptotics. -/
  asymp_neg : ∀ z ∈ S', ∀ i : Fin N,
    Tendsto (fun t : ℝ ↦ (traj z t).2 i) atBot (𝓝 (θAsymp z i)) ∧
      Tendsto (fun t : ℝ ↦ (traj z t).1 i - (θAsymp z i * t + xMinus z i)) atBot (𝓝 0)
  /-- Outgoing ($t \to +\infty$) linear asymptotics. -/
  asymp_pos : ∀ z ∈ S', ∀ i : Fin N,
    Tendsto (fun t : ℝ ↦ (traj z t).2 i) atTop (𝓝 (θAsymp z (σPlus z i))) ∧
      Tendsto (fun t : ℝ ↦
        (traj z t).1 i - (θAsymp z (σPlus z i) * t + xPlus z (σPlus z i))) atTop (𝓝 0)
  /-- Factorised two-body shift relation for $x_i^+ - x_i^-$. -/
  factorised : ∀ z ∈ S', ∀ i : Fin N,
    xPlus z i - xMinus z i =
      ∑ j ∈ Finset.univ.erase i, Real.sign (θAsymp z j - θAsymp z i) *
        φ (θAsymp z i, θAsymp z j)
  /-- Bijection $\mathcal{S}' \to \mathbb{R}^{2N}_{\neq}$ sending $z \mapsto (\mathbf{x}^-(z),
  \boldsymbol{\theta}(z))$. -/
  bijOn_in : BijOn (fun z ↦ (xMinus z, θAsymp z)) S' (distinctMomentumSet N)

/-- Elastic, factorised scattering condition with $C^1$ two-body scattering shift
$\varphi(\theta, \theta')$. -/
def HasElasticFactorisedScattering (H : ∀ N : ℕ, V N × V N → ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ (∀ N : ℕ, ContDiff ℝ 1 (H N) ∧ IsRelabellingInvariant (H N)) ∧
    ∀ N : ℕ, Nonempty (AsymptoticScattering N (H N) φ)

lemma hasElasticFactorisedScattering_iff {H : ∀ N : ℕ, V N × V N → ℝ} {φ : ℝ × ℝ → ℝ} :
    HasElasticFactorisedScattering H φ ↔
      ContDiff ℝ 1 φ ∧ (∀ N : ℕ, ContDiff ℝ 1 (H N) ∧ IsRelabellingInvariant (H N)) ∧
        ∀ N : ℕ, Nonempty (AsymptoticScattering N (H N) φ) := by rfl

/-- Tracer dynamics: elastic, factorised scattering in which the outgoing permutation is
$\sigma^+ = \mathbf{1}$ on $\mathcal{S}'$ for every $N$. -/
def IsTracerDynamics (H : ∀ N : ℕ, V N × V N → ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ (∀ N : ℕ, ContDiff ℝ 1 (H N) ∧ IsRelabellingInvariant (H N)) ∧
    ∀ N : ℕ, ∃ W : AsymptoticScattering N (H N) φ, ∀ z ∈ W.S', W.σPlus z = 1

lemma isTracerDynamics_iff {H : ∀ N : ℕ, V N × V N → ℝ} {φ : ℝ × ℝ → ℝ} :
    IsTracerDynamics H φ ↔
      ContDiff ℝ 1 φ ∧ (∀ N : ℕ, ContDiff ℝ 1 (H N) ∧ IsRelabellingInvariant (H N)) ∧
        ∀ N : ℕ, ∃ W : AsymptoticScattering N (H N) φ, ∀ z ∈ W.S', W.σPlus z = 1 := by rfl

/-- Finite-range tracer dynamics at interaction range $\varepsilon > 0$ with global $C^1$
asymptotic-momentum map $\boldsymbol{\theta}_N$ and $N$-independent cluster functions
$\theta^{(n, r)} \in C^1(\mathbb{R}^{2n})$. -/
def IsFiniteRangeTracerDynamics (ε : ℝ) (H : ∀ N : ℕ, V N × V N → ℝ) (φ : ℝ × ℝ → ℝ)
    (θAsymp : ∀ N : ℕ, V N × V N → V N) : Prop :=
  0 < ε ∧ ContDiff ℝ 1 φ ∧
    (∀ N : ℕ, ContDiff ℝ 1 (H N) ∧ IsRelabellingInvariant (H N) ∧ ContDiff ℝ 1 (θAsymp N)) ∧
    (∀ N : ℕ, ∃ W : AsymptoticScattering N (H N) φ,
      (∀ z ∈ W.S', W.σPlus z = 1) ∧ W.θAsymp = θAsymp N) ∧
    ∃ θLoc : ∀ n : ℕ, Fin n → V n × V n → ℝ,
      (∀ n (r : Fin n), ContDiff ℝ 1 (θLoc n r)) ∧
      ∀ (N : ℕ) (z : V N × V N) (I : Finset (Fin N)),
        I ∈ clusterPartition ε z.1 → ∀ r : Fin I.card,
          θAsymp N z (I.orderEmbOfFin rfl r) = θLoc I.card r (subPhase I z)

lemma isFiniteRangeTracerDynamics_iff {ε : ℝ} {H : ∀ N : ℕ, V N × V N → ℝ} {φ : ℝ × ℝ → ℝ}
    {θAsymp : ∀ N : ℕ, V N × V N → V N} :
    IsFiniteRangeTracerDynamics ε H φ θAsymp ↔
      0 < ε ∧ ContDiff ℝ 1 φ ∧
        (∀ N : ℕ, ContDiff ℝ 1 (H N) ∧ IsRelabellingInvariant (H N) ∧ ContDiff ℝ 1 (θAsymp N)) ∧
        (∀ N : ℕ, ∃ W : AsymptoticScattering N (H N) φ,
          (∀ z ∈ W.S', W.σPlus z = 1) ∧ W.θAsymp = θAsymp N) ∧
        ∃ θLoc : ∀ n : ℕ, Fin n → V n × V n → ℝ,
          (∀ n (r : Fin n), ContDiff ℝ 1 (θLoc n r)) ∧
          ∀ (N : ℕ) (z : V N × V N) (I : Finset (Fin N)),
            I ∈ clusterPartition ε z.1 → ∀ r : Fin I.card,
              θAsymp N z (I.orderEmbOfFin rfl r) = θLoc I.card r (subPhase I z) := by rfl

/-! ### 5. Standard and Generalised $T\bar{T}$-Deformations -/

/-- Explicit phase-space evaluation of the bilinear integral $\int \mathrm{d}y \mathrm{d}z\,
w(y - z)\big(q_a(y) j_b(z) - j_a(y) q_b(z)\big)$ for particle charge weights $A_a, A_b$ with
integrable interaction kernel $w$. -/
def ttbarBilinear {N : ℕ} (H : V N × V N → ℝ) (w : ℝ → ℝ) (A B : Fin N → V N × V N → ℝ)
    (z : V N × V N) : ℝ :=
  let xDot (i : Fin N) := (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 i) H z
  let ADot (i : Fin N) := (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (A i) H z
  let BDot (i : Fin N) := (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B i) H z
  ∑ i : Fin N, ∑ j : Fin N,
    (w (z.1 i - z.1 j) * (A i z * (xDot j * B j z) - (xDot i * A i z) * B j z) -
      A i z * BDot j * (∫ u in Ici (z.1 j), w (z.1 i - u)) +
      ADot i * B j z * (∫ y in Ici (z.1 i), w (y - z.1 j)))

@[simp] lemma ttbarBilinear_apply {N : ℕ} (H : V N × V N → ℝ) (w : ℝ → ℝ)
    (A B : Fin N → V N × V N → ℝ) (z : V N × V N) :
    ttbarBilinear H w A B z = ∑ i : Fin N, ∑ j : Fin N,
      (w (z.1 i - z.1 j) * (A i z *
          (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 j) H z) * B j z) -
        (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 i) H z) * A i z) *
          B j z) -
      A i z * ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B j) H z) *
        (∫ u in Ici (z.1 j), w (z.1 i - u)) +
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (A i) H z) * B j z *
        (∫ y in Ici (z.1 i), w (y - z.1 j))) := by rfl

/-- Standard $T\bar{T}$-deformation of $H_0$ into $H_1$: a differentiable flow
$[0, 1] \ni \lambda \mapsto H_\lambda$ of finite-range Liouville integrable systems driven by
finitely many $C^1$ kernels $w_{a,b}$. -/
def IsTTBarDeformation (H₀ H₁ : ∀ N : ℕ, V N × V N → ℝ) : Prop :=
  ∃ (H : ℝ → ∀ N : ℕ, V N × V N → ℝ) (M : ℕ) (w : Fin M → Fin M → ℝ → ℝ)
      (A : ℝ → ∀ N : ℕ, Fin M → Fin N → V N × V N → ℝ),
    H 0 = H₀ ∧ H 1 = H₁ ∧
    (∀ a b, ContDiff ℝ 1 (w a b)) ∧
    (∀ lam ∈ Icc (0 : ℝ) 1, IsFiniteRangeLiouvilleIntegrable (H lam)) ∧
    ∀ lam ∈ Icc (0 : ℝ) 1, ∀ (N : ℕ) (z : V N × V N),
      (∀ a, IsConservedCurrent (H lam N) (particleDensity (A lam N a))
        (particleCurrent (H lam N) (A lam N a))) ∧
      HasDerivWithinAt (fun μ ↦ H μ N z)
        (∑ a : Fin M, ∑ b : Fin M,
          ttbarBilinear (H lam N) (w a b) (A lam N a) (A lam N b) z) (Icc 0 1) lam

lemma isTTBarDeformation_iff {H₀ H₁ : ∀ N : ℕ, V N × V N → ℝ} :
    IsTTBarDeformation H₀ H₁ ↔
      ∃ (H : ℝ → ∀ N : ℕ, V N × V N → ℝ) (M : ℕ) (w : Fin M → Fin M → ℝ → ℝ)
          (A : ℝ → ∀ N : ℕ, Fin M → Fin N → V N × V N → ℝ),
        H 0 = H₀ ∧ H 1 = H₁ ∧
        (∀ a b, ContDiff ℝ 1 (w a b)) ∧
        (∀ lam ∈ Icc (0 : ℝ) 1, IsFiniteRangeLiouvilleIntegrable (H lam)) ∧
        ∀ lam ∈ Icc (0 : ℝ) 1, ∀ (N : ℕ) (z : V N × V N),
          (∀ a, IsConservedCurrent (H lam N) (particleDensity (A lam N a))
            (particleCurrent (H lam N) (A lam N a))) ∧
          HasDerivWithinAt (fun μ ↦ H μ N z)
            (∑ a : Fin M, ∑ b : Fin M,
              ttbarBilinear (H lam N) (w a b) (A lam N a) (A lam N b) z) (Icc 0 1) lam := by rfl

/-- Generalised $T\bar{T}$-deformation right-hand side:
$-\sum_{i,j} (\dot{x}_i^\lambda - \dot{x}_j^\lambda) w(x_i - x_j, \theta_i^\lambda -
\theta_j^\lambda)$. -/
def genTTBarRHS {N : ℕ} (H : V N × V N → ℝ) (θAsymp : V N × V N → V N) (w : ℝ × ℝ → ℝ)
    (z : V N × V N) : ℝ :=
  - ∑ i : Fin N, ∑ j : Fin N,
    (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 i) H z) -
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 j) H z)) *
      w (z.1 i - z.1 j, θAsymp z i - θAsymp z j)

@[simp] lemma genTTBarRHS_apply {N : ℕ} (H : V N × V N → ℝ) (θAsymp : V N × V N → V N)
    (w : ℝ × ℝ → ℝ) (z : V N × V N) :
    genTTBarRHS H θAsymp w z = - ∑ i : Fin N, ∑ j : Fin N,
      (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 i) H z) -
        ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 j) H z)) *
        w (z.1 i - z.1 j, θAsymp z i - θAsymp z j) := by rfl

/-- Generalised $T\bar{T}$-deformation of $H_0$ into $H_1$: a differentiable flow
$[0, 1] \ni \lambda \mapsto H_\lambda$ of finite-range Liouville integrable tracer systems driven
by a deformation function $w \in C^1(\mathbb{R}^2)$ on the dense scattering subspaces
$\mathcal{S}_\lambda'$. -/
def IsGenTTBarDeformation (H₀ H₁ : ∀ N : ℕ, V N × V N → ℝ) : Prop :=
  ∃ (H : ℝ → ∀ N : ℕ, V N × V N → ℝ) (ε : ℝ → ℝ) (φ : ℝ → ℝ × ℝ → ℝ)
      (θAsymp : ℝ → ∀ N : ℕ, V N × V N → V N) (w : ℝ × ℝ → ℝ),
    H 0 = H₀ ∧ H 1 = H₁ ∧ ContDiff ℝ 1 w ∧
    (∀ lam ∈ Icc (0 : ℝ) 1, IsFiniteRangeLiouvilleIntegrable (H lam)) ∧
    (∀ lam ∈ Icc (0 : ℝ) 1, ∀ (N : ℕ) (z : V N × V N),
      DifferentiableWithinAt ℝ (fun μ ↦ H μ N z) (Icc 0 1) lam) ∧
    ∀ lam ∈ Icc (0 : ℝ) 1,
      0 < ε lam ∧ ContDiff ℝ 1 (φ lam) ∧
      (∀ N : ℕ, ContDiff ℝ 1 (θAsymp lam N)) ∧
      (∃ θLoc : ∀ n : ℕ, Fin n → V n × V n → ℝ,
        (∀ n (r : Fin n), ContDiff ℝ 1 (θLoc n r)) ∧
        ∀ (N : ℕ) (z : V N × V N) (I : Finset (Fin N)),
          I ∈ clusterPartition (ε lam) z.1 → ∀ r : Fin I.card,
            θAsymp lam N z (I.orderEmbOfFin rfl r) = θLoc I.card r (subPhase I z)) ∧
      ∀ N : ℕ, ∃ W : AsymptoticScattering N (H lam N) (φ lam),
        (∀ z ∈ W.S', W.σPlus z = 1) ∧ W.θAsymp = θAsymp lam N ∧
        ∀ z ∈ W.S', HasDerivWithinAt (fun μ ↦ H μ N z)
          (genTTBarRHS (H lam N) (θAsymp lam N) w z) (Icc 0 1) lam

lemma isGenTTBarDeformation_iff {H₀ H₁ : ∀ N : ℕ, V N × V N → ℝ} :
    IsGenTTBarDeformation H₀ H₁ ↔
      ∃ (H : ℝ → ∀ N : ℕ, V N × V N → ℝ) (ε : ℝ → ℝ) (φ : ℝ → ℝ × ℝ → ℝ)
          (θAsymp : ℝ → ∀ N : ℕ, V N × V N → V N) (w : ℝ × ℝ → ℝ),
        H 0 = H₀ ∧ H 1 = H₁ ∧ ContDiff ℝ 1 w ∧
        (∀ lam ∈ Icc (0 : ℝ) 1, IsFiniteRangeLiouvilleIntegrable (H lam)) ∧
        (∀ lam ∈ Icc (0 : ℝ) 1, ∀ (N : ℕ) (z : V N × V N),
          DifferentiableWithinAt ℝ (fun μ ↦ H μ N z) (Icc 0 1) lam) ∧
        ∀ lam ∈ Icc (0 : ℝ) 1,
          0 < ε lam ∧ ContDiff ℝ 1 (φ lam) ∧
          (∀ N : ℕ, ContDiff ℝ 1 (θAsymp lam N)) ∧
          (∃ θLoc : ∀ n : ℕ, Fin n → V n × V n → ℝ,
            (∀ n (r : Fin n), ContDiff ℝ 1 (θLoc n r)) ∧
            ∀ (N : ℕ) (z : V N × V N) (I : Finset (Fin N)),
              I ∈ clusterPartition (ε lam) z.1 → ∀ r : Fin I.card,
                θAsymp lam N z (I.orderEmbOfFin rfl r) = θLoc I.card r (subPhase I z)) ∧
          ∀ N : ℕ, ∃ W : AsymptoticScattering N (H lam N) (φ lam),
            (∀ z ∈ W.S', W.σPlus z = 1) ∧ W.θAsymp = θAsymp lam N ∧
            ∀ z ∈ W.S', HasDerivWithinAt (fun μ ↦ H μ N z)
              (genTTBarRHS (H lam N) (θAsymp lam N) w z) (Icc 0 1) lam := by rfl

/-! ### 6. Thermodynamic Bethe Ansatz -/

/-- Classical Maxwell–Boltzmann free-energy function $\mathsf{F}(\varepsilon) = -e^{-\varepsilon}$
extended to $\varepsilon \in \mathbb{R} \cup \{\pm\infty\}$ with $\mathsf{F}(+\infty) = 0$. -/
def mbFreeEnergy (u : EReal) : ℝ := -(EReal.exp (-u)).toReal

lemma mbFreeEnergy_def (u : EReal) : mbFreeEnergy u = -(EReal.exp (-u)).toReal := by rfl

@[simp] lemma mbFreeEnergy_coe (r : ℝ) : mbFreeEnergy (r : EReal) = -Real.exp (-r) := by
  simp [mbFreeEnergy, ← EReal.coe_neg, EReal.exp_coe, Real.exp_nonneg]

@[simp] lemma mbFreeEnergy_top : mbFreeEnergy ⊤ = 0 := by
  simp [mbFreeEnergy]

/-- The finite-volume spatial box $[-L/2, L/2]^N \times \mathbb{R}^N \subseteq V_N \times V_N$. -/
def boxPhaseSet (L : ℝ) (N : ℕ) : Set (V N × V N) :=
  {z : V N × V N | ∀ i : Fin N, z.1 i ∈ Icc (-L / 2) (L / 2)}

@[simp] lemma mem_boxPhaseSet_iff {L : ℝ} {N : ℕ} {z : V N × V N} :
    z ∈ boxPhaseSet L N ↔ ∀ i : Fin N, z.1 i ∈ Icc (-L / 2) (L / 2) := by rfl

/-- Borel measurability of $[-L/2, L/2]^N \times \mathbb{R}^N$. -/
theorem measurableSet_boxPhaseSet (L : ℝ) (N : ℕ) : MeasurableSet (boxPhaseSet L N) := by
  have heq : boxPhaseSet L N =
      ⋂ i : Fin N, ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))) ⁻¹'
        Icc (-L / 2) (L / 2) := by
    ext z; simp [boxPhaseSet]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage
    (((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))).continuous.measurable)

/-- Grand-canonical partition function on $[-L/2, L/2]^N \times \mathbb{R}^N$. -/
def boxPartitionFunction (B : ∀ N : ℕ, V N × V N → EReal) (L : ℝ) : ℝ≥0∞ :=
  ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
    ∫⁻ z in boxPhaseSet L N, EReal.exp (-B N z)

lemma boxPartitionFunction_def (B : ∀ N : ℕ, V N × V N → EReal) (L : ℝ) :
    boxPartitionFunction B L =
      ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
        ∫⁻ z in boxPhaseSet L N, EReal.exp (-B N z) := by rfl

/-- Grand-canonical partition function on $\mathbb{R}^{2N}$ with $L$-scaled space-varying chemical
potentials. -/
def ldaPartitionFunction (B : ℝ → ∀ N : ℕ, V N × V N → EReal) (L : ℝ) : ℝ≥0∞ :=
  ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
    ∫⁻ z : V N × V N, EReal.exp (-B L N z)

lemma ldaPartitionFunction_def (B : ℝ → ∀ N : ℕ, V N × V N → EReal) (L : ℝ) :
    ldaPartitionFunction B L =
      ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
        ∫⁻ z : V N × V N, EReal.exp (-B L N z) := by rfl

/-- Tracer local-density-approximation grand-canonical partition function
$Z_L = \sum_{N=0}^\infty \frac{1}{(2\pi)^N N!} \int_{\mathbb{R}^{2N}} \prod_{i=1}^N
e^{-\beta(x_i/L, \theta_i(\mathbf{x}, \mathbf{p}))}\, \mathrm{d}\mathbf{x}\mathrm{d}\mathbf{p}$. -/
def tracerLDAPartitionFunction (θAsymp : ∀ N : ℕ, V N × V N → V N) (β : ℝ × ℝ → EReal)
    (L : ℝ) : ℝ≥0∞ :=
  ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
    ∫⁻ z : V N × V N, ∏ i : Fin N, EReal.exp (-β (z.1 i / L, θAsymp N z i))

lemma tracerLDAPartitionFunction_def (θAsymp : ∀ N : ℕ, V N × V N → V N) (β : ℝ × ℝ → EReal)
    (L : ℝ) :
    tracerLDAPartitionFunction θAsymp β L =
      ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
        ∫⁻ z : V N × V N, ∏ i : Fin N, EReal.exp (-β (z.1 i / L, θAsymp N z i)) := by rfl

/-- Finite-volume specific free energy $f_L = -L^{-1} \log Z_L$. -/
def finiteVolFreeEnergy (Z : ℝ → ℝ≥0∞) (L : ℝ) : ℝ :=
  -L⁻¹ * Real.log (Z L).toReal

@[simp] lemma finiteVolFreeEnergy_apply (Z : ℝ → ℝ≥0∞) (L : ℝ) :
    finiteVolFreeEnergy Z L = -L⁻¹ * Real.log (Z L).toReal := by rfl

/-- The vacuum ($N = 0$) contribution bounds the grand-canonical partition function below by $1$.
-/
theorem one_le_tracerLDAPartitionFunction (θAsymp : ∀ N : ℕ, V N × V N → V N)
    (β : ℝ × ℝ → EReal) (L : ℝ) :
    1 ≤ tracerLDAPartitionFunction θAsymp β L := by
  rw [tracerLDAPartitionFunction_def]
  let g : ℕ → ℝ≥0∞ := fun N ↦ ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
    ∫⁻ z : V N × V N, ∏ i : Fin N, EReal.exp (-β (z.1 i / L, θAsymp N z i))
  have h0 : g 0 ≤ ∑' N : ℕ, g N := CompleteLattice.summable.le_tsum 0 (fun _ _ ↦ bot_le)
  have hvol0 : (volume : Measure (V 0)) univ = 1 := by
    have hmp := (PiLp.volume_preserving_ofLp (ι := Fin 0)).measure_preimage
      (MeasurableSet.univ (α := Fin 0 → ℝ)).nullMeasurableSet
    have hpi : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1; simp
    simpa [hpi] using hmp
  have hvol : (volume : Measure (V 0 × V 0)) univ = 1 := by
    rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod, hvol0, mul_one]
  simpa [g, hvol] using h0

/-- Standard homogeneous TBA form for chemical potentials $\beta_0, \ldots, \beta_b \in \mathbb{R}$,
conserved charges $Q_0, \ldots, Q_b$, free-energy function $\mathsf{F}$, and two-body scattering
shift $\varphi$. -/
def TakesTBAForm (H : ∀ N : ℕ, V N × V N → ℝ) (Q : ℕ → ∀ N : ℕ, V N × V N → ℝ) (b : ℕ)
    (β : Fin (b + 1) → ℝ) (F_stat : EReal → ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  IsFiniteRangeLiouvilleIntegrable H ∧ HasElasticFactorisedScattering H φ ∧
    let Z := boxPartitionFunction fun N z ↦
      ((∑ a : Fin (b + 1), β a * Q a.1 N z : ℝ) : EReal)
    (∀ L : ℝ, 0 < L → Z L < ⊤) ∧
    ∃ (ε : ℝ → EReal) (f : ℝ),
      Integrable (fun θ ↦ (2 * Real.pi)⁻¹ * F_stat (ε θ)) ∧
      (∀ θ : ℝ, Integrable (fun θ' ↦ (2 * Real.pi)⁻¹ * φ (θ', θ) * F_stat (ε θ'))) ∧
      Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
      f = (∫ θ : ℝ, (2 * Real.pi)⁻¹ * F_stat (ε θ)) ∧
      ∀ᵐ θ : ℝ, ε θ = ((∑ a : Fin (b + 1), β a * θ ^ a.1 +
        ∫ θ' : ℝ, (2 * Real.pi)⁻¹ * φ (θ', θ) * F_stat (ε θ') : ℝ) : EReal)

lemma takesTBAForm_iff {H : ∀ N : ℕ, V N × V N → ℝ} {Q : ℕ → ∀ N : ℕ, V N × V N → ℝ} {b : ℕ}
    {β : Fin (b + 1) → ℝ} {F_stat : EReal → ℝ} {φ : ℝ × ℝ → ℝ} :
    TakesTBAForm H Q b β F_stat φ ↔
      IsFiniteRangeLiouvilleIntegrable H ∧ HasElasticFactorisedScattering H φ ∧
        let Z := boxPartitionFunction fun N z ↦
          ((∑ a : Fin (b + 1), β a * Q a.1 N z : ℝ) : EReal)
        (∀ L : ℝ, 0 < L → Z L < ⊤) ∧
        ∃ (ε : ℝ → EReal) (f : ℝ),
          Integrable (fun θ ↦ (2 * Real.pi)⁻¹ * F_stat (ε θ)) ∧
          (∀ θ : ℝ, Integrable (fun θ' ↦ (2 * Real.pi)⁻¹ * φ (θ', θ) * F_stat (ε θ'))) ∧
          Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
          f = (∫ θ : ℝ, (2 * Real.pi)⁻¹ * F_stat (ε θ)) ∧
          ∀ᵐ θ : ℝ, ε θ = ((∑ a : Fin (b + 1), β a * θ ^ a.1 +
            ∫ θ' : ℝ, (2 * Real.pi)⁻¹ * φ (θ', θ) * F_stat (ε θ') : ℝ) : EReal) := by rfl

/-- Tracer homogeneous TBA form for a generalised chemical potential
$\beta : \mathbb{R} \to \mathrm{EReal}$. -/
def TakesTracerTBAForm (ε_range : ℝ) (H : ∀ N : ℕ, V N × V N → ℝ)
    (θAsymp : ∀ N : ℕ, V N × V N → V N) (β : ℝ → EReal) (F_stat : EReal → ℝ)
    (φ : ℝ × ℝ → ℝ) : Prop :=
  IsFiniteRangeLiouvilleIntegrable H ∧ IsFiniteRangeTracerDynamics ε_range H φ θAsymp ∧
    let Z := fun L : ℝ ↦
      ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
        ∫⁻ z in boxPhaseSet L N, ∏ i : Fin N, EReal.exp (-β (θAsymp N z i))
    (∀ L : ℝ, 0 < L → Z L < ⊤) ∧
    ∃ (ε : ℝ → EReal) (f : ℝ),
      Integrable (fun θ ↦ (2 * Real.pi)⁻¹ * F_stat (ε θ)) ∧
      (∀ θ : ℝ, Integrable (fun θ' ↦ (2 * Real.pi)⁻¹ * φ (θ', θ) * F_stat (ε θ'))) ∧
      Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
      f = (∫ θ : ℝ, (2 * Real.pi)⁻¹ * F_stat (ε θ)) ∧
      ∀ᵐ θ : ℝ, ε θ = β θ +
        ((∫ θ' : ℝ, (2 * Real.pi)⁻¹ * φ (θ', θ) * F_stat (ε θ') : ℝ) : EReal)

lemma takesTracerTBAForm_iff {ε_range : ℝ} {H : ∀ N : ℕ, V N × V N → ℝ}
    {θAsymp : ∀ N : ℕ, V N × V N → V N} {β : ℝ → EReal} {F_stat : EReal → ℝ}
    {φ : ℝ × ℝ → ℝ} :
    TakesTracerTBAForm ε_range H θAsymp β F_stat φ ↔
      IsFiniteRangeLiouvilleIntegrable H ∧ IsFiniteRangeTracerDynamics ε_range H φ θAsymp ∧
        let Z := fun L : ℝ ↦
          ∑' N : ℕ, ((N.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ N) *
            ∫⁻ z in boxPhaseSet L N, ∏ i : Fin N, EReal.exp (-β (θAsymp N z i))
        (∀ L : ℝ, 0 < L → Z L < ⊤) ∧
        ∃ (ε : ℝ → EReal) (f : ℝ),
          Integrable (fun θ ↦ (2 * Real.pi)⁻¹ * F_stat (ε θ)) ∧
          (∀ θ : ℝ, Integrable (fun θ' ↦ (2 * Real.pi)⁻¹ * φ (θ', θ) * F_stat (ε θ'))) ∧
          Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
          f = (∫ θ : ℝ, (2 * Real.pi)⁻¹ * F_stat (ε θ)) ∧
          ∀ᵐ θ : ℝ, ε θ = β θ +
            ((∫ θ' : ℝ, (2 * Real.pi)⁻¹ * φ (θ', θ) * F_stat (ε θ') : ℝ) : EReal) := by rfl

/-- Local TBA / local-density-approximation form for space-varying generalised chemical potential
$\beta : \mathbb{R} \times \mathbb{R} \to \mathrm{EReal}$. -/
def TakesLocalTBAForm (ε_range : ℝ) (H : ∀ N : ℕ, V N × V N → ℝ)
    (θAsymp : ∀ N : ℕ, V N × V N → V N) (β : ℝ × ℝ → EReal) (F_stat : EReal → ℝ)
    (φ : ℝ × ℝ → ℝ) : Prop :=
  IsFiniteRangeLiouvilleIntegrable H ∧ IsFiniteRangeTracerDynamics ε_range H φ θAsymp ∧
    let Z := tracerLDAPartitionFunction θAsymp β
    (∀ L : ℝ, 0 < L → Z L < ⊤) ∧
    ∃ (ε : ℝ × ℝ → EReal) (f : ℝ),
      Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * F_stat (ε p)) ∧
      (∀ᵐ p : ℝ × ℝ,
        Integrable (fun θ' ↦ (2 * Real.pi)⁻¹ * φ (θ', p.2) * F_stat (ε (p.1, θ')))) ∧
      Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
      f = (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * F_stat (ε p)) ∧
      ∀ᵐ p : ℝ × ℝ, ε p = β p +
        ((∫ θ' : ℝ, (2 * Real.pi)⁻¹ * φ (θ', p.2) * F_stat (ε (p.1, θ')) : ℝ) : EReal)

lemma takesLocalTBAForm_iff {ε_range : ℝ} {H : ∀ N : ℕ, V N × V N → ℝ}
    {θAsymp : ∀ N : ℕ, V N × V N → V N} {β : ℝ × ℝ → EReal} {F_stat : EReal → ℝ}
    {φ : ℝ × ℝ → ℝ} :
    TakesLocalTBAForm ε_range H θAsymp β F_stat φ ↔
      IsFiniteRangeLiouvilleIntegrable H ∧ IsFiniteRangeTracerDynamics ε_range H φ θAsymp ∧
        let Z := tracerLDAPartitionFunction θAsymp β
        (∀ L : ℝ, 0 < L → Z L < ⊤) ∧
        ∃ (ε : ℝ × ℝ → EReal) (f : ℝ),
          Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * F_stat (ε p)) ∧
          (∀ᵐ p : ℝ × ℝ,
            Integrable (fun θ' ↦ (2 * Real.pi)⁻¹ * φ (θ', p.2) * F_stat (ε (p.1, θ')))) ∧
          Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
          f = (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * F_stat (ε p)) ∧
          ∀ᵐ p : ℝ × ℝ, ε p = β p +
            ((∫ θ' : ℝ, (2 * Real.pi)⁻¹ * φ (θ', p.2) * F_stat (ε (p.1, θ')) : ℝ) : EReal) := by
  rfl

/-- Finite-volume TBA form at scale $L > 0$ with differentiable kernel
$\kappa_L(x, \theta, \theta')$ reproducing $\varphi(\theta', \theta)$ at large distance and volume.
-/
def TakesFiniteVolumeTBAForm (ε_range : ℝ) (H : ∀ N : ℕ, V N × V N → ℝ)
    (θAsymp : ∀ N : ℕ, V N × V N → V N) (β : ℝ × ℝ → EReal) (F_stat : EReal → ℝ)
    (φ : ℝ × ℝ → ℝ) (κ : ℝ → ℝ → ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ IsFiniteRangeLiouvilleIntegrable H ∧ IsFiniteRangeTracerDynamics ε_range H φ θAsymp ∧
    (∀ L' : ℝ, 0 < L' → ∀ θ θ' : ℝ, Differentiable ℝ (fun x ↦ κ L' x θ θ')) ∧
    (∀ θ θ' : ℝ, ∃ g : ℝ → ℝ,
      (∀ x : ℝ, Tendsto (fun L' : ℝ ↦ κ L' x θ θ' - κ L' (-x) θ θ') atTop (𝓝 (g x))) ∧
      Tendsto g atTop (𝓝 (φ (θ', θ)))) ∧
    let Z := tracerLDAPartitionFunction θAsymp β
    Z L < ⊤ ∧
    ∃ ε_L : ℝ × ℝ → EReal,
      Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * F_stat (ε_L p)) ∧
      (∀ᵐ p : ℝ × ℝ, Integrable (fun q : ℝ × ℝ ↦
        (2 * Real.pi)⁻¹ * deriv (fun u ↦ κ L u p.2 q.2) (p.1 - q.1) * F_stat (ε_L q))) ∧
      finiteVolFreeEnergy Z L = L⁻¹ * (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * F_stat (ε_L p)) ∧
      ∀ᵐ p : ℝ × ℝ, ε_L p = β (p.1 / L, p.2) +
        ((∫ q : ℝ × ℝ, (2 * Real.pi)⁻¹ * deriv (fun u ↦ κ L u p.2 q.2) (p.1 - q.1) *
          F_stat (ε_L q) : ℝ) : EReal)

lemma takesFiniteVolumeTBAForm_iff {ε_range : ℝ} {H : ∀ N : ℕ, V N × V N → ℝ}
    {θAsymp : ∀ N : ℕ, V N × V N → V N} {β : ℝ × ℝ → EReal} {F_stat : EReal → ℝ}
    {φ : ℝ × ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ → ℝ} {L : ℝ} :
    TakesFiniteVolumeTBAForm ε_range H θAsymp β F_stat φ κ L ↔
      0 < L ∧ IsFiniteRangeLiouvilleIntegrable H ∧ IsFiniteRangeTracerDynamics ε_range H φ θAsymp ∧
        (∀ L' : ℝ, 0 < L' → ∀ θ θ' : ℝ, Differentiable ℝ (fun x ↦ κ L' x θ θ')) ∧
        (∀ θ θ' : ℝ, ∃ g : ℝ → ℝ,
          (∀ x : ℝ, Tendsto (fun L' : ℝ ↦ κ L' x θ θ' - κ L' (-x) θ θ') atTop (𝓝 (g x))) ∧
          Tendsto g atTop (𝓝 (φ (θ', θ)))) ∧
        let Z := tracerLDAPartitionFunction θAsymp β
        Z L < ⊤ ∧
        ∃ ε_L : ℝ × ℝ → EReal,
          Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * F_stat (ε_L p)) ∧
          (∀ᵐ p : ℝ × ℝ, Integrable (fun q : ℝ × ℝ ↦
            (2 * Real.pi)⁻¹ * deriv (fun u ↦ κ L u p.2 q.2) (p.1 - q.1) * F_stat (ε_L q))) ∧
          finiteVolFreeEnergy Z L = L⁻¹ * (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * F_stat (ε_L p)) ∧
          ∀ᵐ p : ℝ × ℝ, ε_L p = β (p.1 / L, p.2) +
            ((∫ q : ℝ × ℝ, (2 * Real.pi)⁻¹ * deriv (fun u ↦ κ L u p.2 q.2) (p.1 - q.1) *
              F_stat (ε_L q) : ℝ) : EReal) := by rfl

end Papers.arxiv_2312_14855
