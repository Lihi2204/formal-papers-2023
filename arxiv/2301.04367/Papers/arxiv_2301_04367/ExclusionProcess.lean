module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "An MCMC sampling of
   densest $k$-sub-graphs of regular graphs with connected complement graph", arXiv:2301.04367,
   https://arxiv.org/abs/2301.04367. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Finset.SymmDiff
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Generalized Exclusion Processes, Looped Token Markov Chains, and MCMC Subgraph Sampling

Formalizes under standard Lean axioms the discrete-time generalized exclusion processes (GEPs),
looped bipartite environments, token-graph Markov chains, reversibility and ergodic convergence,
complement-graph densest $k$-subgraph monotonicity, local MCMC sampling, and classical exclusion
process comparison from Jens Walter Fischer, *An MCMC sampling of densest $k$-sub-graphs of
regular graphs with connected complement graph* (`arXiv:2301.04367v1`).

## Main declarations

* `Papers.arxiv_2301_04367.ParticleConfig`, `particleConfigEquiv`, `IsSingleParticleJump`,
  `IsLiteralOffDiagIndicator`, `gepMatrix`: configuration space $\mathcal{S}_k$, bijection with
  $k$-subsets, repaired jump indicator, impossibility of the literal typo for $k \ge 2$, and $Q$.
* `Papers.arxiv_2301_04367.loopedBipartiteEdges`, `loopedEdgeDist`, `gepLoopedMatrix`,
  `figOneGraph`, `figOneConfig`: looped bipartite environment $B'(\mathfrak{v})$ of size
  $\mathrm{deg}_k(\mathfrak{v}) + k$, uniform GEP kernel, and $6$-vertex $3$-regular witness.
* `Papers.arxiv_2301_04367.tokenChainMatrix`, `tokenStationaryDist`,
  `tokenChain_ergodic_reversible_stationary`: token chain $P_k^{\mathrm{MC}}$, equivariance with
  `gepLoopedMatrix`, reversibility, primitivity, unique stationary $\pi_k^{\mathrm{MC}}$, mixing.

## Source correspondence

* Section 2 (`montecarlo_AAG.tex`): Definition `\label{def:generalized_exclusion_process}`
  (`ParticleConfig`, `IsSingleParticleJump`, `gepMatrix`, `isStochasticMatrix_gepMatrix_iff`);
  $B'_t$ and Figure 1 (`\label{fig:three_reg_graph_underlying}`,
  `\label{fig:bipartite_graph_interpretation_loop}`: `loopedBipartiteEdges`, `loopedEdgeDist`,
  `gepLoopedMatrix`, `figOneGraph`, `figOneConfig`).
* Sections 3 & 5.1 (`montecarlo_RES.tex`, `montecarlo_Proofs.tex`): GEP/token-chain equivalence
  (`reindex_gepLoopedMatrix_eq_tokenChainMatrix`, `vecMul_gepLoopedMatrix_pow_eq`), Proposition
  `\label{prop:exclusion_process_with_loops}` (`tokenChainMatrix_eq_piecewise`), and Theorem
  `\label{thm:stat_dist_S_BE}` (`tokenStationaryDist`, `tokenChain_ergodic_reversible_stationary`).

## Formalization Notes

* Definition 2.1 (`chapters_adjusted/montecarlo_AAG.tex:9`): the literal off-diagonal indicator
  $\eta(u) = \mu(v)$ for $u \notin \{v, w\}$ forces $|\eta| = 1$ and forbids transitions when
  $k \ge 2$ (`not_exists_isLiteralOffDiagIndicator_of_two_le`,
  `not_exists_isLiteralOffDiagIndicator_figOneConfig`); formalized with $\eta(u) = \mu(u)$
  (`IsSingleParticleJump`). Moreover, `isStochasticMatrix_gepMatrix_iff` and
  `exists_rowStochastic_not_isStochasticMatrix_gepMatrix_figOne` clarify that $Q$ requires joint
  edge normalization over occupied-to-vacant pairs rather than per-vertex row-stochasticity.
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2301_04367

/-! ### 1. Particle configurations and generalized exclusion processes -/

/-- The configuration space $\mathcal{S}_k = \{\eta \in \{0, 1\}^V \mid |\eta| = k\}$. -/
abbrev ParticleConfig (V : Type*) [Fintype V] (k : ℕ) : Type _ :=
  {η : V → Fin 2 // (Finset.univ.filter fun v ↦ η v = 1).card = k}

lemma ParticleConfig_def (V : Type*) [Fintype V] (k : ℕ) :
    ParticleConfig V k = {η : V → Fin 2 // (Finset.univ.filter fun v ↦ η v = 1).card = k} := rfl

/-- Canonical equivalence $\eta \mapsto \{v \in V \mid \eta(v) = 1\}$ between `ParticleConfig V k`
and $k$-element subsets of $V$. -/
def particleConfigEquiv (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    ParticleConfig V k ≃ {s : Finset V // s.card = k} where
  toFun η := ⟨Finset.univ.filter fun v ↦ η.1 v = 1, η.2⟩
  invFun s := ⟨fun v ↦ if v ∈ s.1 then 1 else 0, by
    have hf : (Finset.univ.filter fun v ↦ (if v ∈ s.1 then (1 : Fin 2) else 0) = 1) = s.1 := by
      ext v; simp
    rw [hf]; exact s.2⟩
  left_inv η := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : η.1 v = 1
    · simp [h]
    · simp [h]; omega
  right_inv s := by ext v; simp

lemma particleConfigEquiv_def (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ)
    (η : ParticleConfig V k) :
    particleConfigEquiv V k η = ⟨Finset.univ.filter fun v ↦ η.1 v = 1, η.2⟩ := rfl

@[grind =]
lemma mem_particleConfigEquiv_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (η : ParticleConfig V k) (v : V) : v ∈ (particleConfigEquiv V k η).1 ↔ η.1 v = 1 := by
  simp [particleConfigEquiv]

@[simp, grind =]
lemma coe_particleConfigEquiv_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (η : ParticleConfig V k) :
    (particleConfigEquiv V k η).1 = Finset.univ.filter fun v ↦ η.1 v = 1 := rfl

@[simp, grind =]
lemma particleConfigEquiv_symm_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : {s : Finset V // s.card = k}) (v : V) :
    ((particleConfigEquiv V k).symm s).1 v = if v ∈ s.1 then 1 else 0 := rfl

@[simp]
lemma card_particleConfig (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (ParticleConfig V k) = (Fintype.card V).choose k := by
  classical
  have heq : {s : Finset V // s.card = k} ≃ (Finset.univ : Finset V).powersetCard k :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr ((particleConfigEquiv V k).trans heq), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

/-- Single-particle jump relation moving a particle from $v$ to $w$. -/
def IsSingleParticleJump {V : Type*} (η μ : V → Fin 2) (v w : V) : Prop :=
  η v = 1 ∧ μ w = 1 ∧ η w = 0 ∧ μ v = 0 ∧ ∀ u : V, u ≠ v → u ≠ w → η u = μ u

lemma isSingleParticleJump_def {V : Type*} (η μ : V → Fin 2) (v w : V) :
    IsSingleParticleJump η μ v w =
      (η v = 1 ∧ μ w = 1 ∧ η w = 0 ∧ μ v = 0 ∧ ∀ u : V, u ≠ v → u ≠ w → η u = μ u) := rfl

@[simp, grind =]
lemma isSingleParticleJump_iff {V : Type*} {η μ : V → Fin 2} {v w : V} :
    IsSingleParticleJump η μ v w ↔
      η v = 1 ∧ μ w = 1 ∧ η w = 0 ∧ μ v = 0 ∧ ∀ u : V, u ≠ v → u ≠ w → η u = μ u := Iff.rfl

/-- Decidability of `IsSingleParticleJump` on a finite vertex type with decidable equality. -/
instance instDecidableIsSingleParticleJump {V : Type*} [Fintype V] [DecidableEq V]
    (η μ : V → Fin 2) (v w : V) : Decidable (IsSingleParticleJump η μ v w) := by
  rw [isSingleParticleJump_def]; infer_instance

/-- A single-particle jump moves a particle between distinct source and target vertices. -/
lemma IsSingleParticleJump.ne {V : Type*} {η μ : V → Fin 2} {v w : V}
    (h : IsSingleParticleJump η μ v w) : v ≠ w := by
  intro rfl; have := h.1; rw [h.2.2.1] at this; exact absurd this (by decide)

/-- A single-particle jump produces a configuration distinct from the initial configuration. -/
lemma IsSingleParticleJump.config_ne {V : Type*} {η μ : V → Fin 2} {v w : V}
    (h : IsSingleParticleJump η μ v w) : η ≠ μ := by
  intro hEq; have := h.1; rw [hEq, h.2.2.2.1] at this; exact absurd this (by decide)

/-- For any two configurations $\eta$ and $\mu$, at most one ordered pair $(v, w)$ realizes a
single-particle jump from $\eta$ to $\mu$. -/
theorem IsSingleParticleJump.unique {V : Type*} {η μ : V → Fin 2} {v₁ w₁ v₂ w₂ : V}
    (h₁ : IsSingleParticleJump η μ v₁ w₁) (h₂ : IsSingleParticleJump η μ v₂ w₂) :
    v₁ = v₂ ∧ w₁ = w₂ := by
  rcases h₁ with ⟨hηv₁, hμw₁, hηw₁, hμv₁, _⟩
  rcases h₂ with ⟨hηv₂, hμw₂, hηw₂, hμv₂, hfr₂⟩
  refine ⟨?_, ?_⟩
  · by_contra hv
    have hvw : v₁ ≠ w₂ := fun h ↦ by rw [h, hηw₂] at hηv₁; exact absurd hηv₁ (by decide)
    have heq := hfr₂ v₁ hv hvw; rw [hηv₁, hμv₁] at heq; exact absurd heq (by decide)
  · by_contra hw
    have hwv : w₁ ≠ v₂ := fun h ↦ by rw [h, hηv₂] at hηw₁; exact absurd hηw₁ (by decide)
    have heq := hfr₂ w₁ hwv hw; rw [hηw₁, hμw₁] at heq; exact absurd heq (by decide)

/-- Under `particleConfigEquiv`, a single-particle jump from $v$ to $w$ corresponds to $v$ being
occupied, $w$ being vacant, and replacing $v$ by $w$ in the occupied $k$-subset. -/
theorem isSingleParticleJump_iff_particleConfigEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (η μ : ParticleConfig V k) (v w : V) :
    IsSingleParticleJump η.1 μ.1 v w ↔
      v ∈ (particleConfigEquiv V k η).1 ∧ w ∉ (particleConfigEquiv V k η).1 ∧
        (particleConfigEquiv V k μ).1 = insert w ((particleConfigEquiv V k η).1.erase v) := by
  simp only [isSingleParticleJump_iff, mem_particleConfigEquiv_iff]
  have h01 : ∀ x : Fin 2, ¬(x = 1) ↔ x = 0 := fun x ↦ by fin_cases x <;> decide
  refine ⟨fun ⟨hηv, hμw, hηw, hμv, hfr⟩ ↦ ⟨hηv, (h01 _).mpr hηw, ?_⟩, fun ⟨hηv, hηw, hset⟩ ↦ ?_⟩
  · have hvw : v ≠ w := fun h ↦ by rw [h, hηw] at hηv; exact absurd hηv (by decide)
    ext u; simp only [coe_particleConfigEquiv_apply, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_or_ne u w with rfl | huw
    · simp [hμw]
    · rcases eq_or_ne u v with rfl | huv
      · simp [hμv, huw]
      · simp [huw, huv, hfr u huv huw]
  · have hηw0 : η.1 w = 0 := (h01 _).mp hηw
    have hvw : v ≠ w := fun h ↦ hηw (h ▸ hηv)
    have hmem : ∀ u : V, μ.1 u = 1 ↔ u = w ∨ (u ≠ v ∧ η.1 u = 1) := fun u ↦ by
      simpa [coe_particleConfigEquiv_apply] using Finset.ext_iff.mp hset u
    refine ⟨hηv, (hmem w).mpr (Or.inl rfl), hηw0, (h01 _).mp ((hmem v).not.mpr (by
      simp [hvw])), fun u huv huw ↦ ?_⟩
    have hu : μ.1 u = 1 ↔ η.1 u = 1 := by rw [hmem u]; simp [huw, huv]
    rcases (by omega : η.1 u = 0 ∨ η.1 u = 1) with hηu | hηu
    · have hμu : μ.1 u ≠ 1 := fun h ↦ by
        have := hu.mp h; rw [hηu] at this; exact absurd this (by decide)
      have : μ.1 u = 0 := by omega
      rw [hηu, this]
    · rw [hηu, hu.mpr hηu]

/-- The literal off-diagonal indicator condition $\eta(u) = \mu(v)$ for $u \notin \{v, w\}$. -/
def IsLiteralOffDiagIndicator {V : Type*} (η μ : V → Fin 2) (v w : V) : Prop :=
  η v = 1 ∧ μ w = 1 ∧ η w = 0 ∧ μ v = 0 ∧ ∀ u : V, u ≠ v → u ≠ w → η u = μ v

lemma isLiteralOffDiagIndicator_def {V : Type*} (η μ : V → Fin 2) (v w : V) :
    IsLiteralOffDiagIndicator η μ v w =
      (η v = 1 ∧ μ w = 1 ∧ η w = 0 ∧ μ v = 0 ∧ ∀ u : V, u ≠ v → u ≠ w → η u = μ v) := rfl

@[simp, grind =]
lemma isLiteralOffDiagIndicator_iff {V : Type*} {η μ : V → Fin 2} {v w : V} :
    IsLiteralOffDiagIndicator η μ v w ↔
      η v = 1 ∧ μ w = 1 ∧ η w = 0 ∧ μ v = 0 ∧ ∀ u : V, u ≠ v → u ≠ w → η u = μ v := Iff.rfl

/-- For $k \ge 2$, `IsLiteralOffDiagIndicator` forces $|\eta| = 1$ and admits no transitions. -/
theorem not_exists_isLiteralOffDiagIndicator_of_two_le {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (η : ParticleConfig V k) :
    ¬ ∃ (μ : V → Fin 2) (v w : V), IsLiteralOffDiagIndicator η.1 μ v w := by
  classical
  rintro ⟨μ, v, w, hηv, _, hηw, hμv, hfr⟩
  have hsingleton : (Finset.univ.filter fun u ↦ η.1 u = 1) = {v} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hηv⟩; by_contra huv
    rcases eq_or_ne u w with rfl | huw
    · rw [hηw] at hu; exact absurd hu (by decide)
    · have := hfr u huv huw; rw [hu, hμv] at this; exact absurd this (by decide)
  have hcard : (Finset.univ.filter fun u ↦ η.1 u = 1).card = 1 := by
    rw [hsingleton, Finset.card_singleton]
  omega

/-- GEP transition matrix $Q = (q_{\eta, \mu})$ on `ParticleConfig V k` induced by an environment
matrix family $P : \mathcal{S}_k \to \mathbb{R}^{V \times V}$. -/
noncomputable def gepMatrix {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : ParticleConfig V k → Matrix V V ℝ) :
    Matrix (ParticleConfig V k) (ParticleConfig V k) ℝ := by
  classical
  exact Matrix.of fun η μ ↦
    if η = μ then 1 - ∑ ν ∈ Finset.univ.erase η,
      ∑ v : V, ∑ w : V, if IsSingleParticleJump η.1 ν.1 v w then P η v w else 0
    else ∑ v : V, ∑ w : V, if IsSingleParticleJump η.1 μ.1 v w then P η v w else 0

/-- Off-diagonal entry of `gepMatrix P` as the sum over single-particle jumps from $\eta$ to
$\mu$. -/
lemma gepMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : ParticleConfig V k → Matrix V V ℝ) {η μ : ParticleConfig V k} (h : η ≠ μ) :
    gepMatrix P η μ = by
      classical
      exact ∑ v : V, ∑ w : V, if IsSingleParticleJump η.1 μ.1 v w then P η v w else 0 := by
  classical
  simp [gepMatrix, h]

/-- Diagonal entry of `gepMatrix P` as one minus the sum of off-diagonal entries in row $\eta$. -/
lemma gepMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : ParticleConfig V k → Matrix V V ℝ) (η : ParticleConfig V k) :
    gepMatrix P η η = 1 - ∑ μ ∈ Finset.univ.erase η, gepMatrix P η μ := by
  classical
  simp only [gepMatrix, Matrix.of_apply, ↓reduceIte]; congr 1
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_; simp [(Finset.ne_of_mem_erase hμ).symm]

/-- When $\mu$ is obtained from $\eta$ by a single-particle jump from $v$ to $w$, the transition
entry `gepMatrix P η μ` equals $P_\eta(v, w)$. -/
theorem gepMatrix_apply_of_isSingleParticleJump {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : ParticleConfig V k → Matrix V V ℝ) {η μ : ParticleConfig V k} {v w : V}
    (h : IsSingleParticleJump η.1 μ.1 v w) : gepMatrix P η μ = P η v w := by
  classical
  rw [gepMatrix_apply_of_ne P fun hEq ↦ h.config_ne (congrArg Subtype.val hEq)]
  rw [Finset.sum_eq_single v, Finset.sum_eq_single w]
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · intro w' _ hw'; simp only [ite_eq_right_iff]; exact fun h' ↦ absurd (h.unique h').2.symm hw'
  · simp
  · intro v' _ hv'; refine Finset.sum_eq_zero fun w' _ ↦ ?_
    simp only [ite_eq_right_iff]; exact fun h' ↦ absurd (h.unique h').1.symm hv'
  · simp

/-- Distinct configurations $\eta \ne \mu$ not connected by any single-particle jump have zero
transition weight in `gepMatrix P`. -/
theorem gepMatrix_apply_eq_zero_of_not_exists_jump {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : ParticleConfig V k → Matrix V V ℝ) {η μ : ParticleConfig V k} (hne : η ≠ μ)
    (hno : ¬ ∃ v w : V, IsSingleParticleJump η.1 μ.1 v w) : gepMatrix P η μ = 0 := by
  classical
  rw [gepMatrix_apply_of_ne P hne]
  refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  simp only [ite_eq_right_iff]; exact fun hj ↦ absurd ⟨v, w, hj⟩ hno

/-- Every row of `gepMatrix P` sums to $1$. -/
@[simp]
theorem row_sum_gepMatrix {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : ParticleConfig V k → Matrix V V ℝ) (η : ParticleConfig V k) :
    ∑ μ : ParticleConfig V k, gepMatrix P η μ = 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun μ ↦ gepMatrix P η μ) (Finset.mem_univ η),
    gepMatrix_apply_self]; ring

/-- Replacing an element $v \in s$ by an element $w \notin s$ preserves the cardinality $k$ of a
finite set $s$. -/
lemma card_insert_erase_of_mem_notMem {V : Type*} [DecidableEq V] {s : Finset V} {k : ℕ}
    (hs : s.card = k) {v w : V} (hv : v ∈ s) (hw : w ∉ s) :
    (insert w (s.erase v)).card = k := by
  rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hv, ← hs]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hv⟩)

private lemma exists_jump_config {V : Type*} [Fintype V] {k : ℕ}
    (η : ParticleConfig V k) {v w : V} (hv : η.1 v = 1) (hw : η.1 w = 0) :
    ∃ μ₀ : ParticleConfig V k, IsSingleParticleJump η.1 μ₀.1 v w := by
  classical
  let s := (particleConfigEquiv V k η).1
  have hvs : v ∈ s := (mem_particleConfigEquiv_iff η v).mpr hv
  have hws : w ∉ s := by rw [mem_particleConfigEquiv_iff, hw]; decide
  refine ⟨(particleConfigEquiv V k).symm ⟨insert w (s.erase v),
    card_insert_erase_of_mem_notMem (particleConfigEquiv V k η).2 hvs hws⟩, ?_⟩
  exact (isSingleParticleJump_iff_particleConfigEquiv η _ v w).mpr ⟨hvs, hws, by simp [s]⟩

/-- For any configuration $\eta$, the sum of off-diagonal entries of `gepMatrix P` in row $\eta$
equals the sum of $P_\eta(v, w)$ over occupied $v$ and vacant $w$. -/
theorem sum_offDiag_gepMatrix {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : ParticleConfig V k → Matrix V V ℝ) (η : ParticleConfig V k) :
    ∑ μ ∈ Finset.univ.erase η, gepMatrix P η μ =
      ∑ v ∈ Finset.univ.filter (fun v ↦ η.1 v = 1),
        ∑ w ∈ Finset.univ.filter (fun w ↦ η.1 w = 0), P η v w := by
  classical
  have hlhs : ∑ μ ∈ Finset.univ.erase η, gepMatrix P η μ =
      ∑ v : V, ∑ w : V, ∑ μ ∈ Finset.univ.erase η,
        if IsSingleParticleJump η.1 μ.1 v w then P η v w else 0 := by
    calc ∑ μ ∈ Finset.univ.erase η, gepMatrix P η μ
        = ∑ μ ∈ Finset.univ.erase η, ∑ v : V, ∑ w : V,
            if IsSingleParticleJump η.1 μ.1 v w then P η v w else 0 :=
          Finset.sum_congr rfl fun μ hμ ↦ gepMatrix_apply_of_ne P (Finset.ne_of_mem_erase hμ).symm
      _ = ∑ v : V, ∑ μ ∈ Finset.univ.erase η, ∑ w : V,
            if IsSingleParticleJump η.1 μ.1 v w then P η v w else 0 := Finset.sum_comm
      _ = ∑ v : V, ∑ w : V, ∑ μ ∈ Finset.univ.erase η,
            if IsSingleParticleJump η.1 μ.1 v w then P η v w else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hlhs, Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : η.1 v = 1
  · simp only [hv, ↓reduceIte, Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : η.1 w = 0
    · simp only [hw, ↓reduceIte]
      obtain ⟨μ₀, hj₀⟩ := exists_jump_config η hv hw
      have hμ₀_mem : μ₀ ∈ Finset.univ.erase η :=
        Finset.mem_erase.mpr ⟨fun hEq ↦ hj₀.config_ne (congrArg Subtype.val hEq.symm),
          Finset.mem_univ _⟩
      rw [Finset.sum_eq_single μ₀]
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hj₀ hn]
      · intro μ _ hμne; simp only [ite_eq_right_iff]; intro hj
        apply absurd ((particleConfigEquiv V k).injective ?_) hμne; ext u
        rw [((isSingleParticleJump_iff_particleConfigEquiv η μ v w).mp hj).2.2,
          ((isSingleParticleJump_iff_particleConfigEquiv η μ₀ v w).mp hj₀).2.2]
      · exact fun h ↦ absurd hμ₀_mem h
    · simp only [hw, ↓reduceIte]; refine Finset.sum_eq_zero fun μ _ ↦ ?_
      simp only [ite_eq_right_iff]; exact fun hj ↦ absurd hj.2.2.1 hw
  · simp only [hv, ↓reduceIte]; refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
    simp only [ite_eq_right_iff]; exact fun hj ↦ absurd hj.1 hv

/-- `gepMatrix P` is row-stochastic iff every occupied-to-vacant entry is nonnegative and their
total sum per configuration is at most $1$. -/
theorem isStochasticMatrix_gepMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : ParticleConfig V k → Matrix V V ℝ) :
    IsStochasticMatrix (gepMatrix P) ↔
      (∀ η : ParticleConfig V k, ∀ v w : V, η.1 v = 1 → η.1 w = 0 → 0 ≤ P η v w) ∧
      (∀ η : ParticleConfig V k,
        ∑ v ∈ Finset.univ.filter (fun v ↦ η.1 v = 1),
          ∑ w ∈ Finset.univ.filter (fun w ↦ η.1 w = 0), P η v w ≤ 1) := by
  classical
  refine ⟨fun hS ↦ ⟨fun η v w hv hw ↦ ?_, fun η ↦ ?_⟩, fun ⟨hnn, hsum⟩ ↦ ⟨fun η μ ↦ ?_, ?_⟩⟩
  · obtain ⟨μ₀, hj₀⟩ := exists_jump_config η hv hw
    rw [← gepMatrix_apply_of_isSingleParticleJump P hj₀]; exact hS.nonneg η μ₀
  · have hdiag := hS.nonneg η η; rw [gepMatrix_apply_self, sum_offDiag_gepMatrix] at hdiag; linarith
  · rcases eq_or_ne η μ with rfl | hne
    · rw [gepMatrix_apply_self, sum_offDiag_gepMatrix]; linarith [hsum η]
    · by_cases hex : ∃ v w : V, IsSingleParticleJump η.1 μ.1 v w
      · obtain ⟨v, w, hj⟩ := hex; rw [gepMatrix_apply_of_isSingleParticleJump P hj]
        exact hnn η v w hj.1 hj.2.2.1
      · rw [gepMatrix_apply_eq_zero_of_not_exists_jump P hne hex]
  · exact row_sum_gepMatrix P

/-- If every entry of $P_\eta$ is nonnegative and the total sum of all entries of $P_\eta$ is at
most $1$ for each $\eta$, then `gepMatrix P` is row-stochastic. -/
theorem isStochasticMatrix_gepMatrix_of_sum_le_one {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {P : ParticleConfig V k → Matrix V V ℝ} (hnn : ∀ η v w, 0 ≤ P η v w)
    (hsum : ∀ η, ∑ v : V, ∑ w : V, P η v w ≤ 1) : IsStochasticMatrix (gepMatrix P) := by
  classical
  rw [isStochasticMatrix_gepMatrix_iff]
  refine ⟨fun η v w _ _ ↦ hnn η v w, fun η ↦ (?_ : _ ≤ ∑ v : V, ∑ w : V, P η v w).trans (hsum η)⟩
  refine (Finset.sum_le_univ_sum_of_nonneg fun v ↦
    Finset.sum_nonneg fun w _ ↦ hnn η v w).trans ?_
  exact Finset.sum_le_sum fun v _ ↦ Finset.sum_le_univ_sum_of_nonneg fun w ↦ hnn η v w

/-! ### 2. Looped bipartite environment and six-vertex reference graph -/

/-- Directed edge set $\Sigma'_{k,t} = E_{\mathfrak{v}, \mathfrak{v}^c} \sqcup
\{e_{v, v} \mid v \in \mathfrak{v}\}$ of the looped bipartite graph $B'(\mathfrak{v})$. -/
def loopedBipartiteEdges {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) : Finset (V × V) :=
  L.interedges s sᶜ ∪ s.image fun v ↦ (v, v)

lemma loopedBipartiteEdges_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    loopedBipartiteEdges L s = (L.interedges s sᶜ ∪ s.image fun v ↦ (v, v)) := rfl

@[simp, grind =]
lemma mem_loopedBipartiteEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) (e : V × V) :
    e ∈ loopedBipartiteEdges L s ↔
      (e.1 ∈ s ∧ e.2 ∉ s ∧ L.Adj e.1 e.2) ∨ (e.1 = e.2 ∧ e.1 ∈ s) := by
  rcases e with ⟨v, w⟩
  simp only [loopedBipartiteEdges, Finset.mem_union, L.mk_mem_interedges_iff,
    Finset.mem_compl, Finset.mem_image, Prod.mk.injEq]
  refine or_congr Iff.rfl ⟨?_, fun ⟨rfl, hv⟩ ↦ ⟨v, hv, rfl, rfl⟩⟩
  rintro ⟨u, hu, rfl, rfl⟩; exact ⟨rfl, hu⟩

/-- Cut edges from $s$ to $s^c$ are disjoint from self-loops on $s$. -/
lemma disjoint_interedges_loops {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    Disjoint (L.interedges s sᶜ) (s.image fun v ↦ (v, v)) := by
  rw [Finset.disjoint_left]; rintro ⟨v, w⟩ hcut hloop
  rw [L.mk_mem_interedges_iff, Finset.mem_compl] at hcut
  simp only [Finset.mem_image, Prod.mk.injEq] at hloop
  rcases hloop with ⟨u, _, rfl, rfl⟩; exact hcut.2.1 hcut.1

/-- The looped bipartite edge set of $s$ has cardinality $|E_{s, s^c}| + |s|$. -/
@[simp]
theorem card_loopedBipartiteEdges {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    (loopedBipartiteEdges L s).card = (L.interedges s sᶜ).card + s.card := by
  rw [loopedBipartiteEdges, Finset.card_union_of_disjoint (disjoint_interedges_loops L s),
    Finset.card_image_of_injective s fun _ _ h ↦ (Prod.mk.inj h).1]

/-- Uniform edge-selection kernel on `loopedBipartiteEdges L (particleConfigEquiv V k η).1`. -/
noncomputable def loopedEdgeDist {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (η : ParticleConfig V k) : Matrix V V ℝ :=
  let s := (particleConfigEquiv V k η).1
  Matrix.of fun v w ↦
    if (v, w) ∈ loopedBipartiteEdges L s then 1 / ((loopedBipartiteEdges L s).card : ℝ) else 0

lemma loopedEdgeDist_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (η : ParticleConfig V k) :
    loopedEdgeDist L η = Matrix.of fun v w ↦
      if (v, w) ∈ loopedBipartiteEdges L (particleConfigEquiv V k η).1 then
        1 / ((loopedBipartiteEdges L (particleConfigEquiv V k η).1).card : ℝ) else 0 := rfl

@[simp, grind =]
lemma loopedEdgeDist_apply {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (η : ParticleConfig V k) (v w : V) :
    loopedEdgeDist L η v w =
      if (v, w) ∈ loopedBipartiteEdges L (particleConfigEquiv V k η).1 then
        1 / ((loopedBipartiteEdges L (particleConfigEquiv V k η).1).card : ℝ) else 0 := rfl

/-- Every entry of the uniform looped-bipartite edge kernel `loopedEdgeDist L η` is
nonnegative. -/
lemma loopedEdgeDist_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (η : ParticleConfig V k) (v w : V) :
    0 ≤ loopedEdgeDist L η v w := by rw [loopedEdgeDist_apply]; split_ifs <;> positivity

/-- For $1 \le k$, the entries of `loopedEdgeDist L η` sum to $1$ over $V \times V$. -/
theorem sum_loopedEdgeDist_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) (η : ParticleConfig V k) :
    ∑ v : V, ∑ w : V, loopedEdgeDist L η v w = 1 := by
  set s := (particleConfigEquiv V k η).1
  have hpos : (0 : ℝ) < (loopedBipartiteEdges L s).card := by
    rw [card_loopedBipartiteEdges, (particleConfigEquiv V k η).2]
    exact_mod_cast (by omega : 0 < (L.interedges s sᶜ).card + k)
  rw [← Finset.sum_product' (f := fun v w ↦ loopedEdgeDist L η v w)]
  simp only [loopedEdgeDist_apply, Finset.sum_ite_mem, Finset.univ_product_univ, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel hpos.ne'

/-- Transition matrix of the $k$-particle GEP driven by uniform draws on $B'(\mathfrak{v}_\eta)$. -/
noncomputable def gepLoopedMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    Matrix (ParticleConfig V k) (ParticleConfig V k) ℝ := gepMatrix (loopedEdgeDist L (k := k))

lemma gepLoopedMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    gepLoopedMatrix L k = gepMatrix (loopedEdgeDist L (k := k)) := rfl

/-- For $1 \le k$, the looped-bipartite GEP transition matrix `gepLoopedMatrix L k` is
row-stochastic. -/
theorem isStochasticMatrix_gepLoopedMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) :
    IsStochasticMatrix (gepLoopedMatrix L k) :=
  isStochasticMatrix_gepMatrix_of_sum_le_one (loopedEdgeDist_nonneg L)
    fun η ↦ (sum_loopedEdgeDist_eq_one L hk η).le

/-- Symmetrized adjacency predicate of `figOneGraph`. -/
@[reducible]
def figOneAdjBool (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 3 || v == 4)) || (u == 1 && (v == 0 || v == 2 || v == 3)) ||
  (u == 2 && (v == 1 || v == 4 || v == 5)) || (u == 3 && (v == 0 || v == 1 || v == 5)) ||
  (u == 4 && (v == 0 || v == 2 || v == 5)) || (u == 5 && (v == 2 || v == 3 || v == 4))

/-- The $3$-regular $6$-vertex reference graph ($a_1, a_2, a_3, b_1, b_2, b_3 \leftrightarrow
0, 1, 2, 3, 4, 5$). -/
def figOneGraph : SimpleGraph (Fin 6) where
  Adj u v := figOneAdjBool u v = true
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Decidable adjacency relation on `figOneGraph`. -/
@[instance_reducible]
instance instDecidableRelFigOneGraphAdj : DecidableRel figOneGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (figOneAdjBool u v = true))

lemma figOneGraph_adj_iff (u v : Fin 6) :
    figOneGraph.Adj u v ↔ figOneAdjBool u v = true := Iff.rfl

private lemma card_neighborFinset_figOneGraph (v : Fin 6) :
    (Finset.univ.filter fun w ↦ figOneGraph.Adj v w).card = 3 := by
  have hmem : ∀ a b c : Fin 6, (∀ w, figOneGraph.Adj v w ↔ w = a ∨ w = b ∨ w = c) →
      (Finset.univ.filter fun w ↦ figOneGraph.Adj v w).card = ({a, b, c} : Finset (Fin 6)).card :=
    fun a b c h ↦ congrArg Finset.card (by ext w; simp [h w])
  fin_cases v
  · rw [hmem 1 3 4 (fun w ↦ by fin_cases w <;> decide)]; decide
  · rw [hmem 0 2 3 (fun w ↦ by fin_cases w <;> decide)]; decide
  · rw [hmem 1 4 5 (fun w ↦ by fin_cases w <;> decide)]; decide
  · rw [hmem 0 1 5 (fun w ↦ by fin_cases w <;> decide)]; decide
  · rw [hmem 0 2 5 (fun w ↦ by fin_cases w <;> decide)]; decide
  · rw [hmem 2 3 4 (fun w ↦ by fin_cases w <;> decide)]; decide

/-- The $6$-vertex reference graph `figOneGraph` is $3$-regular. -/
theorem isRegularOfDegree_figOneGraph : figOneGraph.IsRegularOfDegree 3 := fun v ↦ by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact card_neighborFinset_figOneGraph v

/-- The $6$-vertex reference graph `figOneGraph` is connected. -/
theorem connected_figOneGraph : figOneGraph.Connected := by
  refine figOneGraph.connected_iff_exists_forall_reachable.mpr ⟨0, fun v ↦ ?_⟩
  have h01 : figOneGraph.Adj 0 1 := by decide
  have h12 : figOneGraph.Adj 1 2 := by decide
  have h03 : figOneGraph.Adj 0 3 := by decide
  have h04 : figOneGraph.Adj 0 4 := by decide
  have h35 : figOneGraph.Adj 3 5 := by decide
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h03.reachable
  · exact h04.reachable
  · exact h03.reachable.trans h35.reachable

/-- The complement of `figOneGraph` is connected. -/
theorem connected_compl_figOneGraph : figOneGraphᶜ.Connected := by
  refine figOneGraphᶜ.connected_iff_exists_forall_reachable.mpr ⟨0, fun v ↦ ?_⟩
  have h02 : figOneGraphᶜ.Adj 0 2 := by decide
  have h23 : figOneGraphᶜ.Adj 2 3 := by decide
  have h05 : figOneGraphᶜ.Adj 0 5 := by decide
  have h51 : figOneGraphᶜ.Adj 5 1 := by decide
  have h14 : figOneGraphᶜ.Adj 1 4 := by decide
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h05.reachable.trans h51.reachable
  · exact h02.reachable
  · exact h02.reachable.trans h23.reachable
  · exact (h05.reachable.trans h51.reachable).trans h14.reachable
  · exact h05.reachable

/-- The reference $3$-particle configuration $\{0, 1, 2\} = \{a_1, a_2, a_3\}$ on `Fin 6`. -/
def figOneConfig : Finset (Fin 6) := {0, 1, 2}

lemma figOneConfig_def : figOneConfig = ({0, 1, 2} : Finset (Fin 6)) := rfl

@[simp] lemma card_figOneConfig : figOneConfig.card = 3 := by decide

private lemma interedges_figOneConfig_eq :
    figOneGraph.interedges figOneConfig figOneConfigᶜ =
      {(0, 3), (0, 4), (1, 3), (2, 4), (2, 5)} := by
  ext ⟨v, w⟩; rw [figOneGraph.mk_mem_interedges_iff, Finset.mem_compl]
  simp only [figOneConfig, figOneGraph_adj_iff]; fin_cases v <;> fin_cases w <;> decide

/-- There are $5$ cut edges between `figOneConfig` and its complement in `figOneGraph`. -/
theorem card_interedges_figOneConfig :
    (figOneGraph.interedges figOneConfig figOneConfigᶜ).card = 5 := by
  rw [interedges_figOneConfig_eq]; decide

/-- The looped bipartite edge set of `figOneConfig` in `figOneGraph` has $8$ directed edges. -/
theorem card_loopedBipartiteEdges_figOneConfig :
    (loopedBipartiteEdges figOneGraph figOneConfig).card = 8 := by
  rw [card_loopedBipartiteEdges, card_interedges_figOneConfig, card_figOneConfig]

/-- On `figOneConfig`, no configuration pair and vertex pair satisfy
`IsLiteralOffDiagIndicator`. -/
theorem not_exists_isLiteralOffDiagIndicator_figOneConfig :
    let η : ParticleConfig (Fin 6) 3 :=
      (particleConfigEquiv (Fin 6) 3).symm ⟨figOneConfig, card_figOneConfig⟩
    ¬ ∃ (μ : Fin 6 → Fin 2) (v w : Fin 6), IsLiteralOffDiagIndicator η.1 μ v w :=
  not_exists_isLiteralOffDiagIndicator_of_two_le (by decide) _

/-- Taking $P^{(\eta)}$ to be the per-vertex simple random walk matrix $(1/3)\mathbf{1}_E$ on
`figOneGraph` gives $q_{\eta,\eta} = -2/3 < 0$, confirming the need for joint edge weights. -/
theorem exists_rowStochastic_not_isStochasticMatrix_gepMatrix_figOne :
    let P : ParticleConfig (Fin 6) 3 → Matrix (Fin 6) (Fin 6) ℝ :=
      fun _ ↦ Matrix.of fun v w ↦ if figOneGraph.Adj v w then (1 / 3 : ℝ) else 0
    let η₀ : ParticleConfig (Fin 6) 3 :=
      (particleConfigEquiv (Fin 6) 3).symm ⟨figOneConfig, card_figOneConfig⟩
    (∀ η, IsStochasticMatrix (P η)) ∧
      gepMatrix P η₀ η₀ = -(2 / 3 : ℝ) ∧ ¬ IsStochasticMatrix (gepMatrix P) := by
  intro P η₀
  have hStoch : ∀ η, IsStochasticMatrix (P η) := fun _ ↦ by
    refine ⟨fun v w ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    simp only [P, Matrix.of_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_neighborFinset_figOneGraph v]; norm_num
  have hdiag : gepMatrix P η₀ η₀ = -(2 / 3 : ℝ) := by
    rw [gepMatrix_apply_self, sum_offDiag_gepMatrix]
    have hocc : (Finset.univ.filter fun v ↦ η₀.1 v = 1) = figOneConfig := by ext v; simp [η₀]
    have hvac : (Finset.univ.filter fun w ↦ η₀.1 w = 0) = figOneConfigᶜ := by ext w; simp [η₀]
    rw [hocc, hvac]
    have hsum : (∑ v ∈ figOneConfig, ∑ w ∈ figOneConfigᶜ, P η₀ v w) =
        ((figOneGraph.interedges figOneConfig figOneConfigᶜ).card : ℝ) * (1 / 3 : ℝ) := by
      rw [← Finset.sum_product' (f := fun v w ↦ P η₀ v w)]
      simp only [P, Matrix.of_apply, SimpleGraph.interedges, Rel.interedges, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, card_interedges_figOneConfig]; norm_num
  refine ⟨hStoch, hdiag, fun hG ↦ ?_⟩; linarith [hG.nonneg η₀ η₀]

/-! ### 3. Associated token Markov chain, equivariance, and stationary ergodicity -/

/-- Transition matrix $P_k^{\mathrm{MC}}$ on $\{s \subseteq V \mid |s| = k\}$ induced by uniform
draws from `loopedBipartiteEdges L s` and updates $s \mapsto (s \setminus \{v\}) \cup \{w\}$. -/
noncomputable def tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    Matrix {s : Finset V // s.card = k} {s : Finset V // s.card = k} ℝ :=
  Matrix.of fun s t ↦
    (((loopedBipartiteEdges L s.1).filter fun e ↦ insert e.2 (s.1.erase e.1) = t.1).card : ℝ) /
      ((loopedBipartiteEdges L s.1).card : ℝ)

lemma tokenChainMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    tokenChainMatrix L k = Matrix.of fun s t ↦
      (((loopedBipartiteEdges L s.1).filter fun e ↦ insert e.2 (s.1.erase e.1) = t.1).card : ℝ) /
        ((loopedBipartiteEdges L s.1).card : ℝ) := rfl

lemma tokenChainMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) (s t : {s : Finset V // s.card = k}) :
    tokenChainMatrix L k s t =
      (((loopedBipartiteEdges L s.1).filter fun e ↦ insert e.2 (s.1.erase e.1) = t.1).card : ℝ) /
        ((loopedBipartiteEdges L s.1).card : ℝ) := rfl

private lemma not_both_diff_of_symmDiff_pair {V : Type*} [DecidableEq V] {A B : Finset V}
    {x y : V} (hcard : A.card = B.card) (hsd : symmDiff A B = {x, y})
    (hxA : x ∈ A) (hxB : x ∉ B) (hyA : y ∈ A) (hyB : y ∉ B) : False := by
  have hsub : B ⊆ A := fun u hu ↦ by
    by_contra huA
    have hu_sd := Finset.mem_symmDiff.mpr (Or.inr ⟨hu, huA⟩)
    rw [hsd, Finset.mem_insert, Finset.mem_singleton] at hu_sd
    rcases hu_sd with rfl | rfl <;> contradiction
  exact hxB ((Finset.eq_of_subset_of_card_le hsub hcard.le) ▸ hxA)

/-- Two $k$-subsets have symmetric difference $\{x, y\}$ along an edge of $L$ if and only if the
second is obtained from the first by swapping along a cut edge of $L$. -/
lemma exists_adj_symmDiff_iff_exists_cut_swap {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (s t : {s : Finset V // s.card = k}) :
    (∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}) ↔
      ∃ v w : V, (v, w) ∈ L.interedges s.1 s.1ᶜ ∧ insert w (s.1.erase v) = t.1 := by
  refine ⟨fun ⟨x, y, hxy, hsd⟩ ↦ ?_, fun ⟨v, w, hvw, hins⟩ ↦ ?_⟩
  · have hx_sd : x ∈ symmDiff s.1 t.1 := by rw [hsd]; simp
    have hy_sd : y ∈ symmDiff s.1 t.1 := by rw [hsd]; simp
    rw [Finset.mem_symmDiff] at hx_sd hy_sd
    have hswap : ∀ a b : V, symmDiff s.1 t.1 = {a, b} → a ∈ s.1 → a ∉ t.1 →
        b ∈ t.1 → b ∉ s.1 → insert b (s.1.erase a) = t.1 := fun a b hsd' _ hat hbt _ ↦ by
      ext u; simp only [Finset.mem_insert, Finset.mem_erase]
      rcases eq_or_ne u b with rfl | hub
      · simp [hbt]
      · rcases eq_or_ne u a with rfl | hua
        · simp [hat, hub]
        · simp only [hub, false_or, hua, ne_eq, not_false_eq_true, true_and]
          refine ⟨fun hus ↦ ?_, fun hut ↦ ?_⟩ <;> by_contra h'
          · have hu_sd := Finset.mem_symmDiff.mpr (Or.inl ⟨hus, h'⟩)
            rw [hsd', Finset.mem_insert, Finset.mem_singleton] at hu_sd
            rcases hu_sd with rfl | rfl <;> contradiction
          · have hu_sd := Finset.mem_symmDiff.mpr (Or.inr ⟨hut, h'⟩)
            rw [hsd', Finset.mem_insert, Finset.mem_singleton] at hu_sd
            rcases hu_sd with rfl | rfl <;> contradiction
    rcases hx_sd with ⟨hxs, hxt⟩ | ⟨hxt, hxs⟩ <;> rcases hy_sd with ⟨hys, hyt⟩ | ⟨hyt, hys⟩
    · exact (not_both_diff_of_symmDiff_pair (by rw [s.2, t.2]) hsd hxs hxt hys hyt).elim
    · exact ⟨x, y, (L.mk_mem_interedges_iff).mpr ⟨hxs, Finset.mem_compl.mpr hys, hxy⟩,
        hswap x y hsd hxs hxt hyt hys⟩
    · exact ⟨y, x, (L.mk_mem_interedges_iff).mpr ⟨hys, Finset.mem_compl.mpr hxs, hxy.symm⟩,
        hswap y x (by rw [hsd, Finset.pair_comm]) hys hyt hxt hxs⟩
    · exact (not_both_diff_of_symmDiff_pair (by rw [s.2, t.2])
        (by rw [symmDiff_comm, hsd]) hxt hxs hyt hys).elim
  · rw [L.mk_mem_interedges_iff, Finset.mem_compl] at hvw
    rcases hvw with ⟨hvs, hws, hadj⟩; refine ⟨v, w, hadj, ?_⟩; rw [← hins]; ext u
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    rcases eq_or_ne u v with rfl | huv
    · simp [hvs, hadj.ne]
    · rcases eq_or_ne u w with rfl | huw
      · simp [hws]
      · simp [huv, huw]

/-- Within a directed edge set whose off-diagonal pairs leave $s$, a cut swap from $s$ to $t$ is
realized by the unique directed edge $(v, w)$. -/
lemma filter_swap_eq_singleton_of_cut {V : Type*} [DecidableEq V] {k : ℕ}
    {s t : {s : Finset V // s.card = k}} {S : Finset (V × V)}
    (hS : ∀ e ∈ S, e.1 ∈ s.1 ∧ (e.2 ∈ s.1 → e.1 = e.2)) {v w : V} (hvw_mem : (v, w) ∈ S)
    (hvs : v ∈ s.1) (hws : w ∉ s.1) (hins : insert w (s.1.erase v) = t.1) :
    (S.filter fun e ↦ insert e.2 (s.1.erase e.1) = t.1) = {(v, w)} := by
  have hne : s.1 ≠ t.1 := fun hEq ↦ hws (hEq ▸ hins ▸ Finset.mem_insert_self w (s.1.erase v))
  ext ⟨v', w'⟩; simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨he, heq'⟩ ↦ ?_, fun ⟨rfl, rfl⟩ ↦ ⟨hvw_mem, hins⟩⟩
  have ⟨hv's, hdiag⟩ := hS (v', w') he; dsimp only at hv's hdiag
  have hw's : w' ∉ s.1 := fun hw'_in ↦ by
    have hveq : v' = w' := hdiag hw'_in; rw [hveq] at heq' hv's
    exact hne ((Finset.insert_erase hv's).symm.trans heq')
  refine ⟨?_, ?_⟩
  · have hv'_not_t : v' ∉ t.1 := by
      rw [← heq', Finset.mem_insert, Finset.mem_erase]
      rintro (rfl | ⟨hne', _⟩)
      · exact hw's hv's
      · exact hne' rfl
    rw [← hins, Finset.mem_insert, Finset.mem_erase] at hv'_not_t
    by_contra hne_v; exact hv'_not_t (Or.inr ⟨hne_v, hv's⟩)
  · have hw'_t : w' ∈ t.1 := heq' ▸ Finset.mem_insert_self w' (s.1.erase v')
    rw [← hins, Finset.mem_insert, Finset.mem_erase] at hw'_t
    rcases hw'_t with rfl | ⟨_, hw's_in⟩
    · rfl
    · exact (hw's hw's_in).elim

/-- Every entry of `tokenChainMatrix L k` is nonnegative. -/
theorem tokenChainMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) (s t : {s : Finset V // s.card = k}) :
    0 ≤ tokenChainMatrix L k s t := by rw [tokenChainMatrix_apply]; positivity

/-- For $1 \le k$, the self-transition probability of `tokenChainMatrix L k` at $s$ equals
$k / (|E_{s, s^c}| + k)$. -/
theorem tokenChainMatrix_self {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k)
    (s : {s : Finset V // s.card = k}) :
    tokenChainMatrix L k s s = (k : ℝ) / (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) := by
  have hpos : (0 : ℝ) < ((L.interedges s.1 s.1ᶜ).card : ℝ) + k := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  rw [tokenChainMatrix_apply, card_loopedBipartiteEdges, s.2, Nat.cast_add,
    div_left_inj₀ hpos.ne', Nat.cast_inj]
  have hfilter : ((loopedBipartiteEdges L s.1).filter fun e ↦ insert e.2 (s.1.erase e.1) = s.1) =
      s.1.image (fun v ↦ (v, v)) := by
    ext ⟨v, w⟩; simp only [Finset.mem_filter, mem_loopedBipartiteEdges_iff, Finset.mem_image,
      Prod.mk.injEq]
    refine ⟨?_, by rintro ⟨u, hu, rfl, rfl⟩; exact ⟨Or.inr ⟨rfl, hu⟩, Finset.insert_erase hu⟩⟩
    rintro ⟨⟨_, hws, _⟩ | ⟨rfl, hvs⟩, heq⟩
    · exact (hws (heq ▸ Finset.mem_insert_self w (s.1.erase v))).elim
    · exact ⟨v, hvs, rfl, rfl⟩
  rw [hfilter, Finset.card_image_of_injective s.1 fun _ _ h ↦ (Prod.mk.inj h).1, s.2]

/-- When $s$ and $t$ differ by a single swap along an edge of $L$, the transition entry
`tokenChainMatrix L k s t` equals $1 / (|E_{s, s^c}| + k)$. -/
theorem tokenChainMatrix_of_adj_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} {s t : {s : Finset V // s.card = k}}
    (h : ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}) :
    tokenChainMatrix L k s t = 1 / (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) := by
  rw [tokenChainMatrix_apply, card_loopedBipartiteEdges, s.2, Nat.cast_add]
  obtain ⟨v, w, hvw, hins⟩ := (exists_adj_symmDiff_iff_exists_cut_swap L s t).mp h
  have hvw_mem := (L.mk_mem_interedges_iff).mp hvw
  have hfilter := filter_swap_eq_singleton_of_cut (S := loopedBipartiteEdges L s.1)
    (fun e he ↦ by
      rcases (mem_loopedBipartiteEdges_iff L s.1 e).mp he with ⟨h1, h2, _⟩ | ⟨h1, h2⟩
      · exact ⟨h1, fun hw ↦ (h2 hw).elim⟩
      · exact ⟨h2, fun _ ↦ h1⟩)
    (Finset.mem_union_left _ hvw) hvw_mem.1 (Finset.mem_compl.mp hvw_mem.2.1) hins
  rw [hfilter, Finset.card_singleton, Nat.cast_one]

/-- Distinct $k$-subsets $s \ne t$ not related by a single edge swap along $L$ have transition
probability zero in `tokenChainMatrix L k`. -/
theorem tokenChainMatrix_of_not_adj_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} {s t : {s : Finset V // s.card = k}}
    (hne : s ≠ t) (hno : ¬ ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}) :
    tokenChainMatrix L k s t = 0 := by
  rw [tokenChainMatrix_apply]
  have hempty : ((loopedBipartiteEdges L s.1).filter fun e ↦ insert e.2 (s.1.erase e.1) = t.1) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro ⟨v, w⟩ hmem heq
    rcases (mem_loopedBipartiteEdges_iff L s.1 (v, w)).mp hmem with ⟨hvs, hws, hadj⟩ | ⟨hvw, hvs⟩
    · exact hno ((exists_adj_symmDiff_iff_exists_cut_swap L s t).mpr ⟨v, w,
        (L.mk_mem_interedges_iff).mpr ⟨hvs, Finset.mem_compl.mpr hws, hadj⟩, heq⟩)
    · dsimp only at hvw hvs; subst hvw; rw [Finset.insert_erase hvs] at heq
      exact hne (Subtype.ext heq)
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Explicit three-branch formula for `tokenChainMatrix L k s t` when $1 \le k$: self-loop weight
$k / (|E_{s, s^c}| + k)$, adjacent single-swap weight $1 / (|E_{s, s^c}| + k)$, and $0$
otherwise. -/
theorem tokenChainMatrix_eq_piecewise {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k)
    (s t : {s : Finset V // s.card = k}) :
    tokenChainMatrix L k s t = by
      classical
      exact if s = t then (k : ℝ) / (((L.interedges s.1 s.1ᶜ).card : ℝ) + k)
      else if ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y} then
        1 / (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) else 0 := by
  classical
  rcases eq_or_ne s t with rfl | hne
  · simp [tokenChainMatrix_self L hk s]
  · simp only [hne, ↓reduceIte]; by_cases hadj : ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}
    · simp [hadj, tokenChainMatrix_of_adj_symmDiff L hadj]
    · simp [hadj, tokenChainMatrix_of_not_adj_of_ne L hne hadj]

/-- For $1 \le k$, every diagonal entry of `tokenChainMatrix L k` is strictly positive. -/
theorem tokenChainMatrix_self_pos {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k)
    (s : {s : Finset V // s.card = k}) : 0 < tokenChainMatrix L k s s := by
  rw [tokenChainMatrix_self L hk s]; have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  positivity

/-- Exact isomorphism between `gepLoopedMatrix L k` and `tokenChainMatrix L k` for $1 \le k$. -/
theorem reindex_gepLoopedMatrix_eq_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) :
    Matrix.reindex (particleConfigEquiv V k) (particleConfigEquiv V k) (gepLoopedMatrix L k) =
      tokenChainMatrix L k := by
  ext s t; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  set η := (particleConfigEquiv V k).symm s; set μ := (particleConfigEquiv V k).symm t
  have hs : (particleConfigEquiv V k η).1 = s.1 := by simp [η]
  have ht : (particleConfigEquiv V k μ).1 = t.1 := by simp [μ]
  rcases eq_or_ne s t with rfl | hne
  · have hημ : η = μ := rfl
    rw [hημ, gepLoopedMatrix_def, gepMatrix_apply_self, sum_offDiag_gepMatrix,
      tokenChainMatrix_self L hk s]
    have hocc : (Finset.univ.filter fun v ↦ μ.1 v = 1) = s.1 := by ext v; simp [μ]
    have hvac : (Finset.univ.filter fun w ↦ μ.1 w = 0) = s.1ᶜ := by ext w; simp [μ]
    rw [hocc, hvac]
    have hsum : (∑ v ∈ s.1, ∑ w ∈ s.1ᶜ, loopedEdgeDist L μ v w) =
        ((L.interedges s.1 s.1ᶜ).card : ℝ) / (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) := by
      rw [← Finset.sum_product' (f := fun v w ↦ loopedEdgeDist L μ v w)]
      have hsub : (s.1 ×ˢ s.1ᶜ).filter (fun e ↦ e ∈ loopedBipartiteEdges L s.1) =
          L.interedges s.1 s.1ᶜ := by
        ext ⟨v, w⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
          mem_loopedBipartiteEdges_iff, L.mk_mem_interedges_iff]
        refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, Or.inl ⟨h1, h2, h3⟩⟩⟩
        rintro ⟨⟨h1, h2⟩, ⟨_, _, h3⟩ | ⟨rfl, _⟩⟩ <;> [exact ⟨h1, h2, h3⟩; exact (h2 h1).elim]
      simp only [loopedEdgeDist_apply, ht, card_loopedBipartiteEdges, s.2, Nat.cast_add]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub, Finset.sum_const, nsmul_eq_mul,
        mul_one_div]
    rw [hsum]; have hden : (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) ≠ 0 := by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity
    field_simp [hden]; ring
  · have hημ : η ≠ μ := fun h ↦ hne (by simpa [η, μ] using congrArg (particleConfigEquiv V k) h)
    by_cases hadj : ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}
    · obtain ⟨v, w, hvw, hins⟩ := (exists_adj_symmDiff_iff_exists_cut_swap L s t).mp hadj
      have hvw_mem := (L.mk_mem_interedges_iff).mp hvw
      have hj : IsSingleParticleJump η.1 μ.1 v w := by
        rw [isSingleParticleJump_iff_particleConfigEquiv, hs, ht]
        exact ⟨hvw_mem.1, Finset.mem_compl.mp hvw_mem.2.1, hins.symm⟩
      have hmem : (v, w) ∈ loopedBipartiteEdges L s.1 := Finset.mem_union_left _ hvw
      rw [gepLoopedMatrix_def, gepMatrix_apply_of_isSingleParticleJump _ hj,
        tokenChainMatrix_of_adj_symmDiff L hadj, loopedEdgeDist_apply, hs,
        card_loopedBipartiteEdges, s.2, Nat.cast_add, ite_eq_left_iff.mpr fun hno ↦ absurd hmem hno]
    · rw [tokenChainMatrix_of_not_adj_of_ne L hne hadj, gepLoopedMatrix_def]
      by_cases hex : ∃ v w : V, IsSingleParticleJump η.1 μ.1 v w
      · obtain ⟨v, w, hj⟩ := hex
        rw [gepMatrix_apply_of_isSingleParticleJump _ hj, loopedEdgeDist_apply, hs]
        rw [isSingleParticleJump_iff_particleConfigEquiv, hs, ht] at hj
        have hnot_mem : (v, w) ∉ loopedBipartiteEdges L s.1 := by
          rw [mem_loopedBipartiteEdges_iff]; rintro (⟨_, _, hl⟩ | ⟨hvw_eq, _⟩)
          · exact hadj ((exists_adj_symmDiff_iff_exists_cut_swap L s t).mpr ⟨v, w,
              (L.mk_mem_interedges_iff).mpr ⟨hj.1, Finset.mem_compl.mpr hj.2.1, hl⟩, hj.2.2.symm⟩)
          · dsimp only at hvw_eq; subst hvw_eq; exact hj.2.1 hj.1
        rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot_mem]
      · exact gepMatrix_apply_eq_zero_of_not_exists_jump _ hημ hex

/-- For $1 \le k$, `tokenChainMatrix L k` is row-stochastic. -/
theorem isStochasticMatrix_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) :
    IsStochasticMatrix (tokenChainMatrix L k) := by
  rw [← reindex_gepLoopedMatrix_eq_tokenChainMatrix L hk]
  have hS := isStochasticMatrix_gepLoopedMatrix L hk
  refine ⟨fun s t ↦ hS.nonneg _ _, fun s ↦ ?_⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (particleConfigEquiv V k).symm
    (fun η ↦ gepLoopedMatrix L k ((particleConfigEquiv V k).symm s) η)).trans (hS.row_sum _)

/-- For $1 \le k$ and all $t \in \mathbb{N}$, reindexing `(gepLoopedMatrix L k) ^ t` along
`particleConfigEquiv V k` yields `(tokenChainMatrix L k) ^ t`. -/
theorem reindex_gepLoopedMatrix_pow_eq_tokenChainMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    Matrix.reindex (particleConfigEquiv V k) (particleConfigEquiv V k)
        ((gepLoopedMatrix L k) ^ t) = (tokenChainMatrix L k) ^ t := by
  rw [← reindex_gepLoopedMatrix_eq_tokenChainMatrix L hk]
  exact (Matrix.reindexAlgEquiv ℝ ℝ (particleConfigEquiv V k)).map_pow (gepLoopedMatrix L k) t

/-- For $1 \le k$, evolving any initial vector $\nu_0$ for $t$ steps under `gepLoopedMatrix L k`
agrees via `particleConfigEquiv V k` with evolving $\nu_0 \circ \mathrm{equiv}^{-1}$ under
`tokenChainMatrix L k`. -/
theorem vecMul_gepLoopedMatrix_pow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k)
    (ν₀ : ParticleConfig V k → ℝ) (t : ℕ) (s : {s : Finset V // s.card = k}) :
    (ν₀ ᵥ* (gepLoopedMatrix L k) ^ t) ((particleConfigEquiv V k).symm s) =
      ((ν₀ ∘ (particleConfigEquiv V k).symm) ᵥ* (tokenChainMatrix L k) ^ t) s := by
  rw [← reindex_gepLoopedMatrix_pow_eq_tokenChainMatrix_pow L hk t]
  simp only [Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact (Equiv.sum_comp (particleConfigEquiv V k).symm
    fun η ↦ ν₀ η * ((gepLoopedMatrix L k) ^ t) η ((particleConfigEquiv V k).symm s)).symm

/-- Stationary distribution $\pi_k^{\mathrm{MC}}(\mathfrak{v}) =
\frac{\mathrm{deg}_k(\mathfrak{v}) + k}{\sum_{\mathfrak{w} \in \mathfrak{V}_k}
(\mathrm{deg}_k(\mathfrak{w}) + k)}$ of `tokenChainMatrix L k`. -/
noncomputable def tokenStationaryDist {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) (s : {s : Finset V // s.card = k}) : ℝ :=
  (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) /
    ∑ t : {s : Finset V // s.card = k}, (((L.interedges t.1 t.1ᶜ).card : ℝ) + k)

lemma tokenStationaryDist_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    tokenStationaryDist L k = fun s ↦ (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) /
      ∑ t : {s : Finset V // s.card = k}, (((L.interedges t.1 t.1ᶜ).card : ℝ) + k) := rfl

lemma tokenStationaryDist_apply {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) (s : {s : Finset V // s.card = k}) :
    tokenStationaryDist L k s = (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) /
      ∑ t : {s : Finset V // s.card = k}, (((L.interedges t.1 t.1ᶜ).card : ℝ) + k) := rfl

/-- The type of $k$-element subsets of a finite type $V$ has cardinality $\binom{|V|}{k}$. -/
lemma card_kSubsets (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card {s : Finset V // s.card = k} = (Fintype.card V).choose k := by
  classical
  have heq : {s : Finset V // s.card = k} ≃ (Finset.univ : Finset V).powersetCard k :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Decomposition of the normalizing denominator of `tokenStationaryDist L k` into the total cut
size over all $k$-subsets plus $k \binom{|V|}{k}$. -/
theorem sum_denom_tokenStationaryDist {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    (∑ t : {s : Finset V // s.card = k}, (((L.interedges t.1 t.1ᶜ).card : ℝ) + k)) =
      (∑ t : {s : Finset V // s.card = k}, ((L.interedges t.1 t.1ᶜ).card : ℝ)) +
        k * ((Fintype.card V).choose k : ℝ) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_kSubsets, nsmul_eq_mul,
    mul_comm]

/-- For $1 \le k \le |V|$, the normalizing denominator of `tokenStationaryDist L k` is strictly
positive. -/
theorem denom_tokenStationaryDist_pos {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    0 < ∑ t : {s : Finset V // s.card = k}, (((L.interedges t.1 t.1ᶜ).card : ℝ) + k) := by
  rw [sum_denom_tokenStationaryDist]
  have hsum_nn : 0 ≤ ∑ t : {s : Finset V // s.card = k}, ((L.interedges t.1 t.1ᶜ).card : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  linarith [mul_pos hk_pos
    (by exact_mod_cast Nat.choose_pos hkn : (0 : ℝ) < (Fintype.card V).choose k)]

/-- For $1 \le k \le |V|$, `tokenStationaryDist L k` assigns strictly positive weight to every
$k$-subset. -/
theorem tokenStationaryDist_pos {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s : {s : Finset V // s.card = k}) : 0 < tokenStationaryDist L k s := by
  rw [tokenStationaryDist_apply]; have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  exact div_pos (by positivity) (denom_tokenStationaryDist_pos L hk hkn)

/-- For $1 \le k \le |V|$, `tokenStationaryDist L k` is a probability distribution on
$k$-subsets. -/
theorem isProbDist_tokenStationaryDist {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    IsProbDist (tokenStationaryDist L k) := by
  refine ⟨fun s ↦ (tokenStationaryDist_pos L hk hkn s).le, ?_⟩
  simp only [tokenStationaryDist_apply, ← Finset.sum_div]
  exact div_self (denom_tokenStationaryDist_pos L hk hkn).ne'

/-- For $1 \le k$ and $k$-subsets $s, t$ differing by an edge swap along $L$, the edge flow
$\pi_k^{\mathrm{MC}}(s) P_k^{\mathrm{MC}}(s, t)$ equals the reciprocal of the normalizing sum. -/
theorem tokenStationaryDist_mul_tokenChainMatrix_of_adj_symmDiff
    {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hk : 1 ≤ k) {s t : {s : Finset V // s.card = k}}
    (h : ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}) :
    tokenStationaryDist L k s * tokenChainMatrix L k s t =
      1 / ∑ u : {s : Finset V // s.card = k}, (((L.interedges u.1 u.1ᶜ).card : ℝ) + k) := by
  rw [tokenStationaryDist_apply, tokenChainMatrix_of_adj_symmDiff L h]
  have hpos : (((L.interedges s.1 s.1ᶜ).card : ℝ) + k) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  field_simp [hpos]

/-- `tokenStationaryDist L k` satisfies detailed balance with respect to
`tokenChainMatrix L k`. -/
theorem isReversibleMeasure_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    IsReversibleMeasure (tokenChainMatrix L k) (tokenStationaryDist L k) := by
  intro s t; rcases eq_or_ne s t with rfl | hne
  · rfl
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso; apply hne; ext u; rw [Finset.card_eq_zero.mp s.2, Finset.card_eq_zero.mp t.2]
    · have hsymm : (∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}) ↔
          (∃ x y : V, L.Adj x y ∧ symmDiff t.1 s.1 = {x, y}) := by simp_rw [symmDiff_comm s.1 t.1]
      by_cases hadj : ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}
      · rw [tokenStationaryDist_mul_tokenChainMatrix_of_adj_symmDiff L hk hadj,
          tokenStationaryDist_mul_tokenChainMatrix_of_adj_symmDiff L hk (hsymm.mp hadj)]
      · rw [tokenChainMatrix_of_not_adj_of_ne L hne hadj,
          tokenChainMatrix_of_not_adj_of_ne L hne.symm (hsymm.not.mp hadj), mul_zero, mul_zero]

/-- For $1 \le k$, `tokenStationaryDist L k` is a stationary measure of
`tokenChainMatrix L k`. -/
theorem isStationaryMeasure_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) :
    IsStationaryMeasure (tokenChainMatrix L k) (tokenStationaryDist L k) :=
  (isReversibleMeasure_tokenChainMatrix L k).isStationaryMeasure
    (isStochasticMatrix_tokenChainMatrix L hk)

/-- For $1 \le k$, `tokenChainMatrix L k` is aperiodic because every state has a positive
self-loop weight. -/
theorem isAperiodic_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (tokenChainMatrix L k).IsAperiodic := by
  rw [Matrix.isAperiodic_iff]; intro s; refine ⟨0, fun m _ ↦ ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 0 < (tokenChainMatrix L k ^ 1) s s := by simpa using tokenChainMatrix_self_pos L hk s
    exact Matrix.pow_apply_add_pos_of_pos (tokenChainMatrix_nonneg L k) (ih (Nat.zero_le m)) h1

/-- Two $k$-subsets differ by a single edge swap along $L$. -/
def singleSwapStep {V : Type*} [DecidableEq V] (L : SimpleGraph V) {k : ℕ}
    (s t : {s : Finset V // s.card = k}) : Prop :=
  ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}

lemma singleSwapStep_def {V : Type*} [DecidableEq V] (L : SimpleGraph V) {k : ℕ}
    (s t : {s : Finset V // s.card = k}) :
    singleSwapStep L s t = (∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}) := rfl

@[simp, grind =]
lemma singleSwapStep_iff {V : Type*} [DecidableEq V] {L : SimpleGraph V} {k : ℕ}
    {s t : {s : Finset V // s.card = k}} :
    singleSwapStep L s t ↔ ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y} := Iff.rfl

/-- Replacing $a \in s$ by an adjacent vertex $b \notin s$ yields a `singleSwapStep L`
transition. -/
lemma singleSwapStep_of_insert_erase {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} {s t : {s : Finset V // s.card = k}} {a b : V} (hadj : L.Adj a b)
    (has : a ∈ s.1) (hbs : b ∉ s.1) (ht : t.1 = insert b (s.1.erase a)) :
    singleSwapStep L s t := by
  refine ⟨a, b, hadj, ?_⟩; rw [ht]; ext u
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  rcases eq_or_ne u a with rfl | hua
  · simp [has, hadj.ne]
  · rcases eq_or_ne u b with rfl | hub <;> [simp [hbs]; simp [hua, hub]]

private lemma reflTransGen_singleSwapStep_of_walk {V : Type*} [DecidableEq V]
    (L : SimpleGraph V) {x y : V} (p : L.Walk x y) :
    ∀ {k : ℕ} (s : {s : Finset V // s.card = k}), x ∈ s.1 → y ∉ s.1 →
      ∀ (t : {s : Finset V // s.card = k}), t.1 = insert y (s.1.erase x) →
        Relation.ReflTransGen (singleSwapStep L) s t := by
  induction p with
  | nil => intro k s hxs hys _ _; exact (hys hxs).elim
  | @cons x z y hxz q ih =>
    intro k s hxs hys t ht
    have hxy : x ≠ y := fun h ↦ hys (h ▸ hxs)
    by_cases hzs : z ∈ s.1
    · let s₁ : {s : Finset V // s.card = k} :=
        ⟨insert y (s.1.erase z), card_insert_erase_of_mem_notMem s.2 hzs hys⟩
      have hxs₁ : x ∈ s₁.1 := by simp [s₁, hxz.ne, hxs]
      have hzs₁ : z ∉ s₁.1 := by simp [s₁, show z ≠ y from fun h ↦ hys (h ▸ hzs)]
      have ht₁ : t.1 = insert z (s₁.1.erase x) := by
        rw [ht]; ext u; simp only [s₁, Finset.mem_insert, Finset.mem_erase]
        rcases eq_or_ne u z with rfl | huz
        · simp [hxz.ne.symm, hzs]
        · rcases eq_or_ne u y with rfl | huy <;> [simp [hxy.symm]; simp [huz, huy]]
      exact (ih s hzs hys s₁ rfl).tail (singleSwapStep_of_insert_erase hxz hxs₁ hzs₁ ht₁)
    · rcases eq_or_ne z y with rfl | hzy
      · exact Relation.ReflTransGen.single (singleSwapStep_of_insert_erase hxz hxs hys ht)
      · let s₁ : {s : Finset V // s.card = k} :=
          ⟨insert z (s.1.erase x), card_insert_erase_of_mem_notMem s.2 hxs hzs⟩
        have ht₁ : t.1 = insert y (s₁.1.erase z) := by
          rw [ht]; congr 1; simp only [s₁]
          rw [Finset.erase_insert (fun h ↦ hzs (Finset.mem_of_mem_erase h))]
        exact Relation.ReflTransGen.head (singleSwapStep_of_insert_erase hxz hxs hzs rfl)
          (ih s₁ (Finset.mem_insert_self z _) (by simp [s₁, hzy.symm, hys]) t ht₁)

/-- On a connected graph $L$, any two $k$-subsets are connected by a finite sequence of single
edge swaps along $L$. -/
lemma reflTransGen_singleSwapStep_of_connected {V : Type*} [DecidableEq V]
    {L : SimpleGraph V} (hL : L.Connected) {k : ℕ} (s t : {s : Finset V // s.card = k}) :
    Relation.ReflTransGen (singleSwapStep L) s t := by
  suffices ∀ m : ℕ, ∀ s : {s : Finset V // s.card = k}, (s.1 \ t.1).card = m →
      Relation.ReflTransGen (singleSwapStep L) s t from this (s.1 \ t.1).card s rfl
  intro m; induction m with
  | zero =>
    intro s hm
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
    exact (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2]))) ▸
      Relation.ReflTransGen.refl
  | succ m ih =>
    intro s hm
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (s.1 \ t.1).card)
    rw [Finset.mem_sdiff] at hx
    have hcard_ts : (t.1 \ s.1).card = m + 1 := by
      have h1 := Finset.card_sdiff_add_card_inter s.1 t.1
      have h2 := Finset.card_sdiff_add_card_inter t.1 s.1
      rw [Finset.inter_comm] at h2; rw [s.2] at h1; rw [t.2] at h2; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (t.1 \ s.1).card)
    rw [Finset.mem_sdiff] at hy; obtain ⟨p⟩ := hL x y
    let s' : {s : Finset V // s.card = k} :=
      ⟨insert y (s.1.erase x), card_insert_erase_of_mem_notMem s.2 hx.1 hy.2⟩
    have hdiff : s'.1 \ t.1 = (s.1 \ t.1).erase x := by
      ext u; simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      rcases eq_or_ne u y with rfl | huy
      · simp [hy.1]
      · rcases eq_or_ne u x with rfl | hux <;> [simp [huy]; simp [huy, hux]]
    have hm' : (s'.1 \ t.1).card = m := by
      rw [hdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx), hm]; rfl
    exact (reflTransGen_singleSwapStep_of_walk L p s hx.1 hy.2 s' rfl).trans (ih s' hm')

/-- On a connected graph $L$ with $1 \le k$, `tokenChainMatrix L k` is irreducible. -/
theorem isIrreducible_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {k : ℕ} (hk : 1 ≤ k) :
    (tokenChainMatrix L k).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess (tokenChainMatrix_nonneg L k)]
  intro s t; induction reflTransGen_singleSwapStep_of_connected hL s t with
  | refl => exact Matrix.hasAccess_of_pos (tokenChainMatrix_self_pos L hk s)
  | @tail u w _ huw ih =>
    have hw_pos : 0 < tokenChainMatrix L k u w := by
      rw [tokenChainMatrix_of_adj_symmDiff L huw]
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity
    exact ih.trans (tokenChainMatrix_nonneg L k) (Matrix.hasAccess_of_pos hw_pos)

/-- On a connected graph $L$ with $1 \le k$, `tokenChainMatrix L k` is primitive. -/
theorem isPrimitive_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {k : ℕ} (hk : 1 ≤ k) :
    (tokenChainMatrix L k).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_tokenChainMatrix hL hk, isAperiodic_tokenChainMatrix L hk⟩

/-- Any stationary probability distribution of an irreducible matrix coincides with a strictly
positive stationary probability distribution. -/
lemma eq_of_isStationaryMeasure_of_isIrreducible {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} {π μ : S → ℝ} (hIrr : P.IsIrreducible)
    (hπ_stat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hμ_stat : IsStationaryMeasure P μ) (hμ_prob : IsProbDist μ) : μ = π := by
  have hPπ : Pᵀ *ᵥ π = (1 : ℝ) • π := by rw [Matrix.mulVec_transpose, one_smul]; exact hπ_stat
  have hPμ : Pᵀ *ᵥ μ = (1 : ℝ) • μ := by rw [Matrix.mulVec_transpose, one_smul]; exact hμ_stat
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by have := hμ_prob.sum_eq_one; simp [h0] at this
  obtain ⟨c, _, rfl⟩ := hIrr.transpose.exists_pos_eq_smul_of_mulVec_eq_smul hπ_pos hPπ
    hμ_prob.nonneg hμ_ne hPμ
  have hc : c = 1 := by
    have hsum := hμ_prob.sum_eq_one
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ_prob.sum_eq_one, mul_one] at hsum
    exact hsum
  rw [hc, one_smul]

/-- On a connected graph $L$ with $1 \le k \le |V|$, `tokenStationaryDist L k` is the unique
stationary probability distribution of `tokenChainMatrix L k`. -/
theorem eq_tokenStationaryDist_of_isStationaryMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) {μ : {s : Finset V // s.card = k} → ℝ}
    (hμ_stat : IsStationaryMeasure (tokenChainMatrix L k) μ) (hμ_prob : IsProbDist μ) :
    μ = tokenStationaryDist L k :=
  eq_of_isStationaryMeasure_of_isIrreducible (isIrreducible_tokenChainMatrix hL hk)
    (isStationaryMeasure_tokenChainMatrix L hk) (isProbDist_tokenStationaryDist L hk hkn)
    (tokenStationaryDist_pos L hk hkn) hμ_stat hμ_prob

/-- On a connected graph $L$ with $1 \le k \le |V|$, the worst-case total variation distance from
`tokenChainMatrix L k` to `tokenStationaryDist L k` converges to $0$. -/
theorem tendsto_maxTvDist_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    Tendsto ((tokenChainMatrix L k).maxTvDist (tokenStationaryDist L k)) atTop (𝓝 0) :=
  (isPrimitive_tokenChainMatrix hL hk).tendsto_maxTvDist
    (isStochasticMatrix_tokenChainMatrix L hk) (isStationaryMeasure_tokenChainMatrix L hk)
    (isProbDist_tokenStationaryDist L hk hkn)

/-- On a connected graph $L$ with $1 \le k \le |V|$, for any initial probability distribution
$\nu$, the $t$-step distribution $\nu P_k^{\mathrm{MC}\,t}$ converges in total variation to
`tokenStationaryDist L k`. -/
theorem tendsto_tvDistVec_tokenChainMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) {ν : {s : Finset V // s.card = k} → ℝ}
    (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦ tvDistVec (ν ᵥ* (tokenChainMatrix L k) ^ t) (tokenStationaryDist L k))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ tvDistVec_nonneg _ _)
    (fun t ↦ Matrix.tvDistVec_vecMul_pow_le_maxTvDist _ _ t hν)
    (tendsto_maxTvDist_tokenChainMatrix hL hk hkn)

/-- Full ergodic, reversible, and stationary characterization of $\mathfrak{S}_k^{\mathrm{MC}}$ for
$k \in \{1, \dots, |V| - 1\}$ on a connected simple graph $L$. -/
theorem tokenChain_ergodic_reversible_stationary {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < Fintype.card V) :
    (tokenChainMatrix L k).IsAperiodic ∧ (tokenChainMatrix L k).IsIrreducible ∧
      (tokenChainMatrix L k).IsPrimitive ∧
      IsReversibleMeasure (tokenChainMatrix L k) (tokenStationaryDist L k) ∧
      IsStationaryMeasure (tokenChainMatrix L k) (tokenStationaryDist L k) ∧
      IsProbDist (tokenStationaryDist L k) ∧
      (∀ μ, IsStationaryMeasure (tokenChainMatrix L k) μ → IsProbDist μ →
        μ = tokenStationaryDist L k) ∧
      Tendsto ((tokenChainMatrix L k).maxTvDist (tokenStationaryDist L k)) atTop (𝓝 0) :=
  ⟨isAperiodic_tokenChainMatrix L hk, isIrreducible_tokenChainMatrix hL hk,
    isPrimitive_tokenChainMatrix hL hk, isReversibleMeasure_tokenChainMatrix L k,
    isStationaryMeasure_tokenChainMatrix L hk, isProbDist_tokenStationaryDist L hk hkn.le,
    fun _ hstat hprob ↦ eq_tokenStationaryDist_of_isStationaryMeasure hL hk hkn.le hstat hprob,
    tendsto_maxTvDist_tokenChainMatrix hL hk hkn.le⟩

end Papers.arxiv_2301_04367
