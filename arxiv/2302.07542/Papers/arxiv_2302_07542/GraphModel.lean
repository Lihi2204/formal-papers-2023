module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingemar Kaj, Carina F. Mugal, Rebekka
   Müller, "A Wright-Fisher graph model and the impact of directional selection on genetic
   variation", arXiv:2302.07542, https://arxiv.org/abs/2302.07542. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.ScaleSpeed
public import PaperLib.Probability.MarkovProcess.ReversibleSemigroup
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wright-Fisher Graph State Space, Diffusion Kernels, and Boundary Detailed Balance

This module formalizes the foundational objects of the multi-allele Wright-Fisher graph model
with reversible boundary mutation and directional selection from Kaj, Mugal, and Müller
(`arXiv:2302.07542`, Section 2):

1. **Graph state space (`StateSpace`, `boundaryPoint`, `interiorPoint`, `edgeSubspace`)**:
   compact graph state space $D = \partial D \cup D^\circ \subset \mathcal{V} \times \mathcal{V}
   \times [0, 1)$ with monomorphic boundary vertices $(u, u, 0) \in \partial D$ and polymorphic
   directed open edges $(u, v, y) \in D^\circ$ ($u \ne v$, $0 < y < 1$).
2. **Reversible irreducible mutation rates and directional selection**: edge set $\mathcal{E}$,
   irreducibility and reversibility conditions (`IsIrreducibleReversibleMutation`) inducing a
   connected `SimpleGraph V`, anti-symmetric selection coefficients $\gamma_{uv} = -\gamma_{vu}$,
   and static fitness landscapes $\gamma_{uv} = F_v - F_u$.
3. **Wright-Fisher diffusion scale, speed, fixation probability, and Green's function**:
   closed-form functions `wfScale` ($S_\gamma$), `wfSpeed` ($m_\gamma$), `wfFixationProb`
   ($q_\gamma$), and `wfGreen` ($G_\gamma$), edge-reversal symmetry `wfGreen_neg_one_sub`, and
   exact bridging identities to Feller's `ProbabilityTheory.scaleFunction`,
   `ProbabilityTheory.speedDensity`, `ProbabilityTheory.harmonicExitProb`, and
   `ProbabilityTheory.greenKernel`.
4. **Embedded boundary chain, CTMC semigroup bridge, and detailed balance
   (`IsBoundaryDetailedBalance`)**: detailed balance equations $\eta_u^x \lambda_{uv}
   q_{\gamma_{uv}}(x) = \eta_v^x \lambda_{vu} q_{\gamma_{vu}}(x)$, Markov generator matrix
   $\mathcal{H}_x$ (`embeddedGeneratorMatrix`) and reversible/stationary continuous-time
   semigroup $\exp(t \mathcal{H}_x)$, positivity and uniqueness on connected graphs, sharp
   existence under reversible mutation rates and static fitness landscapes, and 3-cycle
   counterexamples showing that standing assumptions alone do not guarantee existence.

## Main declarations

* `Papers.arxiv_2302_07542.StateSpace`, `Papers.arxiv_2302_07542.boundaryPoint`,
  `Papers.arxiv_2302_07542.interiorPoint`, `Papers.arxiv_2302_07542.edgeSubspace`:
  graph-valued state space $D = \partial D \cup D^\circ$ and edge subspaces $D_{e_{uv}}$.
* `Papers.arxiv_2302_07542.IsIrreducibleReversibleMutation`,
  `Papers.arxiv_2302_07542.mutationSimpleGraph`: reversible boundary mutation conditions and
  associated connected simple graph.
* `Papers.arxiv_2302_07542.IsAntisymmetricSelection`,
  `Papers.arxiv_2302_07542.fitnessSelection`: anti-symmetric and fitness-induced selection.
* `Papers.arxiv_2302_07542.wfScale`, `Papers.arxiv_2302_07542.wfSpeed`,
  `Papers.arxiv_2302_07542.wfFixationProb`, `Papers.arxiv_2302_07542.wfGreen`,
  `Papers.arxiv_2302_07542.wfGreen_neg_one_sub`:
  Wright-Fisher scale, speed, fixation probability, Green kernel, and reversal symmetry.
* `Papers.arxiv_2302_07542.embeddedGeneratorMatrix`,
  `Papers.arxiv_2302_07542.isMarkovGenerator_embeddedGeneratorMatrix`,
  `Papers.arxiv_2302_07542.IsBoundaryDetailedBalance`: canonical CTMC generator matrix,
  reversible and stationary semigroup $\exp(t \mathcal{H}_x)$, uniqueness, sharp existence on
  reversible mutation graphs with fitness landscapes
  (`IsBoundaryDetailedBalance.exists_of_reversibleMutation_fitnessLandscape`), and 3-cycle
  non-existence counterexamples (`no_boundaryDetailedBalance_threeCycle_cyclicSelection`,
  `no_boundaryDetailedBalance_threeCycle_asymmetricMutation`).

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2302.07542`, Section 2):
* Section 2 (lines 151–175): `StateSpace`, `boundaryPoint`, `interiorPoint`, `boundarySet`,
  `interiorSet`, `edgeSubspace`.
* Section 2.1 (lines 185–214): `IsIrreducibleReversibleMutation`, `mutationSimpleGraph`,
  `IsIrreducibleReversibleMutation.connected_mutationSimpleGraph`.
* Section 2.2 (Eq. (2), line 231):
  `IsAntisymmetricSelection`, `fitnessSelection`, `isAntisymmetricSelection_fitnessSelection`,
  `wfGreen_neg_one_sub`.
* Section 2.3: `wfScale`, `wfSpeed`, `wfFixationProb`, `wfGreen`,
  `wfScale_eq_scaleFunction`, `wfSpeed_eq_half_speedDensity`,
  `wfFixationProb_eq_harmonicExitProb`, `wfGreen_eq_greenKernel_mul_speedDensity`.
* Section 2.3 (Eq. (6), lines 272–287): `embeddedRate`,
  `embeddedGenerator`, `embeddedGeneratorMatrix`, `isMarkovGenerator_embeddedGeneratorMatrix`,
  `IsBoundaryDetailedBalance`, `IsBoundaryDetailedBalance.stationary_embeddedGenerator`,
  `IsBoundaryDetailedBalance.isReversibleMeasure_embeddedGeneratorMatrix`,
  `IsBoundaryDetailedBalance.isReversibleMeasure_exp_embeddedGeneratorMatrix`,
  `IsBoundaryDetailedBalance.isStationaryMeasure_exp_embeddedGeneratorMatrix`,
  `IsBoundaryDetailedBalance.unique_of_irreducible`,
  `IsBoundaryDetailedBalance.exists_of_fitnessLandscape`,
  `IsBoundaryDetailedBalance.exists_of_reversibleMutation_fitnessLandscape`.

## Formalization Notes

* **Erratum 3** (`manuscript.tex` lines 272–287, 346): Section 2.3 asserts that the standing
  assumptions of Sections 2.1–2.2 (`IsIrreducibleReversibleMutation` and
  `IsAntisymmetricSelection`) alone yield a unique boundary detailed-balance measure $\eta^x$.
  On graphs with cycles, Kolmogorov's cycle criterion can fail under either cyclic anti-symmetric
  selection (`no_boundaryDetailedBalance_threeCycle_cyclicSelection`) or asymmetric positive
  mutation rates (`no_boundaryDetailedBalance_threeCycle_asymmetricMutation`). Under reversible
  mutation rates ($\pi_u \lambda_{uv} = \pi_v \lambda_{vu}$) and a static fitness landscape
  ($\gamma_{uv} = F_v - F_u$), the exact detailed-balance measure exists
  (`IsBoundaryDetailedBalance.exists_of_reversibleMutation_fitnessLandscape`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2302_07542

section StateSpace

variable {V : Type*}

/-- Predicate characterizing points $(u, v, y) \in \mathcal{V} \times \mathcal{V} \times [0, 1)$
in the Wright-Fisher graph state space $D = \partial D \cup D^\circ$: either a monomorphic vertex
$(u, u, 0) \in \partial D$ or an interior edge point $(u, v, y) \in D^\circ$ with $u \ne v$ and
$0 < y < 1$. -/
@[expose] def IsStatePoint (z : V × V × ℝ) : Prop :=
  (z.1 = z.2.1 ∧ z.2.2 = 0) ∨ (z.1 ≠ z.2.1 ∧ z.2.2 ∈ Ioo 0 1)

/-- The compact graph state space $D = \partial D \cup D^\circ$ of the multi-allele Wright-Fisher
jump-diffusion process. -/
abbrev StateSpace (V : Type*) := {z : V × V × ℝ // IsStatePoint z}

/-- Monomorphic boundary state $(u, u, 0) \in \partial D$ corresponding to allelic type $u$. -/
@[expose] def boundaryPoint (u : V) : StateSpace V :=
  ⟨(u, u, 0), Or.inl ⟨rfl, rfl⟩⟩

/-- Polymorphic interior state $(u, v, y) \in D^\circ$ on the directed edge from $u$ to $v$
with mutant frequency $y \in (0, 1)$. -/
@[expose] def interiorPoint (u v : V) (y : ℝ) (huv : u ≠ v) (hy : y ∈ Ioo 0 1) : StateSpace V :=
  ⟨(u, v, y), Or.inr ⟨huv, hy⟩⟩

/-- The discrete monomorphic boundary $\partial D = \{(u, u, 0) : u \in \mathcal{V}\}$. -/
def boundarySet (V : Type*) : Set (StateSpace V) :=
  range boundaryPoint

/-- The continuous polymorphic interior $D^\circ = \{(u, v, y) : u \ne v,\, 0 < y < 1\}$. -/
def interiorSet (V : Type*) : Set (StateSpace V) :=
  {z : StateSpace V | z.1.1 ≠ z.1.2.1}

/-- The half-open directed edge subspace $D_{e_{uv}} = \{(u, u, 0)\} \cup \{(u, v, y) :
0 < y < 1\}$ consisting of the initial vertex state $(u, u, 0)$ and all polymorphic states on
the directed edge from $u$ to $v$. -/
def edgeSubspace (u v : V) : Set (StateSpace V) :=
  insert (boundaryPoint u) {z : StateSpace V | z.1.1 = u ∧ z.1.2.1 = v}

@[simp]
lemma boundaryPoint_val (u : V) : (boundaryPoint u).1 = (u, u, 0) := rfl

@[simp]
lemma interiorPoint_val (u v : V) (y : ℝ) (huv : u ≠ v) (hy : y ∈ Ioo 0 1) :
    (interiorPoint u v y huv hy).1 = (u, v, y) := rfl

lemma boundaryPoint_injective : Function.Injective (boundaryPoint (V := V)) := by
  intro u v h
  exact congrArg (fun z : StateSpace V ↦ z.1.1) h

lemma boundaryPoint_mem_boundarySet (u : V) : boundaryPoint u ∈ boundarySet V :=
  ⟨u, rfl⟩

lemma interiorPoint_mem_interiorSet {u v : V} {y : ℝ} (huv : u ≠ v) (hy : y ∈ Ioo 0 1) :
    interiorPoint u v y huv hy ∈ interiorSet V :=
  huv

lemma mem_boundarySet_iff {z : StateSpace V} :
    z ∈ boundarySet V ↔ z.1.1 = z.1.2.1 ∧ z.1.2.2 = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨z.1.1, Subtype.ext ?_⟩
    rcases z with ⟨⟨u, v, y⟩, hz⟩
    dsimp at h1 h2
    subst h1; subst h2
    rfl

lemma mem_interiorSet_iff {z : StateSpace V} :
    z ∈ interiorSet V ↔ z.1.1 ≠ z.1.2.1 ∧ z.1.2.2 ∈ Ioo 0 1 := by
  constructor
  · intro h
    rcases z.2 with ⟨heq, _⟩ | ⟨hne, hy⟩
    · exact absurd heq h
    · exact ⟨hne, hy⟩
  · exact fun h ↦ h.1

/-- Decomposition $D = \partial D \cup D^\circ$. -/
theorem boundarySet_union_interiorSet (V : Type*) :
    boundarySet V ∪ interiorSet V = univ := by
  ext z
  simp only [mem_union, mem_univ, iff_true, mem_boundarySet_iff, mem_interiorSet_iff]
  exact z.2

/-- Disjointness $\partial D \cap D^\circ = \emptyset$. -/
theorem disjoint_boundarySet_interiorSet (V : Type*) :
    Disjoint (boundarySet V) (interiorSet V) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [mem_boundarySet_iff] at hz1
  exact hz2 hz1.1

/-- Covering of $D$ by the edge subspaces $D_{e_{uv}}$ whenever every vertex has at least one
distinct neighbor. -/
theorem iUnion_edgeSubspace_eq_univ (hcov : ∀ u : V, ∃ v : V, u ≠ v) :
    (⋃ p : {p : V × V // p.1 ≠ p.2}, edgeSubspace p.1.1 p.1.2) = univ := by
  ext z
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases z.2 with ⟨heq, hy0⟩ | ⟨hne, _⟩
  · obtain ⟨v, huv⟩ := hcov z.1.1
    refine ⟨⟨(z.1.1, v), huv⟩, Or.inl (Subtype.ext ?_)⟩
    rcases z with ⟨⟨u, w, y⟩, _⟩
    dsimp at heq hy0
    subst heq; subst hy0
    rfl
  · exact ⟨⟨(z.1.1, z.1.2.1), hne⟩, Or.inr ⟨rfl, rfl⟩⟩

end StateSpace

section MutationAndSelection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed edge set $\mathcal{E} = \{(u, v) : u \ne v,\, \lambda_{uv} > 0\}$. -/
def edgeSet (lam : V → V → ℝ) : Set (V × V) :=
  {e : V × V | e.1 ≠ e.2 ∧ 0 < lam e.1 e.2}

/-- Total outgoing mutation intensity $\lambda_u = \sum_{v \ne u} \lambda_{uv}$ at vertex $u$. -/
@[expose] def totalMutationRate (lam : V → V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ Finset.univ.erase u, lam u v

lemma totalMutationRate_def (lam : V → V → ℝ) (u : V) :
    totalMutationRate lam u = ∑ v ∈ Finset.univ.erase u, lam u v := rfl

/-- The conditions (i)–(iii) of Section 2.1 ensuring every allelic type is essential,
all boundary mutations are reversible, and the mutation graph is irreducible. -/
structure IsIrreducibleReversibleMutation (lam : V → V → ℝ) : Prop where
  diag_zero : ∀ u, lam u u = 0
  nonneg : ∀ u v, 0 ≤ lam u v
  essential : ∀ u, 0 < totalMutationRate lam u
  reversible : ∀ u v, u ≠ v → (0 < lam u v ↔ 0 < lam v u)
  irreducible : ∀ u v, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < lam a b) u v

/-- The undirected simple graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ induced by reversible
positive mutation rates $\lambda_{uv} > 0$. -/
@[expose] def mutationSimpleGraph (lam : V → V → ℝ)
    (hrev : ∀ u v, u ≠ v → (0 < lam u v ↔ 0 < lam v u)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ 0 < lam u v
  symm := ⟨fun u v h ↦ ⟨h.1.symm, (hrev u v h.1).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Under `IsIrreducibleReversibleMutation`, the underlying simple graph $\mathcal{G}$ is
connected (and nontrivial when nonempty). -/
theorem IsIrreducibleReversibleMutation.connected_mutationSimpleGraph [Nonempty V]
    {lam : V → V → ℝ} (h : IsIrreducibleReversibleMutation lam) :
    (mutationSimpleGraph lam h.reversible).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  induction h.irreducible u v with
  | refl => exact SimpleGraph.Reachable.refl u
  | @tail b c _ hbc ih =>
    exact ih.trans (SimpleGraph.Adj.reachable hbc)

theorem IsIrreducibleReversibleMutation.exists_neighbor
    {lam : V → V → ℝ} (h : IsIrreducibleReversibleMutation lam) (u : V) :
    ∃ v : V, u ≠ v ∧ 0 < lam u v := by
  by_contra! hall
  have hsum : totalMutationRate lam u ≤ 0 := by
    rw [totalMutationRate_def]
    refine Finset.sum_nonpos fun v hv ↦ ?_
    exact hall v (Finset.ne_of_mem_erase hv).symm
  linarith [h.essential u]

theorem IsIrreducibleReversibleMutation.nontrivial [Nonempty V]
    {lam : V → V → ℝ} (h : IsIrreducibleReversibleMutation lam) :
    Nontrivial V := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, huv, _⟩ := h.exists_neighbor u
  exact ⟨⟨u, v, huv⟩⟩

end MutationAndSelection

section DirectionalSelection

variable {V : Type*}

/-- Anti-symmetric selection coefficients $\gamma_{uv} = -\gamma_{vu}$ (`def:timereversible_sel`).
-/
@[expose] def IsAntisymmetricSelection (gamma : V → V → ℝ) : Prop :=
  ∀ u v, gamma u v = -gamma v u

lemma IsAntisymmetricSelection.self_eq_zero {gamma : V → V → ℝ}
    (h : IsAntisymmetricSelection gamma) (u : V) : gamma u u = 0 := by
  have := h u u
  linarith

/-- Directional selection coefficients induced by a static fitness landscape $F : \mathcal{V} \to
\mathbb{R}$ via $\gamma_{uv} = F_v - F_u$ (`def:fitness_sel`). -/
@[expose] def fitnessSelection (F : V → ℝ) (u v : V) : ℝ :=
  F v - F u

lemma fitnessSelection_def (F : V → ℝ) (u v : V) :
    fitnessSelection F u v = F v - F u := rfl

lemma isAntisymmetricSelection_fitnessSelection (F : V → ℝ) :
    IsAntisymmetricSelection (fitnessSelection F) := by
  intro u v
  simp [fitnessSelection]

end DirectionalSelection

section WrightFisherDiffusion

/-- Wright-Fisher diffusion drift $b_\gamma(y) = \gamma y (1 - y)$ on $[0, 1]$. -/
def wfDrift (gamma y : ℝ) : ℝ :=
  gamma * y * (1 - y)

/-- Wright-Fisher diffusion variance $a(y) = y (1 - y)$ on $[0, 1]$. -/
def wfDiffusionCoeff (y : ℝ) : ℝ :=
  y * (1 - y)

/-- Scale function $S_\gamma(x) = \frac{1}{2\gamma}(1 - e^{-2\gamma x})$ ($\gamma \ne 0$) and
$S_0(x) = x$ of the one-dimensional Wright-Fisher diffusion with selection $\gamma$. -/
@[expose] noncomputable def wfScale (gamma x : ℝ) : ℝ :=
  if gamma = 0 then x else (1 - Real.exp (-2 * gamma * x)) / (2 * gamma)

/-- Speed density $m_\gamma(x) = \frac{e^{2\gamma x}}{x(1 - x)}$ on $(0, 1)$. -/
@[expose] noncomputable def wfSpeed (gamma x : ℝ) : ℝ :=
  Real.exp (2 * gamma * x) / (x * (1 - x))

lemma wfSpeed_def (gamma x : ℝ) :
    wfSpeed gamma x = Real.exp (2 * gamma * x) / (x * (1 - x)) := rfl

/-- Fixation probability $q_\gamma(x) = \frac{1 - e^{-2\gamma x}}{1 - e^{-2\gamma}}$
($\gamma \ne 0$) and $q_0(x) = x$ starting from initial mutant frequency $x \in [0, 1]$. -/
@[expose] noncomputable def wfFixationProb (gamma x : ℝ) : ℝ :=
  if gamma = 0 then x else (1 - Real.exp (-2 * gamma * x)) / (1 - Real.exp (-2 * gamma))

/-- Green's function $G_\gamma(x, y)$ of the Wright-Fisher diffusion with selection $\gamma$
(`eq:green_def`). -/
@[expose] noncomputable def wfGreen (gamma x y : ℝ) : ℝ :=
  if x ≤ y then
    2 * wfFixationProb gamma x * (wfScale gamma 1 - wfScale gamma y) * wfSpeed gamma y
  else
    2 * (1 - wfFixationProb gamma x) * (wfScale gamma y - wfScale gamma 0) * wfSpeed gamma y

@[simp]
lemma wfScale_zero_param (x : ℝ) : wfScale 0 x = x := by
  simp [wfScale]

lemma wfScale_of_ne_zero {gamma : ℝ} (hgamma : gamma ≠ 0) (x : ℝ) :
    wfScale gamma x = (1 - Real.exp (-2 * gamma * x)) / (2 * gamma) := by
  simp [wfScale, hgamma]

@[simp]
lemma wfScale_zero_arg (gamma : ℝ) : wfScale gamma 0 = 0 := by
  by_cases h : gamma = 0 <;> simp [wfScale, h]

@[simp]
lemma wfFixationProb_zero_param (x : ℝ) : wfFixationProb 0 x = x := by
  simp [wfFixationProb]

lemma wfFixationProb_of_ne_zero {gamma : ℝ} (hgamma : gamma ≠ 0) (x : ℝ) :
    wfFixationProb gamma x = (1 - Real.exp (-2 * gamma * x)) / (1 - Real.exp (-2 * gamma)) := by
  simp [wfFixationProb, hgamma]

@[simp]
lemma wfFixationProb_zero_arg (gamma : ℝ) : wfFixationProb gamma 0 = 0 := by
  by_cases h : gamma = 0 <;> simp [wfFixationProb, h]

private lemma one_sub_exp_neg_two_mul_ne_zero {gamma : ℝ} (hgamma : gamma ≠ 0) :
    1 - Real.exp (-2 * gamma) ≠ 0 := by
  intro heq
  have hexp : Real.exp (-2 * gamma) = Real.exp 0 := by linarith [Real.exp_zero]
  have harg : -2 * gamma = 0 := Real.exp_injective hexp
  exact hgamma (by linarith)

@[simp]
lemma wfFixationProb_one_arg (gamma : ℝ) : wfFixationProb gamma 1 = 1 := by
  by_cases h : gamma = 0
  · simp [wfFixationProb, h]
  · rw [wfFixationProb_of_ne_zero h, mul_one]
    exact div_self (one_sub_exp_neg_two_mul_ne_zero h)

lemma wfScale_one_ne_zero (gamma : ℝ) : wfScale gamma 1 ≠ 0 := by
  by_cases h : gamma = 0
  · simp [wfScale, h]
  · rw [wfScale_of_ne_zero h, mul_one]
    exact div_ne_zero (one_sub_exp_neg_two_mul_ne_zero h) (mul_ne_zero two_ne_zero h)

lemma wfFixationProb_eq_scale_div (gamma x : ℝ) :
    wfFixationProb gamma x = wfScale gamma x / wfScale gamma 1 := by
  by_cases h : gamma = 0
  · simp [wfFixationProb, wfScale, h]
  · rw [wfFixationProb_of_ne_zero h, wfScale_of_ne_zero h, wfScale_of_ne_zero h, mul_one]
    field_simp [mul_ne_zero two_ne_zero h]

lemma hasDerivAt_wfScale (gamma x : ℝ) :
    HasDerivAt (wfScale gamma) (Real.exp (-2 * gamma * x)) x := by
  by_cases h : gamma = 0
  · subst h
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    simpa [wfScale] using hid.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ wfScale_zero_param t)
  · have h1 : HasDerivAt (fun t ↦ -2 * gamma * t) (-2 * gamma) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * gamma)
    have h2 : HasDerivAt (fun t ↦ (1 - Real.exp (-2 * gamma * t)) / (2 * gamma))
        (Real.exp (-2 * gamma * x)) x := by
      convert ((hasDerivAt_const x (1 : ℝ)).sub h1.exp).div_const (2 * gamma) using 1
      field_simp [mul_ne_zero two_ne_zero h]
      ring
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    exact wfScale_of_ne_zero h t

lemma strictMono_wfScale (gamma : ℝ) : StrictMono (wfScale gamma) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_wfScale gamma x).deriv]
    exact Real.exp_pos _

lemma wfFixationProb_pos {gamma x : ℝ} (hx : 0 < x) : 0 < wfFixationProb gamma x := by
  rw [wfFixationProb_eq_scale_div]
  have hs0 : 0 < wfScale gamma x := by
    simpa using strictMono_wfScale gamma hx
  have hs1 : 0 < wfScale gamma 1 := by
    simpa using strictMono_wfScale gamma zero_lt_one
  exact div_pos hs0 hs1

lemma wfFixationProb_lt_one {gamma x : ℝ} (hx : x < 1) : wfFixationProb gamma x < 1 := by
  rw [wfFixationProb_eq_scale_div]
  have hs1 : 0 < wfScale gamma 1 := by
    simpa using strictMono_wfScale gamma zero_lt_one
  rw [div_lt_one hs1]
  exact strictMono_wfScale gamma hx

lemma wfFixationProb_nonneg {gamma x : ℝ} (hx : 0 ≤ x) : 0 ≤ wfFixationProb gamma x := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · exact (wfFixationProb_pos hlt).le

lemma wfFixationProb_le_one {gamma x : ℝ} (hx : x ≤ 1) : wfFixationProb gamma x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · exact (wfFixationProb_lt_one hlt).le

/-- Fixation probability duality $1 - q_\gamma(1 - x) = q_{-\gamma}(x)$ (Section 2.3, line 275). -/
theorem one_sub_wfFixationProb_one_sub (gamma x : ℝ) :
    1 - wfFixationProb gamma (1 - x) = wfFixationProb (-gamma) x := by
  by_cases h : gamma = 0
  · subst h; simp
  · have hn : -gamma ≠ 0 := neg_ne_zero.mpr h
    rw [wfFixationProb_of_ne_zero h, wfFixationProb_of_ne_zero hn]
    have hden := one_sub_exp_neg_two_mul_ne_zero h
    have hden' := one_sub_exp_neg_two_mul_ne_zero hn
    have h2ng : -2 * -gamma = 2 * gamma := by ring
    have he1 : Real.exp (-2 * gamma * (1 - x)) =
        Real.exp (-2 * gamma) * Real.exp (2 * gamma * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * gamma) * Real.exp (-2 * gamma) = 1 := by
      rw [← Real.exp_add]; simp
    rw [one_sub_div hden, div_eq_div_iff hden hden', h2ng, he1]
    linear_combination (1 - Real.exp (2 * gamma * x)) * he2

/-- Ratio identity $q_\gamma(x) / q_{-\gamma}(x) = e^{2\gamma(1 - x)}$ for $x > 0$. -/
theorem wfFixationProb_div_neg {gamma x : ℝ} (hx0 : 0 < x) :
    wfFixationProb gamma x / wfFixationProb (-gamma) x = Real.exp (2 * gamma * (1 - x)) := by
  by_cases h : gamma = 0
  · subst h; simp [hx0.ne']
  · have hn : -gamma ≠ 0 := neg_ne_zero.mpr h
    have hq_pos : 0 < wfFixationProb (-gamma) x := wfFixationProb_pos hx0
    rw [div_eq_iff hq_pos.ne', wfFixationProb_of_ne_zero h, wfFixationProb_of_ne_zero hn]
    have hden := one_sub_exp_neg_two_mul_ne_zero h
    have hden' := one_sub_exp_neg_two_mul_ne_zero hn
    have h2ng : -2 * -gamma = 2 * gamma := by ring
    rw [div_eq_iff hden, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hden', h2ng]
    have h1 : Real.exp (2 * gamma * (1 - x)) =
        Real.exp (-2 * gamma * x) * Real.exp (2 * gamma) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-2 * gamma * x) * Real.exp (2 * gamma * x) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : Real.exp (-2 * gamma) * Real.exp (2 * gamma) = 1 := by
      rw [← Real.exp_add]; simp
    rw [h1]
    linear_combination (Real.exp (-2 * gamma * x) - 1) * h3 +
      Real.exp (2 * gamma) * (1 - Real.exp (-2 * gamma)) * h2

lemma wfSpeed_pos (gamma : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < wfSpeed gamma y :=
  div_pos (Real.exp_pos _) (mul_pos hy0 (sub_pos.mpr hy1))

lemma wfGreen_eq_of_le {gamma x y : ℝ} (hxy : x ≤ y) :
    wfGreen gamma x y =
      2 * wfFixationProb gamma x * (wfScale gamma 1 - wfScale gamma y) * wfSpeed gamma y := by
  simp [wfGreen, hxy]

lemma wfGreen_eq_of_gt {gamma x y : ℝ} (hxy : y < x) :
    wfGreen gamma x y =
      2 * (1 - wfFixationProb gamma x) * (wfScale gamma y - wfScale gamma 0) * wfSpeed gamma y := by
  simp [wfGreen, not_le.mpr hxy]

lemma wfGreen_nonneg (gamma : ℝ) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Ioo 0 1) :
    0 ≤ wfGreen gamma x y := by
  have hm : 0 < wfSpeed gamma y := wfSpeed_pos gamma hy.1 hy.2
  by_cases hxy : x ≤ y
  · rw [wfGreen_eq_of_le hxy]
    refine mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (wfFixationProb_nonneg hx.1)) ?_) hm.le
    exact sub_nonneg.mpr ((strictMono_wfScale gamma).monotone hy.2.le)
  · rw [wfGreen_eq_of_gt (not_le.mp hxy)]
    refine mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (sub_nonneg.mpr (wfFixationProb_le_one hx.2))) ?_) hm.le
    exact sub_nonneg.mpr ((strictMono_wfScale gamma).monotone hy.1.le)

/-- Exact bridge between the Wright-Fisher scale function `wfScale` and Feller's general
`ProbabilityTheory.scaleFunction` on $[0, 1]$. -/
theorem wfScale_eq_scaleFunction (gamma : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    wfScale gamma x = ProbabilityTheory.scaleFunction (wfDrift gamma) wfDiffusionCoeff 0 x := by
  rw [ProbabilityTheory.scaleFunction_apply]
  have hsd : EqOn (ProbabilityTheory.scaleDeriv (wfDrift gamma) wfDiffusionCoeff 0)
      (fun y ↦ Real.exp (-2 * gamma * y)) (uIcc 0 x) := by
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    rw [ProbabilityTheory.scaleDeriv_apply]
    congr 1
    have hcongr : ∀ᵐ (u : ℝ) ∂volume, u ∈ uIoc 0 y →
        2 * wfDrift gamma u / wfDiffusionCoeff u = 2 * gamma := by
      have hne1 : ∀ᵐ (u : ℝ) ∂volume, u ≠ 1 := ae_iff.mpr (by simp)
      filter_upwards [hne1] with u hu1 hu
      rw [uIoc_of_le hy.1] at hu
      have hu_lt : u < 1 := lt_of_le_of_ne ((hu.2.trans hy.2).trans hx.2) hu1
      dsimp only [wfDrift, wfDiffusionCoeff]
      field_simp [hu.1.ne', (sub_pos.mpr hu_lt).ne']
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hsd]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_wfScale gamma t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x)
  rw [hftc, wfScale_zero_arg, sub_zero]

/-- Exact bridge between `wfSpeed` and Feller's `ProbabilityTheory.speedDensity` on $(0, 1)$. -/
theorem wfSpeed_eq_half_speedDensity (gamma : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    wfSpeed gamma y =
      (1 / 2) * ProbabilityTheory.speedDensity (wfDrift gamma) wfDiffusionCoeff 0 y := by
  rw [ProbabilityTheory.speedDensity_apply, wfSpeed, wfDiffusionCoeff]
  have hsd : ProbabilityTheory.scaleDeriv (wfDrift gamma) wfDiffusionCoeff 0 y =
      Real.exp (-2 * gamma * y) := by
    rw [ProbabilityTheory.scaleDeriv_apply]
    congr 1
    have hcongr : ∀ᵐ (u : ℝ) ∂volume, u ∈ uIoc 0 y →
        2 * wfDrift gamma u / wfDiffusionCoeff u = 2 * gamma := by
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      rw [uIoc_of_le hy.1.le] at hu
      have hu_lt : u < 1 := lt_of_le_of_lt hu.2 hy.2
      dsimp only [wfDrift, wfDiffusionCoeff]
      field_simp [hu.1.ne', (sub_pos.mpr hu_lt).ne']
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsd]
  have hexp : Real.exp (2 * gamma * y) * Real.exp (-2 * gamma * y) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_pos : Real.exp (-2 * gamma * y) ≠ 0 := (Real.exp_pos _).ne'
  calc
    Real.exp (2 * gamma * y) / (y * (1 - y))
        = (Real.exp (2 * gamma * y) * Real.exp (-2 * gamma * y)) /
            (y * (1 - y) * Real.exp (-2 * gamma * y)) := by
          rw [mul_div_mul_right _ _ hexp_pos]
    _ = (1 / 2) * (2 / (y * (1 - y) * Real.exp (-2 * gamma * y))) := by
          rw [hexp]; ring

/-- Exact bridge between `wfFixationProb` and Feller's `ProbabilityTheory.harmonicExitProb`
on $[0, 1]$. -/
theorem wfFixationProb_eq_harmonicExitProb (gamma : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    wfFixationProb gamma x =
      ProbabilityTheory.harmonicExitProb (wfDrift gamma) wfDiffusionCoeff 0 0 1 x := by
  rw [wfFixationProb_eq_scale_div, ProbabilityTheory.harmonicExitProb_apply,
    ProbabilityTheory.scaleFunction_self, sub_zero, sub_zero,
    wfScale_eq_scaleFunction gamma hx,
    wfScale_eq_scaleFunction gamma ⟨zero_le_one, le_rfl⟩]

/-- Exact bridge between `wfGreen` and Feller's `ProbabilityTheory.greenKernel` on $(0, 1)^2$. -/
theorem wfGreen_eq_greenKernel_mul_speedDensity (gamma : ℝ) {x y : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    wfGreen gamma x y =
      ProbabilityTheory.greenKernel (wfDrift gamma) wfDiffusionCoeff 0 0 1 x y *
        ProbabilityTheory.speedDensity (wfDrift gamma) wfDiffusionCoeff 0 y := by
  rw [ProbabilityTheory.greenKernel_apply, ProbabilityTheory.scaleFunction_self, sub_zero, sub_zero,
    ← wfScale_eq_scaleFunction gamma ⟨zero_le_one, le_rfl⟩]
  have hm : ProbabilityTheory.speedDensity (wfDrift gamma) wfDiffusionCoeff 0 y =
      2 * wfSpeed gamma y := by
    rw [wfSpeed_eq_half_speedDensity gamma hy]; ring
  rw [hm]
  by_cases hxy : x ≤ y
  · rw [wfGreen_eq_of_le hxy, min_eq_left hxy, max_eq_right hxy,
      ← wfScale_eq_scaleFunction gamma ⟨hx.1.le, hx.2.le⟩,
      ← wfScale_eq_scaleFunction gamma ⟨hy.1.le, hy.2.le⟩,
      wfFixationProb_eq_scale_div]
    ring
  · have hyx : y < x := not_le.mp hxy
    rw [wfGreen_eq_of_gt hyx, min_eq_right hyx.le, max_eq_left hyx.le,
      ← wfScale_eq_scaleFunction gamma ⟨hy.1.le, hy.2.le⟩,
      ← wfScale_eq_scaleFunction gamma ⟨hx.1.le, hx.2.le⟩,
      wfFixationProb_eq_scale_div, wfScale_zero_arg, sub_zero]
    have hs1 : wfScale gamma 1 ≠ 0 := wfScale_one_ne_zero gamma
    field_simp [hs1]

/-- Occupation-time Green potential identity (`eq:green_integral`):
$\int_0^1 G_\gamma(x, y) g(y)\,dy =
\mathrm{diffusionGreenPotential}(b_\gamma, a, 0, 0, 1, g, x)$. -/
theorem integral_wfGreen_mul_eq_diffusionGreenPotential (gamma : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (g : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..1, wfGreen gamma x y * g y) =
      ProbabilityTheory.diffusionGreenPotential (wfDrift gamma) wfDiffusionCoeff 0 0 1 g x := by
  rw [ProbabilityTheory.greenPotential_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1 hyI
  rw [uIoc_of_le zero_le_one] at hyI
  have hy : y ∈ Ioo 0 1 := ⟨hyI.1, lt_of_le_of_ne hyI.2 hy1⟩
  rw [wfGreen_eq_greenKernel_mul_speedDensity gamma hx hy]
  ring

private lemma wfScale_neg_one_sub_mul_wfSpeed (gamma : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    wfScale (-gamma) (1 - y) * wfSpeed (-gamma) (1 - y) =
      (wfScale gamma 1 - wfScale gamma y) * wfSpeed gamma y := by
  have hy0 : y ≠ 0 := hy.1.ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hden : (1 - y) * (1 - (1 - y)) = y * (1 - y) := by ring
  by_cases h : gamma = 0
  · subst h
    simp only [neg_zero, wfScale_zero_param, wfSpeed_def, mul_zero, zero_mul, Real.exp_zero]
    rw [hden]
  · have hn : -gamma ≠ 0 := neg_ne_zero.mpr h
    rw [wfScale_of_ne_zero hn, wfScale_of_ne_zero h, wfScale_of_ne_zero h, wfSpeed_def,
      wfSpeed_def, hden, show 2 * -gamma = -(2 * gamma) by ring, div_neg]
    have h1 : Real.exp (2 * gamma * (1 - y)) * Real.exp (-(2 * gamma * (1 - y))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp (-(2 * gamma * y)) * Real.exp (2 * gamma * y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : Real.exp (-(2 * gamma)) * Real.exp (2 * gamma * y) =
        Real.exp (-(2 * gamma * (1 - y))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show -2 * -gamma * (1 - y) = 2 * gamma * (1 - y) by ring,
      show -(2 * gamma) * (1 - y) = -(2 * gamma * (1 - y)) by ring,
      show -2 * gamma * 1 = -(2 * gamma) by ring,
      show -2 * gamma * y = -(2 * gamma * y) by ring]
    field_simp [hy0, hy1, mul_ne_zero two_ne_zero h]
    linear_combination h1 - h2 + h3

/-- Reversal symmetry $G_{-\gamma}(1 - x, 1 - y) = G_\gamma(x, y)$ of the Wright-Fisher
Green's function on $(0, 1)^2$. -/
theorem wfGreen_neg_one_sub (gamma : ℝ) {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    wfGreen (-gamma) (1 - x) (1 - y) = wfGreen gamma x y := by
  have hdual : 1 - wfFixationProb (-gamma) (1 - x) = wfFixationProb gamma x := by
    simpa only [neg_neg] using one_sub_wfFixationProb_one_sub (-gamma) x
  have hdual' : wfFixationProb (-gamma) (1 - x) = 1 - wfFixationProb gamma x := by
    linarith [hdual]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hlt' : 1 - y < 1 - x := by linarith
    have hss1 := wfScale_neg_one_sub_mul_wfSpeed gamma hy
    rw [wfGreen_eq_of_gt hlt', wfGreen_eq_of_le hlt.le, wfScale_zero_arg, sub_zero, hdual]
    calc
      2 * wfFixationProb gamma x * wfScale (-gamma) (1 - y) * wfSpeed (-gamma) (1 - y)
          = 2 * wfFixationProb gamma x *
              (wfScale (-gamma) (1 - y) * wfSpeed (-gamma) (1 - y)) := by ring
      _ = 2 * wfFixationProb gamma x *
            ((wfScale gamma 1 - wfScale gamma y) * wfSpeed gamma y) := by rw [hss1]
      _ = 2 * wfFixationProb gamma x * (wfScale gamma 1 - wfScale gamma y) *
            wfSpeed gamma y := by ring
  · have hx' : 1 - x ∈ Ioo 0 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
    have hss2 : (wfScale (-gamma) 1 - wfScale (-gamma) (1 - x)) * wfSpeed (-gamma) (1 - x) =
        wfScale gamma x * wfSpeed gamma x := by
      simpa only [neg_neg, sub_sub_cancel] using
        (wfScale_neg_one_sub_mul_wfSpeed (-gamma) hx').symm
    rw [wfGreen_eq_of_le le_rfl, wfGreen_eq_of_le le_rfl, hdual']
    have hdiag : (1 - wfFixationProb gamma x) * wfScale gamma x =
        wfFixationProb gamma x * (wfScale gamma 1 - wfScale gamma x) := by
      rw [wfFixationProb_eq_scale_div]
      have hs1 : wfScale gamma 1 ≠ 0 := wfScale_one_ne_zero gamma
      field_simp [hs1]
    calc
      2 * (1 - wfFixationProb gamma x) * (wfScale (-gamma) 1 - wfScale (-gamma) (1 - x)) *
          wfSpeed (-gamma) (1 - x)
          = 2 * (1 - wfFixationProb gamma x) *
              ((wfScale (-gamma) 1 - wfScale (-gamma) (1 - x)) * wfSpeed (-gamma) (1 - x)) := by
            ring
      _ = 2 * ((1 - wfFixationProb gamma x) * wfScale gamma x) * wfSpeed gamma x := by
            rw [hss2]; ring
      _ = 2 * (wfFixationProb gamma x * (wfScale gamma 1 - wfScale gamma x)) *
            wfSpeed gamma x := by rw [hdiag]
      _ = 2 * wfFixationProb gamma x * (wfScale gamma 1 - wfScale gamma x) *
            wfSpeed gamma x := by ring
  · have hle' : 1 - x ≤ 1 - y := by linarith
    have hy' : 1 - y ∈ Ioo 0 1 := ⟨sub_pos.mpr hy.2, sub_lt_self 1 hy.1⟩
    have hss2 : (wfScale (-gamma) 1 - wfScale (-gamma) (1 - y)) * wfSpeed (-gamma) (1 - y) =
        wfScale gamma y * wfSpeed gamma y := by
      simpa only [neg_neg, sub_sub_cancel] using
        (wfScale_neg_one_sub_mul_wfSpeed (-gamma) hy').symm
    rw [wfGreen_eq_of_le hle', wfGreen_eq_of_gt hgt, wfScale_zero_arg, sub_zero, hdual']
    calc
      2 * (1 - wfFixationProb gamma x) * (wfScale (-gamma) 1 - wfScale (-gamma) (1 - y)) *
          wfSpeed (-gamma) (1 - y)
          = 2 * (1 - wfFixationProb gamma x) *
              ((wfScale (-gamma) 1 - wfScale (-gamma) (1 - y)) * wfSpeed (-gamma) (1 - y)) := by
            ring
      _ = 2 * (1 - wfFixationProb gamma x) * (wfScale gamma y * wfSpeed gamma y) := by rw [hss2]
      _ = 2 * (1 - wfFixationProb gamma x) * wfScale gamma y * wfSpeed gamma y := by ring

end WrightFisherDiffusion

section BoundaryDetailedBalance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Embedded boundary transition rate $h_{uv}(x) = \lambda_{uv} q_{\gamma_{uv}}(x)$ ($u \ne v$). -/
@[expose] noncomputable def embeddedRate (lam gamma : V → V → ℝ) (x : ℝ) (u v : V) : ℝ :=
  if u = v then 0 else lam u v * wfFixationProb (gamma u v) x

/-- Infinitesimal generator $\mathcal{H}_x$ of the embedded continuous-time Markov chain on
$\partial D$ with suppressed polymorphic excursions. -/
@[expose] noncomputable def embeddedGenerator (lam gamma : V → V → ℝ) (x : ℝ) (u v : V) : ℝ :=
  if u = v then
    -(∑ w ∈ Finset.univ.erase u, embeddedRate lam gamma x u w) / x
  else
    embeddedRate lam gamma x u v / x

/-- Detailed-balance stationary probability distribution $(\eta_u^x)_{u \in \mathcal{V}}$ on
$\partial D$ (`def:detailed_balance`). -/
structure IsBoundaryDetailedBalance (lam gamma : V → V → ℝ) (x : ℝ) (eta : V → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ eta u
  sum_one : ∑ u : V, eta u = 1
  balance : ∀ u v, u ≠ v →
    eta u * embeddedRate lam gamma x u v = eta v * embeddedRate lam gamma x v u

lemma IsBoundaryDetailedBalance.balance_raw {lam gamma : V → V → ℝ} {x : ℝ} {eta : V → ℝ}
    (h : IsBoundaryDetailedBalance lam gamma x eta) {u v : V} (huv : u ≠ v) :
    eta u * lam u v * wfFixationProb (gamma u v) x =
      eta v * lam v u * wfFixationProb (gamma v u) x := by
  have hb := h.balance u v huv
  simp only [embeddedRate, huv, huv.symm, ↓reduceIte] at hb
  linarith

/-- Any detailed-balance measure $\eta^x$ is a stationary distribution for the embedded Markov
chain generator $\mathcal{H}_x$, i.e. $\sum_u \eta_u^x (\mathcal{H}_x)_{uv} = 0$. -/
theorem IsBoundaryDetailedBalance.stationary_embeddedGenerator
    {lam gamma : V → V → ℝ} {x : ℝ} {eta : V → ℝ}
    (h : IsBoundaryDetailedBalance lam gamma x eta) (v : V) :
    ∑ u : V, eta u * embeddedGenerator lam gamma x u v = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  simp only [embeddedGenerator, ↓reduceIte]
  have h_off : ∑ u ∈ Finset.univ.erase v,
      eta u * (if u = v then -(∑ w ∈ Finset.univ.erase u, embeddedRate lam gamma x u w) / x
        else embeddedRate lam gamma x u v / x) =
      ∑ u ∈ Finset.univ.erase v, eta v * embeddedRate lam gamma x v u / x := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    simp only [huv, ↓reduceIte]
    rw [mul_div_assoc', h.balance u v huv]
  rw [h_off, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- On an irreducible reversible mutation graph with $x \in (0, 1)$, every vertex carries strictly
positive detailed-balance weight $\eta_u^x > 0$. -/
theorem IsBoundaryDetailedBalance.pos_of_irreducible
    {lam gamma : V → V → ℝ} (hm : IsIrreducibleReversibleMutation lam)
    {x : ℝ} (hx : x ∈ Ioo 0 1) {eta : V → ℝ}
    (h : IsBoundaryDetailedBalance lam gamma x eta) (u : V) :
    0 < eta u := by
  have hex : ∃ w : V, 0 < eta w := by
    by_contra! hall
    have hsum : ∑ w : V, eta w ≤ 0 := Finset.sum_nonpos fun w _ ↦ hall w
    linarith [h.sum_one]
  obtain ⟨w, hw⟩ := hex
  have hreach := hm.irreducible w u
  induction hreach with
  | refl => exact hw
  | @tail a b _ hab ih =>
    have hb := h.balance a b hab.1
    simp only [embeddedRate, hab.1, hab.1.symm, ↓reduceIte] at hb
    have hq_ab : 0 < wfFixationProb (gamma a b) x := wfFixationProb_pos hx.1
    have hq_ba : 0 < wfFixationProb (gamma b a) x := wfFixationProb_pos hx.1
    have hlam_ba : 0 < lam b a := (hm.reversible a b hab.1).mp hab.2
    have hpos : 0 < eta b * (lam b a * wfFixationProb (gamma b a) x) := by
      rw [← hb]
      exact mul_pos ih (mul_pos hab.2 hq_ab)
    exact pos_of_mul_pos_left hpos (mul_nonneg hlam_ba.le hq_ba.le)

/-- Uniqueness of the boundary detailed-balance probability measure $\eta^x$ on an irreducible
reversible graph for $x \in (0, 1)$. -/
theorem IsBoundaryDetailedBalance.unique_of_irreducible
    {lam gamma : V → V → ℝ} (hm : IsIrreducibleReversibleMutation lam)
    {x : ℝ} (hx : x ∈ Ioo 0 1) {eta1 eta2 : V → ℝ}
    (h1 : IsBoundaryDetailedBalance lam gamma x eta1)
    (h2 : IsBoundaryDetailedBalance lam gamma x eta2) :
    eta1 = eta2 := by
  ext u
  by_cases hV : Nonempty V
  · obtain ⟨u₀⟩ := hV
    have hratio : ∀ v : V, eta1 v * eta2 u₀ = eta2 v * eta1 u₀ := by
      intro v
      have hreach := hm.irreducible u₀ v
      induction hreach with
      | refl => ring
      | @tail a b _ hab ih =>
        have hb1 := h1.balance a b hab.1
        have hb2 := h2.balance a b hab.1
        simp only [embeddedRate, hab.1, hab.1.symm, ↓reduceIte] at hb1 hb2
        have hpos : lam b a * wfFixationProb (gamma b a) x ≠ 0 :=
          (mul_pos ((hm.reversible a b hab.1).mp hab.2) (wfFixationProb_pos hx.1)).ne'
        have hstep : eta1 b * eta2 a = eta2 b * eta1 a := by
          apply mul_right_cancel₀ hpos
          calc
            eta1 b * eta2 a * (lam b a * wfFixationProb (gamma b a) x)
                = (eta1 b * (lam b a * wfFixationProb (gamma b a) x)) * eta2 a := by ring
            _ = (eta1 a * (lam a b * wfFixationProb (gamma a b) x)) * eta2 a := by rw [← hb1]
            _ = eta1 a * (eta2 a * (lam a b * wfFixationProb (gamma a b) x)) := by ring
            _ = eta1 a * (eta2 b * (lam b a * wfFixationProb (gamma b a) x)) := by rw [hb2]
            _ = eta2 b * eta1 a * (lam b a * wfFixationProb (gamma b a) x) := by ring
        have ha1 : eta1 a ≠ 0 := (h1.pos_of_irreducible hm hx a).ne'
        apply mul_right_cancel₀ ha1
        calc
          eta1 b * eta2 u₀ * eta1 a = (eta1 b * eta2 a) * (eta1 u₀ / eta2 u₀) * eta2 u₀ := by
            have hu2 : eta2 u₀ ≠ 0 := (h2.pos_of_irreducible hm hx u₀).ne'
            field_simp [hu2]
            linear_combination eta1 b * ih
          _ = (eta2 b * eta1 a) * (eta1 u₀ / eta2 u₀) * eta2 u₀ := by rw [hstep]
          _ = eta2 b * eta1 u₀ * eta1 a := by
            have hu2 : eta2 u₀ ≠ 0 := (h2.pos_of_irreducible hm hx u₀).ne'
            field_simp [hu2]
    have hsum : (∑ v : V, eta1 v) * eta2 u₀ = (∑ v : V, eta2 v) * eta1 u₀ := by
      simp_rw [Finset.sum_mul, hratio]
    rw [h1.sum_one, h2.sum_one, one_mul, one_mul] at hsum
    have hu := hratio u
    rw [hsum] at hu
    exact mul_right_cancel₀ (h1.pos_of_irreducible hm hx u₀).ne' hu
  · exact False.elim (hV ⟨u⟩)

/-- Explicit existence of a boundary detailed-balance measure $\eta^x$ for symmetric mutation
rates $\lambda_{uv} = \lambda_{vu}$ and static fitness-landscape selection $\gamma_{uv} =
F_v - F_u$, given by $\eta_u^x = e^{2 F_u (1 - x)} / \sum_w e^{2 F_w (1 - x)}$. -/
theorem IsBoundaryDetailedBalance.exists_of_fitnessLandscape [Nonempty V]
    {lam : V → V → ℝ} (hsymm : ∀ u v, lam u v = lam v u)
    (F : V → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsBoundaryDetailedBalance lam (fitnessSelection F) x
      (fun u ↦ Real.exp (2 * F u * (1 - x)) / ∑ w : V, Real.exp (2 * F w * (1 - x))) := by
  have hZ : 0 < ∑ w : V, Real.exp (2 * F w * (1 - x)) :=
    Finset.sum_pos (fun w _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun u ↦ div_nonneg (Real.exp_pos _).le hZ.le, ?_, fun u v huv ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hZ.ne']
  · simp only [embeddedRate, huv, huv.symm, ↓reduceIte]
    have hanti : fitnessSelection F v u = -fitnessSelection F u v :=
      isAntisymmetricSelection_fitnessSelection F v u
    have hq_div : wfFixationProb (fitnessSelection F u v) x /
        wfFixationProb (fitnessSelection F v u) x =
        Real.exp (2 * (F v - F u) * (1 - x)) := by
      rw [hanti]
      exact wfFixationProb_div_neg hx.1
    have hq : wfFixationProb (fitnessSelection F u v) x =
        wfFixationProb (fitnessSelection F v u) x * Real.exp (2 * (F v - F u) * (1 - x)) := by
      rw [mul_comm]
      exact (div_eq_iff (wfFixationProb_pos hx.1).ne').mp hq_div
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hZ.ne' hZ.ne']
    rw [hsymm u v, hq]
    have hexp : Real.exp (2 * F u * (1 - x)) * Real.exp (2 * (F v - F u) * (1 - x)) =
        Real.exp (2 * F v * (1 - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (2 * F u * (1 - x)) *
          (lam v u * (wfFixationProb (fitnessSelection F v u) x *
            Real.exp (2 * (F v - F u) * (1 - x)))) *
          ∑ w : V, Real.exp (2 * F w * (1 - x))
          = (Real.exp (2 * F u * (1 - x)) * Real.exp (2 * (F v - F u) * (1 - x))) *
              (lam v u * wfFixationProb (fitnessSelection F v u) x *
                ∑ w : V, Real.exp (2 * F w * (1 - x))) := by ring
      _ = Real.exp (2 * F v * (1 - x)) *
            (lam v u * wfFixationProb (fitnessSelection F v u) x) *
            ∑ w : V, Real.exp (2 * F w * (1 - x)) := by rw [hexp]; ring

/-- Matrix representation of the embedded boundary continuous-time Markov chain generator
$\mathcal{H}_x$. -/
@[expose] noncomputable def embeddedGeneratorMatrix (lam gamma : V → V → ℝ) (x : ℝ) :
    Matrix V V ℝ :=
  Matrix.of (embeddedGenerator lam gamma x)

@[simp]
lemma embeddedGeneratorMatrix_apply (lam gamma : V → V → ℝ) (x : ℝ) (u v : V) :
    embeddedGeneratorMatrix lam gamma x u v = embeddedGenerator lam gamma x u v := rfl

/-- For nonnegative mutation rates and entry frequency $x \in (0, 1)$, the embedded boundary
generator matrix $\mathcal{H}_x$ is a conservative finite-state Markov generator. -/
theorem isMarkovGenerator_embeddedGeneratorMatrix {lam gamma : V → V → ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (embeddedGeneratorMatrix lam gamma x).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun u v huv ↦ ?_, fun u ↦ ?_⟩
  · simp only [embeddedGeneratorMatrix_apply, embeddedGenerator, embeddedRate, huv, ↓reduceIte]
    exact div_nonneg (mul_nonneg (hlam u v) (wfFixationProb_nonneg hx.1.le)) hx.1.le
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [embeddedGeneratorMatrix_apply, embeddedGenerator, ↓reduceIte]
    have hsum : ∑ v ∈ Finset.univ.erase u,
        (if u = v then -(∑ w ∈ Finset.univ.erase u, embeddedRate lam gamma x u w) / x
          else embeddedRate lam gamma x u v / x) =
        ∑ v ∈ Finset.univ.erase u, embeddedRate lam gamma x u v / x := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      simp only [huv, ↓reduceIte]
    rw [hsum, ← Finset.sum_div]
    ring

/-- Every boundary detailed-balance measure $\eta^x$ is reversible for the embedded Markov
generator matrix $\mathcal{H}_x$. -/
theorem IsBoundaryDetailedBalance.isReversibleMeasure_embeddedGeneratorMatrix
    {lam gamma : V → V → ℝ} {x : ℝ} {eta : V → ℝ}
    (h : IsBoundaryDetailedBalance lam gamma x eta) :
    ProbabilityTheory.IsReversibleMeasure (embeddedGeneratorMatrix lam gamma x) eta := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]
  intro u v
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [embeddedGeneratorMatrix_apply, embeddedGenerator, huv, Ne.symm huv, ↓reduceIte]
    rw [← mul_div_assoc, ← mul_div_assoc, h.balance u v huv]

/-- Every boundary detailed-balance measure $\eta^x$ is reversible for the continuous-time Markov
semigroup $\exp(t \mathcal{H}_x)$ at every time $t \in \mathbb{R}$. -/
theorem IsBoundaryDetailedBalance.isReversibleMeasure_exp_embeddedGeneratorMatrix
    {lam gamma : V → V → ℝ} {x : ℝ} {eta : V → ℝ}
    (h : IsBoundaryDetailedBalance lam gamma x eta) (t : ℝ) :
    ProbabilityTheory.IsReversibleMeasure
      (NormedSpace.exp (t • embeddedGeneratorMatrix lam gamma x)) eta :=
  Matrix.isReversibleMeasure_exp_smul h.isReversibleMeasure_embeddedGeneratorMatrix t

/-- Every boundary detailed-balance measure $\eta^x$ is stationary for the continuous-time Markov
semigroup $\exp(t \mathcal{H}_x)$ at every time $t \in \mathbb{R}$. -/
theorem IsBoundaryDetailedBalance.isStationaryMeasure_exp_embeddedGeneratorMatrix
    {lam gamma : V → V → ℝ} (hlam : ∀ u v, 0 ≤ lam u v) {x : ℝ} (hx : x ∈ Ioo 0 1)
    {eta : V → ℝ} (h : IsBoundaryDetailedBalance lam gamma x eta) (t : ℝ) :
    ProbabilityTheory.IsStationaryMeasure
      (NormedSpace.exp (t • embeddedGeneratorMatrix lam gamma x)) eta :=
  (isMarkovGenerator_embeddedGeneratorMatrix hlam hx).isStationaryMeasure_of_isReversibleMeasure
    h.isReversibleMeasure_embeddedGeneratorMatrix t

/-- Sharp existence of a boundary detailed-balance measure $\eta^x$ whenever the mutation rates
satisfy detailed balance $\pi_u \lambda_{uv} = \pi_v \lambda_{vu}$ with respect to a strictly
positive vertex weight $\pi$ and directional selection is induced by a static fitness landscape
$\gamma_{uv} = F_v - F_u$. -/
theorem IsBoundaryDetailedBalance.exists_of_reversibleMutation_fitnessLandscape [Nonempty V]
    {lam : V → V → ℝ} {pi : V → ℝ} (hpi_pos : ∀ u, 0 < pi u)
    (hrev : ∀ u v, u ≠ v → pi u * lam u v = pi v * lam v u)
    (F : V → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsBoundaryDetailedBalance lam (fitnessSelection F) x
      (fun u ↦ pi u * Real.exp (2 * F u * (1 - x)) /
        ∑ w : V, pi w * Real.exp (2 * F w * (1 - x))) := by
  have hZ : 0 < ∑ w : V, pi w * Real.exp (2 * F w * (1 - x)) :=
    Finset.sum_pos (fun w _ ↦ mul_pos (hpi_pos w) (Real.exp_pos _)) Finset.univ_nonempty
  refine ⟨fun u ↦ div_nonneg (mul_nonneg (hpi_pos u).le (Real.exp_pos _).le) hZ.le, ?_,
    fun u v huv ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hZ.ne']
  · simp only [embeddedRate, huv, huv.symm, ↓reduceIte]
    have hanti : fitnessSelection F v u = -fitnessSelection F u v :=
      isAntisymmetricSelection_fitnessSelection F v u
    have hq_div : wfFixationProb (fitnessSelection F u v) x /
        wfFixationProb (fitnessSelection F v u) x =
        Real.exp (2 * (F v - F u) * (1 - x)) := by
      rw [hanti]
      exact wfFixationProb_div_neg hx.1
    have hq : wfFixationProb (fitnessSelection F u v) x =
        wfFixationProb (fitnessSelection F v u) x * Real.exp (2 * (F v - F u) * (1 - x)) := by
      rw [mul_comm]
      exact (div_eq_iff (wfFixationProb_pos hx.1).ne').mp hq_div
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hZ.ne' hZ.ne']
    rw [hq]
    have hbal := hrev u v huv
    have hexp : Real.exp (2 * F u * (1 - x)) * Real.exp (2 * (F v - F u) * (1 - x)) =
        Real.exp (2 * F v * (1 - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      pi u * Real.exp (2 * F u * (1 - x)) *
          (lam u v * (wfFixationProb (fitnessSelection F v u) x *
            Real.exp (2 * (F v - F u) * (1 - x)))) *
          ∑ w : V, pi w * Real.exp (2 * F w * (1 - x))
          = (pi u * lam u v) *
              (Real.exp (2 * F u * (1 - x)) * Real.exp (2 * (F v - F u) * (1 - x))) *
              (wfFixationProb (fitnessSelection F v u) x *
                ∑ w : V, pi w * Real.exp (2 * F w * (1 - x))) := by ring
      _ = (pi v * lam v u) * Real.exp (2 * F v * (1 - x)) *
            (wfFixationProb (fitnessSelection F v u) x *
              ∑ w : V, pi w * Real.exp (2 * F w * (1 - x))) := by rw [hbal, hexp]
      _ = pi v * Real.exp (2 * F v * (1 - x)) *
            (lam v u * wfFixationProb (fitnessSelection F v u) x) *
            ∑ w : V, pi w * Real.exp (2 * F w * (1 - x)) := by ring

end BoundaryDetailedBalance

section DetailedBalanceCounterexamples

/-- On a 3-cycle with symmetric unit mutation rates and cyclic anti-symmetric selection, no
boundary detailed-balance measure exists for any $x \in (0, 1)$, demonstrating that
irreducible reversible mutation support and anti-symmetric selection alone do not imply
detailed balance. -/
theorem no_boundaryDetailedBalance_threeCycle_cyclicSelection {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ∃ (lam gamma : Fin 3 → Fin 3 → ℝ),
      IsIrreducibleReversibleMutation lam ∧
      (∀ u v, lam u v = lam v u) ∧
      IsAntisymmetricSelection gamma ∧
      ¬ ∃ eta : Fin 3 → ℝ, IsBoundaryDetailedBalance lam gamma x eta := by
  let lam : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
  let gamma : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1
    else if (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2) then -1
    else 0
  have hm : IsIrreducibleReversibleMutation lam := by
    refine ⟨fun u ↦ by simp [lam], fun u v ↦ ?_, fun u ↦ ?_, fun u v huv ↦ ?_, fun u v ↦ ?_⟩
    · dsimp only [lam]; split_ifs <;> norm_num
    · rw [totalMutationRate_def, Finset.sum_erase_eq_sub (Finset.mem_univ u)]
      fin_cases u <;> simp [lam, Fin.sum_univ_three]
    · simp [lam, huv, huv.symm]
    · by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨huv, by simp [lam, huv]⟩
  refine ⟨lam, gamma, hm, ?_, ?_, ?_⟩
  · intro u v
    by_cases huv : u = v <;> simp [lam, huv, eq_comm]
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [gamma]
  · rintro ⟨eta, heta⟩
    have h0_pos : 0 < eta 0 := heta.pos_of_irreducible hm hx 0
    have h1_pos : 0 < eta 1 := heta.pos_of_irreducible hm hx 1
    have h2_pos : 0 < eta 2 := heta.pos_of_irreducible hm hx 2
    have h01 : eta 0 * wfFixationProb 1 x = eta 1 * wfFixationProb (-1) x := by
      have h := heta.balance_raw (by decide : (0 : Fin 3) ≠ 1)
      simpa [lam, gamma] using h
    have h12 : eta 1 * wfFixationProb 1 x = eta 2 * wfFixationProb (-1) x := by
      have h := heta.balance_raw (by decide : (1 : Fin 3) ≠ 2)
      simpa [lam, gamma] using h
    have h20 : eta 2 * wfFixationProb 1 x = eta 0 * wfFixationProb (-1) x := by
      have h := heta.balance_raw (by decide : (2 : Fin 3) ≠ 0)
      simpa [lam, gamma] using h
    have hq_pos : 0 < wfFixationProb 1 x := wfFixationProb_pos hx.1
    have hq_neg : 0 < wfFixationProb (-1) x := wfFixationProb_pos hx.1
    have hratio : wfFixationProb 1 x / wfFixationProb (-1) x = Real.exp (2 * 1 * (1 - x)) :=
      wfFixationProb_div_neg hx.1
    have hexp_gt : 1 < Real.exp (2 * 1 * (1 - x)) :=
      Real.one_lt_exp_iff.mpr (by linarith [hx.2])
    have hq_lt : wfFixationProb (-1) x < wfFixationProb 1 x :=
      (one_lt_div hq_neg).mp (hratio.symm ▸ hexp_gt)
    have hlt01 : eta 0 < eta 1 := by
      have : eta 0 * wfFixationProb 1 x < eta 1 * wfFixationProb 1 x := by
        rw [h01]; exact mul_lt_mul_of_pos_left hq_lt h1_pos
      exact lt_of_mul_lt_mul_right this hq_pos.le
    have hlt12 : eta 1 < eta 2 := by
      have : eta 1 * wfFixationProb 1 x < eta 2 * wfFixationProb 1 x := by
        rw [h12]; exact mul_lt_mul_of_pos_left hq_lt h2_pos
      exact lt_of_mul_lt_mul_right this hq_pos.le
    have hlt20 : eta 2 < eta 0 := by
      have : eta 2 * wfFixationProb 1 x < eta 0 * wfFixationProb 1 x := by
        rw [h20]; exact mul_lt_mul_of_pos_left hq_lt h0_pos
      exact lt_of_mul_lt_mul_right this hq_pos.le
    linarith

/-- On a 3-cycle with neutral selection and asymmetric positive bidirectional mutation rates
($2$ clockwise, $1$ counterclockwise), no boundary detailed-balance measure exists for any
$x \in (0, 1)$. -/
theorem no_boundaryDetailedBalance_threeCycle_asymmetricMutation {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ∃ (lam : Fin 3 → Fin 3 → ℝ),
      IsIrreducibleReversibleMutation lam ∧
      ¬ ∃ eta : Fin 3 → ℝ, IsBoundaryDetailedBalance lam (fun _ _ ↦ 0) x eta := by
  let lam : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 2
    else if u = v then 0 else 1
  have hm : IsIrreducibleReversibleMutation lam := by
    refine ⟨fun u ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_, fun u v huv ↦ ?_, fun u v ↦ ?_⟩
    · fin_cases u <;> simp [lam]
    · fin_cases u <;> fin_cases v <;> simp [lam]
    · rw [totalMutationRate_def, Finset.sum_erase_eq_sub (Finset.mem_univ u)]
      fin_cases u <;> simp [lam, Fin.sum_univ_three] <;> norm_num
    · fin_cases u <;> fin_cases v <;> simp [lam] at huv ⊢
    · by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨huv, ?_⟩
        fin_cases u <;> fin_cases v <;> simp [lam] at huv ⊢
  refine ⟨lam, hm, ?_⟩
  rintro ⟨eta, heta⟩
  have h0_pos : 0 < eta 0 := heta.pos_of_irreducible hm hx 0
  have h01 : eta 0 * 2 * x = eta 1 * 1 * x := by
    have h := heta.balance_raw (by decide : (0 : Fin 3) ≠ 1)
    simpa [lam] using h
  have h12 : eta 1 * 2 * x = eta 2 * 1 * x := by
    have h := heta.balance_raw (by decide : (1 : Fin 3) ≠ 2)
    simpa [lam] using h
  have h20 : eta 2 * 2 * x = eta 0 * 1 * x := by
    have h := heta.balance_raw (by decide : (2 : Fin 3) ≠ 0)
    simpa [lam] using h
  have e01 : eta 0 * 2 = eta 1 := by
    have := mul_right_cancel₀ hx.1.ne' h01
    linarith
  have e12 : eta 1 * 2 = eta 2 := by
    have := mul_right_cancel₀ hx.1.ne' h12
    linarith
  have e20 : eta 2 * 2 = eta 0 := by
    have := mul_right_cancel₀ hx.1.ne' h20
    linarith
  linarith

end DetailedBalanceCounterexamples

end Papers.arxiv_2302_07542
