module

/- Source paper attribution (adapted work):
   Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen,
   "Causal Entropy and Information Gain for Measuring Causal Control",
   arXiv:2309.07703 (v1, 2023), https://arxiv.org/abs/2309.07703
   Copyright © 2023 Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and
   Thijs van Ommen.
   Source licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Structural Causal Models, Atomic Interventions, Total Causal Effect, and Base-2 Entropy

Formalization of Section 2 of
Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen,
*Causal Entropy and Information Gain for Measuring Causal Control* (`arXiv:2309.07703v1`).

## Main declarations

- `Papers.arxiv_2309_07703.StructuralCausalModel`: discrete structural causal model bundling a
  finite directed acyclic causal graph $G^{\mathcal{C}}$ on endogenous variables $V$, finite
  exogenous noise ranges, structural assignments $f_{X_i}(\mathrm{PA}_{X_i}, N_{X_i})$, and
  independent marginal noise distributions $p_{N_{X_i}}$.
- `Papers.arxiv_2309_07703.StructuralCausalModel.evalNoise`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.existsUnique_structural_solution`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.jointNoiseDist`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.entailedDist`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.entailedMarginal`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.entailedPairDist`:
  entailed joint and marginal distributions $p^{\mathcal{C}}_{\mathbf{X}}$ and
  $p^{\mathcal{C}}_{X_i}$.
- `Papers.arxiv_2309_07703.StructuralCausalModel.atomicIntervention`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.intervenedEval`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.postInterventionDist`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.postInterventionMarginal`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.postInterventionDist_eq_map_intervenedEval`:
  atomic intervention $\mathrm{do}(X_i = x)$, post-atomic-intervention SCM
  $\mathcal{C}^{\mathrm{do}(X_i = x)}$, and post-intervention distribution
  $p^{\mathrm{do}(X_i = x)}$.
- `Papers.arxiv_2309_07703.StructuralCausalModel.HasTotalCausalEffect`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.HasTotalCausalEffect.reflTransGen`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.HasTotalCausalEffect.not_symm`:
  total causal effect $X \to Y$ and DAG reachability and asymmetry of total causal effect.
- `Papers.arxiv_2309_07703.shannonEntropyBits`,
  `Papers.arxiv_2309_07703.shannonEntropyBits_eq_neg_sum_logb`,
  `Papers.arxiv_2309_07703.condEntropyPointwiseBits`,
  `Papers.arxiv_2309_07703.condEntropyBits`,
  `Papers.arxiv_2309_07703.condEntropyBits_eq_joint_sub_fst`:
  base-$2$ Shannon entropy $H(X)$ and conditional entropy $H(Y \mid X)$.
- `Papers.arxiv_2309_07703.mutualInfoKLBits`, `Papers.arxiv_2309_07703.mutualInfoBits`,
  `Papers.arxiv_2309_07703.mutualInfoKLBits_eq_mutualInfoBits`,
  `Papers.arxiv_2309_07703.mutualInfoBits_eq_fst_sub_cond_swap`,
  `Papers.arxiv_2309_07703.mutualInfoBits_comm`,
  `Papers.arxiv_2309_07703.mutualInfoBits_nonneg`:
  base-$2$ mutual information $I(X; Y)$ via KL divergence and via expected entropy reduction, and
  their equivalence.

## Source correspondence

- Definition 1 (`ecai23_article.tex:137-150`):
  `Papers.arxiv_2309_07703.StructuralCausalModel`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.jointNoiseDist`
- Definition 2 (`ecai23_article.tex:159-164`):
  `Papers.arxiv_2309_07703.StructuralCausalModel.evalNoise`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.existsUnique_structural_solution`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.entailedDist`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.entailedMarginal`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.entailedMarginal_apply_eq_sum`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.entailedPairDist`
- Definition 3 (`ecai23_article.tex:175-187`):
  `Papers.arxiv_2309_07703.StructuralCausalModel.atomicIntervention`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.intervenedEval`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.postInterventionDist`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.postInterventionMarginal`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.postInterventionDist_eq_map_intervenedEval`
- Definition 4 (`ecai23_article.tex:192-195`):
  `Papers.arxiv_2309_07703.StructuralCausalModel.HasTotalCausalEffect`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.HasTotalCausalEffect.reflTransGen`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.HasTotalCausalEffect.not_symm`
- Definition 5, Eq. (1), Eq. (2) (`ecai23_article.tex:208-224`):
  `Papers.arxiv_2309_07703.shannonEntropyBits`,
  `Papers.arxiv_2309_07703.shannonEntropyBits_eq_neg_sum_logb`,
  `Papers.arxiv_2309_07703.condEntropyPointwiseBits`,
  `Papers.arxiv_2309_07703.condEntropyBits`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.varEntropy`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.varCondEntropyPointwise`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.varCondEntropy`
- Definition 6, Eq. (3), Eq. (4) (`ecai23_article.tex:244-258`):
  `Papers.arxiv_2309_07703.mutualInfoKLBits`,
  `Papers.arxiv_2309_07703.mutualInfoBits`,
  `Papers.arxiv_2309_07703.mutualInfoKLBits_eq_mutualInfoBits`,
  `Papers.arxiv_2309_07703.mutualInfoBits_eq_fst_sub_cond_swap`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.varMutualInfo`,
  `Papers.arxiv_2309_07703.StructuralCausalModel.varMutualInfo_eq_varEntropy_sub_varCondEntropy`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Function Relation

namespace Papers.«arxiv_2309_07703»

open InformationTheory

/-! ### Structural Causal Models, Entailed Distributions, and Interventions -/

universe u

/-- A discrete *Structural Causal Model (SCM)*
$\mathcal{C} = (\mathbf{X}, \mathbf{N}, S, p_{\mathbf{N}})$ over a type $V$ of endogenous variable
indices with finite value ranges $R : V \to \mathrm{Type}\ u$. Each endogenous variable $i \in V$
has an exogenous noise variable $N_{X_i}$ taking values in a finite range `NoiseRange i` with
distribution `noiseDist i`, parents $\mathrm{PA}_{X_i} = G^{\mathcal{C}}.\mathrm{inNeighborSet}\ i$
in a directed acyclic causal graph `graph`, and deterministic structural assignment
$f_{X_i} : R_{\mathrm{PA}_{X_i}} \times R_{N_{X_i}} \to R_{X_i}$. -/
structure StructuralCausalModel (V : Type u) [Fintype V] (R : V → Type u) where
  /-- Range $R_{N_{X_i}}$ of the exogenous noise variable $N_{X_i}$ for each $i \in V$. -/
  NoiseRange : V → Type u
  /-- Each exogenous noise variable has finite range. -/
  [instFintypeNoiseRange : ∀ i, Fintype (NoiseRange i)]
  /-- The causal graph $G^{\mathcal{C}} = (V, E)$ with edges $(p, i)$ for
  $p \in \mathrm{PA}_{X_i}$. -/
  graph : Digraph V
  /-- The causal graph $G^{\mathcal{C}}$ is a directed acyclic graph (DAG). -/
  isAcyclic : graph.IsAcyclic
  /-- Structural assignment $f_{X_i} : R_{\mathrm{PA}_{X_i}} \times R_{N_{X_i}} \to R_{X_i}$. -/
  assign : ∀ i : V, (∀ p : graph.inNeighborSet i, R p.1) → NoiseRange i → R i
  /-- Marginal distribution $p_{N_{X_i}}$ of the exogenous noise variable $N_{X_i}$; the joint noise
  distribution $p_{\mathbf{N}}$ is the independent product `PMF.pi noiseDist`. -/
  noiseDist : ∀ i : V, PMF (NoiseRange i)

instance instFintypeNoiseRange {V : Type u} [Fintype V] {R : V → Type u}
    (C : StructuralCausalModel V R) (i : V) : Fintype (C.NoiseRange i) :=
  C.instFintypeNoiseRange i

namespace StructuralCausalModel

variable {V : Type u} [Fintype V] {R : V → Type u}

/-- The parent-to-child adjacency relation `C.graph.Adj` of an SCM is well-founded. -/
theorem wellFounded_adj (C : StructuralCausalModel V R) : WellFounded C.graph.Adj := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp C.isAcyclic
  exact Subrelation.wf (fun {u v} huv ↦ hσ huv) (InvImage.wf σ wellFounded_lt)

/-- Directed reachability `ReflTransGen C.graph.Adj` in the acyclic causal graph of an SCM is
antisymmetric. -/
theorem reflTransGen_antisymm (C : StructuralCausalModel V R) {u v : V}
    (huv : ReflTransGen C.graph.Adj u v) (hvu : ReflTransGen C.graph.Adj v u) : u = v :=
  C.isAcyclic.eq_of_reflTransGen huv hvu

/-- Unique recursive evaluation of all endogenous variables $\mathbf{X}$ as a deterministic
function of a noise realization $\mathbf{n} \in \prod_{i \in V} R_{N_{X_i}}$ along the DAG
$G^{\mathcal{C}}$. -/
@[expose] def evalNoise (C : StructuralCausalModel V R) (n : ∀ i, C.NoiseRange i) : ∀ i, R i :=
  WellFounded.fix C.wellFounded_adj fun i rec ↦ C.assign i (fun p ↦ rec p.1 p.2) (n i)

/-- Definitional unfolding of `StructuralCausalModel.evalNoise`. -/
lemma evalNoise_def (C : StructuralCausalModel V R) (n : ∀ i, C.NoiseRange i) :
  C.evalNoise n =
    WellFounded.fix C.wellFounded_adj (fun i rec ↦ C.assign i (fun p ↦ rec p.1 p.2) (n i)) := rfl

/-- At every endogenous node $i \in V$, `C.evalNoise n i` satisfies the structural equation
$X_i = f_{X_i}(\mathrm{PA}_{X_i}, N_{X_i})$. -/
theorem evalNoise_apply (C : StructuralCausalModel V R)
    (n : ∀ i, C.NoiseRange i) (i : V) :
    C.evalNoise n i = C.assign i (fun p ↦ C.evalNoise n p.1) (n i) :=
  WellFounded.fix_eq C.wellFounded_adj (fun j rec ↦ C.assign j (fun p ↦ rec p.1 p.2) (n j)) i

/-- A profile `x : ∀ i, R i` satisfies all structural equations for noise realization `n` if and
only if `x = C.evalNoise n`. -/
theorem eq_evalNoise_iff (C : StructuralCausalModel V R) (n : ∀ i, C.NoiseRange i)
    (x : ∀ i, R i) :
    x = C.evalNoise n ↔ ∀ i : V, x i = C.assign i (fun p ↦ x p.1) (n i) := by
  refine ⟨fun h i ↦ by rw [h, C.evalNoise_apply], fun hx ↦ funext fun i ↦ ?_⟩
  refine C.wellFounded_adj.induction (C := fun j ↦ x j = C.evalNoise n j) i fun j ih ↦ ?_
  rw [hx j, C.evalNoise_apply]
  congr 1
  exact funext fun p ↦ ih p.1 p.2

/-- For every noise realization `n`, there exists a unique endogenous configuration `x : ∀ i, R i`
satisfying $x_i = f_{X_i}(x_{\mathrm{PA}_{X_i}}, n_i)$ for all $i \in V$. -/
theorem existsUnique_structural_solution (C : StructuralCausalModel V R)
    (n : ∀ i, C.NoiseRange i) :
    ∃! x : ∀ i, R i, ∀ i : V, x i = C.assign i (fun p ↦ x p.1) (n i) :=
  ⟨C.evalNoise n, fun i ↦ C.evalNoise_apply n i, fun x hx ↦ (C.eq_evalNoise_iff n x).mpr hx⟩

/-- The jointly independent exogenous noise distribution
$p_{\mathbf{N}} = \prod_{i \in V} p_{N_{X_i}}$ of an SCM. -/
@[expose] def jointNoiseDist (C : StructuralCausalModel V R) : PMF (∀ i, C.NoiseRange i) :=
  PMF.pi C.noiseDist

/-- Definitional unfolding of `StructuralCausalModel.jointNoiseDist`. -/
lemma jointNoiseDist_def (C : StructuralCausalModel V R) :
    C.jointNoiseDist = PMF.pi C.noiseDist := rfl

/-- Pointwise evaluation of `C.jointNoiseDist` as the product $\prod_{i \in V} p_{N_{X_i}}(n_i)$. -/
@[simp, grind =] lemma jointNoiseDist_apply (C : StructuralCausalModel V R)
    (n : ∀ i, C.NoiseRange i) :
    C.jointNoiseDist n = ∏ i : V, C.noiseDist i (n i) := rfl

/-- The joint distribution $p^{\mathcal{C}}_{\mathbf{X}}$ over the endogenous variables $\mathbf{X}$
entailed by an SCM $\mathcal{C}$. -/
@[expose] def entailedDist (C : StructuralCausalModel V R) : PMF (∀ i, R i) :=
  C.jointNoiseDist.map C.evalNoise

/-- Definitional unfolding of `StructuralCausalModel.entailedDist`. -/
lemma entailedDist_def (C : StructuralCausalModel V R) :
    C.entailedDist = C.jointNoiseDist.map C.evalNoise := rfl

/-- Uniqueness characterization of `C.entailedDist`: any map
$\Phi : (\prod_i R_{N_{X_i}}) \to (\prod_i R_{X_i})$ satisfying the structural assignments
$X_i = f_{X_i}(\mathrm{PA}_{X_i}, N_{X_i})$ induces the entailed distribution
$p^{\mathcal{C}}_{\mathbf{X}}$. -/
theorem map_jointNoiseDist_eq_entailedDist_of_structural (C : StructuralCausalModel V R)
    {Φ : (∀ i, C.NoiseRange i) → (∀ i, R i)}
    (hΦ : ∀ (n : ∀ i, C.NoiseRange i) (i : V), Φ n i = C.assign i (fun p ↦ Φ n p.1) (n i)) :
    C.jointNoiseDist.map Φ = C.entailedDist := by
  have hfun : Φ = C.evalNoise := funext fun n ↦ (C.eq_evalNoise_iff n (Φ n)).mpr (hΦ n)
  rw [hfun, C.entailedDist_def]

/-- For a given endogenous variable $X_i \in V$, the marginalized entailed distribution
$p^{\mathcal{C}}_{X_i}$. -/
@[expose] def entailedMarginal (C : StructuralCausalModel V R) (i : V) : PMF (R i) :=
  C.entailedDist.map (fun x ↦ x i)

/-- Definitional unfolding of `StructuralCausalModel.entailedMarginal`. -/
lemma entailedMarginal_def (C : StructuralCausalModel V R) (i : V) :
    C.entailedMarginal i = C.entailedDist.map (fun x ↦ x i) := rfl

/-- `C.entailedMarginal i` is equivalently the pushforward of `C.jointNoiseDist` by
`fun n ↦ C.evalNoise n i`. -/
theorem entailedMarginal_eq_map_jointNoiseDist (C : StructuralCausalModel V R) (i : V) :
    C.entailedMarginal i = C.jointNoiseDist.map (fun n ↦ C.evalNoise n i) := by
  rw [C.entailedMarginal_def, C.entailedDist_def, PMF.map_comp]; rfl

/-- Marginalization formula
$p^{\mathcal{C}}_{X_i}(x_i) = \sum_{\mathbf{x} : x_i} p^{\mathcal{C}}_{\mathbf{X}}(\mathbf{x})$
on finite endogenous ranges. -/
theorem entailedMarginal_apply_eq_sum [DecidableEq V] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    (C : StructuralCausalModel V R) (i : V) (xi : R i) :
    C.entailedMarginal i xi =
      ∑ x : ∀ j, R j, if x i = xi then C.entailedDist x else 0 := by
  rw [C.entailedMarginal_def, PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : xi = x i <;> simp [h, eq_comm]

/-- Entailed joint distribution $p^{\mathcal{C}}_{X, Y}$ of a pair of endogenous variables
$(X, Y) \in V \times V$. -/
@[expose] def entailedPairDist (C : StructuralCausalModel V R) (X Y : V) : PMF (R X × R Y) :=
  C.entailedDist.map (fun x ↦ (x X, x Y))

/-- Definitional unfolding of `StructuralCausalModel.entailedPairDist`. -/
lemma entailedPairDist_def (C : StructuralCausalModel V R) (X Y : V) :
    C.entailedPairDist X Y = C.entailedDist.map (fun x ↦ (x X, x Y)) := rfl

/-- The first marginal of `C.entailedPairDist X Y` is `C.entailedMarginal X`. -/
@[simp, grind =] theorem map_fst_entailedPairDist (C : StructuralCausalModel V R) (X Y : V) :
    (C.entailedPairDist X Y).map Prod.fst = C.entailedMarginal X := by
  rw [entailedPairDist_def, entailedMarginal_def, PMF.map_comp]; rfl

/-- The second marginal of `C.entailedPairDist X Y` is `C.entailedMarginal Y`. -/
@[simp, grind =] theorem map_snd_entailedPairDist (C : StructuralCausalModel V R) (X Y : V) :
    (C.entailedPairDist X Y).map Prod.snd = C.entailedMarginal Y := by
  rw [entailedPairDist_def, entailedMarginal_def, PMF.map_comp]; rfl

/-- Given an SCM $\mathcal{C}$, an endogenous variable $i \in V$, and a value $x \in R_i$, the
post-atomic-intervention SCM $\mathcal{C}^{\mathrm{do}(X_i = x)}$ differs from $\mathcal{C}$ only at
$i$: its incoming edges into $i$ are removed ($\mathrm{PA}_{X_i} = \emptyset$), its noise variable
$\tilde{N}_{X_i}$ has range $R_{X_i}$ with point-mass distribution $\mathbf{1}_x$ (`PMF.pure x`),
and its structural assignment is replaced by the identity
$\tilde{f}_{X_i}(\tilde{N}_{X_i}) = \tilde{N}_{X_i}$. -/
@[expose] def atomicIntervention [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) : StructuralCausalModel V R where
  NoiseRange j := if j = i then R i else C.NoiseRange j
  instFintypeNoiseRange j := by
    by_cases hj : j = i
    · simpa [hj] using ‹∀ k, Fintype (R k)› i
    · simpa [hj] using C.instFintypeNoiseRange j
  graph := { Adj := fun u v ↦ v ≠ i ∧ C.graph.Adj u v }
  isAcyclic := C.isAcyclic.anti fun _ _ h ↦ h.2
  assign j parents noise :=
    if hj : j = i then
      cast (by simp [hj]) noise
    else
      C.assign j (fun p ↦ parents ⟨p.1, hj, p.2⟩) (cast (by simp [hj]) noise)
  noiseDist j :=
    if hj : j = i then
      (PMF.pure x).map (Equiv.cast (by simp [hj]))
    else
      (C.noiseDist j).map (Equiv.cast (by simp [hj]))

private lemma atomicIntervention_noiseRange [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) (j : V) :
    (C.atomicIntervention i x).NoiseRange j = if j = i then R i else C.NoiseRange j := rfl

private lemma atomicIntervention_assign_self [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i)
    (parents : ∀ p : (C.atomicIntervention i x).graph.inNeighborSet i, R p.1)
    (noise : (C.atomicIntervention i x).NoiseRange i) :
    (C.atomicIntervention i x).assign i parents noise =
      cast (by rw [atomicIntervention_noiseRange]; simp) noise := by
  dsimp [atomicIntervention]
  exact dite_eq_left_of_eq_true (eq_true rfl)

private lemma atomicIntervention_assign_of_ne [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) {j : V} (hj : j ≠ i)
    (parents : ∀ p : (C.atomicIntervention i x).graph.inNeighborSet j, R p.1)
    (noise : (C.atomicIntervention i x).NoiseRange j) :
    (C.atomicIntervention i x).assign j parents noise =
      C.assign j (fun p ↦ parents ⟨p.1, hj, p.2⟩)
        (cast (by rw [atomicIntervention_noiseRange]; simp [hj]) noise) := by
  dsimp [atomicIntervention]
  exact dite_eq_right_of_eq_false (eq_false hj)

private lemma atomicIntervention_noiseDist_self [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) :
    (C.atomicIntervention i x).noiseDist i =
      (PMF.pure x).map (Equiv.cast (by rw [atomicIntervention_noiseRange]; simp)) := by
  dsimp [atomicIntervention]
  exact dite_eq_left_of_eq_true (eq_true rfl)

private lemma atomicIntervention_noiseDist_of_ne [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) {j : V} (hj : j ≠ i) :
    (C.atomicIntervention i x).noiseDist j =
      (C.noiseDist j).map (Equiv.cast (by rw [atomicIntervention_noiseRange]; simp [hj])) := by
  dsimp [atomicIntervention]
  exact dite_eq_right_of_eq_false (eq_false hj)

/-- Direct evaluation of endogenous variables after atomically setting $X_i = x$ on noise
realization $n \in \prod_{j \in V} R_{N_{X_j}}$. -/
@[expose] def intervenedEval [DecidableEq V] (C : StructuralCausalModel V R) (i : V) (x : R i)
    (n : ∀ j, C.NoiseRange j) : ∀ j, R j :=
  WellFounded.fix C.wellFounded_adj fun j (rec : ∀ y, C.graph.Adj y j → R y) ↦
    if hj : j = i then cast (congrArg R hj.symm) x
    else C.assign j (fun p ↦ rec p.1 p.2) (n j)

/-- Definitional unfolding of `StructuralCausalModel.intervenedEval`. -/
lemma intervenedEval_def [DecidableEq V] (C : StructuralCausalModel V R) (i : V) (x : R i)
    (n : ∀ j, C.NoiseRange j) :
    C.intervenedEval i x n =
      WellFounded.fix C.wellFounded_adj (fun j (rec : ∀ y, C.graph.Adj y j → R y) ↦
        if hj : j = i then cast (congrArg R hj.symm) x
        else C.assign j (fun p ↦ rec p.1 p.2) (n j)) := rfl

/-- One-step recursive unfolding of `C.intervenedEval i x n j`. -/
theorem intervenedEval_apply [DecidableEq V] (C : StructuralCausalModel V R) (i : V) (x : R i)
    (n : ∀ j, C.NoiseRange j) (j : V) :
    C.intervenedEval i x n j =
      if hj : j = i then cast (congrArg R hj.symm) x
      else C.assign j (fun p ↦ C.intervenedEval i x n p.1) (n j) :=
  WellFounded.fix_eq C.wellFounded_adj
    (fun k (rec : ∀ y, C.graph.Adj y k → R y) ↦
      if hk : k = i then cast (congrArg R hk.symm) x
      else C.assign k (fun p ↦ rec p.1 p.2) (n k)) j

/-- Under $\mathrm{do}(X_i = x)$, the intervened variable $X_i$ evaluates deterministically to
$x$. -/
@[simp, grind =] theorem intervenedEval_self [DecidableEq V] (C : StructuralCausalModel V R)
    (i : V) (x : R i) (n : ∀ j, C.NoiseRange j) :
    C.intervenedEval i x n i = x := by
  rw [C.intervenedEval_apply, dite_eq_left_of_eq_true (eq_true rfl), cast_eq]

/-- Under $\mathrm{do}(X_i = x)$, every non-intervened variable $j \ne i$ evaluates via its original
structural assignment $f_{X_j}(\mathrm{PA}_{X_j}, N_{X_j})$. -/
theorem intervenedEval_of_ne [DecidableEq V] (C : StructuralCausalModel V R) (i : V) (x : R i)
    (n : ∀ j, C.NoiseRange j) {j : V} (hj : j ≠ i) :
    C.intervenedEval i x n j = C.assign j (fun p ↦ C.intervenedEval i x n p.1) (n j) := by
  rw [C.intervenedEval_apply, dite_eq_right_of_eq_false (eq_false hj)]

/-- `C.intervenedEval i x n` is independent of the $i$-th noise coordinate $n_i$. -/
theorem intervenedEval_congr_of_ne [DecidableEq V] (C : StructuralCausalModel V R) (i : V)
    (x : R i) {n₁ n₂ : ∀ j, C.NoiseRange j} (hn : ∀ j, j ≠ i → n₁ j = n₂ j) :
    C.intervenedEval i x n₁ = C.intervenedEval i x n₂ := by
  funext j
  refine C.wellFounded_adj.induction
    (C := fun k ↦ C.intervenedEval i x n₁ k = C.intervenedEval i x n₂ k) j fun k ih ↦ ?_
  by_cases hk : k = i
  · subst hk; simp
  · rw [C.intervenedEval_of_ne i x n₁ hk, C.intervenedEval_of_ne i x n₂ hk, hn k hk]
    congr 1
    exact funext fun p ↦ ih p.1 p.2

/-- The joint distribution $p^{\mathrm{do}(X_i = x)} := p^{\mathcal{C}^{\mathrm{do}(X_i = x)}}$
entailed by the post-atomic-intervention SCM $\mathcal{C}^{\mathrm{do}(X_i = x)}$. -/
@[expose] def postInterventionDist [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) : PMF (∀ j, R j) :=
  (C.atomicIntervention i x).entailedDist

/-- Definitional unfolding of `StructuralCausalModel.postInterventionDist`. -/
lemma postInterventionDist_def [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) :
    C.postInterventionDist i x = (C.atomicIntervention i x).entailedDist := rfl

/-- The marginal distribution $p^{\mathrm{do}(X_i = x)}_{X_j}$ of variable $X_j$ under the atomic
intervention $\mathrm{do}(X_i = x)$. -/
@[expose] def postInterventionMarginal [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) (j : V) : PMF (R j) :=
  (C.atomicIntervention i x).entailedMarginal j

/-- Definitional unfolding of `StructuralCausalModel.postInterventionMarginal`. -/
lemma postInterventionMarginal_def [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) (j : V) :
    C.postInterventionMarginal i x j = (C.atomicIntervention i x).entailedMarginal j := rfl

/-- The post-intervention marginal $p^{\mathrm{do}(X_i = x)}_{X_j}$ is the $j$-th coordinate
pushforward of `C.postInterventionDist i x`. -/
theorem postInterventionMarginal_eq_map [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) (j : V) :
    C.postInterventionMarginal i x j = (C.postInterventionDist i x).map (fun y ↦ y j) := rfl

private lemma evalNoise_atomicIntervention_eq_intervenedEval [DecidableEq V]
    [∀ j, Fintype (R j)] (C : StructuralCausalModel V R) (i : V) (x : R i)
    (m : ∀ j, (C.atomicIntervention i x).NoiseRange j) (n : ∀ j, C.NoiseRange j)
    (hmi : cast (by rw [atomicIntervention_noiseRange]; simp) (m i) = x)
    (hmj : ∀ j (hj : j ≠ i), cast (by rw [atomicIntervention_noiseRange]; simp [hj]) (m j) = n j) :
    (C.atomicIntervention i x).evalNoise m = C.intervenedEval i x n := by
  funext j
  refine C.wellFounded_adj.induction
    (C := fun k ↦ (C.atomicIntervention i x).evalNoise m k = C.intervenedEval i x n k) j
    fun k ih ↦ ?_
  rw [(C.atomicIntervention i x).evalNoise_apply]
  by_cases hk : k = i
  · subst hk
    rw [C.intervenedEval_self, C.atomicIntervention_assign_self, hmi]
  · rw [C.intervenedEval_of_ne i x n hk, C.atomicIntervention_assign_of_ne i x hk, hmj k hk]
    congr 1
    exact funext fun p ↦ ih p.1 p.2

/-- The post-intervention joint distribution $p^{\mathrm{do}(X_i = x)}$ entailed by
$\mathcal{C}^{\mathrm{do}(X_i = x)}$ equals the pushforward of the original noise distribution
$p_{\mathbf{N}}$ by `C.intervenedEval i x`. -/
theorem postInterventionDist_eq_map_intervenedEval [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) :
    C.postInterventionDist i x = C.jointNoiseDist.map (C.intervenedEval i x) := by
  classical
  ext y
  rw [postInterventionDist_def, entailedDist_def, PMF.map_apply, PMF.map_apply,
    tsum_fintype, tsum_fintype]
  let S := ∀ j : {k : V // k ≠ i}, C.NoiseRange j.1
  let eOrig : (C.NoiseRange i × S) ≃ (∀ j, C.NoiseRange j) :=
    { toFun := fun ⟨ni, s⟩ j ↦ if hj : j = i then cast (congrArg C.NoiseRange hj.symm) ni
        else s ⟨j, hj⟩
      invFun := fun n ↦ (n i, fun j ↦ n j.1)
      left_inv := fun ⟨ni, s⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
      right_inv := fun n ↦ funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  let eInt : (R i × S) ≃ (∀ j, (C.atomicIntervention i x).NoiseRange j) :=
    { toFun := fun ⟨ri, s⟩ j ↦
        if hj : j = i then
          cast (by rw [atomicIntervention_noiseRange]; simp [hj]) ri
        else
          cast (by rw [atomicIntervention_noiseRange]; simp [hj]) (s ⟨j, hj⟩)
      invFun := fun m ↦
        (cast (by rw [atomicIntervention_noiseRange]; simp) (m i),
          fun j ↦ cast (by rw [atomicIntervention_noiseRange]; simp [j.2]) (m j.1))
      left_inv := fun ⟨ri, s⟩ ↦ by
        refine Prod.ext (by simp) (funext fun j ↦ ?_)
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false j.2), cast_cast, cast_eq]
      right_inv := fun m ↦ funext fun j ↦ by
        dsimp
        by_cases hj : j = i
        · subst hj
          rw [dite_eq_left_of_eq_true (eq_true rfl), cast_cast, cast_eq]
        · rw [dite_eq_right_of_eq_false (eq_false hj), cast_cast, cast_eq] }
  rw [← eInt.sum_comp, ← eOrig.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  obtain ⟨ni₀⟩ := (C.noiseDist i).support_nonempty
  have hEvalOrig : ∀ (ni : C.NoiseRange i) (s : S),
      C.intervenedEval i x (eOrig (ni, s)) = C.intervenedEval i x (eOrig (ni₀, s)) := fun ni s ↦
    C.intervenedEval_congr_of_ne i x fun j hj ↦ by simp [eOrig, hj]
  have hEvalInt : ∀ s : S,
      (C.atomicIntervention i x).evalNoise (eInt (x, s)) =
        C.intervenedEval i x (eOrig (ni₀, s)) := fun s ↦ by
    refine C.evalNoise_atomicIntervention_eq_intervenedEval i x (eInt (x, s)) (eOrig (ni₀, s)) ?_ ?_
    · simp [eInt]
    · intro j hj
      dsimp [eInt, eOrig]
      rw [dite_eq_right_of_eq_false (eq_false hj), dite_eq_right_of_eq_false (eq_false hj),
        cast_cast, cast_eq]
  have hProdInt : ∀ (ri : R i) (s : S),
      (C.atomicIntervention i x).jointNoiseDist (eInt (ri, s)) =
        (if ri = x then 1 else 0) * ∏ j : {k : V // k ≠ i}, C.noiseDist j.1 (s j) := fun ri s ↦ by
    rw [jointNoiseDist_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · have heInt_i : eInt (ri, s) i =
          Equiv.cast (by rw [atomicIntervention_noiseRange]; simp) ri := by
        dsimp [eInt]
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
      rw [C.atomicIntervention_noiseDist_self, heInt_i, PMF.map_apply, tsum_fintype,
        Finset.sum_eq_single ri]
      · simp [PMF.pure_apply, eq_comm]
      · intro b _ hb
        simp [hb.symm]
      · intro h; exact False.elim (h (Finset.mem_univ ri))
    · refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      have heInt_j : eInt (ri, s) j =
          Equiv.cast (by rw [atomicIntervention_noiseRange]; simp [hne]) (s ⟨j, hne⟩) := by
        dsimp [eInt]
        rw [dite_eq_right_of_eq_false (eq_false hne)]
      rw [C.atomicIntervention_noiseDist_of_ne i x hne, heInt_j, PMF.map_apply, tsum_fintype,
        Finset.sum_eq_single (s ⟨j, hne⟩)]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have hProdOrig : ∀ (ni : C.NoiseRange i) (s : S),
      C.jointNoiseDist (eOrig (ni, s)) =
        C.noiseDist i ni * ∏ j : {k : V // k ≠ i}, C.noiseDist j.1 (s j) := fun ni s ↦ by
    rw [jointNoiseDist_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [eOrig]
    · refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [eOrig, hne]
  have hLhs :
      (∑ ri : R i, ∑ s : S,
        if y = (C.atomicIntervention i x).evalNoise (eInt (ri, s)) then
          (C.atomicIntervention i x).jointNoiseDist (eInt (ri, s))
        else 0) =
      ∑ s : S, if y = C.intervenedEval i x (eOrig (ni₀, s)) then
        ∏ j : {k : V // k ≠ i}, C.noiseDist j.1 (s j) else 0 := by
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hEvalInt s, hProdInt x s]
      simp
    · intro ri _ hri
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [hProdInt ri s]
      simp [hri]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  have hRhs :
      (∑ ni : C.NoiseRange i, ∑ s : S,
        if y = C.intervenedEval i x (eOrig (ni, s)) then
          C.jointNoiseDist (eOrig (ni, s))
        else 0) =
      ∑ s : S, if y = C.intervenedEval i x (eOrig (ni₀, s)) then
        ∏ j : {k : V // k ≠ i}, C.noiseDist j.1 (s j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [hEvalOrig _ s, hProdOrig _ s]
    by_cases hy : y = C.intervenedEval i x (eOrig (ni₀, s))
    · simp only [hy, ↓reduceIte, ← Finset.sum_mul]
      have hsum1 : ∑ ni : C.NoiseRange i, C.noiseDist i ni = 1 :=
        (tsum_fintype fun ni ↦ C.noiseDist i ni).symm.trans (C.noiseDist i).tsum_coe
      rw [hsum1, one_mul]
    · simp [hy]
  convert hLhs.trans hRhs.symm

/-- The post-intervention marginal distribution $p^{\mathrm{do}(X_i = x)}_{X_j}$ equals the
pushforward of `C.jointNoiseDist` by `fun n ↦ C.intervenedEval i x n j`. -/
theorem postInterventionMarginal_eq_map_jointNoiseDist [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) (j : V) :
    C.postInterventionMarginal i x j =
      C.jointNoiseDist.map (fun n ↦ C.intervenedEval i x n j) := by
  rw [C.postInterventionMarginal_eq_map, C.postInterventionDist_eq_map_intervenedEval, PMF.map_comp]
  rfl

/-- Under the atomic intervention $\mathrm{do}(X_i = x)$, the marginal distribution of the
intervened variable $X_i$ is the point mass `PMF.pure x`. -/
@[simp, grind =] theorem postInterventionMarginal_self [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (i : V) (x : R i) :
    C.postInterventionMarginal i x i = PMF.pure x := by
  classical
  rw [postInterventionMarginal_eq_map_jointNoiseDist]
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  simp only [intervenedEval_self]
  by_cases hy : y = x
  · simp only [hy, ↓reduceIte, PMF.tsum_coe]
  · simp only [hy, ↓reduceIte, tsum_zero]

/-- If there is no directed path from $X$ to $Y$ in $G^{\mathcal{C}}$, then for every noise
realization $n$ and intervention value $x \in R_X$, `C.intervenedEval X x n Y = C.evalNoise n Y`. -/
theorem intervenedEval_eq_evalNoise_of_not_reflTransGen [DecidableEq V]
    (C : StructuralCausalModel V R) {X Y : V} (hnot : ¬ ReflTransGen C.graph.Adj X Y)
    (x : R X) (n : ∀ j, C.NoiseRange j) :
    C.intervenedEval X x n Y = C.evalNoise n Y := by
  revert hnot
  refine C.wellFounded_adj.induction
    (C := fun j ↦ ¬ ReflTransGen C.graph.Adj X j → C.intervenedEval X x n j = C.evalNoise n j) Y
    fun j ih hnot ↦ ?_
  have hjX : j ≠ X := fun h ↦ hnot (h ▸ ReflTransGen.refl)
  rw [C.intervenedEval_of_ne X x n hjX, C.evalNoise_apply]
  congr 1
  exact funext fun p ↦ ih p.1 p.2 fun hXp ↦ hnot (hXp.tail p.2)

/-- If $Y$ is not a directed descendant of $X$ in $G^{\mathcal{C}}$
(`¬ ReflTransGen C.graph.Adj X Y`), then the post-intervention marginal $p^{\mathrm{do}(X = x)}_Y$
equals the observational marginal $p_Y$ for every $x \in R_X$. -/
theorem postInterventionMarginal_eq_entailedMarginal_of_not_reflTransGen [DecidableEq V]
    [∀ j, Fintype (R j)] (C : StructuralCausalModel V R) {X Y : V}
    (hnot : ¬ ReflTransGen C.graph.Adj X Y) (x : R X) :
    C.postInterventionMarginal X x Y = C.entailedMarginal Y := by
  rw [postInterventionMarginal_eq_map_jointNoiseDist, entailedMarginal_eq_map_jointNoiseDist]
  congr 1
  exact funext fun n ↦ C.intervenedEval_eq_evalNoise_of_not_reflTransGen hnot x n

/-- Endogenous variable $X$ has a *total causal effect* on endogenous variable $Y$ in
$\mathcal{C}$, denoted $X \to Y$, if there exists $x \in R_X$ such that
$p^{\mathrm{do}(X = x)}_Y \ne p_Y$. -/
@[expose] def HasTotalCausalEffect [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (X Y : V) : Prop :=
  ∃ x : R X, C.postInterventionMarginal X x Y ≠ C.entailedMarginal Y

/-- Definitional unfolding of `StructuralCausalModel.HasTotalCausalEffect`. -/
lemma hasTotalCausalEffect_def [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (X Y : V) :
    C.HasTotalCausalEffect X Y =
      (∃ x : R X, C.postInterventionMarginal X x Y ≠ C.entailedMarginal Y) := rfl

/-- Equivalence characterization of `C.HasTotalCausalEffect X Y`. -/
@[simp, grind =] lemma hasTotalCausalEffect_iff [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (X Y : V) :
    C.HasTotalCausalEffect X Y ↔
      ∃ x : R X, C.postInterventionMarginal X x Y ≠ C.entailedMarginal Y := Iff.rfl

/-- Negation characterization of `C.HasTotalCausalEffect X Y`: $X$ has no total causal effect on
$Y$ iff $p^{\mathrm{do}(X = x)}_Y = p_Y$ for all $x \in R_X$. -/
theorem not_hasTotalCausalEffect_iff [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) (X Y : V) :
    ¬ C.HasTotalCausalEffect X Y ↔
      ∀ x : R X, C.postInterventionMarginal X x Y = C.entailedMarginal Y := by
  rw [C.hasTotalCausalEffect_def]
  simp

/-- If $X$ has a total causal effect on $Y$, then there is a directed path from $X$ to $Y$ in the
causal graph $G^{\mathcal{C}}$. -/
theorem HasTotalCausalEffect.reflTransGen [DecidableEq V] [∀ j, Fintype (R j)]
    {C : StructuralCausalModel V R} {X Y : V} (h : C.HasTotalCausalEffect X Y) :
    ReflTransGen C.graph.Adj X Y := by
  by_contra hnot
  rcases h with ⟨x, hx⟩
  exact hx (C.postInterventionMarginal_eq_entailedMarginal_of_not_reflTransGen hnot x)

/-- If $Y$ is not a directed descendant of $X$ in $G^{\mathcal{C}}$, then $X$ has no total causal
effect on $Y$. -/
theorem not_hasTotalCausalEffect_of_not_reflTransGen [DecidableEq V] [∀ j, Fintype (R j)]
    (C : StructuralCausalModel V R) {X Y : V} (hnot : ¬ ReflTransGen C.graph.Adj X Y) :
    ¬ C.HasTotalCausalEffect X Y :=
  fun h ↦ hnot (HasTotalCausalEffect.reflTransGen (C := C) h)

/-- Asymmetry of total causal effect in an acyclic causal graph: for any distinct variables
$X \ne Y$ of an SCM $\mathcal{C}$, if $X$ has a total causal effect on $Y$, then $Y$ cannot have a
total causal effect on $X$. -/
theorem HasTotalCausalEffect.not_symm [DecidableEq V] [∀ j, Fintype (R j)]
    {C : StructuralCausalModel V R} {X Y : V} (hXY : X ≠ Y)
    (h : C.HasTotalCausalEffect X Y) : ¬ C.HasTotalCausalEffect Y X :=
  fun hYX ↦ hXY (C.reflTransGen_antisymm h.reflTransGen hYX.reflTransGen)

end StructuralCausalModel

/-! ### Base-2 Shannon Entropy, Conditional Entropy, and Mutual Information -/

section EntropyBits

variable {α : Type*} [Fintype α]

/-- Base-$2$ Shannon entropy $H_{X \sim p}(X) = -\sum_{x \in R_X} p(x) \log_2 p(x)$ of a discrete
distribution `p : PMF α`, measured in bits. -/
@[expose] def shannonEntropyBits (p : PMF α) : ℝ :=
  pmfEntropyBase 2 p

/-- Definitional unfolding of `shannonEntropyBits` in terms of `pmfEntropyBase 2`. -/
lemma shannonEntropyBits_def (p : PMF α) :
    shannonEntropyBits p = pmfEntropyBase 2 p := rfl

/-- Explicit base-$2$ logarithm formula:
$H_{X \sim p}(X) = -\sum_{x \in R_X} p(x) \log_2 p(x)$. -/
theorem shannonEntropyBits_eq_neg_sum_logb (p : PMF α) :
    shannonEntropyBits p = -∑ x : α, (p x).toReal * Real.logb 2 (p x).toReal := by
  rw [shannonEntropyBits_def, pmfEntropyBase_def, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.negMulLog, Real.logb, Nat.cast_ofNat]
  ring

/-- Base-$2$ Shannon entropy is nonnegative. -/
theorem shannonEntropyBits_nonneg (p : PMF α) : 0 ≤ shannonEntropyBits p :=
  pmfEntropyBase_nonneg 2 p

/-- Base-$2$ Shannon entropy of a point-mass distribution `PMF.pure a` vanishes. -/
@[simp, grind =] theorem shannonEntropyBits_pure (a : α) :
    shannonEntropyBits (PMF.pure a) = 0 :=
  pmfEntropyBase_pure 2 a

/-- Conversion between base-$2$ Shannon entropy `shannonEntropyBits` (in bits) and natural-base
Shannon entropy `pmfShannonEntropyReal` (in nats). -/
theorem shannonEntropyBits_eq_div_log_two (p : PMF α) :
    shannonEntropyBits p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [shannonEntropyBits_def, pmfEntropyBase_def, pmfShannonEntropyReal_def, Nat.cast_ofNat]

end EntropyBits

section CondEntropyPointwise

variable {α β : Type*} [Fintype β]

/-- Pointwise conditional entropy $H(Y \mid X = x) = H_{Y \sim p_{Y \mid X = x}}(Y)$ in bits for a
joint distribution $p_{X, Y} : \mathrm{PMF}(\alpha \times \beta)$ at $x \in \alpha$. -/
@[expose] def condEntropyPointwiseBits (p : PMF (α × β)) (x : α) : ℝ :=
  (∑ y : β, Real.negMulLog ((p (x, y)).toReal / (p.map Prod.fst x).toReal)) / Real.log 2

/-- Definitional unfolding of `condEntropyPointwiseBits`. -/
lemma condEntropyPointwiseBits_def (p : PMF (α × β)) (x : α) :
    condEntropyPointwiseBits p x =
      (∑ y : β, Real.negMulLog ((p (x, y)).toReal / (p.map Prod.fst x).toReal)) / Real.log 2 :=
  rfl

/-- Explicit base-$2$ sum formula for $H(Y \mid X = x)$:
$-\sum_{y \in R_Y} p_{Y \mid X = x}(y) \log_2 p_{Y \mid X = x}(y)$. -/
theorem condEntropyPointwiseBits_eq_neg_sum_logb (p : PMF (α × β)) (x : α) :
    condEntropyPointwiseBits p x =
      -∑ y : β, ((p (x, y)).toReal / (p.map Prod.fst x).toReal) *
        Real.logb 2 ((p (x, y)).toReal / (p.map Prod.fst x).toReal) := by
  rw [condEntropyPointwiseBits_def, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.negMulLog, Real.logb]
  ring

private lemma map_fst_toReal_eq_sum (p : PMF (α × β)) (x : α) :
    (p.map Prod.fst x).toReal = ∑ y : β, (p (x, y)).toReal := by
  rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun y _ ↦ p.apply_ne_top (x, y)]

/-- When $p_X(x) \ne 0$, `condEntropyPointwiseBits p x` coincides with the base-$2$ Shannon entropy
`shannonEntropyBits` of the conditional distribution $p_{Y \mid X = x}$. -/
theorem condEntropyPointwiseBits_eq_shannonEntropyBits_fiberCond (p : PMF (α × β)) (x : α)
    (hx : p.map Prod.fst x ≠ 0) :
    condEntropyPointwiseBits p x =
      shannonEntropyBits ((p.fiberCond Prod.fst x hx).map Prod.snd) := by
  classical
  rw [condEntropyPointwiseBits_def, shannonEntropyBits_def, pmfEntropyBase_def, Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  have hmap : (p.fiberCond Prod.fst x hx).map Prod.snd y = p (x, y) * (p.map Prod.fst x)⁻¹ := by
    rw [PMF.map_snd_apply, tsum_eq_single x]
    · simp [PMF.fiberCond_apply]
    · intro x' hx'
      simp [PMF.fiberCond_apply, hx']
  rw [hmap, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]

end CondEntropyPointwise

section CondEntropyAndMutualInformation

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Conditional entropy $H(Y \mid X) := \mathbb{E}_{x \sim p_X}[H(Y \mid X = x)]$ of $Y$
conditioned on $X$ under a joint distribution $p_{X, Y} : \mathrm{PMF}(\alpha \times \beta)$,
measured in bits. -/
@[expose] def condEntropyBits (p : PMF (α × β)) : ℝ :=
  ∑ x : α, (p.map Prod.fst x).toReal * condEntropyPointwiseBits p x

/-- Definitional unfolding of `condEntropyBits`. -/
lemma condEntropyBits_def (p : PMF (α × β)) :
    condEntropyBits p = ∑ x : α, (p.map Prod.fst x).toReal * condEntropyPointwiseBits p x := rfl

omit [Fintype β] in
private lemma map_snd_toReal_eq_sum (p : PMF (α × β)) (y : β) :
    (p.map Prod.snd y).toReal = ∑ x : α, (p (x, y)).toReal := by
  rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top (x, y)]

/-- Conditional entropy $H(Y \mid X)$ is nonnegative. -/
theorem condEntropyBits_nonneg (p : PMF (α × β)) : 0 ≤ condEntropyBits p := by
  rw [condEntropyBits_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  by_cases hx : (p.map Prod.fst x).toReal = 0
  · rw [hx, zero_mul]
  · refine mul_nonneg ENNReal.toReal_nonneg ?_
    rw [condEntropyPointwiseBits_def]
    refine div_nonneg (Finset.sum_nonneg fun y _ ↦ ?_) (Real.log_nonneg (by norm_num))
    refine Real.negMulLog_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
    have hx_pos : 0 < (p.map Prod.fst x).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
    rw [div_le_one hx_pos, map_fst_toReal_eq_sum]
    exact Finset.single_le_sum (f := fun y' ↦ (p (x, y')).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)

/-- Chain rule for base-$2$ conditional entropy: $H(Y \mid X) = H(X, Y) - H(X)$. -/
theorem condEntropyBits_eq_joint_sub_fst (p : PMF (α × β)) :
    condEntropyBits p = shannonEntropyBits p - shannonEntropyBits (p.map Prod.fst) := by
  rw [condEntropyBits_def, shannonEntropyBits_def, shannonEntropyBits_def, pmfEntropyBase_def,
    pmfEntropyBase_def, Nat.cast_ofNat, ← sub_div]
  simp_rw [condEntropyPointwiseBits_def, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : (p.map Prod.fst x).toReal = 0
  · have hxy0 : ∀ y : β, (p (x, y)).toReal = 0 := fun y ↦ by
      have hsum := map_fst_toReal_eq_sum p x
      rw [hx] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hsum.symm
        y (Finset.mem_univ y)
    rw [hx]
    simp [hxy0]
  · rw [Finset.mul_sum]
    have hterm : ∀ y : β,
        (p.map Prod.fst x).toReal *
            Real.negMulLog ((p (x, y)).toReal / (p.map Prod.fst x).toReal) =
          Real.negMulLog (p (x, y)).toReal +
            (p (x, y)).toReal * Real.log (p.map Prod.fst x).toReal := fun y ↦ by
      by_cases hxy : (p (x, y)).toReal = 0
      · simp [hxy]
      · rw [Real.negMulLog, Real.negMulLog, Real.log_div hxy hx]
        field_simp [hx]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_fst_toReal_eq_sum p x,
      Real.negMulLog]
    ring

/-- Mutual information $I(X; Y)$ defined via the Kullback–Leibler divergence between the joint
distribution $p_{X, Y}$ and the product of marginals $p_X p_Y$:
$$I(X; Y) := \sum_{(x, y) \in R_X \times R_Y} p_{X, Y}(x, y)
  \log_2 \frac{p_{X, Y}(x, y)}{p_X(x) p_Y(y)}.$$ -/
@[expose] def mutualInfoKLBits (p : PMF (α × β)) : ℝ :=
  ∑ xy : α × β, (p xy).toReal *
    Real.logb 2 ((p xy).toReal / ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal))

/-- Definitional unfolding of `mutualInfoKLBits`. -/
lemma mutualInfoKLBits_def (p : PMF (α × β)) :
    mutualInfoKLBits p =
      ∑ xy : α × β, (p xy).toReal *
        Real.logb 2
          ((p xy).toReal / ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal)) := rfl

/-- Mutual information $I(X; Y) := H(Y) - H(Y \mid X)$ defined as expected entropy reduction of $Y$
from observing $X$. -/
@[expose] def mutualInfoBits (p : PMF (α × β)) : ℝ :=
  shannonEntropyBits (p.map Prod.snd) - condEntropyBits p

/-- Definitional unfolding of `mutualInfoBits`. -/
lemma mutualInfoBits_def (p : PMF (α × β)) :
    mutualInfoBits p = shannonEntropyBits (p.map Prod.snd) - condEntropyBits p := rfl

/-- Mutual information $I(X; Y)$ equals $H(X) + H(Y) - H(X, Y)$. -/
theorem mutualInfoBits_eq_add_sub_joint (p : PMF (α × β)) :
    mutualInfoBits p =
      shannonEntropyBits (p.map Prod.fst) + shannonEntropyBits (p.map Prod.snd) -
        shannonEntropyBits p := by
  rw [mutualInfoBits_def, condEntropyBits_eq_joint_sub_fst]
  ring

/-- The KL-divergence formula and the entropy-reduction formula for base-$2$ mutual information
coincide. -/
theorem mutualInfoKLBits_eq_mutualInfoBits (p : PMF (α × β)) :
    mutualInfoKLBits p = mutualInfoBits p := by
  rw [mutualInfoKLBits_def, mutualInfoBits_eq_add_sub_joint, shannonEntropyBits_def,
    shannonEntropyBits_def, shannonEntropyBits_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def, Nat.cast_ofNat]
  simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  rw [← add_div, ← sub_div]
  congr 1
  have hterm : ∀ xy : α × β,
      (p xy).toReal *
          Real.log ((p xy).toReal /
            ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal)) =
        -(p xy).toReal * Real.log (p.map Prod.fst xy.1).toReal +
          (-(p xy).toReal * Real.log (p.map Prod.snd xy.2).toReal) -
          Real.negMulLog (p xy).toReal := fun ⟨x, y⟩ ↦ by
    by_cases hxy : (p (x, y)).toReal = 0
    · simp [hxy]
    · have hx : (p.map Prod.fst x).toReal ≠ 0 := by
        intro hx0
        have hle : (p (x, y)).toReal ≤ (p.map Prod.fst x).toReal := by
          rw [map_fst_toReal_eq_sum]
          exact Finset.single_le_sum (f := fun y' ↦ (p (x, y')).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
        exact hxy (le_antisymm (hle.trans_eq hx0) ENNReal.toReal_nonneg)
      have hy : (p.map Prod.snd y).toReal ≠ 0 := by
        intro hy0
        have hle : (p (x, y)).toReal ≤ (p.map Prod.snd y).toReal := by
          rw [map_snd_toReal_eq_sum]
          exact Finset.single_le_sum (f := fun x' ↦ (p (x', y)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
        exact hxy (le_antisymm (hle.trans_eq hy0) ENNReal.toReal_nonneg)
      rw [Real.log_div hxy (mul_ne_zero hx hy), Real.log_mul hx hy, Real.negMulLog]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← map_fst_toReal_eq_sum p x,
      Real.negMulLog, neg_mul]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← map_snd_toReal_eq_sum p y,
      Real.negMulLog, neg_mul]

/-- Reverse entropy-reduction identity for mutual information:
$I(X; Y) = H(X) - H(X \mid Y)$. -/
theorem mutualInfoBits_eq_fst_sub_cond_swap (p : PMF (α × β)) :
    mutualInfoBits p =
      shannonEntropyBits (p.map Prod.fst) - condEntropyBits (p.map Prod.swap) := by
  have hfst_swap : (p.map Prod.swap).map Prod.fst = p.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hswap_ent : shannonEntropyBits (p.map Prod.swap) = shannonEntropyBits p := by
    rw [shannonEntropyBits_def, shannonEntropyBits_def, pmfEntropyBase_def, pmfEntropyBase_def]
    congr 1
    have hmap : ∀ yx : β × α, (p.map Prod.swap yx).toReal = (p yx.swap).toReal := fun ⟨y, x⟩ ↦ by
      classical
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x, y)]
      · simp
      · rintro ⟨x', y'⟩ _ hne
        have hne' : (y, x) ≠ (y', x') := fun h ↦
          hne (Prod.ext (Prod.ext_iff.mp h).2.symm (Prod.ext_iff.mp h).1.symm)
        simp [hne']
      · intro h; exact False.elim (h (Finset.mem_univ (x, y)))
    simp_rw [hmap]
    exact (Equiv.prodComm β α).sum_comp fun xy ↦ Real.negMulLog (p xy).toReal
  rw [condEntropyBits_eq_joint_sub_fst (p.map Prod.swap), hfst_swap, hswap_ent,
    mutualInfoBits_eq_add_sub_joint]
  ring

/-- Symmetry of mutual information: $I(X; Y) = I(Y; X)$. -/
theorem mutualInfoBits_comm (p : PMF (α × β)) :
    mutualInfoBits (p.map Prod.swap) = mutualInfoBits p := by
  have hsnd_swap : (p.map Prod.swap).map Prod.snd = p.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [mutualInfoBits_def (p.map Prod.swap), hsnd_swap, ← mutualInfoBits_eq_fst_sub_cond_swap]

/-- Mutual information $I(X; Y)$ is nonnegative (Gibbs' inequality in bits). -/
theorem mutualInfoBits_nonneg (p : PMF (α × β)) : 0 ≤ mutualInfoBits p := by
  rw [← mutualInfoKLBits_eq_mutualInfoBits, mutualInfoKLBits_def]
  simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  refine div_nonneg ?_ (Real.log_nonneg (by norm_num))
  have hkl :
      ∑ xy : α × β, (p xy).toReal *
          Real.log ((p xy).toReal /
            ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal)) =
        ∑ xy : α × β,
          ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal) *
            klFun ((p xy).toReal /
              ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal)) := by
    have hterm : ∀ xy : α × β,
        ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal) *
            klFun ((p xy).toReal /
              ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal)) =
          (p xy).toReal *
            Real.log ((p xy).toReal /
              ((p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal)) -
          (p xy).toReal +
          (p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal := fun ⟨x, y⟩ ↦ by
      by_cases hxy : (p (x, y)).toReal = 0
      · simp [InformationTheory.klFun_apply, hxy]
      · have hx : (p.map Prod.fst x).toReal ≠ 0 := by
          intro hx0
          have hle : (p (x, y)).toReal ≤ (p.map Prod.fst x).toReal := by
            rw [map_fst_toReal_eq_sum]
            exact Finset.single_le_sum (f := fun y' ↦ (p (x, y')).toReal)
              (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
          exact hxy (le_antisymm (hle.trans_eq hx0) ENNReal.toReal_nonneg)
        have hy : (p.map Prod.snd y).toReal ≠ 0 := by
          intro hy0
          have hle : (p (x, y)).toReal ≤ (p.map Prod.snd y).toReal := by
            rw [map_snd_toReal_eq_sum]
            exact Finset.single_le_sum (f := fun x' ↦ (p (x', y)).toReal)
              (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
          exact hxy (le_antisymm (hle.trans_eq hy0) ENNReal.toReal_nonneg)
        have hprod : (p.map Prod.fst x).toReal * (p.map Prod.snd y).toReal ≠ 0 := mul_ne_zero hx hy
        rw [InformationTheory.klFun_apply]
        field_simp [hprod]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_toReal_eq_one]
    have hprod_sum :
        ∑ xy : α × β, (p.map Prod.fst xy.1).toReal * (p.map Prod.snd xy.2).toReal = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (p.map Prod.snd).sum_toReal_eq_one, mul_one,
        (p.map Prod.fst).sum_toReal_eq_one]
    rw [hprod_sum]
    ring
  rw [hkl]
  refine Finset.sum_nonneg fun xy _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (InformationTheory.klFun_nonneg (div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))

/-- By nonnegativity of mutual information, conditioning cannot increase entropy:
$H(Y \mid X) \le H(Y)$. -/
theorem condEntropyBits_le_shannonEntropyBits_snd (p : PMF (α × β)) :
    condEntropyBits p ≤ shannonEntropyBits (p.map Prod.snd) :=
  sub_nonneg.mp (mutualInfoBits_nonneg p)

end CondEntropyAndMutualInformation

/-! ### Entropy, Conditional Entropy, and Mutual Information of SCM Variables -/

namespace StructuralCausalModel

variable {V : Type u} [Fintype V] {R : V → Type u}

/-- Base-$2$ Shannon entropy $H(X) = H_{X \sim p^{\mathcal{C}}_X}(X)$ of an endogenous variable
$X \in V$ in an SCM $\mathcal{C}$. -/
@[expose] def varEntropy (C : StructuralCausalModel V R) (X : V) [Fintype (R X)] : ℝ :=
  shannonEntropyBits (C.entailedMarginal X)

/-- Definitional unfolding of `StructuralCausalModel.varEntropy`. -/
lemma varEntropy_def (C : StructuralCausalModel V R) (X : V) [Fintype (R X)] :
    C.varEntropy X = shannonEntropyBits (C.entailedMarginal X) := rfl

/-- Pointwise conditional entropy $H(Y \mid X = x)$ of $Y$ given $X = x$ in an SCM $\mathcal{C}$. -/
@[expose] def varCondEntropyPointwise (C : StructuralCausalModel V R) (Y X : V) [Fintype (R Y)]
    (x : R X) : ℝ :=
  condEntropyPointwiseBits (C.entailedPairDist X Y) x

/-- Definitional unfolding of `StructuralCausalModel.varCondEntropyPointwise`. -/
lemma varCondEntropyPointwise_def (C : StructuralCausalModel V R) (Y X : V) [Fintype (R Y)]
    (x : R X) :
    C.varCondEntropyPointwise Y X x = condEntropyPointwiseBits (C.entailedPairDist X Y) x := rfl

/-- Conditional entropy $H(Y \mid X) = \mathbb{E}_{x \sim p_X}[H(Y \mid X = x)]$ of endogenous
variable $Y$ conditioned on endogenous variable $X$ in an SCM $\mathcal{C}$. -/
@[expose] def varCondEntropy (C : StructuralCausalModel V R) (Y X : V) [Fintype (R X)]
    [Fintype (R Y)] : ℝ :=
  condEntropyBits (C.entailedPairDist X Y)

/-- Definitional unfolding of `StructuralCausalModel.varCondEntropy`. -/
lemma varCondEntropy_def (C : StructuralCausalModel V R) (Y X : V)
    [Fintype (R X)] [Fintype (R Y)] :
    C.varCondEntropy Y X = condEntropyBits (C.entailedPairDist X Y) := rfl

/-- Expected-value expansion of `C.varCondEntropy Y X`:
$H(Y \mid X) = \sum_{x \in R_X} p_X(x) H(Y \mid X = x)$. -/
theorem varCondEntropy_eq_sum (C : StructuralCausalModel V R) (Y X : V)
    [Fintype (R X)] [Fintype (R Y)] :
    C.varCondEntropy Y X =
      ∑ x : R X, (C.entailedMarginal X x).toReal * C.varCondEntropyPointwise Y X x := by
  rw [C.varCondEntropy_def, condEntropyBits_def, C.map_fst_entailedPairDist]
  rfl

/-- Mutual information $I(X; Y)$ between endogenous variables $X$ and $Y$ in an SCM
$\mathcal{C}$. -/
@[expose] def varMutualInfo (C : StructuralCausalModel V R) (X Y : V) [Fintype (R X)]
    [Fintype (R Y)] : ℝ :=
  mutualInfoBits (C.entailedPairDist X Y)

/-- Definitional unfolding of `StructuralCausalModel.varMutualInfo`. -/
lemma varMutualInfo_def (C : StructuralCausalModel V R) (X Y : V)
    [Fintype (R X)] [Fintype (R Y)] :
    C.varMutualInfo X Y = mutualInfoBits (C.entailedPairDist X Y) := rfl

/-- Entropy-reduction identity $I(X; Y) = H(Y) - H(Y \mid X)$ for endogenous variables of an
SCM. -/
theorem varMutualInfo_eq_varEntropy_sub_varCondEntropy (C : StructuralCausalModel V R)
    (X Y : V) [Fintype (R X)] [Fintype (R Y)] :
    C.varMutualInfo X Y = C.varEntropy Y - C.varCondEntropy Y X := by
  rw [C.varMutualInfo_def, mutualInfoBits_def, C.map_snd_entailedPairDist, C.varEntropy_def,
    C.varCondEntropy_def]

/-- Symmetry $I(X; Y) = I(Y; X)$ for endogenous variables of an SCM. -/
theorem varMutualInfo_comm (C : StructuralCausalModel V R) (X Y : V)
    [Fintype (R X)] [Fintype (R Y)] :
    C.varMutualInfo X Y = C.varMutualInfo Y X := by
  have hswap : (C.entailedPairDist X Y).map Prod.swap = C.entailedPairDist Y X := by
    rw [entailedPairDist_def, entailedPairDist_def, PMF.map_comp]; rfl
  rw [varMutualInfo_def, varMutualInfo_def, ← hswap, mutualInfoBits_comm]

end StructuralCausalModel

attribute [nolint defsWithUnderscore]
  StructuralCausalModel.NoiseRange
  StructuralCausalModel.instFintypeNoiseRange
  StructuralCausalModel.graph
  StructuralCausalModel.assign
  StructuralCausalModel.noiseDist
  instFintypeNoiseRange
  StructuralCausalModel.evalNoise
  StructuralCausalModel.jointNoiseDist
  StructuralCausalModel.entailedDist
  StructuralCausalModel.entailedMarginal
  StructuralCausalModel.entailedPairDist
  StructuralCausalModel.atomicIntervention
  StructuralCausalModel.intervenedEval
  StructuralCausalModel.postInterventionDist
  StructuralCausalModel.postInterventionMarginal
  StructuralCausalModel.HasTotalCausalEffect
  shannonEntropyBits
  condEntropyPointwiseBits
  condEntropyBits
  mutualInfoKLBits
  mutualInfoBits
  StructuralCausalModel.varEntropy
  StructuralCausalModel.varCondEntropyPointwise
  StructuralCausalModel.varCondEntropy
  StructuralCausalModel.varMutualInfo

end Papers.«arxiv_2309_07703»
