module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Attractor for minimal
   iterated function systems", arXiv:2303.12349, https://arxiv.org/abs/2303.12349. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.ChainMixing
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteAttractor
public import PaperLib.Dynamics.IteratedFunctionSystem.StrictAttractor
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Iterated Function Semigroups, Forward Minimality, Equicontinuity, and Hutchinson Attractors

Foundational definitions, equivalences, hyperspace metrics, attracting fixed-point
characterizations, and concrete `unitInterval` witnesses from Section 1 of Aliasghar Sarizadeh,
*Attractor for minimal iterated function systems* (`arXiv:2303.12349v1`, *Collectanea Mathematica*,
DOI `10.1007/s13348-023-00422-8`), reusing `Dynamics.setClosedHutchinsonOp`,
`Dynamics.IsStrictAttractor`, `Dynamics.IsStrictAttractorFullBasin`, and
`Dynamics.strictAttractorBasin`.

## Main declarations

- `Papers.arxiv_2303_12349.ifsStepSet`, `Papers.arxiv_2303_12349.ifsSemigroup`,
  `Papers.arxiv_2303_12349.ifsWordLen`: $k$-step compositions $\Phi^k$, generated semigroup
  $\Phi^+$, and minimal word length $|\varphi|$.
- `Papers.arxiv_2303_12349.ifsForwardOrbit`, `Papers.arxiv_2303_12349.IsIFSTransitivePt`,
  `Papers.arxiv_2303_12349.ifsTransSet`, `Papers.arxiv_2303_12349.IsIFSForwardInvariant`,
  `Papers.arxiv_2303_12349.IsIFSSemigroupInvariant`,
  `Papers.arxiv_2303_12349.IsForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.isForwardMinimalIFS_iff_ifsTransSet_eq_univ`,
  `Papers.arxiv_2303_12349.IsForwardMinimalIFS.of_subfamily`,
  `Papers.arxiv_2303_12349.IsForwardMinimalIFS.exists_finset_preimage_eq_univ`: forward orbits,
  transitivity, invariance, and forward minimality.
- `Papers.arxiv_2303_12349.ifsSupDist`, `Papers.arxiv_2303_12349.ifsSupPseudoMetricSpace`,
  `Papers.arxiv_2303_12349.ifsAugmentedMetricSpace`,
  `Papers.arxiv_2303_12349.IsIFSEquicontinuousPt`,
  `Papers.arxiv_2303_12349.isIFSEquicontinuousPt_iff_continuousAt_id`,
  `Papers.arxiv_2303_12349.IsIFSSensitivePt`, `Papers.arxiv_2303_12349.IsSensitiveIFS`,
  `Papers.arxiv_2303_12349.IsEquicontinuousIFS`,
  `Papers.arxiv_2303_12349.toTopologicalSpace_ifsAugmentedMetricSpace_eq_iff`,
  `Papers.arxiv_2303_12349.toTopologicalSpace_ifsSupPseudoMetricSpace_eq_of_id_mem`: supremum
  pseudometric $d_\Phi$, sensitivity, and equicontinuity.
- `Papers.arxiv_2303_12349.closedHutchinsonOp`,
  `Papers.arxiv_2303_12349.coe_hutchinsonOp_eq_closedHutchinsonOp`,
  `Papers.arxiv_2303_12349.coe_iterate_hutchinsonOp`,
  `Papers.arxiv_2303_12349.iterate_closedHutchinsonOp_eq`,
  `Papers.arxiv_2303_12349.uniformContinuous_hutchinsonOp`,
  `Papers.arxiv_2303_12349.dist_top_le_of_le`,
  `Papers.arxiv_2303_12349.dist_top_le_of_forall_exists_dist_le`,
  `Papers.arxiv_2303_12349.dist_top_lt_of_forall_exists_dist_lt`,
  `Papers.arxiv_2303_12349.hutchinsonSupDist`,
  `Papers.arxiv_2303_12349.hutchinsonSupDistMetricSpace`,
  `Papers.arxiv_2303_12349.equicontinuousAt_iterate_hutchinsonOp_iff_continuousAt_id`,
  `Papers.arxiv_2303_12349.IsIFSAttractor`, `Papers.arxiv_2303_12349.IsAsymptoticallyStableIFS`,
  `Papers.arxiv_2303_12349.IsIFSStrictAttractor`, `Papers.arxiv_2303_12349.ifsAttractorBasin`,
  `Papers.arxiv_2303_12349.IsIFSStrictAttractor.tendsto_of_subset_ifsAttractorBasin`,
  `Papers.arxiv_2303_12349.IsQuasiSymmetricIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_iff`,
  `Papers.arxiv_2303_12349.IsMetricAttractingFixedPt`,
  `Papers.arxiv_2303_12349.exists_iterate_subset_of_trapping_nhds`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_iff_exists_trapping_nhds`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_of_local_contraction`,
  `Papers.arxiv_2303_12349.isMetricAttractingFixedPt_of_contractingWith`,
  `Papers.arxiv_2303_12349.dyadicUnitIFS`, `Papers.arxiv_2303_12349.unitTentMap`,
  `Papers.arxiv_2303_12349.tentFoldUnitIFS`: Hutchinson iterates, $d_F$, attractors, basins,
  quasi-symmetry, shadowing, attracting fixed points, and `unitInterval` witnesses.

## Source correspondence

- Section 1, lines 92–116 & Section 2, Eq. `\label{minimalpro}` (line 367):
  `Papers.arxiv_2303_12349.ifsStepSet`, `Papers.arxiv_2303_12349.ifsSemigroup`,
  `Papers.arxiv_2303_12349.ifsWordLen`, `Papers.arxiv_2303_12349.ifsForwardOrbit`,
  `Papers.arxiv_2303_12349.IsIFSTransitivePt`, `Papers.arxiv_2303_12349.ifsTransSet`,
  `Papers.arxiv_2303_12349.IsIFSForwardInvariant`,
  `Papers.arxiv_2303_12349.IsIFSSemigroupInvariant`,
  `Papers.arxiv_2303_12349.IsForwardMinimalIFS`.
- Section 1, lines 118–133 (Eq. `\label{defmetric}`):
  `Papers.arxiv_2303_12349.ifsSupDist`, `Papers.arxiv_2303_12349.ifsSupPseudoMetricSpace`,
  `Papers.arxiv_2303_12349.ifsAugmentedMetricSpace`,
  `Papers.arxiv_2303_12349.IsIFSEquicontinuousPt`,
  `Papers.arxiv_2303_12349.IsIFSSensitivePt`, `Papers.arxiv_2303_12349.IsSensitiveIFS`,
  `Papers.arxiv_2303_12349.IsEquicontinuousIFS`.
- Section 1, lines 136–208 & Section 2, line 364:
  `Papers.arxiv_2303_12349.closedHutchinsonOp`, `Papers.arxiv_2303_12349.hutchinsonSupDist`,
  `Papers.arxiv_2303_12349.IsIFSAttractor`, `Papers.arxiv_2303_12349.IsAsymptoticallyStableIFS`,
  `Papers.arxiv_2303_12349.IsIFSStrictAttractor`, `Papers.arxiv_2303_12349.ifsAttractorBasin`,
  `Papers.arxiv_2303_12349.IsIFSStrictAttractor.tendsto_of_subset_ifsAttractorBasin`,
  `Papers.arxiv_2303_12349.IsQuasiSymmetricIFS`,
  `Papers.arxiv_2303_12349.hasShadowing_hutchinsonOp_iff`,
  `Papers.arxiv_2303_12349.IsMetricAttractingFixedPt`.

## Formalization notes

- Section 1, line 122 (`arXiv:2303.12349v1`): $d_\Phi$ is a pseudometric in general when
  non-injective continuous generators share fibers, since $\mathrm{id}_X \notin \Phi^+$ need not
  separate points (`Papers.arxiv_2303_12349.ifsSupDist_tentFoldUnitIFS_zero_one` on
  `unitInterval`). Topological equivalence on line 132 holds for $\max(d, d_\Phi)$
  (`Papers.arxiv_2303_12349.toTopologicalSpace_ifsAugmentedMetricSpace_eq_iff`) or when
  $\mathrm{id}_X \in \Phi^+$
  (`Papers.arxiv_2303_12349.toTopologicalSpace_ifsSupPseudoMetricSpace_eq_of_id_mem`).
- Section 1, lines 113 & 154 (`arXiv:2303.12349v1`): line 113 defines semigroup invariance via
  $\phi(A) = A$ for all $\phi \in \Phi^+$, whereas an attractor $A \in \mathcal{K}(X)$ on line 154
  satisfies Hutchinson invariance $F(A) = A$
  (`Papers.arxiv_2303_12349.IsIFSAttractor.hutchinsonOp_eq`), not branchwise surjectivity
  (`Papers.arxiv_2303_12349.not_isIFSSemigroupInvariant_dyadicUnitIFS_univ`).
-/

public section

namespace Papers.arxiv_2303_12349

open Set Filter TopologicalSpace Metric Dynamics PaperLib.Dynamics
open scoped NNReal Topology

/-! ### 1. Semigroup $\Phi^+$, $k$-step compositions $\Phi^k$, and minimal word length -/

section Semigroup
variable {ι κ X : Type*}

/-- The $k$-step composition family $\Phi^k$ generated by $w : \iota \to X \to X$. -/
@[expose] def ifsStepSet (w : ι → X → X) : ℕ → Set (X → X)
  | 0 => {id}
  | k + 1 => {φ | ∃ i : ι, ∃ ψ ∈ ifsStepSet w k, φ = w i ∘ ψ}

lemma ifsStepSet_zero (w : ι → X → X) : ifsStepSet w 0 = {id} := rfl
lemma ifsStepSet_succ (w : ι → X → X) (k : ℕ) :
    ifsStepSet w (k + 1) = {φ | ∃ i : ι, ∃ ψ ∈ ifsStepSet w k, φ = w i ∘ ψ} := rfl
@[simp, grind =] lemma mem_ifsStepSet_zero_iff {w : ι → X → X} {φ : X → X} :
    φ ∈ ifsStepSet w 0 ↔ φ = id := Iff.rfl
@[simp, grind =] lemma mem_ifsStepSet_succ_iff {w : ι → X → X} {k : ℕ} {φ : X → X} :
    φ ∈ ifsStepSet w (k + 1) ↔ ∃ i : ι, ∃ ψ ∈ ifsStepSet w k, φ = w i ∘ ψ := Iff.rfl
lemma mem_ifsStepSet_one_iff {w : ι → X → X} {φ : X → X} :
    φ ∈ ifsStepSet w 1 ↔ ∃ i : ι, φ = w i := by simp
lemma gen_mem_ifsStepSet_one (w : ι → X → X) (i : ι) : w i ∈ ifsStepSet w 1 :=
  mem_ifsStepSet_one_iff.mpr ⟨i, rfl⟩

/-- Composition maps $\Phi^m \times \Phi^n$ into $\Phi^{m+n}$. -/
theorem comp_mem_ifsStepSet_add {w : ι → X → X} {m n : ℕ} {φ ψ : X → X}
    (hφ : φ ∈ ifsStepSet w m) (hψ : ψ ∈ ifsStepSet w n) : φ ∘ ψ ∈ ifsStepSet w (m + n) := by
  induction m generalizing φ with
  | zero =>
    rcases mem_ifsStepSet_zero_iff.mp hφ with rfl
    simpa only [Function.id_comp, Nat.zero_add] using hψ
  | succ m ih =>
    rcases mem_ifsStepSet_succ_iff.mp hφ with ⟨i, φ', hφ', rfl⟩
    rw [Nat.succ_add]; exact ⟨i, φ' ∘ ψ, ih hφ', rfl⟩

lemma iterate_mem_ifsStepSet (w : ι → X → X) (i : ι) (n : ℕ) : (w i)^[n] ∈ ifsStepSet w n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ']; exact ⟨i, (w i)^[n], ih, rfl⟩

lemma finite_ifsStepSet [Finite ι] (w : ι → X → X) (k : ℕ) : (ifsStepSet w k).Finite := by
  induction k with
  | zero => exact finite_singleton id
  | succ k ih =>
    have h_eq : ifsStepSet w (k + 1) = ⋃ i : ι, (fun ψ ↦ w i ∘ ψ) '' ifsStepSet w k := by
      ext φ; simp [eq_comm]
    rw [h_eq]; exact finite_iUnion fun i ↦ ih.image _

lemma nonempty_ifsStepSet [Nonempty ι] (w : ι → X → X) (k : ℕ) : (ifsStepSet w k).Nonempty :=
  let ⟨i⟩ := ‹Nonempty ι›; ⟨(w i)^[k], iterate_mem_ifsStepSet w i k⟩

lemma continuous_of_mem_ifsStepSet [TopologicalSpace X] {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) {k : ℕ} {φ : X → X} (hφ : φ ∈ ifsStepSet w k) :
    Continuous φ := by
  induction k generalizing φ with
  | zero => rcases mem_ifsStepSet_zero_iff.mp hφ with rfl; exact continuous_id
  | succ k ih =>
    rcases mem_ifsStepSet_succ_iff.mp hφ with ⟨i, ψ, hψ, rfl⟩; exact (hw i).comp (ih hψ)

lemma ifsStepSet_subset_of_subfamily {w : ι → X → X} {w' : κ → X → X}
    (hsub : ∀ j : κ, ∃ i : ι, w' j = w i) (k : ℕ) : ifsStepSet w' k ⊆ ifsStepSet w k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rintro _ ⟨j, ψ, hψ, rfl⟩; obtain ⟨i, hi⟩ := hsub j; exact ⟨i, ψ, ih hψ, by rw [hi]⟩

/-- The composition semigroup $\Phi^+ := \bigcup_{k \ge 1} \Phi^k$ generated by $w$. -/
@[expose] def ifsSemigroup (w : ι → X → X) : Set (X → X) := ⋃ k ≥ 1, ifsStepSet w k

lemma ifsSemigroup_def (w : ι → X → X) : ifsSemigroup w = ⋃ k ≥ 1, ifsStepSet w k := rfl
@[simp, grind =] lemma mem_ifsSemigroup_iff {w : ι → X → X} {φ : X → X} :
    φ ∈ ifsSemigroup w ↔ ∃ k ≥ 1, φ ∈ ifsStepSet w k := by simp [ifsSemigroup]
lemma mem_ifsSemigroup_of_mem_ifsStepSet {w : ι → X → X} {k : ℕ} (hk : 1 ≤ k) {φ : X → X}
    (hφ : φ ∈ ifsStepSet w k) : φ ∈ ifsSemigroup w := mem_ifsSemigroup_iff.mpr ⟨k, hk, hφ⟩
lemma gen_mem_ifsSemigroup (w : ι → X → X) (i : ι) : w i ∈ ifsSemigroup w :=
  mem_ifsSemigroup_of_mem_ifsStepSet le_rfl (gen_mem_ifsStepSet_one w i)
lemma comp_mem_ifsSemigroup {w : ι → X → X} {φ ψ : X → X}
    (hφ : φ ∈ ifsSemigroup w) (hψ : ψ ∈ ifsSemigroup w) : φ ∘ ψ ∈ ifsSemigroup w := by
  obtain ⟨m, hm, hφm⟩ := mem_ifsSemigroup_iff.mp hφ
  obtain ⟨n, _, hψn⟩ := mem_ifsSemigroup_iff.mp hψ
  exact mem_ifsSemigroup_of_mem_ifsStepSet (by omega) (comp_mem_ifsStepSet_add hφm hψn)
lemma iterate_mem_ifsSemigroup (w : ι → X → X) (i : ι) {n : ℕ} (hn : 1 ≤ n) :
    (w i)^[n] ∈ ifsSemigroup w :=
  mem_ifsSemigroup_of_mem_ifsStepSet hn (iterate_mem_ifsStepSet w i n)
lemma nonempty_ifsSemigroup [Nonempty ι] (w : ι → X → X) : (ifsSemigroup w).Nonempty :=
  let ⟨i⟩ := ‹Nonempty ι›; ⟨w i, gen_mem_ifsSemigroup w i⟩
lemma continuous_of_mem_ifsSemigroup [TopologicalSpace X] {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) {φ : X → X} (hφ : φ ∈ ifsSemigroup w) : Continuous φ :=
  let ⟨_, _, hφk⟩ := mem_ifsSemigroup_iff.mp hφ; continuous_of_mem_ifsStepSet hw hφk
lemma ifsSemigroup_subset_of_subfamily {w : ι → X → X} {w' : κ → X → X}
    (hsub : ∀ j : κ, ∃ i : ι, w' j = w i) : ifsSemigroup w' ⊆ ifsSemigroup w := fun _ hφ ↦
  let ⟨k, hk, hφk⟩ := mem_ifsSemigroup_iff.mp hφ
  mem_ifsSemigroup_of_mem_ifsStepSet hk (ifsStepSet_subset_of_subfamily hsub k hφk)

/-- Minimal word length $|\varphi| \ge 1$ of $\varphi \in \Phi^+$. -/
@[expose] noncomputable def ifsWordLen (w : ι → X → X) (φ : X → X) (hφ : φ ∈ ifsSemigroup w) : ℕ :=
  @Nat.find (fun n ↦ 1 ≤ n ∧ φ ∈ ifsStepSet w n) (Classical.decPred _) (mem_ifsSemigroup_iff.mp hφ)

lemma ifsWordLen_def (w : ι → X → X) (φ : X → X) (hφ : φ ∈ ifsSemigroup w) :
    ifsWordLen w φ hφ = @Nat.find (fun n ↦ 1 ≤ n ∧ φ ∈ ifsStepSet w n) (Classical.decPred _)
      (mem_ifsSemigroup_iff.mp hφ) := rfl
lemma ifsWordLen_pos {w : ι → X → X} {φ : X → X} (hφ : φ ∈ ifsSemigroup w) :
    1 ≤ ifsWordLen w φ hφ :=
  (@Nat.find_spec (fun n ↦ 1 ≤ n ∧ φ ∈ ifsStepSet w n) (Classical.decPred _)
    (mem_ifsSemigroup_iff.mp hφ)).1
lemma mem_ifsStepSet_ifsWordLen {w : ι → X → X} {φ : X → X} (hφ : φ ∈ ifsSemigroup w) :
    φ ∈ ifsStepSet w (ifsWordLen w φ hφ) :=
  (@Nat.find_spec (fun n ↦ 1 ≤ n ∧ φ ∈ ifsStepSet w n) (Classical.decPred _)
    (mem_ifsSemigroup_iff.mp hφ)).2
lemma ifsWordLen_le_of_mem_ifsStepSet {w : ι → X → X} {φ : X → X} (hφ : φ ∈ ifsSemigroup w)
    {n : ℕ} (hn : 1 ≤ n) (h : φ ∈ ifsStepSet w n) : ifsWordLen w φ hφ ≤ n :=
  @Nat.find_min' (fun k ↦ 1 ≤ k ∧ φ ∈ ifsStepSet w k) (Classical.decPred _)
    (mem_ifsSemigroup_iff.mp hφ) n ⟨hn, h⟩

end Semigroup

/-! ### 2. Forward orbits, transitive points, invariance, and forward minimality -/

section Minimality
variable {ι κ X : Type*}

/-- The forward orbit $\mathcal{O}^+_\Phi(x) := \{\varphi(x) \mid \varphi \in \Phi^+\}$ of $x$. -/
@[expose] def ifsForwardOrbit (w : ι → X → X) (x : X) : Set X :=
  {y : X | ∃ φ ∈ ifsSemigroup w, φ x = y}

lemma ifsForwardOrbit_def (w : ι → X → X) (x : X) :
    ifsForwardOrbit w x = {y : X | ∃ φ ∈ ifsSemigroup w, φ x = y} := rfl
@[simp, grind =] lemma mem_ifsForwardOrbit_iff {w : ι → X → X} {x y : X} :
    y ∈ ifsForwardOrbit w x ↔ ∃ φ ∈ ifsSemigroup w, φ x = y := Iff.rfl
lemma apply_mem_ifsForwardOrbit {w : ι → X → X} {φ : X → X} (hφ : φ ∈ ifsSemigroup w) (x : X) :
    φ x ∈ ifsForwardOrbit w x := ⟨φ, hφ, rfl⟩
lemma nonempty_ifsForwardOrbit [Nonempty ι] (w : ι → X → X) (x : X) :
    (ifsForwardOrbit w x).Nonempty :=
  let ⟨φ, hφ⟩ := nonempty_ifsSemigroup w; ⟨φ x, apply_mem_ifsForwardOrbit hφ x⟩

/-- A point $x \in X$ is a transitive point of $(X, \Phi^+)$ if
$\overline{\mathcal{O}^+_\Phi(x)} = X$. -/
@[expose] def IsIFSTransitivePt [TopologicalSpace X] (w : ι → X → X) (x : X) : Prop :=
  closure (ifsForwardOrbit w x) = Set.univ

lemma isIFSTransitivePt_def [TopologicalSpace X] (w : ι → X → X) (x : X) :
    IsIFSTransitivePt w x = (closure (ifsForwardOrbit w x) = Set.univ) := rfl
@[simp, grind =] lemma isIFSTransitivePt_iff [TopologicalSpace X] {w : ι → X → X} {x : X} :
    IsIFSTransitivePt w x ↔ closure (ifsForwardOrbit w x) = Set.univ := Iff.rfl
lemma IsIFSTransitivePt.dense [TopologicalSpace X] {w : ι → X → X} {x : X}
    (hx : IsIFSTransitivePt w x) : Dense (ifsForwardOrbit w x) := dense_iff_closure_eq.mpr hx
lemma IsIFSTransitivePt.exists_mem_open [TopologicalSpace X] {w : ι → X → X} {x : X}
    (hx : IsIFSTransitivePt w x) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ φ ∈ ifsSemigroup w, φ x ∈ U := by
  obtain ⟨_, hyU, φ, hφ, rfl⟩ := hx.dense.inter_open_nonempty U hU hne; exact ⟨φ, hφ, hyU⟩

/-- The set $\mathrm{Trans}(\Phi)$ of all transitive points of $(X, \Phi^+)$. -/
@[expose] def ifsTransSet [TopologicalSpace X] (w : ι → X → X) : Set X :=
  {x : X | IsIFSTransitivePt w x}

lemma ifsTransSet_def [TopologicalSpace X] (w : ι → X → X) :
    ifsTransSet w = {x : X | IsIFSTransitivePt w x} := rfl
@[simp, grind =] lemma mem_ifsTransSet_iff [TopologicalSpace X] {w : ι → X → X} {x : X} :
    x ∈ ifsTransSet w ↔ IsIFSTransitivePt w x := Iff.rfl

/-- A subset $A \subseteq X$ is forward invariant if $\varphi(A) \subseteq A$ for all
$\varphi \in \Phi^+$. -/
@[expose] def IsIFSForwardInvariant (w : ι → X → X) (A : Set X) : Prop :=
  ∀ φ ∈ ifsSemigroup w, φ '' A ⊆ A

lemma isIFSForwardInvariant_def (w : ι → X → X) (A : Set X) :
    IsIFSForwardInvariant w A = ∀ φ ∈ ifsSemigroup w, φ '' A ⊆ A := rfl
@[simp, grind =] lemma isIFSForwardInvariant_iff {w : ι → X → X} {A : Set X} :
    IsIFSForwardInvariant w A ↔ ∀ φ ∈ ifsSemigroup w, φ '' A ⊆ A := Iff.rfl

/-- Forward invariance under $\Phi^+$ is equivalent to generator-wise `Set.MapsTo` invariance. -/
theorem isIFSForwardInvariant_iff_forall_mapsTo {w : ι → X → X} {A : Set X} :
    IsIFSForwardInvariant w A ↔ ∀ i : ι, MapsTo (w i) A A := by
  refine ⟨fun h i x hx ↦ h (w i) (gen_mem_ifsSemigroup w i) (mem_image_of_mem _ hx), fun h ↦ ?_⟩
  have hstep : ∀ (k : ℕ) (φ : X → X), φ ∈ ifsStepSet w k → MapsTo φ A A := by
    intro k; induction k with
    | zero => rintro φ rfl; exact mapsTo_id A
    | succ k ih => rintro φ ⟨i, ψ, hψ, rfl⟩; exact (h i).comp (ih ψ hψ)
  intro φ hφ; obtain ⟨k, _, hφk⟩ := mem_ifsSemigroup_iff.mp hφ; exact (hstep k φ hφk).image_subset

/-- For continuous generators $w_i$, $\overline{\mathcal{O}^+_\Phi(x)}$ is forward invariant. -/
theorem isIFSForwardInvariant_closure_ifsForwardOrbit [TopologicalSpace X] {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (x : X) :
    IsIFSForwardInvariant w (closure (ifsForwardOrbit w x)) := by
  refine isIFSForwardInvariant_iff_forall_mapsTo.mpr fun i ↦ mapsTo_iff_image_subset.mpr ?_
  have horb : w i '' ifsForwardOrbit w x ⊆ ifsForwardOrbit w x := by
    rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    exact ⟨w i ∘ ψ, comp_mem_ifsSemigroup (gen_mem_ifsSemigroup w i) hψ, rfl⟩
  exact (image_closure_subset_closure_image (hw i)).trans (closure_mono horb)

/-- A subset $A \subseteq X$ is semigroup-invariant if $\varphi(A) = A$ for all
$\varphi \in \Phi^+$. -/
@[expose] def IsIFSSemigroupInvariant (w : ι → X → X) (A : Set X) : Prop :=
  ∀ φ ∈ ifsSemigroup w, φ '' A = A

lemma isIFSSemigroupInvariant_def (w : ι → X → X) (A : Set X) :
    IsIFSSemigroupInvariant w A = ∀ φ ∈ ifsSemigroup w, φ '' A = A := rfl
@[simp, grind =] lemma isIFSSemigroupInvariant_iff {w : ι → X → X} {A : Set X} :
    IsIFSSemigroupInvariant w A ↔ ∀ φ ∈ ifsSemigroup w, φ '' A = A := Iff.rfl
lemma IsIFSSemigroupInvariant.isIFSForwardInvariant {w : ι → X → X} {A : Set X}
    (h : IsIFSSemigroupInvariant w A) : IsIFSForwardInvariant w A := fun φ hφ ↦ (h φ hφ).subset

/-- An IFS $(X, \Phi^+)$ is forward minimal if $X$ has no nonempty proper closed forward-invariant
subset. -/
@[expose] def IsForwardMinimalIFS [TopologicalSpace X] (w : ι → X → X) : Prop :=
  ∀ A : Set X, A.Nonempty → IsClosed A → IsIFSForwardInvariant w A → A = Set.univ

lemma isForwardMinimalIFS_def [TopologicalSpace X] (w : ι → X → X) : IsForwardMinimalIFS w =
    ∀ A : Set X, A.Nonempty → IsClosed A → IsIFSForwardInvariant w A → A = Set.univ := rfl
@[simp, grind =] lemma isForwardMinimalIFS_iff [TopologicalSpace X] {w : ι → X → X} :
    IsForwardMinimalIFS w ↔
      ∀ A : Set X, A.Nonempty → IsClosed A → IsIFSForwardInvariant w A → A = Set.univ := Iff.rfl

/-- Forward minimality is equivalent to every point of $X$ being transitive. -/
theorem isForwardMinimalIFS_iff_forall_isIFSTransitivePt [TopologicalSpace X] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) :
    IsForwardMinimalIFS w ↔ ∀ x : X, IsIFSTransitivePt w x := by
  refine ⟨fun hmin x ↦ hmin (closure (ifsForwardOrbit w x))
    (nonempty_ifsForwardOrbit w x).closure isClosed_closure
    (isIFSForwardInvariant_closure_ifsForwardOrbit hw x), fun htrans A hAne hAcl hAinv ↦ ?_⟩
  obtain ⟨x, hx⟩ := hAne
  have horb : ifsForwardOrbit w x ⊆ A := by rintro _ ⟨φ, hφ, rfl⟩; exact hAinv φ hφ ⟨x, hx, rfl⟩
  exact eq_univ_of_univ_subset ((htrans x).symm.subset.trans (hAcl.closure_subset_iff.mpr horb))

/-- Forward minimality is equivalent to $\mathrm{Trans}(\Phi) = X$. -/
theorem isForwardMinimalIFS_iff_ifsTransSet_eq_univ [TopologicalSpace X] [Nonempty ι]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) :
    IsForwardMinimalIFS w ↔ ifsTransSet w = Set.univ := by
  rw [isForwardMinimalIFS_iff_forall_isIFSTransitivePt hw, eq_univ_iff_forall]; rfl

/-- Subfamily monotonicity of forward minimality. -/
theorem IsForwardMinimalIFS.of_subfamily [TopologicalSpace X] {w : ι → X → X} {w' : κ → X → X}
    (hsub : ∀ j : κ, ∃ i : ι, w' j = w i) (hmin : IsForwardMinimalIFS w') :
    IsForwardMinimalIFS w := fun A hAne hAcl hAinv ↦
  hmin A hAne hAcl <| isIFSForwardInvariant_iff_forall_mapsTo.mpr fun j ↦ by
    obtain ⟨i, hi⟩ := hsub j; rw [hi]; exact isIFSForwardInvariant_iff_forall_mapsTo.mp hAinv i

/-- On a compact space $X$, forward minimality yields a finite open preimage cover of $X$. -/
theorem IsForwardMinimalIFS.exists_finset_preimage_eq_univ [TopologicalSpace X] [CompactSpace X]
    [Nonempty ι] {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ S : Finset (X → X), S.Nonempty ∧ (↑S : Set (X → X)) ⊆ ifsSemigroup w ∧
      (⋃ φ ∈ S, φ ⁻¹' U) = Set.univ := by
  classical
  have hcov : (Set.univ : Set X) ⊆ ⋃ φ : ifsSemigroup w, φ.1 ⁻¹' U := fun x _ ↦ by
    obtain ⟨φ, hφ, hxU⟩ :=
      ((isForwardMinimalIFS_iff_forall_isIFSTransitivePt hw).mp hmin x).exists_mem_open hU hne
    exact mem_iUnion.mpr ⟨⟨φ, hφ⟩, hxU⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun φ : ifsSemigroup w ↦ φ.1 ⁻¹' U)
    (fun φ ↦ hU.preimage (continuous_of_mem_ifsSemigroup hw φ.2)) hcov
  let S : Finset (X → X) := T.image Subtype.val
  have hS_sub : (↑S : Set (X → X)) ⊆ ifsSemigroup w := fun ψ hψ ↦ by
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hψ); exact φ.2
  have hS_univ : (⋃ φ ∈ S, φ ⁻¹' U) = Set.univ := eq_univ_of_univ_subset (hT.trans fun x hx ↦ by
    obtain ⟨φ, hφT, hxU⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨φ.1, Finset.mem_image_of_mem Subtype.val hφT, hxU⟩)
  obtain ⟨u, _⟩ := hne
  obtain ⟨φ, hφS, _⟩ := mem_iUnion₂.mp (hS_univ.symm ▸ mem_univ u)
  exact ⟨S, ⟨φ, hφS⟩, hS_sub, hS_univ⟩

end Minimality

/-! ### 3. Supremum pseudometric $d_\Phi$, sensitivity, and equicontinuity -/

section SupDistAndSensitivity
variable {ι κ X : Type*}

private lemma toTopologicalSpace_eq_of_forall_dist {Y : Type*} (m₁ m₂ : PseudoMetricSpace Y)
    (h₁₂ : ∀ (x : Y) {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ y : Y,
      @dist Y m₁.toDist y x < δ → @dist Y m₂.toDist y x < ε)
    (h₂₁ : ∀ (x : Y) {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ y : Y,
      @dist Y m₂.toDist y x < δ → @dist Y m₁.toDist y x < ε) :
    m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace := by
  have open_iff : ∀ (m : PseudoMetricSpace Y) (s : Set Y),
      @IsOpen Y m.toUniformSpace.toTopologicalSpace s ↔
        ∀ x ∈ s, ∃ ε > 0, ∀ y : Y, @dist Y m.toDist y x < ε → y ∈ s := fun m s ↦ by
    let _ : PseudoMetricSpace Y := m
    exact Metric.isOpen_iff.trans <| forall₂_congr fun _ _ ↦
      exists_congr fun _ ↦ and_congr_right fun _ ↦ Iff.rfl
  refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
  rw [open_iff m₁ s, open_iff m₂ s]
  exact ⟨fun hs x hx ↦ let ⟨ε, hε, hsub⟩ := hs x hx; let ⟨δ, hδ, hd⟩ := h₂₁ x hε
    ⟨δ, hδ, fun y hy ↦ hsub y (hd y hy)⟩,
    fun hs x hx ↦ let ⟨ε, hε, hsub⟩ := hs x hx; let ⟨δ, hδ, hd⟩ := h₁₂ x hε
    ⟨δ, hδ, fun y hy ↦ hsub y (hd y hy)⟩⟩

private lemma exists_delta_of_toTopologicalSpace_eq {Y : Type*} (m₁ m₂ : PseudoMetricSpace Y)
    (heq : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (x : Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Y, @dist Y m₂.toDist y x < δ → @dist Y m₁.toDist y x < ε := by
  have hopen₁ : @IsOpen Y m₁.toUniformSpace.toTopologicalSpace
      {y : Y | @dist Y m₁.toDist y x < ε} := by
    let _ : PseudoMetricSpace Y := m₁; exact Metric.isOpen_ball
  let _ : PseudoMetricSpace Y := m₂
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (heq ▸ hopen₁) x (by simp [m₁.dist_self, hε])
  exact ⟨δ, hδ, fun y hy ↦ hsub hy⟩

section PseudoMetric
variable [PseudoMetricSpace X]

/-- The supremum pseudometric $d_\Phi(x_1, x_2) := \sup_{\varphi \in \Phi^+}
\mathrm{dist}(\varphi(x_1), \varphi(x_2))$. -/
@[expose] noncomputable def ifsSupDist (w : ι → X → X) (x₁ x₂ : X) : ℝ :=
  sSup ((fun φ : X → X ↦ dist (φ x₁) (φ x₂)) '' ifsSemigroup w)

lemma ifsSupDist_def (w : ι → X → X) (x₁ x₂ : X) :
    ifsSupDist w x₁ x₂ = sSup ((fun φ : X → X ↦ dist (φ x₁) (φ x₂)) '' ifsSemigroup w) := rfl
lemma ifsSupDist_nonneg (w : ι → X → X) (x₁ x₂ : X) : 0 ≤ ifsSupDist w x₁ x₂ := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨φ, _, rfl⟩; exact dist_nonneg
@[simp, grind =] lemma ifsSupDist_self (w : ι → X → X) (x : X) : ifsSupDist w x x = 0 := by
  refine le_antisymm (Real.sSup_nonpos ?_) (ifsSupDist_nonneg w x x); rintro _ ⟨φ, _, rfl⟩; simp
lemma ifsSupDist_comm (w : ι → X → X) (x₁ x₂ : X) : ifsSupDist w x₁ x₂ = ifsSupDist w x₂ x₁ := by
  simp only [ifsSupDist_def, dist_comm]

lemma bddAbove_image_dist_ifsSemigroup [BoundedSpace X] (w : ι → X → X) (x₁ x₂ : X) :
    BddAbove ((fun φ : X → X ↦ dist (φ x₁) (φ x₂)) '' ifsSemigroup w) := by
  refine ⟨Metric.diam (Set.univ : Set X), ?_⟩; rintro _ ⟨φ, _, rfl⟩
  exact Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
    (mem_univ _) (mem_univ _)
lemma dist_apply_le_ifsSupDist [BoundedSpace X] {w : ι → X → X} {φ : X → X}
    (hφ : φ ∈ ifsSemigroup w) (x₁ x₂ : X) : dist (φ x₁) (φ x₂) ≤ ifsSupDist w x₁ x₂ :=
  le_csSup (bddAbove_image_dist_ifsSemigroup w x₁ x₂) (mem_image_of_mem _ hφ)
lemma ifsSupDist_le_iff [BoundedSpace X] [Nonempty ι] {w : ι → X → X} {x₁ x₂ : X} {c : ℝ} :
    ifsSupDist w x₁ x₂ ≤ c ↔ ∀ φ ∈ ifsSemigroup w, dist (φ x₁) (φ x₂) ≤ c := by
  rw [ifsSupDist_def, csSup_le_iff (bddAbove_image_dist_ifsSemigroup w x₁ x₂)
    ((nonempty_ifsSemigroup w).image _), forall_mem_image]
lemma ifsSupDist_le_diam_univ [BoundedSpace X] [Nonempty ι] (w : ι → X → X) (x₁ x₂ : X) :
    ifsSupDist w x₁ x₂ ≤ Metric.diam (Set.univ : Set X) :=
  ifsSupDist_le_iff.mpr fun _ _ ↦ Metric.dist_le_diam_of_mem
    (Bornology.isBounded_univ.mpr inferInstance) (mem_univ _) (mem_univ _)
lemma ifsSupDist_triangle [BoundedSpace X] [Nonempty ι] (w : ι → X → X) (x₁ x₂ x₃ : X) :
    ifsSupDist w x₁ x₃ ≤ ifsSupDist w x₁ x₂ + ifsSupDist w x₂ x₃ :=
  ifsSupDist_le_iff.mpr fun φ hφ ↦ (dist_triangle (φ x₁) (φ x₂) (φ x₃)).trans
    (add_le_add (dist_apply_le_ifsSupDist hφ x₁ x₂) (dist_apply_le_ifsSupDist hφ x₂ x₃))

/-- The pseudometric space $(X, d_\Phi)$ induced by `Papers.arxiv_2303_12349.ifsSupDist`. -/
@[expose, instance_reducible]
noncomputable def ifsSupPseudoMetricSpace [BoundedSpace X] [Nonempty ι]
    (w : ι → X → X) : PseudoMetricSpace X where
  dist := ifsSupDist w
  dist_self := ifsSupDist_self w
  dist_comm := ifsSupDist_comm w
  dist_triangle := ifsSupDist_triangle w

lemma ifsSupPseudoMetricSpace_dist [BoundedSpace X] [Nonempty ι] (w : ι → X → X) (x₁ x₂ : X) :
    @dist X (ifsSupPseudoMetricSpace w).toDist x₁ x₂ = ifsSupDist w x₁ x₂ := rfl

private lemma isBounded_ifsSupPseudoMetricSpace [BoundedSpace X] [Nonempty ι]
    (w : ι → X → X) (U : Set X) :
    @Bornology.IsBounded X (ifsSupPseudoMetricSpace w).toBornology U := by
  let D : ℝ := Metric.diam (Set.univ : Set X)
  have hD : ∀ x y : X, ifsSupDist w x y ≤ D := ifsSupDist_le_diam_univ w
  let _ : PseudoMetricSpace X := ifsSupPseudoMetricSpace w
  exact Metric.isBounded_iff.mpr ⟨D, fun x _ y _ ↦ hD x y⟩

/-- A point $x \in X$ is an equicontinuous point of $(X, \Phi^+)$ if $\Phi^+$ is equicontinuous at
$x$. -/
@[expose] def IsIFSEquicontinuousPt (w : ι → X → X) (x : X) : Prop :=
  EquicontinuousAt (fun φ : ifsSemigroup w ↦ (φ : X → X)) x

lemma isIFSEquicontinuousPt_def (w : ι → X → X) (x : X) :
    IsIFSEquicontinuousPt w x = EquicontinuousAt (fun φ : ifsSemigroup w ↦ (φ : X → X)) x := rfl
@[simp, grind =] theorem isIFSEquicontinuousPt_iff {w : ι → X → X} {x : X} :
    IsIFSEquicontinuousPt w x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ∀ φ ∈ ifsSemigroup w, dist (φ x) (φ y) < ε := by
  simp only [isIFSEquicontinuousPt_def, Metric.equicontinuousAt_iff, Subtype.forall]

/-- Equivalence between `Papers.arxiv_2303_12349.IsIFSEquicontinuousPt` and continuity of
$\mathrm{id}_X : (X, d) \to (X, d_\Phi)$ at $x$. -/
theorem isIFSEquicontinuousPt_iff_continuousAt_id [BoundedSpace X] [Nonempty ι]
    {w : ι → X → X} {x : X} :
    IsIFSEquicontinuousPt w x ↔
      @ContinuousAt X X ‹PseudoMetricSpace X›.toUniformSpace.toTopologicalSpace
        (ifsSupPseudoMetricSpace w).toUniformSpace.toTopologicalSpace id x := by
  refine isIFSEquicontinuousPt_iff.trans (Iff.trans ?_
    (@Metric.continuousAt_iff X X ‹PseudoMetricSpace X› (ifsSupPseudoMetricSpace w) id x).symm)
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hy ↦ (ifsSupDist_le_iff.mpr fun φ hφ ↦ ?_).trans_lt (half_lt_self hε)⟩
    rw [dist_comm]; exact (hball y hy φ hφ).le
  · obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy φ hφ ↦ ?_⟩
    rw [dist_comm]; exact (dist_apply_le_ifsSupDist hφ y x).trans_lt (hball hy)

/-- A point $x \in X$ is a sensitive point of $(X, \Phi^+)$ if it is not equicontinuous. -/
@[expose] def IsIFSSensitivePt (w : ι → X → X) (x : X) : Prop := ¬ IsIFSEquicontinuousPt w x

lemma isIFSSensitivePt_def (w : ι → X → X) (x : X) :
    IsIFSSensitivePt w x = ¬ IsIFSEquicontinuousPt w x := rfl
@[simp, grind =] lemma isIFSSensitivePt_iff {w : ι → X → X} {x : X} :
    IsIFSSensitivePt w x ↔ ¬ IsIFSEquicontinuousPt w x := Iff.rfl
/-- Metric $\varepsilon$-$\delta$ characterization of
`Papers.arxiv_2303_12349.IsIFSSensitivePt`. -/
theorem isIFSSensitivePt_iff_exists_pos {w : ι → X → X} {x : X} :
    IsIFSSensitivePt w x ↔
      ∃ ε > 0, ∀ δ > 0, ∃ y : X, dist y x < δ ∧ ∃ φ ∈ ifsSemigroup w, ε ≤ dist (φ x) (φ y) := by
  rw [isIFSSensitivePt_iff, isIFSEquicontinuousPt_iff]; push Not; rfl

/-- An IFS $(X, \Phi^+)$ is sensitive if some $\varepsilon > 0$ bounds below the $d_\Phi$-diameter
of every nonempty open subset $U \subseteq X$. -/
@[expose] def IsSensitiveIFS [BoundedSpace X] [Nonempty ι] (w : ι → X → X) : Prop :=
  ∃ ε > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ε ≤ @Metric.diam X (ifsSupPseudoMetricSpace w) U

lemma isSensitiveIFS_def [BoundedSpace X] [Nonempty ι] (w : ι → X → X) : IsSensitiveIFS w =
    ∃ ε > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
      ε ≤ @Metric.diam X (ifsSupPseudoMetricSpace w) U := rfl
@[simp, grind =] lemma isSensitiveIFS_iff [BoundedSpace X] [Nonempty ι] {w : ι → X → X} :
    IsSensitiveIFS w ↔ ∃ ε > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
      ε ≤ @Metric.diam X (ifsSupPseudoMetricSpace w) U := Iff.rfl

/-- Pointwise pair criterion for `Papers.arxiv_2303_12349.IsSensitiveIFS`. -/
theorem isSensitiveIFS_of_forall_open_exists [BoundedSpace X] [Nonempty ι] {w : ι → X → X}
    (h : ∃ ε > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ x₁ ∈ U, ∃ x₂ ∈ U, ∃ φ ∈ ifsSemigroup w, ε ≤ dist (φ x₁) (φ x₂)) :
    IsSensitiveIFS w := by
  obtain ⟨ε, hε, hpair⟩ := h; refine ⟨ε, hε, fun U hU hne ↦ ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, φ, hφ, hdist⟩ := hpair U hU hne
  have hsup : ε ≤ ifsSupDist w x₁ x₂ := hdist.trans (dist_apply_le_ifsSupDist hφ x₁ x₂)
  have hbdd := isBounded_ifsSupPseudoMetricSpace w U
  let _ : PseudoMetricSpace X := ifsSupPseudoMetricSpace w
  exact hsup.trans (Metric.dist_le_diam_of_mem hbdd hx₁ hx₂)

/-- Extraction of separated pairs in every nonempty open set from
`Papers.arxiv_2303_12349.IsSensitiveIFS`. -/
theorem IsSensitiveIFS.exists_pair_dist_ge [BoundedSpace X] [Nonempty ι] {w : ι → X → X}
    (hsens : IsSensitiveIFS w) :
    ∃ c > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ x₁ ∈ U, ∃ x₂ ∈ U, ∃ φ ∈ ifsSemigroup w, c ≤ dist (φ x₁) (φ x₂) := by
  obtain ⟨ε, hε, hdiam⟩ := hsens; refine ⟨ε / 2, half_pos hε, fun U hU hne ↦ ?_⟩
  have hlt : ε / 2 < @Metric.diam X (ifsSupPseudoMetricSpace w) U :=
    (half_lt_self hε).trans_le (hdiam U hU hne)
  by_contra! hcon
  have hsup : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ifsSupDist w x₁ x₂ ≤ ε / 2 := fun x₁ hx₁ x₂ hx₂ ↦
    ifsSupDist_le_iff.mpr fun φ hφ ↦ (hcon x₁ hx₁ x₂ hx₂ φ hφ).le
  have hle : @Metric.diam X (ifsSupPseudoMetricSpace w) U ≤ ε / 2 := by
    let _ : PseudoMetricSpace X := ifsSupPseudoMetricSpace w
    exact Metric.diam_le_of_forall_dist_le (half_pos hε).le hsup
  exact hlt.not_ge hle

/-- Subfamily monotonicity of `Papers.arxiv_2303_12349.IsSensitiveIFS`. -/
theorem IsSensitiveIFS.of_subfamily [BoundedSpace X] [Nonempty ι] [Nonempty κ]
    {w : ι → X → X} {w' : κ → X → X} (hsub : ∀ j : κ, ∃ i : ι, w' j = w i)
    (hsens : IsSensitiveIFS w') : IsSensitiveIFS w := by
  obtain ⟨c, hc, hpair⟩ := hsens.exists_pair_dist_ge
  refine isSensitiveIFS_of_forall_open_exists ⟨c, hc, fun U hU hne ↦ ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, φ, hφ, hdist⟩ := hpair U hU hne
  exact ⟨x₁, hx₁, x₂, hx₂, φ, ifsSemigroup_subset_of_subfamily hsub hφ, hdist⟩

/-- An IFS admitting an equicontinuous point cannot be sensitive. -/
theorem not_isSensitiveIFS_of_exists_isIFSEquicontinuousPt [BoundedSpace X] [Nonempty ι]
    {w : ι → X → X} (heq : ∃ x : X, IsIFSEquicontinuousPt w x) : ¬ IsSensitiveIFS w := by
  obtain ⟨x, hx⟩ := heq; intro hsens; obtain ⟨c, hc, hpair⟩ := hsens.exists_pair_dist_ge
  obtain ⟨δ, hδ, hball⟩ := isIFSEquicontinuousPt_iff.mp hx (c / 2) (half_pos hc)
  obtain ⟨x₁, hx₁, x₂, hx₂, φ, hφ, hdist⟩ :=
    hpair (Metric.ball x δ) Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
  have htri : dist (φ x₁) (φ x₂) < c :=
    calc dist (φ x₁) (φ x₂)
        ≤ dist (φ x) (φ x₁) + dist (φ x) (φ x₂) := dist_triangle_left _ _ _
      _ < c / 2 + c / 2 := add_lt_add (hball x₁ (Metric.mem_ball.mp hx₁) φ hφ)
          (hball x₂ (Metric.mem_ball.mp hx₂) φ hφ)
      _ = c := add_halves c
  exact htri.not_ge hdist

/-- An IFS $(X, \Phi^+)$ is equicontinuous if every point of $X$ is an equicontinuous point. -/
@[expose] def IsEquicontinuousIFS (w : ι → X → X) : Prop := ∀ x : X, IsIFSEquicontinuousPt w x

lemma isEquicontinuousIFS_def (w : ι → X → X) :
    IsEquicontinuousIFS w = ∀ x : X, IsIFSEquicontinuousPt w x := rfl
@[simp, grind =] lemma isEquicontinuousIFS_iff {w : ι → X → X} :
    IsEquicontinuousIFS w ↔ ∀ x : X, IsIFSEquicontinuousPt w x := Iff.rfl
/-- `Papers.arxiv_2303_12349.IsEquicontinuousIFS` is equivalent to `Equicontinuous` of
$\Phi^+$. -/
theorem isEquicontinuousIFS_iff_equicontinuous {w : ι → X → X} :
    IsEquicontinuousIFS w ↔ Equicontinuous (fun φ : ifsSemigroup w ↦ (φ : X → X)) := Iff.rfl

end PseudoMetric

section AugmentedMetric
variable [MetricSpace X] [BoundedSpace X] [Nonempty ι]

/-- The augmented metric space on $X$ with distance $\max(\mathrm{dist}(x_1, x_2),
d_\Phi(x_1, x_2))$. -/
@[expose, instance_reducible]
noncomputable def ifsAugmentedMetricSpace (w : ι → X → X) : MetricSpace X where
  dist x₁ x₂ := max (dist x₁ x₂) (ifsSupDist w x₁ x₂)
  dist_self x := by simp
  dist_comm x₁ x₂ := by rw [dist_comm, ifsSupDist_comm]
  dist_triangle x₁ x₂ x₃ := max_le
    ((dist_triangle x₁ x₂ x₃).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((ifsSupDist_triangle w x₁ x₂ x₃).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  eq_of_dist_eq_zero {x₁ x₂} h := dist_eq_zero.mp <|
    le_antisymm ((le_max_left (dist x₁ x₂) (ifsSupDist w x₁ x₂)).trans h.le) dist_nonneg

lemma ifsAugmentedMetricSpace_dist (w : ι → X → X) (x₁ x₂ : X) :
    @dist X (ifsAugmentedMetricSpace w).toDist x₁ x₂ = max (dist x₁ x₂) (ifsSupDist w x₁ x₂) := rfl

/-- On a bounded metric space $X$, $\max(d, d_\Phi)$ induces the ambient topology on $X$ if and only
if $(X, \Phi^+)$ is equicontinuous. -/
theorem toTopologicalSpace_ifsAugmentedMetricSpace_eq_iff {w : ι → X → X} :
    (ifsAugmentedMetricSpace w).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace X›.toUniformSpace.toTopologicalSpace ↔ IsEquicontinuousIFS w := by
  refine ⟨fun heq x ↦ isIFSEquicontinuousPt_iff.mpr fun ε hε ↦ ?_, fun heq ↦
    toTopologicalSpace_eq_of_forall_dist (ifsAugmentedMetricSpace w).toPseudoMetricSpace
      ‹MetricSpace X›.toPseudoMetricSpace ?_ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := exists_delta_of_toTopologicalSpace_eq
      (ifsAugmentedMetricSpace w).toPseudoMetricSpace ‹MetricSpace X›.toPseudoMetricSpace heq x hε
    refine ⟨δ, hδ, fun y hy φ hφ ↦ ?_⟩
    rw [dist_comm]
    exact (dist_apply_le_ifsSupDist hφ y x).trans_lt
      ((le_max_right (dist y x) (ifsSupDist w y x)).trans_lt (hball y hy))
  · exact fun x {ε} hε ↦ ⟨ε, hε, fun y hy ↦ (le_max_left (dist y x) (ifsSupDist w y x)).trans_lt hy⟩
  · intro x ε hε
    obtain ⟨δ, hδ, hball⟩ := isIFSEquicontinuousPt_iff.mp (heq x) (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun y hy ↦ max_lt ?_ ?_⟩
    · exact (hy.trans_le (min_le_right _ _)).trans (half_lt_self hε)
    · refine (ifsSupDist_le_iff.mpr fun φ hφ ↦ ?_).trans_lt (half_lt_self hε)
      rw [dist_comm]; exact (hball y (hy.trans_le (min_le_left _ _)) φ hφ).le

/-- When $\mathrm{id}_X \in \Phi^+$ and $(X, \Phi^+)$ is equicontinuous on a bounded metric space,
$d_\Phi$ induces the ambient topology on $X$. -/
theorem toTopologicalSpace_ifsSupPseudoMetricSpace_eq_of_id_mem {w : ι → X → X}
    (hid : id ∈ ifsSemigroup w) (heq : IsEquicontinuousIFS w) :
    (ifsSupPseudoMetricSpace w).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace X›.toUniformSpace.toTopologicalSpace := by
  refine toTopologicalSpace_eq_of_forall_dist (ifsSupPseudoMetricSpace w)
    ‹MetricSpace X›.toPseudoMetricSpace
    (fun x {ε} hε ↦ ⟨ε, hε, fun y hy ↦ (dist_apply_le_ifsSupDist hid y x).trans_lt hy⟩) ?_
  intro x ε hε
  obtain ⟨δ, hδ, hball⟩ := isIFSEquicontinuousPt_iff.mp (heq x) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy ↦ (ifsSupDist_le_iff.mpr fun φ hφ ↦ ?_).trans_lt (half_lt_self hε)⟩
  rw [dist_comm]; exact (hball y hy φ hφ).le

end AugmentedMetric
end SupDistAndSensitivity

/-! ### 4. Hutchinson iterates, $d_F$, attractors, basins, quasi-symmetry, and fixed points -/

section HutchinsonIterates
variable {ι X : Type*} [TopologicalSpace X]

/-- The closed set-level Hutchinson operator $F(Y) := \overline{\bigcup_{i \in \iota} w_i(Y)}$. -/
abbrev closedHutchinsonOp (w : ι → X → X) (Y : Set X) : Set X :=
  Dynamics.setClosedHutchinsonOp w Y

lemma closedHutchinsonOp_def (w : ι → X → X) :
    closedHutchinsonOp w = fun Y : Set X ↦ closure (setHutchinsonOp w Y) :=
  funext fun Y ↦ setClosedHutchinsonOp_eq_closure_setHutchinsonOp w Y
@[simp, grind =] lemma closedHutchinsonOp_apply (w : ι → X → X) (Y : Set X) :
    closedHutchinsonOp w Y = closure (setHutchinsonOp w Y) :=
  setClosedHutchinsonOp_eq_closure_setHutchinsonOp w Y

/-- On a Hausdorff space $X$, `Dynamics.hutchinsonOp` agrees with
`Papers.arxiv_2303_12349.closedHutchinsonOp`. -/
theorem coe_hutchinsonOp_eq_closedHutchinsonOp [T2Space X] [Finite ι] [Nonempty ι]
    (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) (B : NonemptyCompacts X) :
    (hutchinsonOp w hw B : Set X) = closedHutchinsonOp w (B : Set X) := by
  rw [closedHutchinsonOp_apply, ← coe_hutchinsonOp_eq_setHutchinsonOp w hw B]
  exact (hutchinsonOp w hw B).isCompact.isClosed.closure_eq.symm

/-- Representation of `(hutchinsonOp w hw)^[k] B` as $\bigcup_{\varphi \in \Phi^k} \varphi(B)$. -/
theorem coe_iterate_hutchinsonOp [Finite ι] [Nonempty ι]
    (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) (k : ℕ) (B : NonemptyCompacts X) :
    ((hutchinsonOp w hw)^[k] B : Set X) = ⋃ φ ∈ ifsStepSet w k, φ '' (B : Set X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_hutchinsonOp, ih]; ext x
    simp only [mem_iUnion, mem_image, mem_ifsStepSet_succ_iff]
    constructor
    · rintro ⟨i, _, ⟨ψ, hψ, y, hyB, rfl⟩, rfl⟩; exact ⟨w i ∘ ψ, ⟨i, ψ, hψ, rfl⟩, y, hyB, rfl⟩
    · rintro ⟨_, ⟨i, ψ, hψ, rfl⟩, y, hyB, rfl⟩; exact ⟨i, ψ y, ⟨ψ, hψ, y, hyB, rfl⟩, rfl⟩

lemma mem_iterate_hutchinsonOp_iff [Finite ι] [Nonempty ι]
    (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) (k : ℕ) (B : NonemptyCompacts X) {x : X} :
    x ∈ (hutchinsonOp w hw)^[k] B ↔ ∃ φ ∈ ifsStepSet w k, ∃ y ∈ B, φ y = x := by
  rw [← SetLike.mem_coe, coe_iterate_hutchinsonOp]; simp

/-- For $k \ge 1$ and continuous $w_i$, $F^{[k]}(Y) = \overline{\bigcup_{\varphi \in \Phi^k}
\varphi(Y)}$. -/
theorem iterate_closedHutchinsonOp_eq (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    {k : ℕ} (hk : 1 ≤ k) (Y : Set X) :
    (closedHutchinsonOp w)^[k] Y = closure (⋃ φ ∈ ifsStepSet w k, φ '' Y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_one, closedHutchinsonOp_apply, setHutchinsonOp_apply]
    congr 1; ext x; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (Nat.succ_pos m), closedHutchinsonOp_apply,
      setHutchinsonOp_apply]
    let S : Set X := ⋃ ψ ∈ ifsStepSet w (m + 1), ψ '' Y
    have hcl : closure (⋃ i : ι, w i '' closure S) = closure (⋃ i : ι, w i '' S) := by
      refine le_antisymm (closure_minimal (iUnion_subset fun i ↦ ?_) isClosed_closure)
        (closure_mono (iUnion_mono fun i ↦ image_mono subset_closure))
      exact (image_closure_subset_closure_image (hw i)).trans
        (closure_mono (subset_iUnion (fun j ↦ w j '' S) i))
    rw [hcl]; congr 1; ext x
    simp only [S, mem_iUnion, mem_image, mem_ifsStepSet_succ_iff]
    constructor
    · rintro ⟨i, _, ⟨ψ, hψ, y, hy, rfl⟩, rfl⟩; exact ⟨w i ∘ ψ, ⟨i, ψ, hψ, rfl⟩, y, hy, rfl⟩
    · rintro ⟨_, ⟨i, ψ, hψ, rfl⟩, y, hy, rfl⟩; exact ⟨i, ψ y, ⟨ψ, hψ, y, hy, rfl⟩, rfl⟩

end HutchinsonIterates

section CompactHyperspace
variable {ι X : Type*} [MetricSpace X]

/-- The supremum metric $d_F(A, B) := \sup_{n \ge 0} d_{\mathrm{H}}(F^{[n]}(A), F^{[n]}(B))$ on
$\mathcal{K}(X)$. -/
@[expose] noncomputable def hutchinsonSupDist [Finite ι] [Nonempty ι] (w : ι → X → X)
    (hw : ∀ i : ι, Continuous (w i)) (A B : NonemptyCompacts X) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ dist ((hutchinsonOp w hw)^[n] A) ((hutchinsonOp w hw)^[n] B))

lemma hutchinsonSupDist_def [Finite ι] [Nonempty ι] (w : ι → X → X)
    (hw : ∀ i : ι, Continuous (w i)) (A B : NonemptyCompacts X) : hutchinsonSupDist w hw A B =
      sSup (Set.range fun n : ℕ ↦ dist ((hutchinsonOp w hw)^[n] A) ((hutchinsonOp w hw)^[n] B)) :=
  rfl

lemma hutchinsonSupDist_comm [Finite ι] [Nonempty ι] (w : ι → X → X)
    (hw : ∀ i : ι, Continuous (w i)) (A B : NonemptyCompacts X) :
    hutchinsonSupDist w hw A B = hutchinsonSupDist w hw B A := by
  simp only [hutchinsonSupDist_def, dist_comm]

section Compact
variable [CompactSpace X]

/-- Antitonicity of Hausdorff distance to `⊤ : NonemptyCompacts X`. -/
theorem dist_top_le_of_le [Nonempty X] {A B : NonemptyCompacts X} (hAB : A ≤ B) :
    dist B (⊤ : NonemptyCompacts X) ≤ dist A (⊤ : NonemptyCompacts X) := by
  refine ENNReal.toReal_mono (edist_ne_top A ⊤) ?_
  rw [NonemptyCompacts.edist_eq, NonemptyCompacts.edist_eq, NonemptyCompacts.coe_top]
  refine hausdorffEDist_le_of_infEDist (fun x _ ↦ by simp [infEDist_zero_of_mem (mem_univ x)])
    fun y _ ↦ ?_
  rw [hausdorffEDist_comm]
  exact (infEDist_anti hAB).trans (infEDist_le_hausdorffEDist_of_mem (mem_univ y))

/-- Upper bound $d_{\mathrm{H}}(A, X) \le r$ when every $y \in X$ lies within distance $r \ge 0$ of
$A$. -/
theorem dist_top_le_of_forall_exists_dist_le [Nonempty X] {A : NonemptyCompacts X} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ y : X, ∃ a ∈ (A : Set X), dist y a ≤ r) :
    dist A (⊤ : NonemptyCompacts X) ≤ r := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_top]
  exact hausdorffDist_le_of_mem_dist hr (fun x _ ↦ ⟨x, mem_univ x, by simp [hr]⟩) fun y _ ↦ h y

/-- Strict upper bound $d_{\mathrm{H}}(A, X) < r$ on a compact metric space. -/
theorem dist_top_lt_of_forall_exists_dist_lt [Nonempty X] {A : NonemptyCompacts X} {r : ℝ}
    (h : ∀ y : X, ∃ a ∈ (A : Set X), dist y a < r) : dist A (⊤ : NonemptyCompacts X) < r := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_infDist_pt (A : Set X)).continuousOn
  obtain ⟨a₀, ha₀, hlt⟩ := h y₀
  refine (dist_top_le_of_forall_exists_dist_le infDist_nonneg fun y ↦ ?_).trans_lt
    ((infDist_le_dist_of_mem ha₀).trans_lt hlt)
  obtain ⟨a, ha, hdist⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty y
  exact ⟨a, ha, hdist.symm.le.trans (hy₀ (mem_univ y))⟩

section FiniteNonempty
variable [Finite ι] [Nonempty ι]

/-- On a compact metric space $X$, `Dynamics.hutchinsonOp` is uniformly continuous. -/
theorem uniformContinuous_hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) :
    UniformContinuous (hutchinsonOp w hw) := by
  cases nonempty_fintype ι
  have hcoe : ∀ (s : Finset ι) (hs : s.Nonempty) (B : NonemptyCompacts X),
      ((s.sup' hs fun i ↦ B.map (w i) (hw i) : NonemptyCompacts X) : Set X) =
        ⋃ i ∈ s, w i '' (B : Set X) := by
    intro s hs B; induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simp
    | cons i s _ hs ih =>
      rw [Finset.sup'_cons hs, NonemptyCompacts.coe_sup, NonemptyCompacts.coe_map, ih]; ext; simp
  have h_eq : hutchinsonOp w hw = fun B : NonemptyCompacts X ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ B.map (w i) (hw i)) :=
    funext fun B ↦ NonemptyCompacts.ext <| by rw [coe_hutchinsonOp, hcoe]; simp
  rw [h_eq]
  have hsup : ∀ (s : Finset ι) (hs : s.Nonempty),
      UniformContinuous (fun B : NonemptyCompacts X ↦ s.sup' hs (fun i ↦ B.map (w i) (hw i))) := by
    intro s hs; induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using (CompactSpace.uniformContinuous_of_continuous (hw i)).nonemptyCompacts_map
    | cons i s _ hs ih =>
      simp_rw [Finset.sup'_cons hs]
      exact ((CompactSpace.uniformContinuous_of_continuous (hw i)).nonemptyCompacts_map)
        |>.sup_nonemptyCompacts ih
  exact hsup Finset.univ Finset.univ_nonempty

lemma bddAbove_range_dist_iterate_hutchinsonOp (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A B : NonemptyCompacts X) : BddAbove (Set.range fun n : ℕ ↦
      dist ((hutchinsonOp w hw)^[n] A) ((hutchinsonOp w hw)^[n] B)) := by
  refine ⟨Metric.diam (Set.univ : Set (NonemptyCompacts X)), ?_⟩; rintro _ ⟨n, rfl⟩
  exact Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
    (mem_univ _) (mem_univ _)
lemma dist_iterate_le_hutchinsonSupDist (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A B : NonemptyCompacts X) (n : ℕ) :
    dist ((hutchinsonOp w hw)^[n] A) ((hutchinsonOp w hw)^[n] B) ≤ hutchinsonSupDist w hw A B :=
  le_csSup (bddAbove_range_dist_iterate_hutchinsonOp w hw A B) ⟨n, rfl⟩

/-- Bound $d_{\mathrm{H}}(A, B) \le d_F(A, B)$ from the $n = 0$ term. -/
theorem dist_le_hutchinsonSupDist (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A B : NonemptyCompacts X) : dist A B ≤ hutchinsonSupDist w hw A B :=
  dist_iterate_le_hutchinsonSupDist w hw A B 0

lemma hutchinsonSupDist_le_iff {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A B : NonemptyCompacts X} {c : ℝ} : hutchinsonSupDist w hw A B ≤ c ↔
      ∀ n : ℕ, dist ((hutchinsonOp w hw)^[n] A) ((hutchinsonOp w hw)^[n] B) ≤ c := by
  rw [hutchinsonSupDist_def, csSup_le_iff (bddAbove_range_dist_iterate_hutchinsonOp w hw A B)
    (range_nonempty _), forall_mem_range]
lemma hutchinsonSupDist_self (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : hutchinsonSupDist w hw A A = 0 :=
  le_antisymm (hutchinsonSupDist_le_iff.mpr fun _ ↦ by simp)
    (dist_nonneg.trans (dist_le_hutchinsonSupDist w hw A A))
lemma hutchinsonSupDist_triangle (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A B C : NonemptyCompacts X) :
    hutchinsonSupDist w hw A C ≤ hutchinsonSupDist w hw A B + hutchinsonSupDist w hw B C :=
  hutchinsonSupDist_le_iff.mpr fun n ↦ (dist_triangle _ _ _).trans
    (add_le_add (dist_iterate_le_hutchinsonSupDist w hw A B n)
      (dist_iterate_le_hutchinsonSupDist w hw B C n))
@[simp, grind =] lemma hutchinsonSupDist_eq_zero {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A B : NonemptyCompacts X} : hutchinsonSupDist w hw A B = 0 ↔ A = B :=
  ⟨fun h ↦ dist_eq_zero.mp (le_antisymm ((dist_le_hutchinsonSupDist w hw A B).trans h.le)
    dist_nonneg), fun h ↦ h ▸ hutchinsonSupDist_self w hw A⟩

/-- The `MetricSpace` structure on `NonemptyCompacts X` with distance
`Papers.arxiv_2303_12349.hutchinsonSupDist`. -/
@[expose, instance_reducible]
noncomputable def hutchinsonSupDistMetricSpace (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) :
    MetricSpace (NonemptyCompacts X) where
  dist := hutchinsonSupDist w hw
  dist_self := hutchinsonSupDist_self w hw
  dist_comm := hutchinsonSupDist_comm w hw
  dist_triangle := hutchinsonSupDist_triangle w hw
  eq_of_dist_eq_zero h := hutchinsonSupDist_eq_zero.mp h

lemma hutchinsonSupDistMetricSpace_dist (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A B : NonemptyCompacts X) :
    @dist (NonemptyCompacts X) (hutchinsonSupDistMetricSpace w hw).toDist A B =
      hutchinsonSupDist w hw A B := rfl

/-- Equicontinuity of $\{F^{[n]}\}_{n \in \mathbb{N}}$ at $K$ is equivalent to continuity of
$\mathrm{id} : (\mathcal{K}(X), d_{\mathrm{H}}) \to (\mathcal{K}(X), d_F)$ at $K$. -/
theorem equicontinuousAt_iterate_hutchinsonOp_iff_continuousAt_id (w : ι → X → X)
    (hw : ∀ i : ι, Continuous (w i)) (K : NonemptyCompacts X) :
    EquicontinuousAt (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) K ↔
      @ContinuousAt (NonemptyCompacts X) (NonemptyCompacts X) inferInstance
        (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace id K := by
  refine Metric.equicontinuousAt_iff.trans (Iff.trans ?_
    (@Metric.continuousAt_iff (NonemptyCompacts X) (NonemptyCompacts X) inferInstance
      (hutchinsonSupDistMetricSpace w hw).toPseudoMetricSpace id K).symm)
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun L hL ↦ (hutchinsonSupDist_le_iff.mpr fun n ↦ ?_).trans_lt (half_lt_self hε)⟩
    rw [dist_comm]; exact (hball L hL n).le
  · obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun L hL n ↦ ?_⟩
    rw [dist_comm]; exact (dist_iterate_le_hutchinsonSupDist w hw L K n).trans_lt (hball hL)

end FiniteNonempty
end Compact
end CompactHyperspace

section AttractorsAndFixedPoints
variable {ι X : Type*}

section IFSAttractors
variable [TopologicalSpace X] [Finite ι] [Nonempty ι]

/-- A nonempty compact set $A \in \mathcal{K}(X)$ is an attractor of $(X, \Phi^+)$ if
$F^{[j]}(B) \to A$ in the Vietoris topology for every $B \in \mathcal{K}(X)$. -/
abbrev IsIFSAttractor (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : Prop :=
  Dynamics.IsStrictAttractorFullBasin w hw A

lemma isIFSAttractor_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : IsIFSAttractor w hw A =
      ∀ B : NonemptyCompacts X, Tendsto (fun j : ℕ ↦ (hutchinsonOp w hw)^[j] B) atTop (𝓝 A) :=
  rfl
@[grind =] lemma isIFSAttractor_iff {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} : IsIFSAttractor w hw A ↔
      ∀ B : NonemptyCompacts X, Tendsto (fun j : ℕ ↦ (hutchinsonOp w hw)^[j] B) atTop (𝓝 A) :=
  Iff.rfl
lemma IsIFSAttractor.hutchinsonOp_eq [T2Space X] {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} (hA : IsIFSAttractor w hw A) : hutchinsonOp w hw A = A :=
  hA.isStrictAttractor.hutchinsonOp_eq
lemma IsIFSAttractor.tendsto {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} (hA : IsIFSAttractor w hw A) (B : NonemptyCompacts X) :
    Tendsto (fun j : ℕ ↦ (hutchinsonOp w hw)^[j] B) atTop (𝓝 A) := hA B

/-- An IFS $(X, \Phi^+)$ is asymptotically stable if it admits an attractor. -/
@[expose] def IsAsymptoticallyStableIFS (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) : Prop :=
  ∃ A : NonemptyCompacts X, IsIFSAttractor w hw A

lemma isAsymptoticallyStableIFS_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) :
    IsAsymptoticallyStableIFS w hw = ∃ A : NonemptyCompacts X, IsIFSAttractor w hw A := rfl
@[simp, grind =] lemma isAsymptoticallyStableIFS_iff {w : ι → X → X}
    {hw : ∀ i : ι, Continuous (w i)} :
    IsAsymptoticallyStableIFS w hw ↔ ∃ A : NonemptyCompacts X, IsIFSAttractor w hw A := Iff.rfl

/-- A nonempty compact set $A \in \mathcal{K}(X)$ is a strict attractor if some open $U \supseteq A$
satisfies $F^{[j]}(B) \to A$ for every $B \in \mathcal{K}(X)$ with $B \subseteq U$. -/
abbrev IsIFSStrictAttractor (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : Prop :=
  Dynamics.IsStrictAttractor w hw A

lemma isIFSStrictAttractor_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : IsIFSStrictAttractor w hw A = (∃ U : Set X, IsOpen U ∧
      (A : Set X) ⊆ U ∧ ∀ B : NonemptyCompacts X, (B : Set X) ⊆ U →
        Tendsto (fun j : ℕ ↦ (hutchinsonOp w hw)^[j] B) atTop (𝓝 A)) := rfl
@[grind =] lemma isIFSStrictAttractor_iff {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} : IsIFSStrictAttractor w hw A ↔ ∃ U : Set X, IsOpen U ∧
      (A : Set X) ⊆ U ∧ ∀ B : NonemptyCompacts X, (B : Set X) ⊆ U →
        Tendsto (fun j : ℕ ↦ (hutchinsonOp w hw)^[j] B) atTop (𝓝 A) := Iff.rfl

/-- The basin $B(A)$ of $A \in \mathcal{K}(X)$, defined as the union of all open neighborhoods
$U \supseteq A$ whose nonempty compact subsets iterate to $A$. -/
abbrev ifsAttractorBasin (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : Set X :=
  Dynamics.strictAttractorBasin w hw A

lemma ifsAttractorBasin_def (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (A : NonemptyCompacts X) : ifsAttractorBasin w hw A = ⋃₀ {U : Set X | IsOpen U ∧
      (A : Set X) ⊆ U ∧ ∀ B : NonemptyCompacts X, (B : Set X) ⊆ U →
        Tendsto (fun j : ℕ ↦ (hutchinsonOp w hw)^[j] B) atTop (𝓝 A)} := rfl
@[grind =] lemma mem_ifsAttractorBasin_iff {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)}
    {A : NonemptyCompacts X} {x : X} : x ∈ ifsAttractorBasin w hw A ↔ ∃ U : Set X,
      (IsOpen U ∧ (A : Set X) ⊆ U ∧ ∀ B : NonemptyCompacts X, (B : Set X) ⊆ U →
        Tendsto (fun j : ℕ ↦ (hutchinsonOp w hw)^[j] B) atTop (𝓝 A)) ∧ x ∈ U := Iff.rfl

/-- Basin completeness (Section 1, Eq. `\ref{3}` & line 167): every nonempty compact subset of
`Papers.arxiv_2303_12349.ifsAttractorBasin w hw A` converges to `A` under Hutchinson iteration. -/
theorem IsIFSStrictAttractor.tendsto_of_subset_ifsAttractorBasin [T2Space X]
    {w : ι → X → X} {hw : ∀ i : ι, Continuous (w i)} {A B : NonemptyCompacts X}
    (hB : (B : Set X) ⊆ ifsAttractorBasin w hw A) :
    Tendsto (fun j : ℕ ↦ (hutchinsonOp w hw)^[j] B) atTop (𝓝 A) := by
  obtain ⟨x, hxB⟩ := B.nonempty
  obtain ⟨U, hU, _⟩ := Dynamics.mem_strictAttractorBasin_iff.mp (hB hxB)
  exact hU.isStrictAttractor.isStrictAttractorOn_basin.tendsto hB

end IFSAttractors

section MetricIFSAttractors
variable [MetricSpace X] [Finite ι] [Nonempty ι]

/-- The Banach–Hutchinson attractor of a hyperbolic IFS satisfies
`Papers.arxiv_2303_12349.IsIFSAttractor`. -/
theorem IsHyperbolicIFS.isIFSAttractor_attractor [CompleteSpace X] [Nonempty X]
    {w : ι → X → X} (hw : IsHyperbolicIFS w) : IsIFSAttractor w hw.continuous hw.attractor :=
  Dynamics.IsHyperbolicIFS.isStrictAttractorFullBasin_attractor hw

/-- Symmetric Hausdorff pseudo-orbit formulation of `Dynamics.HasShadowing` for
`Dynamics.hutchinsonOp`. -/
theorem hasShadowing_hutchinsonOp_iff (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i)) :
    HasShadowing (hutchinsonOp w hw) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℕ → NonemptyCompacts X,
        (∀ j : ℕ, dist (ξ (j + 1)) (hutchinsonOp w hw (ξ j)) < δ) →
        ∃ Y : NonemptyCompacts X, ∀ j : ℕ, dist (ξ j) ((hutchinsonOp w hw)^[j] Y) < ε := by
  simp only [hasShadowing_iff, isDeltaPseudoOrbit_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ forall_congr' fun ξ ↦
    imp_congr (forall_congr' fun j ↦ by rw [dist_comm])
      (exists_congr fun Y ↦ forall_congr' fun j ↦ by rw [dist_comm])

end MetricIFSAttractors

/-- An IFS generated by $w$ is quasi-symmetric if $\Phi^+$ contains an element and a two-sided
inverse in $\Phi^+$. -/
@[expose] def IsQuasiSymmetricIFS (w : ι → X → X) : Prop :=
  ∃ φ ∈ ifsSemigroup w, ∃ ψ ∈ ifsSemigroup w, Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ

lemma isQuasiSymmetricIFS_def (w : ι → X → X) : IsQuasiSymmetricIFS w = (∃ φ ∈ ifsSemigroup w,
    ∃ ψ ∈ ifsSemigroup w, Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ) := rfl
@[simp, grind =] lemma isQuasiSymmetricIFS_iff {w : ι → X → X} : IsQuasiSymmetricIFS w ↔
    ∃ φ ∈ ifsSemigroup w, ∃ ψ ∈ ifsSemigroup w,
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ := Iff.rfl
lemma IsQuasiSymmetricIFS.id_mem_ifsSemigroup {w : ι → X → X} (h : IsQuasiSymmetricIFS w) :
    id ∈ ifsSemigroup w := by
  obtain ⟨φ, hφ, ψ, hψ, hleft, _⟩ := h
  exact (funext hleft : ψ ∘ φ = id) ▸ comp_mem_ifsSemigroup hψ hφ

/-- A point $p \in X$ is a metric attracting fixed point of $\varphi : X \to X$ if $\varphi(p) = p$,
$p$ is Lyapunov stable, and points in some open ball around $p$ converge to $p$ under
$\varphi^{[n]}$. -/
@[expose] def IsMetricAttractingFixedPt [PseudoMetricSpace X] (φ : X → X) (p : X) : Prop :=
  Function.IsFixedPt φ p ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x p < δ → ∀ n : ℕ, dist (φ^[n] x) p < ε) ∧
    (∃ δ₀ > 0, ∀ x : X, dist x p < δ₀ → Tendsto (fun n : ℕ ↦ φ^[n] x) atTop (𝓝 p))

lemma isMetricAttractingFixedPt_def [PseudoMetricSpace X] (φ : X → X) (p : X) :
    IsMetricAttractingFixedPt φ p = (Function.IsFixedPt φ p ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x p < δ → ∀ n : ℕ, dist (φ^[n] x) p < ε) ∧
      (∃ δ₀ > 0, ∀ x : X, dist x p < δ₀ → Tendsto (fun n : ℕ ↦ φ^[n] x) atTop (𝓝 p))) := rfl
@[simp, grind =] lemma isMetricAttractingFixedPt_iff [PseudoMetricSpace X] {φ : X → X} {p : X} :
    IsMetricAttractingFixedPt φ p ↔ Function.IsFixedPt φ p ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x p < δ → ∀ n : ℕ, dist (φ^[n] x) p < ε) ∧
      (∃ δ₀ > 0, ∀ x : X, dist x p < δ₀ → Tendsto (fun n : ℕ ↦ φ^[n] x) atTop (𝓝 p)) := Iff.rfl

/-- Uniform shrinking of trapping-neighborhood iterates on a compact Hausdorff space. -/
theorem exists_iterate_subset_of_trapping_nhds [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {φ : X → X} (hφ : Continuous φ) {p : X} {U : Set X}
    (htrap : φ '' closure U ⊆ U) (hinter : (⋂ n : ℕ, φ^[n] '' U) = {p})
    {V : Set X} (hV : IsOpen V) (hpV : p ∈ V) : ∃ n₀ : ℕ, ∀ n ≥ n₀, φ^[n] '' U ⊆ V := by
  let K : ℕ → Set X := fun n ↦ φ^[n] '' closure U
  have hK_anti : Antitone K := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [K]; rw [Function.iterate_succ, image_comp]
    exact image_mono (htrap.trans subset_closure)
  have hK_closed : ∀ n : ℕ, IsClosed (K n ∩ Vᶜ) := fun n ↦
    ((isClosed_closure.isCompact.image (hφ.iterate n)).isClosed).inter hV.isClosed_compl
  have hK_inter : (⋂ n : ℕ, K n) = {p} := by
    rw [← hinter]; refine Subset.antisymm (fun y hy ↦ mem_iInter.mpr fun n ↦ ?_)
      (iInter_mono fun n ↦ image_mono subset_closure)
    have hy1 : y ∈ K (n + 1) := mem_iInter.mp hy (n + 1)
    dsimp only [K] at hy1; rw [Function.iterate_succ, image_comp] at hy1
    exact image_mono htrap hy1
  have hdisj : Disjoint (Set.univ : Set X) (⋂ n : ℕ, (K n ∩ Vᶜ)) := by
    rw [Set.disjoint_iff_inter_eq_empty, univ_inter, ← iInter_inter, hK_inter]
    ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false,
      iff_false, not_and, not_not]; rintro rfl; exact hpV
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed (fun n ↦ K n ∩ Vᶜ) hK_closed hdisj
  have ht_empty : (⋂ i ∈ t, (K i ∩ Vᶜ)) = ∅ := by
    simpa only [Set.disjoint_iff_inter_eq_empty, univ_inter] using ht
  refine ⟨t.sup id, fun n hn x hx ↦ ?_⟩
  have hxK : x ∈ K (t.sup id) := hK_anti hn (image_mono subset_closure hx)
  by_contra hxV
  have hx_mem : x ∈ ⋂ i ∈ t, (K i ∩ Vᶜ) :=
    mem_iInter₂.mpr fun i hi ↦ ⟨hK_anti (Finset.le_sup (f := id) hi) hxK, hxV⟩
  rw [ht_empty] at hx_mem; exact hx_mem

private lemma exists_iterate_closedBall_subset_ball [MetricSpace X] [CompactSpace X]
    {φ : X → X} (hφ : Continuous φ) {p : X}
    (hstab : ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x p < δ → ∀ n : ℕ, dist (φ^[n] x) p < ε)
    {R : ℝ} (htend : ∀ x ∈ Metric.closedBall p R, Tendsto (fun n : ℕ ↦ φ^[n] x) atTop (𝓝 p))
    {ε : ℝ} (hε : 0 < ε) : ∃ N ≥ 1, ∀ x ∈ Metric.closedBall p R, dist (φ^[N] x) p < ε := by
  obtain ⟨ρ, hρ, hρ_stab⟩ := hstab ε hε
  have hcov : Metric.closedBall p R ⊆ ⋃ n : ℕ, (φ^[n + 1]) ⁻¹' Metric.ball p ρ := fun x hx ↦ by
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (htend x hx)) ρ hρ
    exact mem_iUnion.mpr ⟨n, hn (n + 1) (Nat.le_succ n)⟩
  obtain ⟨s, hs⟩ := isClosed_closedBall.isCompact.elim_finite_subcover
    (fun n : ℕ ↦ (φ^[n + 1]) ⁻¹' Metric.ball p ρ)
    (fun n ↦ Metric.isOpen_ball.preimage (hφ.iterate (n + 1))) hcov
  let N : ℕ := s.sup (· + 1) + 1
  refine ⟨N, Nat.succ_pos _, fun x hx ↦ ?_⟩
  obtain ⟨n, hns, hxn⟩ := mem_iUnion₂.mp (hs hx)
  have hn_le : n + 1 ≤ N := le_trans (Finset.le_sup (f := (· + 1)) hns) (Nat.le_succ _)
  have hiter : φ^[N] x = φ^[N - (n + 1)] (φ^[n + 1] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn_le]
  rw [hiter]; exact hρ_stab (φ^[n + 1] x) (Metric.mem_ball.mp hxn) (N - (n + 1))

/-- Conley trapping-neighborhood characterization of
`Papers.arxiv_2303_12349.IsMetricAttractingFixedPt` on a compact metric space. -/
theorem isMetricAttractingFixedPt_iff_exists_trapping_nhds [MetricSpace X] [CompactSpace X]
    {φ : X → X} (hφ : Continuous φ) {p : X} :
    IsMetricAttractingFixedPt φ p ↔
      ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ φ '' closure U ⊆ U ∧ (⋂ n : ℕ, φ^[n] '' U) = {p} := by
  refine ⟨fun ⟨hfix, hstab, δ₀, hδ₀, htend⟩ ↦ ?_, fun ⟨U, hU, hpU, htrap, hinter⟩ ↦ ?_⟩
  · let R : ℝ := δ₀ / 2; have hR : 0 < R := half_pos hδ₀
    have htendR : ∀ x ∈ Metric.closedBall p R, Tendsto (fun n : ℕ ↦ φ^[n] x) atTop (𝓝 p) :=
      fun x hx ↦ htend x ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hδ₀))
    obtain ⟨N, hN, hNR⟩ := exists_iterate_closedBall_subset_ball hφ hstab htendR (half_pos hR)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let r : ℕ → ℝ := fun j ↦ R - ((j : ℝ) / (N : ℝ)) * (R / 2)
    have hr_gt : ∀ j < N, R / 2 < r j := fun j hj ↦ by
      dsimp only [r]
      have hjN : (j : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hj); nlinarith
    let U : Set X := ⋂ j ∈ Finset.range N, (φ^[j]) ⁻¹' Metric.ball p (r j)
    have hU_open : IsOpen U := (Finset.finite_toSet (Finset.range N)).isOpen_biInter
      fun j _ ↦ Metric.isOpen_ball.preimage (hφ.iterate j)
    have hpU : p ∈ U := mem_iInter₂.mpr fun j hj ↦ by
      rw [mem_preimage, hfix.iterate j, Metric.mem_ball, dist_self]
      exact (half_pos hR).trans (hr_gt j (Finset.mem_range.mp hj))
    have hcl_le : ∀ x ∈ closure U, ∀ j < N, dist (φ^[j] x) p ≤ r j := fun x hx j hj ↦ by
      have hsub : U ⊆ (φ^[j]) ⁻¹' Metric.closedBall p (r j) := fun y hy ↦
        Metric.ball_subset_closedBall (mem_iInter₂.mp hy j (Finset.mem_range.mpr hj))
      exact Metric.mem_closedBall.mp
        ((isClosed_closedBall.preimage (hφ.iterate j)).closure_subset_iff.mpr hsub hx)
    have htrap : φ '' closure U ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩; refine mem_iInter₂.mpr fun j hj ↦ ?_
      have hj' : j < N := Finset.mem_range.mp hj
      rw [mem_preimage, ← Function.iterate_succ_apply, Metric.mem_ball]
      by_cases hj1 : j + 1 < N
      · refine (hcl_le x hx (j + 1) hj1).trans_lt ?_; dsimp only [r]
        have hstep : ((j : ℝ) / (N : ℝ)) < (((j + 1 : ℕ) : ℝ) / (N : ℝ)) :=
          div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hN_pos
        nlinarith
      · obtain rfl : N = j + 1 := by omega
        have hxR : x ∈ Metric.closedBall p R := by
          simpa only [Function.iterate_zero_apply, r, Nat.cast_zero, zero_div, zero_mul, sub_zero,
            Metric.mem_closedBall] using hcl_le x hx 0 hN
        exact (hNR x hxR).trans (hr_gt j hj')
    refine ⟨U, hU_open, hpU, htrap, Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_⟩
    · rw [mem_singleton_iff]; refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨M, _, hM⟩ := exists_iterate_closedBall_subset_ball hφ hstab htendR hε
      obtain ⟨x, hxU, rfl⟩ := mem_iInter.mp hy M
      have hx0 := mem_iInter₂.mp hxU 0 (Finset.mem_range.mpr hN)
      simp only [Function.iterate_zero, preimage_id_eq, id_eq, r, Nat.cast_zero, zero_div,
        zero_mul, sub_zero] at hx0
      exact (hM x (Metric.ball_subset_closedBall hx0)).le
    · rw [mem_singleton_iff.mp hy]; exact mem_iInter.mpr fun n ↦ ⟨p, hpU, hfix.iterate n⟩
  · have hfix : Function.IsFixedPt φ p := by
      have hp_mem : φ p ∈ ⋂ n : ℕ, φ^[n] '' U := mem_iInter.mpr fun n ↦ by
        cases n with
        | zero =>
          simpa only [Function.iterate_zero, image_id] using
            htrap (mem_image_of_mem φ (subset_closure hpU))
        | succ n =>
          have hpn : p ∈ φ^[n] '' U := mem_iInter.mp (hinter.symm ▸ mem_singleton p) n
          rw [Function.iterate_succ', image_comp]; exact mem_image_of_mem φ hpn
      rwa [hinter, mem_singleton_iff] at hp_mem
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hU p hpU
    refine ⟨hfix, fun ε hε ↦ ?_, δ₀, hδ₀, fun x hx ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨n₀, hn₀⟩ := exists_iterate_subset_of_trapping_nhds hφ htrap hinter
        Metric.isOpen_ball (Metric.mem_ball_self hε)
      let W : Set X := U ∩ ⋂ k ∈ Finset.range n₀, (φ^[k]) ⁻¹' Metric.ball p ε
      have hW_open : IsOpen W := hU.inter <| (Finset.finite_toSet (Finset.range n₀)).isOpen_biInter
        fun k _ ↦ Metric.isOpen_ball.preimage (hφ.iterate k)
      have hpW : p ∈ W := ⟨hpU, mem_iInter₂.mpr fun k _ ↦ by
        rw [mem_preimage, hfix.iterate k]; exact Metric.mem_ball_self hε⟩
      obtain ⟨δ, hδ, hballW⟩ := Metric.isOpen_iff.mp hW_open p hpW
      refine ⟨δ, hδ, fun x hx n ↦ ?_⟩; obtain ⟨hxU, hxk⟩ := hballW hx
      by_cases hn : n < n₀
      · exact Metric.mem_ball.mp (mem_iInter₂.mp hxk n (Finset.mem_range.mpr hn))
      · exact Metric.mem_ball.mp (hn₀ n (Nat.le_of_not_lt hn) (mem_image_of_mem _ hxU))
    · obtain ⟨n₀, hn₀⟩ := exists_iterate_subset_of_trapping_nhds hφ htrap hinter
        Metric.isOpen_ball (Metric.mem_ball_self hε)
      exact ⟨n₀, fun n hn ↦ Metric.mem_ball.mp (hn₀ n hn (mem_image_of_mem _ (hball₀ hx)))⟩

/-- Sufficient local contraction criterion for
`Papers.arxiv_2303_12349.IsMetricAttractingFixedPt`. -/
theorem isMetricAttractingFixedPt_of_local_contraction [PseudoMetricSpace X]
    {φ : X → X} {p : X} {r c : ℝ} (hfix : Function.IsFixedPt φ p)
    (hr : 0 < r) (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hcon : ∀ x : X, dist x p < r → dist (φ x) p ≤ c * dist x p) :
    IsMetricAttractingFixedPt φ p := by
  have hiter : ∀ x : X, dist x p < r → ∀ n : ℕ, dist (φ^[n] x) p ≤ c ^ n * dist x p := by
    intro x hx n; induction n with
    | zero => simp
    | succ n ih =>
      have hxn_lt : dist (φ^[n] x) p < r :=
        (ih.trans (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ hc₀ hc₁.le))).trans_lt hx
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hcon (φ^[n] x) hxn_lt).trans (mul_le_mul_of_nonneg_left ih hc₀)
  refine ⟨hfix, fun ε hε ↦ ⟨min r ε, lt_min hr hε, fun x hx n ↦ ?_⟩, r, hr, fun x hx ↦ ?_⟩
  · exact ((hiter x (lt_min_iff.mp hx).1 n).trans
      (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ hc₀ hc₁.le))).trans_lt (lt_min_iff.mp hx).2
  · rw [tendsto_iff_dist_tendsto_zero]; refine squeeze_zero (fun _ ↦ dist_nonneg) (hiter x hx) ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).mul_const (dist x p)

/-- Every fixed point of a global strict contraction on a metric space is attracting. -/
theorem isMetricAttractingFixedPt_of_contractingWith [MetricSpace X]
    {K : ℝ≥0} {φ : X → X} (hφ : ContractingWith K φ) {p : X} (hfix : Function.IsFixedPt φ p) :
    IsMetricAttractingFixedPt φ p :=
  isMetricAttractingFixedPt_of_local_contraction hfix zero_lt_one K.coe_nonneg
    (NNReal.coe_lt_one.mpr hφ.1) fun x _ ↦ by simpa only [hfix.eq] using hφ.2.dist_le_mul x p

end AttractorsAndFixedPoints

/-! ### 5. Concrete `unitInterval` witnesses and sharpness counterexamples -/

section UnitIntervalWitnesses

/-- The 2-branch dyadic IFS on `unitInterval` given by $w_i(x) = (x + i) / 2$. -/
@[expose] noncomputable def dyadicUnitIFS (i : Fin 2) (x : unitInterval) : unitInterval :=
  ⟨((x : ℝ) + (i : ℝ)) / 2, by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      { norm_num; exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩ }⟩

lemma dyadicUnitIFS_def : dyadicUnitIFS = fun (i : Fin 2) (x : unitInterval) ↦
    ⟨((x : ℝ) + (i : ℝ)) / 2, by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        { norm_num; exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩ }⟩ := rfl
@[simp, grind =] lemma coe_dyadicUnitIFS_apply (i : Fin 2) (x : unitInterval) :
    (dyadicUnitIFS i x : ℝ) = ((x : ℝ) + (i : ℝ)) / 2 := rfl

/-- `Papers.arxiv_2303_12349.dyadicUnitIFS` is hyperbolic with contraction factor $1 / 2$. -/
theorem isHyperbolicIFSWith_dyadicUnitIFS : IsHyperbolicIFSWith (1 / 2) dyadicUnitIFS := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change |((x : ℝ) + (i : ℝ)) / 2 - ((y : ℝ) + (i : ℝ)) / 2| ≤ ↑(1 / 2 : ℝ≥0) * |(x : ℝ) - (y : ℝ)|
  have hsub : ((x : ℝ) + (i : ℝ)) / 2 - ((y : ℝ) + (i : ℝ)) / 2 = (1 / 2) * ((x : ℝ) - (y : ℝ)) :=
    by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]; push_cast; exact le_rfl

lemma continuous_dyadicUnitIFS (i : Fin 2) : Continuous (dyadicUnitIFS i) :=
  isHyperbolicIFSWith_dyadicUnitIFS.continuous i

/-- The unique compact attractor of `Papers.arxiv_2303_12349.dyadicUnitIFS` is `⊤`. -/
theorem attractor_dyadicUnitIFS :
    isHyperbolicIFSWith_dyadicUnitIFS.isHyperbolicIFS.attractor =
      (⊤ : NonemptyCompacts unitInterval) := by
  refine (eq_attractor_of_iUnion_image_eq isHyperbolicIFSWith_dyadicUnitIFS.isHyperbolicIFS
    (B := ⊤) ?_).symm
  rw [NonemptyCompacts.coe_top]; refine eq_univ_of_forall fun y ↦ ?_
  rcases le_total (y : ℝ) (1 / 2) with hy | hy
  · refine mem_iUnion.mpr ⟨0, ⟨2 * (y : ℝ), ⟨by linarith [y.2.1], by linarith⟩⟩, mem_univ _, ?_⟩
    ext; simp
  · refine mem_iUnion.mpr ⟨1, ⟨2 * (y : ℝ) - 1, ⟨by linarith, by linarith [y.2.2]⟩⟩, mem_univ _, ?_⟩
    ext; norm_num [coe_dyadicUnitIFS_apply]

/-- The whole unit interval `⊤` is an IFS attractor of
`Papers.arxiv_2303_12349.dyadicUnitIFS`. -/
theorem isIFSAttractor_dyadicUnitIFS_top :
    IsIFSAttractor dyadicUnitIFS continuous_dyadicUnitIFS ⊤ := by
  simpa only [attractor_dyadicUnitIFS] using
    IsHyperbolicIFS.isIFSAttractor_attractor isHyperbolicIFSWith_dyadicUnitIFS.isHyperbolicIFS

/-- `Papers.arxiv_2303_12349.dyadicUnitIFS` is forward minimal on `unitInterval`. -/
theorem isForwardMinimalIFS_dyadicUnitIFS : IsForwardMinimalIFS dyadicUnitIFS := by
  intro A hAne hAcl hAinv
  have hsub := attractor_subset_of_mapsTo isHyperbolicIFSWith_dyadicUnitIFS.isHyperbolicIFS
    hAcl hAne (isIFSForwardInvariant_iff_forall_mapsTo.mp hAinv)
  rw [attractor_dyadicUnitIFS, NonemptyCompacts.coe_top] at hsub
  exact eq_univ_of_univ_subset hsub

/-- The origin `0 : unitInterval` is a metric attracting fixed point of `dyadicUnitIFS 0`. -/
theorem isMetricAttractingFixedPt_dyadicUnitIFS_zero :
    IsMetricAttractingFixedPt (dyadicUnitIFS 0) 0 :=
  isMetricAttractingFixedPt_of_contractingWith
    (isHyperbolicIFSWith_dyadicUnitIFS.contractingWith 0) (Subtype.ext (by simp))

/-- `Set.univ` is not semigroup-invariant under `Papers.arxiv_2303_12349.dyadicUnitIFS`. -/
theorem not_isIFSSemigroupInvariant_dyadicUnitIFS_univ :
    ¬ IsIFSSemigroupInvariant dyadicUnitIFS Set.univ := by
  intro h
  have hmem : (1 : unitInterval) ∈ dyadicUnitIFS 0 '' Set.univ := by
    rw [h (dyadicUnitIFS 0) (gen_mem_ifsSemigroup dyadicUnitIFS 0)]; exact mem_univ 1
  obtain ⟨x, _, hx⟩ := hmem
  have hval : (x : ℝ) / 2 = 1 := by simpa using congr_arg Subtype.val hx
  linarith [x.2.2]

/-- The full tent map $T(x) = 1 - |2x - 1|$ on `unitInterval`. -/
@[expose] noncomputable def unitTentMap (x : unitInterval) : unitInterval :=
  ⟨1 - |2 * (x : ℝ) - 1|, by
    have habs : |2 * (x : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (2 * (x : ℝ) - 1)]⟩⟩

lemma unitTentMap_def : unitTentMap = fun x : unitInterval ↦ ⟨1 - |2 * (x : ℝ) - 1|, by
    have habs : |2 * (x : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (2 * (x : ℝ) - 1)]⟩⟩ := rfl
@[simp, grind =] lemma coe_unitTentMap_apply (x : unitInterval) :
    (unitTentMap x : ℝ) = 1 - |2 * (x : ℝ) - 1| := rfl
lemma continuous_unitTentMap : Continuous unitTentMap := Continuous.subtype_mk (by fun_prop) _
private lemma coe_unitTentMap_of_le_half {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) :
    (unitTentMap x : ℝ) = 2 * (x : ℝ) := by
  rw [coe_unitTentMap_apply, abs_of_nonpos (by linarith)]; ring
@[simp] lemma unitTentMap_zero : unitTentMap 0 = 0 := by ext; simp
@[simp] lemma unitTentMap_one : unitTentMap 1 = 0 := by ext; norm_num [coe_unitTentMap_apply]

/-- The 3-branch tent-folded IFS on `unitInterval`: $\phi_0 = T/4$, $\phi_1 = T/4 + 1/4$,
$\phi_2 = 1 - T/2$. -/
@[expose] noncomputable def tentFoldUnitIFS : Fin 3 → unitInterval → unitInterval
  | ⟨0, _⟩, x => ⟨(unitTentMap x : ℝ) / 4,
      ⟨by linarith [(unitTentMap x).2.1], by linarith [(unitTentMap x).2.2]⟩⟩
  | ⟨1, _⟩, x => ⟨(unitTentMap x : ℝ) / 4 + 1 / 4,
      ⟨by linarith [(unitTentMap x).2.1], by linarith [(unitTentMap x).2.2]⟩⟩
  | ⟨2, _⟩, x => ⟨1 - (unitTentMap x : ℝ) / 2,
      ⟨by linarith [(unitTentMap x).2.2], by linarith [(unitTentMap x).2.1]⟩⟩

@[simp, grind =] lemma coe_tentFoldUnitIFS_zero (x : unitInterval) :
    (tentFoldUnitIFS 0 x : ℝ) = (unitTentMap x : ℝ) / 4 := rfl
@[simp, grind =] lemma coe_tentFoldUnitIFS_one (x : unitInterval) :
    (tentFoldUnitIFS 1 x : ℝ) = (unitTentMap x : ℝ) / 4 + 1 / 4 := rfl
@[simp, grind =] lemma coe_tentFoldUnitIFS_two (x : unitInterval) :
    (tentFoldUnitIFS 2 x : ℝ) = 1 - (unitTentMap x : ℝ) / 2 := rfl

/-- Every branch of `Papers.arxiv_2303_12349.tentFoldUnitIFS` is continuous on `unitInterval`. -/
theorem continuous_tentFoldUnitIFS (i : Fin 3) : Continuous (tentFoldUnitIFS i) := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_unitTentMap |>.div_const 4)
      _
  · exact Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_unitTentMap |>.div_const 4).add continuous_const) _
  · exact Continuous.subtype_mk
      (continuous_const.sub (continuous_subtype_val.comp continuous_unitTentMap |>.div_const 2)) _
  · omega

/-- `Papers.arxiv_2303_12349.tentFoldUnitIFS` is forward minimal on `unitInterval`. -/
theorem isForwardMinimalIFS_tentFoldUnitIFS : IsForwardMinimalIFS tentFoldUnitIFS := by
  intro A hAne hAcl hAinv
  have hmaps := isIFSForwardInvariant_iff_forall_mapsTo.mp hAinv
  obtain ⟨x₀, hx₀⟩ := hAne
  let a₀ : unitInterval := tentFoldUnitIFS 0 x₀
  have ha₀_le : (a₀ : ℝ) ≤ 1 / 2 := by
    change (unitTentMap x₀ : ℝ) / 4 ≤ 1 / 2; linarith [(unitTentMap x₀).2.2]
  let B : Set unitInterval := dyadicUnitIFS 0 ⁻¹' A
  have hB_ne : B.Nonempty := by
    let t₀ : unitInterval := ⟨2 * (a₀ : ℝ), ⟨by linarith [a₀.2.1], by linarith⟩⟩
    have ht₀ : dyadicUnitIFS 0 t₀ = a₀ := Subtype.ext (by simp [t₀])
    exact ⟨t₀, by change dyadicUnitIFS 0 t₀ ∈ A; rw [ht₀]; exact hmaps 0 hx₀⟩
  have hB_inv : IsIFSForwardInvariant dyadicUnitIFS B := by
    refine isIFSForwardInvariant_iff_forall_mapsTo.mpr fun i t ht ↦ ?_
    have ht_half : (dyadicUnitIFS 0 t : ℝ) ≤ 1 / 2 := by
      have h0 : (dyadicUnitIFS 0 t : ℝ) = (t : ℝ) / 2 := by simp
      linarith [t.2.2]
    have htent : (unitTentMap (dyadicUnitIFS 0 t) : ℝ) = (t : ℝ) := by
      rw [coe_unitTentMap_of_le_half ht_half]; simp; ring
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have heq : dyadicUnitIFS 0 (dyadicUnitIFS 0 t) = tentFoldUnitIFS 0 (dyadicUnitIFS 0 t) :=
        Subtype.ext (by rw [coe_tentFoldUnitIFS_zero, htent]; simp; ring)
      change dyadicUnitIFS 0 (dyadicUnitIFS 0 t) ∈ A; rw [heq]; exact hmaps 0 ht
    · have heq : dyadicUnitIFS 0 (dyadicUnitIFS 1 t) = tentFoldUnitIFS 1 (dyadicUnitIFS 0 t) :=
        Subtype.ext <| by
          rw [coe_tentFoldUnitIFS_one, htent, coe_dyadicUnitIFS_apply, coe_dyadicUnitIFS_apply]
          norm_num; ring
      change dyadicUnitIFS 0 (dyadicUnitIFS 1 t) ∈ A; rw [heq]; exact hmaps 1 ht
  have hB_univ : B = Set.univ :=
    isForwardMinimalIFS_dyadicUnitIFS B hB_ne (hAcl.preimage (continuous_dyadicUnitIFS 0)) hB_inv
  have hleft : ∀ u : unitInterval, (u : ℝ) ≤ 1 / 2 → u ∈ A := fun u hu ↦ by
    let t : unitInterval := ⟨2 * (u : ℝ), ⟨by linarith [u.2.1], by linarith⟩⟩
    have htB : dyadicUnitIFS 0 t ∈ A := by change t ∈ B; rw [hB_univ]; exact mem_univ t
    have htu : dyadicUnitIFS 0 t = u := Subtype.ext (by simp [t])
    rwa [htu] at htB
  refine eq_univ_of_forall fun y ↦ ?_
  rcases le_total (y : ℝ) (1 / 2) with hy | hy
  · exact hleft y hy
  · have hsymm : (unitInterval.symm y : ℝ) ≤ 1 / 2 := by rw [unitInterval.coe_symm_eq]; linarith
    have heq : tentFoldUnitIFS 2 (unitInterval.symm y) = y := Subtype.ext (by
      rw [coe_tentFoldUnitIFS_two, coe_unitTentMap_of_le_half hsymm, unitInterval.coe_symm_eq]
      ring)
    rw [← heq]; exact hmaps 2 (hleft (unitInterval.symm y) hsymm)

/-- The origin `0 : unitInterval` is a metric attracting fixed point of `tentFoldUnitIFS 0`. -/
theorem isMetricAttractingFixedPt_tentFoldUnitIFS_zero :
    IsMetricAttractingFixedPt (tentFoldUnitIFS 0) 0 := by
  refine isMetricAttractingFixedPt_of_local_contraction (Subtype.ext (by simp))
    (r := 1 / 2) (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ ?_
  have hx_half : (x : ℝ) ≤ 1 / 2 := by
    have hdist : |(x : ℝ) - 0| < 1 / 2 := hx
    rw [sub_zero, abs_of_nonneg x.2.1] at hdist; exact hdist.le
  change |(tentFoldUnitIFS 0 x : ℝ) - 0| ≤ (1 / 2) * |(x : ℝ) - 0|
  rw [coe_tentFoldUnitIFS_zero, coe_unitTentMap_of_le_half hx_half, sub_zero, sub_zero,
    abs_of_nonneg (by linarith [x.2.1]), abs_of_nonneg x.2.1]
  linarith

/-- `Papers.arxiv_2303_12349.tentFoldUnitIFS` satisfies
`ifsSupDist tentFoldUnitIFS 0 1 = 0` with `0 ≠ 1`. -/
theorem ifsSupDist_tentFoldUnitIFS_zero_one :
    ifsSupDist tentFoldUnitIFS 0 1 = 0 ∧ (0 : unitInterval) ≠ 1 := by
  have hgen : ∀ i : Fin 3, tentFoldUnitIFS i 0 = tentFoldUnitIFS i 1 := by
    rintro ⟨_ | _ | _ | n, hn⟩ <;> [ (ext; simp); (ext; simp); (ext; simp); omega ]
  have hstep : ∀ (m : ℕ) (φ : unitInterval → unitInterval),
      φ ∈ ifsStepSet tentFoldUnitIFS (m + 1) → φ 0 = φ 1 := by
    intro m; induction m with
    | zero => intro φ hφ; obtain ⟨i, rfl⟩ := mem_ifsStepSet_one_iff.mp hφ; exact hgen i
    | succ m ih => rintro φ ⟨i, ψ, hψ, rfl⟩; simp only [Function.comp_apply, ih ψ hψ]
  refine ⟨le_antisymm (ifsSupDist_le_iff.mpr fun φ hφ ↦ ?_)
    (ifsSupDist_nonneg tentFoldUnitIFS 0 1), zero_ne_one⟩
  obtain ⟨k, hk, hφk⟩ := mem_ifsSemigroup_iff.mp hφ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [hstep m φ hφk, dist_self]

end UnitIntervalWitnesses

end Papers.arxiv_2303_12349
