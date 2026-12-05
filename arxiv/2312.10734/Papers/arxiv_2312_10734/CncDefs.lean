module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2312_10734.BellPolytopes
public import Papers.arxiv_2312_10734.CliffordGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Joint Rank, Closed Non-Contextual Sets, and Pauli Subset Operators

This module defines the polyhedral rank predicates and closed non-contextual (cnc) Pauli subsets
underlying the vertex and facet structure of $\mathrm{MP}$, $\overline{\mathrm{MP}}$, and
$\Lambda_2$, under standard Lean axioms:

1. **Joint rank, vertex adjacency, and vertex degeneracy**: joint active halfspaces, joint rank
   $\mathrm{rank}_H(x, y)$, neighbors, $k$-neighbors, and degenerate versus non-degenerate
   polyhedron vertices.
2. **Closed non-contextual (cnc) subsets**: closed Pauli subsets, cnc sets, non-local and maximal
   non-local cnc sets, and explicit enumeration of the $6$ $\bar T_1$ and $9$ $\bar T_2$ maximal
   non-local cnc sets ($15$ in total).
3. **Pauli subset operators and non-local expectation vectors**: operator expansion
   $A_\Gamma^\chi = \frac{1}{4}\sum_{a \in \Gamma} (-1)^{\chi(a)} T_a$ and non-local expectation
   vector $v_{(\Omega, \gamma)} \in \mathbb{R}^9$.

## Main declarations

- `jointActiveHalfspaces`, `jointRank`, `IsPolytopeNeighbor`, `IsPolytopeKNeighbor`,
  `IsDegenerateVertex`, `IsNonDegenerateVertex`, `finrank_nonLocalVec`, `finrank_expectationVec`:
  joint rank, vertex adjacency, and vertex degeneracy on finite halfspace polyhedra.
- `IsClosedPauliSet`, `IsCncSet`, `IsNonLocalCncSet`, `IsMaxNonLocalCncSet`, `IsT1BarCncSet`,
  `IsT2BarCncSet`, `t1BarCncFinset`, `t2BarCncFinset`, `maxNonLocalCncFinset`:
  classification and finite sets of the $6 + 9 = 15$ maximal non-local cnc sets.
- `pauliSubsetOp`, `merminVertexOf`, `piProj_expectationVecOfOp_pauliSubsetOp`:
  operator realization $A_\Gamma^\chi$ and its non-local Pauli projection $v_{(\Omega, \gamma)}$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 3.1 (lines 620–715), Equations (16)–(17): cnc sets and $\bar T_1$, $\bar T_2$ maximal
    non-local cnc sets.
  - Section 6 (lines 2210–2218): operator expansion $A_\Gamma^\chi$.
  - Appendix A.1 (lines 2343–2352), Definition A.1: joint rank,
    neighbors, and $k$-neighbors.
-/

public section

namespace Papers.arxiv_2312_10734

open scoped Matrix

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Polyhedral Joint Rank, Neighbors, and Degeneracy -/

section PolyhedralRank

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Finite set $\mathcal{Z}_x \cap \mathcal{Z}_y$ of halfspaces in `H` simultaneously tight at
`x` and `y`. -/
noncomputable def jointActiveHalfspaces (H : Finset (Convex.AffineHalfspace ℝ V)) (x y : V) :
    Finset (Convex.AffineHalfspace ℝ V) := by
  classical
  exact Convex.activeHalfspaces H x ∩ Convex.activeHalfspaces H y

/-- Membership in `jointActiveHalfspaces H x y` holds iff `h ∈ H` is tight at both `x` and `y`. -/
@[simp, grind =]
lemma mem_jointActiveHalfspaces_iff (H : Finset (Convex.AffineHalfspace ℝ V)) (x y : V)
    (h : Convex.AffineHalfspace ℝ V) :
    h ∈ jointActiveHalfspaces H x y ↔ h ∈ H ∧ h.lin x = h.rhs ∧ h.lin y = h.rhs := by
  classical
  simp only [jointActiveHalfspaces, Finset.mem_inter, Convex.mem_activeHalfspaces_iff]
  tauto

/-- Subspace of `V →ₗ[ℝ] ℝ` spanned by the linear functionals of a halfspace set `S`. -/
noncomputable def halfspaceLinSpan (S : Finset (Convex.AffineHalfspace ℝ V)) :
    Submodule ℝ (V →ₗ[ℝ] ℝ) :=
  ⨆ h ∈ S, Submodule.span ℝ ({h.lin} : Set (V →ₗ[ℝ] ℝ))

/-- Unapplied definitional expansion of `halfspaceLinSpan`. -/
lemma halfspaceLinSpan_def (S : Finset (Convex.AffineHalfspace ℝ V)) :
    halfspaceLinSpan S = ⨆ h ∈ S, Submodule.span ℝ ({h.lin} : Set (V →ₗ[ℝ] ℝ)) := by rfl

/-- Joint rank $\mathrm{rank}_H(x, y)$ of two points $x, y \in V$ with respect to a halfspace
family $H$: the dimension of the linear span of functionals in $H$ tight at both $x$ and $y$. -/
noncomputable def jointRank (H : Finset (Convex.AffineHalfspace ℝ V)) (x y : V) : ℕ :=
  Module.finrank ℝ (halfspaceLinSpan (jointActiveHalfspaces H x y))

/-- Unapplied definitional expansion of `jointRank`. -/
lemma jointRank_def (H : Finset (Convex.AffineHalfspace ℝ V)) (x y : V) :
    jointRank H x y = Module.finrank ℝ (halfspaceLinSpan (jointActiveHalfspaces H x y)) := by rfl

/-- Symmetry of `jointRank`. -/
lemma jointRank_comm (H : Finset (Convex.AffineHalfspace ℝ V)) (x y : V) :
    jointRank H x y = jointRank H y x := by
  have heq : jointActiveHalfspaces H x y = jointActiveHalfspaces H y x := by
    ext h; simp [and_comm]
  rw [jointRank_def, jointRank_def, heq]

/-- Self-active halfspace identity `jointActiveHalfspaces H x x = Convex.activeHalfspaces H x`. -/
@[simp]
lemma jointActiveHalfspaces_self (H : Finset (Convex.AffineHalfspace ℝ V)) (x : V) :
    jointActiveHalfspaces H x x = Convex.activeHalfspaces H x := by
  ext h; simp

/-- Two extreme points $v, w$ of `Convex.polyhedron H` are $k$-neighbors if their joint rank equals
$\dim_{\mathbb{R}} V - k$ (written additively as $\mathrm{rank}_H(v, w) + k = \dim_{\mathbb{R}} V$
with $v \ne w$ when $k > 0$). -/
def IsPolytopeKNeighbor (H : Finset (Convex.AffineHalfspace ℝ V)) (k : ℕ) (v w : V) : Prop :=
  v ∈ (Convex.polyhedron H).extremePoints ℝ ∧
    w ∈ (Convex.polyhedron H).extremePoints ℝ ∧
    jointRank H v w + k = Module.finrank ℝ V

/-- Defining equivalence for `IsPolytopeKNeighbor`. -/
@[simp, grind =]
lemma isPolytopeKNeighbor_iff (H : Finset (Convex.AffineHalfspace ℝ V)) (k : ℕ) (v w : V) :
    IsPolytopeKNeighbor H k v w ↔
      v ∈ (Convex.polyhedron H).extremePoints ℝ ∧
        w ∈ (Convex.polyhedron H).extremePoints ℝ ∧
        jointRank H v w + k = Module.finrank ℝ V := Iff.rfl

/-- Two extreme points $v, w$ of `Convex.polyhedron H` are neighbors if their joint rank equals
$\dim_{\mathbb{R}} V - 1$, i.e., they are $1$-neighbors. -/
def IsPolytopeNeighbor (H : Finset (Convex.AffineHalfspace ℝ V)) (v w : V) : Prop :=
  IsPolytopeKNeighbor H 1 v w

/-- Defining equivalence for `IsPolytopeNeighbor`. -/
@[simp, grind =]
lemma isPolytopeNeighbor_iff (H : Finset (Convex.AffineHalfspace ℝ V)) (v w : V) :
    IsPolytopeNeighbor H v w ↔
      v ∈ (Convex.polyhedron H).extremePoints ℝ ∧
        w ∈ (Convex.polyhedron H).extremePoints ℝ ∧
        jointRank H v w + 1 = Module.finrank ℝ V := Iff.rfl

/-- Symmetry of `IsPolytopeNeighbor`. -/
lemma IsPolytopeNeighbor.symm {H : Finset (Convex.AffineHalfspace ℝ V)} {v w : V}
    (h : IsPolytopeNeighbor H v w) : IsPolytopeNeighbor H w v :=
  ⟨h.2.1, h.1, (jointRank_comm H w v).trans rfl ▸ h.2.2⟩

/-- Characterization of extreme points via self joint rank in finite dimensions. -/
lemma mem_extremePoints_polyhedron_iff_jointRank_self [Module.Finite ℝ V]
    (H : Finset (Convex.AffineHalfspace ℝ V)) (u : V) :
    u ∈ (Convex.polyhedron H).extremePoints ℝ ↔
      u ∈ Convex.polyhedron H ∧ jointRank H u u = Module.finrank ℝ V := by
  rw [Convex.mem_extremePoints_polyhedron_iff_finrank_iSup_eq, jointRank_def,
    jointActiveHalfspaces_self, halfspaceLinSpan_def]

/-- Two neighbor vertices in a finite-dimensional polyhedron are necessarily distinct. -/
lemma IsPolytopeNeighbor.ne [Module.Finite ℝ V] {H : Finset (Convex.AffineHalfspace ℝ V)} {v w : V}
    (h : IsPolytopeNeighbor H v w) : v ≠ w := by
  rintro rfl
  have hself := ((mem_extremePoints_polyhedron_iff_jointRank_self H v).mp h.1).2
  have h1 := h.2.2
  omega

/-- An extreme point $v$ of `Convex.polyhedron H` is **degenerate** with respect to `H` if strictly
more than $\dim_{\mathbb{R}} V$ halfspaces of `H` are tight at $v$. -/
def IsDegenerateVertex (H : Finset (Convex.AffineHalfspace ℝ V)) (v : V) : Prop :=
  v ∈ (Convex.polyhedron H).extremePoints ℝ ∧
    Module.finrank ℝ V < (Convex.activeHalfspaces H v).card

/-- Defining equivalence for `IsDegenerateVertex`. -/
@[simp, grind =]
lemma isDegenerateVertex_iff (H : Finset (Convex.AffineHalfspace ℝ V)) (v : V) :
    IsDegenerateVertex H v ↔
      v ∈ (Convex.polyhedron H).extremePoints ℝ ∧
        Module.finrank ℝ V < (Convex.activeHalfspaces H v).card := Iff.rfl

/-- An extreme point $v$ of `Convex.polyhedron H` is **non-degenerate** with respect to `H` if
exactly $\dim_{\mathbb{R}} V$ halfspaces of `H` are tight at $v$. -/
def IsNonDegenerateVertex (H : Finset (Convex.AffineHalfspace ℝ V)) (v : V) : Prop :=
  v ∈ (Convex.polyhedron H).extremePoints ℝ ∧
    (Convex.activeHalfspaces H v).card = Module.finrank ℝ V

/-- Defining equivalence for `IsNonDegenerateVertex`. -/
@[simp, grind =]
lemma isNonDegenerateVertex_iff (H : Finset (Convex.AffineHalfspace ℝ V)) (v : V) :
    IsNonDegenerateVertex H v ↔
      v ∈ (Convex.polyhedron H).extremePoints ℝ ∧
        (Convex.activeHalfspaces H v).card = Module.finrank ℝ V := Iff.rfl

end PolyhedralRank

/-- Dimension of the non-local expectation space `NonLocalVec` ($\mathbb{R}^9$) is $9$. -/
lemma finrank_nonLocalVec : Module.finrank ℝ NonLocalVec = 9 := by
  rw [Module.finrank_pi, card_nonLocalPauli]

/-- Dimension of the full expectation space `ExpectationVec` ($\mathbb{R}^{15}$) is $15$. -/
lemma finrank_expectationVec : Module.finrank ℝ ExpectationVec = 15 := by
  rw [Module.finrank_pi, card_nonZeroPauli]

/-! ### 2. Closed Non-Contextual (cnc) Sets and Maximal Non-Local cnc Sets -/

/-- A finite subset $\Omega \subseteq E$ is **closed** under commuting Pauli multiplication if
$a + b \in \Omega$ for all $a, b \in \Omega$ with $\omega(a, b) = 0$. -/
def IsClosedPauliSet (Ω : Finset PauliIdx) : Prop :=
  ∀ a ∈ Ω, ∀ b ∈ Ω, symplecticOmega a b = 0 → a + b ∈ Ω

/-- Defining equivalence for `IsClosedPauliSet`. -/
@[simp, grind =]
lemma isClosedPauliSet_iff (Ω : Finset PauliIdx) :
    IsClosedPauliSet Ω ↔ ∀ a ∈ Ω, ∀ b ∈ Ω, symplecticOmega a b = 0 → a + b ∈ Ω := Iff.rfl

/-- Decidability of `IsClosedPauliSet`. -/
instance instDecidablePredIsClosedPauliSet : DecidablePred IsClosedPauliSet := fun Ω =>
  inferInstanceAs (Decidable (∀ a ∈ Ω, ∀ b ∈ Ω, symplecticOmega a b = 0 → a + b ∈ Ω))

/-- A finite subset $\Omega \subseteq E$ is **closed non-contextual (cnc)** if $\Omega$ is nonempty,
closed under commuting sums (hence $0 \in \Omega$), and admits an outcome assignment
$\gamma : E \to \mathbb{Z}_2$ on $\Omega$. -/
def IsCncSet (Ω : Finset PauliIdx) : Prop :=
  (0 : PauliIdx) ∈ Ω ∧ IsClosedPauliSet Ω ∧
    ∃ γ : PauliIdx → ZMod 2, IsOutcomeAssignment (Ω : Set PauliIdx) γ

/-- Defining equivalence for `IsCncSet`. -/
@[simp, grind =]
lemma isCncSet_iff (Ω : Finset PauliIdx) :
    IsCncSet Ω ↔ (0 : PauliIdx) ∈ Ω ∧ IsClosedPauliSet Ω ∧
      ∃ γ : PauliIdx → ZMod 2, IsOutcomeAssignment (Ω : Set PauliIdx) γ := Iff.rfl

/-- A cnc set $\Omega \subseteq E$ is **non-local** if every nonzero element of $\Omega$ lies in
$E^{\mathrm{nl}}$. -/
def IsNonLocalCncSet (Ω : Finset PauliIdx) : Prop :=
  IsCncSet Ω ∧ ∀ a ∈ Ω, a ≠ 0 → IsNonLocalPauli a

/-- Defining equivalence for `IsNonLocalCncSet`. -/
@[simp, grind =]
lemma isNonLocalCncSet_iff (Ω : Finset PauliIdx) :
    IsNonLocalCncSet Ω ↔ IsCncSet Ω ∧ ∀ a ∈ Ω, a ≠ 0 → IsNonLocalPauli a := Iff.rfl

/-- A non-local cnc set $\Omega$ is **maximal** (among non-local cnc sets, i.e., in
$\{0\} \cup E^{\mathrm{nl}}$) if no strictly larger non-local cnc set contains $\Omega$. -/
def IsMaxNonLocalCncSet (Ω : Finset PauliIdx) : Prop :=
  IsNonLocalCncSet Ω ∧ ∀ Ω' : Finset PauliIdx, IsNonLocalCncSet Ω' → Ω ⊆ Ω' → Ω' = Ω

/-- Defining equivalence for `IsMaxNonLocalCncSet`. -/
@[simp, grind =]
lemma isMaxNonLocalCncSet_iff (Ω : Finset PauliIdx) :
    IsMaxNonLocalCncSet Ω ↔
      IsNonLocalCncSet Ω ∧ ∀ Ω' : Finset PauliIdx, IsNonLocalCncSet Ω' → Ω ⊆ Ω' → Ω' = Ω :=
  Iff.rfl

/-- A finite subset $\Omega \subseteq E$ is a **$\bar T_1$ cnc set** if $\Omega = \{0, a, b, c\}$
for three pairwise anti-commuting non-local Pauli indices $a, b, c \in E^{\mathrm{nl}}$. -/
def IsT1BarCncSet (Ω : Finset PauliIdx) : Prop :=
  ∃ a ∈ nonLocalPauliFinset, ∃ b ∈ nonLocalPauliFinset, ∃ c ∈ nonLocalPauliFinset,
    symplecticOmega a b = 1 ∧ symplecticOmega a c = 1 ∧ symplecticOmega b c = 1 ∧
      Ω = {0, a, b, c}

/-- Defining equivalence for `IsT1BarCncSet`. -/
@[simp, grind =]
lemma isT1BarCncSet_iff (Ω : Finset PauliIdx) :
    IsT1BarCncSet Ω ↔
      ∃ a ∈ nonLocalPauliFinset, ∃ b ∈ nonLocalPauliFinset, ∃ c ∈ nonLocalPauliFinset,
        symplecticOmega a b = 1 ∧ symplecticOmega a c = 1 ∧ symplecticOmega b c = 1 ∧
          Ω = {0, a, b, c} := Iff.rfl

/-- Decidability of `IsT1BarCncSet`. -/
instance instDecidablePredIsT1BarCncSet : DecidablePred IsT1BarCncSet := fun Ω =>
  inferInstanceAs (Decidable
    (∃ a ∈ nonLocalPauliFinset, ∃ b ∈ nonLocalPauliFinset, ∃ c ∈ nonLocalPauliFinset,
      symplecticOmega a b = 1 ∧ symplecticOmega a c = 1 ∧ symplecticOmega b c = 1 ∧
        Ω = {0, a, b, c}))

/-- A finite subset $\Omega \subseteq E$ is a **$\bar T_2$ cnc set** if $\Omega = I \cup I'$ for
two non-local maximal isotropic subspaces $I, I'$ intersecting in a $2$-element set $\{0, a\}$. -/
def IsT2BarCncSet (Ω : Finset PauliIdx) : Prop :=
  ∃ I ∈ nonLocalMaxIsotropicFinset, ∃ I' ∈ nonLocalMaxIsotropicFinset,
    (I ∩ I').card = 2 ∧ Ω = I ∪ I'

/-- Defining equivalence for `IsT2BarCncSet`. -/
@[simp, grind =]
lemma isT2BarCncSet_iff (Ω : Finset PauliIdx) :
    IsT2BarCncSet Ω ↔
      ∃ I ∈ nonLocalMaxIsotropicFinset, ∃ I' ∈ nonLocalMaxIsotropicFinset,
        (I ∩ I').card = 2 ∧ Ω = I ∪ I' := Iff.rfl

/-- Decidability of `IsT2BarCncSet`. -/
instance instDecidablePredIsT2BarCncSet : DecidablePred IsT2BarCncSet := fun Ω =>
  inferInstanceAs (Decidable
    (∃ I ∈ nonLocalMaxIsotropicFinset, ∃ I' ∈ nonLocalMaxIsotropicFinset,
      (I ∩ I').card = 2 ∧ Ω = I ∪ I'))

/-- Finite set `{0} ∪ E^{\mathrm{nl}}` of the $10$ indices appearing in Mermin cnc sets. -/
@[expose] def zeroOrNonLocalFinset : Finset PauliIdx :=
  insert 0 nonLocalPauliFinset

/-- Membership in `zeroOrNonLocalFinset`. -/
@[simp, grind =]
lemma mem_zeroOrNonLocalFinset_iff (a : PauliIdx) :
    a ∈ zeroOrNonLocalFinset ↔ a = 0 ∨ IsNonLocalPauli a := by
  simp [zeroOrNonLocalFinset]

/-- Ordered triples of pairwise anti-commuting non-local Pauli indices for the $6$ $\bar T_1$ cnc
sets ($3$ rows and $3$ columns of the $3 \times 3$ joint Pauli table). -/
@[expose] def t1BarGens : Fin 6 → PauliIdx × PauliIdx × PauliIdx
  | 0 => (idxXX, idxXY, idxXZ)
  | 1 => (idxYX, idxYY, idxYZ)
  | 2 => (idxZX, idxZY, idxZZ)
  | 3 => (idxXX, idxYX, idxZX)
  | 4 => (idxXY, idxYY, idxZY)
  | 5 => (idxXZ, idxYZ, idxZZ)

/-- The $k$-th $\bar T_1$ cnc set ($k \in \mathrm{Fin}\,6$). -/
@[expose] def t1BarCncOf (k : Fin 6) : Finset PauliIdx :=
  let g := t1BarGens k
  {0, g.1, g.2.1, g.2.2}

/-- Distinct indices $k \in \mathrm{Fin}\,6$ determine distinct $\bar T_1$ cnc sets. -/
lemma t1BarCncOf_injective : Function.Injective t1BarCncOf := by
  have hsep : ∀ k1 k2 : Fin 6, k1 ≠ k2 →
      (t1BarGens k1).1 ∉ t1BarCncOf k2 ∨ (t1BarGens k1).2.1 ∉ t1BarCncOf k2 := by decide
  intro k1 k2 h
  by_contra hne
  have hm1 : (t1BarGens k1).1 ∈ t1BarCncOf k2 := h ▸ by simp [t1BarCncOf]
  have hm2 : (t1BarGens k1).2.1 ∈ t1BarCncOf k2 := h ▸ by simp [t1BarCncOf]
  rcases hsep k1 k2 hne with h1 | h2
  · exact h1 hm1
  · exact h2 hm2

/-- Cardinality of `t1BarCncOf k` is $4$. -/
lemma card_t1BarCncOf (k : Fin 6) : (t1BarCncOf k).card = 4 := by
  fin_cases k <;> decide

/-- Finite set of all $6$ $\bar T_1$ cnc sets. -/
def t1BarCncFinset : Finset (Finset PauliIdx) :=
  Finset.univ.image t1BarCncOf

/-- Membership in `t1BarCncFinset` unpacks to some `t1BarCncOf k`. -/
lemma mem_t1BarCncFinset_iff_exists (Ω : Finset PauliIdx) :
    Ω ∈ t1BarCncFinset ↔ ∃ k : Fin 6, t1BarCncOf k = Ω := by
  simp [t1BarCncFinset]

/-- Membership in `t1BarCncFinset` is equivalent to `IsT1BarCncSet`. -/
@[simp, grind =]
lemma mem_t1BarCncFinset_iff (Ω : Finset PauliIdx) :
    Ω ∈ t1BarCncFinset ↔ IsT1BarCncSet Ω := by
  rw [mem_t1BarCncFinset_iff_exists, isT1BarCncSet_iff]
  have hfwd : ∀ k : Fin 6,
      (t1BarGens k).1 ∈ nonLocalPauliFinset ∧
      (t1BarGens k).2.1 ∈ nonLocalPauliFinset ∧
      (t1BarGens k).2.2 ∈ nonLocalPauliFinset ∧
      symplecticOmega (t1BarGens k).1 (t1BarGens k).2.1 = 1 ∧
      symplecticOmega (t1BarGens k).1 (t1BarGens k).2.2 = 1 ∧
      symplecticOmega (t1BarGens k).2.1 (t1BarGens k).2.2 = 1 := by decide
  have hbwd : ∀ i1 j1 i2 j2 i3 j3 : Fin 3,
      symplecticOmega (jointNonLocal i1 j1).1 (jointNonLocal i2 j2).1 = 1 →
      symplecticOmega (jointNonLocal i1 j1).1 (jointNonLocal i3 j3).1 = 1 →
      symplecticOmega (jointNonLocal i2 j2).1 (jointNonLocal i3 j3).1 = 1 →
      ∃ k : Fin 6,
        (jointNonLocal i1 j1).1 ∈ t1BarCncOf k ∧
        (jointNonLocal i2 j2).1 ∈ t1BarCncOf k ∧
        (jointNonLocal i3 j3).1 ∈ t1BarCncOf k := by
    intro i1 j1 i2 j2
    fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;> decide
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨h1, h2, h3, w12, w13, w23⟩ := hfwd k
    exact ⟨(t1BarGens k).1, h1, (t1BarGens k).2.1, h2, (t1BarGens k).2.2, h3,
      w12, w13, w23, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, rfl⟩
    have hanl := mem_nonLocalPauliFinset_iff.mp ha
    have hbnl := mem_nonLocalPauliFinset_iff.mp hb
    have hcnl := mem_nonLocalPauliFinset_iff.mp hc
    let p1 := nonLocalPauliEquiv ⟨a, hanl⟩
    let p2 := nonLocalPauliEquiv ⟨b, hbnl⟩
    let p3 := nonLocalPauliEquiv ⟨c, hcnl⟩
    have ha_eq : (jointNonLocal p1.1 p1.2).1 = a :=
      congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨a, hanl⟩)
    have hb_eq : (jointNonLocal p2.1 p2.2).1 = b :=
      congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨b, hbnl⟩)
    have hc_eq : (jointNonLocal p3.1 p3.2).1 = c :=
      congrArg Subtype.val (nonLocalPauliEquiv.symm_apply_apply ⟨c, hcnl⟩)
    obtain ⟨k, hm1, hm2, hm3⟩ := hbwd p1.1 p1.2 p2.1 p2.2 p3.1 p3.2
      (by rwa [ha_eq, hb_eq]) (by rwa [ha_eq, hc_eq]) (by rwa [hb_eq, hc_eq])
    rw [ha_eq] at hm1; rw [hb_eq] at hm2; rw [hc_eq] at hm3
    have hne_ab : a ≠ b := fun h => by
      subst h; rw [symplecticOmega_self] at hab; exact zero_ne_one hab
    have hne_ac : a ≠ c := fun h => by
      subst h; rw [symplecticOmega_self] at hac; exact zero_ne_one hac
    have hne_bc : b ≠ c := fun h => by
      subst h; rw [symplecticOmega_self] at hbc; exact zero_ne_one hbc
    have hsub : ({0, a, b, c} : Finset PauliIdx) ⊆ t1BarCncOf k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [t1BarCncOf]
      · exact hm1
      · exact hm2
      · exact hm3
    have hcard4 : ({0, a, b, c} : Finset PauliIdx).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_bc]
      · simp [hne_ab, hne_ac]
      · simp [hanl.ne_zero.symm, hbnl.ne_zero.symm, hcnl.ne_zero.symm]
    exact ⟨k, (Finset.eq_of_subset_of_card_le hsub (by rw [card_t1BarCncOf, hcard4])).symm⟩

/-- There are $6$ $\bar T_1$ cnc sets. -/
theorem card_t1BarCncFinset : t1BarCncFinset.card = 6 := by
  rw [t1BarCncFinset, Finset.card_image_of_injective _ t1BarCncOf_injective]
  decide

/-- Every $\bar T_1$ cnc set has cardinality $4$. -/
lemma card_eq_four_of_mem_t1BarCncFinset {Ω : Finset PauliIdx} (hΩ : Ω ∈ t1BarCncFinset) :
    Ω.card = 4 := by
  obtain ⟨k, rfl⟩ := (mem_t1BarCncFinset_iff_exists Ω).mp hΩ
  exact card_t1BarCncOf k

/-- Ordered pair of the two indices in `Fin 3` distinct from `i`. -/
@[expose] def fin3OtherTwo : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- The $(i, j)$-th $\bar T_2$ cnc set ($i, j \in \mathrm{Fin}\,3$), whose apex intersection is
$\{0, A_i \otimes B_j\}$ and whose $4$ boundary elements are $A_{i'} \otimes B_{j'}$ for
$i' \ne i$, $j' \ne j$. -/
@[expose] def t2BarCncOf (i j : Fin 3) : Finset PauliIdx :=
  let r := fin3OtherTwo i
  let c := fin3OtherTwo j
  {0, (jointNonLocal i j).1,
    (jointNonLocal r.1 c.1).1, (jointNonLocal r.2 c.2).1,
    (jointNonLocal r.1 c.2).1, (jointNonLocal r.2 c.1).1}

/-- Distinct `(i, j)` pairs determine distinct $\bar T_2$ cnc sets. -/
lemma t2BarCncOf_injective :
    Function.Injective (fun p : Fin 3 × Fin 3 => t2BarCncOf p.1 p.2) := by
  have hsep : ∀ i1 j1 i2 j2 : Fin 3, (i1, j1) ≠ (i2, j2) →
      ∃ x ∈ t2BarCncOf i1 j1, x ∉ t2BarCncOf i2 j2 := by decide
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  dsimp only at h
  by_contra hne
  obtain ⟨x, hx1, hx2⟩ := hsep i1 j1 i2 j2 hne
  exact hx2 (h ▸ hx1)

/-- Cardinality of `t2BarCncOf i j` is $6$. -/
lemma card_t2BarCncOf (i j : Fin 3) : (t2BarCncOf i j).card = 6 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Finite set of all $9$ $\bar T_2$ cnc sets. -/
def t2BarCncFinset : Finset (Finset PauliIdx) :=
  Finset.univ.image (fun p : Fin 3 × Fin 3 => t2BarCncOf p.1 p.2)

/-- Membership in `t2BarCncFinset` unpacks to some `t2BarCncOf i j`. -/
lemma mem_t2BarCncFinset_iff_exists (Ω : Finset PauliIdx) :
    Ω ∈ t2BarCncFinset ↔ ∃ i j : Fin 3, t2BarCncOf i j = Ω := by
  simp [t2BarCncFinset, Prod.exists]

/-- Membership in `t2BarCncFinset` is equivalent to `IsT2BarCncSet`. -/
@[simp, grind =]
lemma mem_t2BarCncFinset_iff (Ω : Finset PauliIdx) :
    Ω ∈ t2BarCncFinset ↔ IsT2BarCncSet Ω := by
  rw [mem_t2BarCncFinset_iff_exists, isT2BarCncSet_iff]
  have hfwd : ∀ i j : Fin 3, ∃ k1 k2 : Fin 6,
      (nonLocalIsoSubspace k1 ∩ nonLocalIsoSubspace k2).card = 2 ∧
      ∀ x : PauliIdx,
        x ∈ t2BarCncOf i j ↔ x ∈ nonLocalIsoSubspace k1 ∪ nonLocalIsoSubspace k2 := by decide
  have hbwd : ∀ k1 k2 : Fin 6,
      (nonLocalIsoSubspace k1 ∩ nonLocalIsoSubspace k2).card = 2 →
      ∃ p : Fin 3 × Fin 3,
        ∀ x : PauliIdx,
          x ∈ t2BarCncOf p.1 p.2 ↔ x ∈ nonLocalIsoSubspace k1 ∪ nonLocalIsoSubspace k2 := by
    decide
  constructor
  · rintro ⟨i, j, rfl⟩
    obtain ⟨k1, k2, hcard, hext⟩ := hfwd i j
    exact ⟨nonLocalIsoSubspace k1, (mem_nonLocalMaxIsotropicFinset_iff _).mpr ⟨k1, rfl⟩,
      nonLocalIsoSubspace k2, (mem_nonLocalMaxIsotropicFinset_iff _).mpr ⟨k2, rfl⟩,
      hcard, Finset.ext hext⟩
  · rintro ⟨I, hI, I', hI', hcard, rfl⟩
    obtain ⟨k1, rfl⟩ := (mem_nonLocalMaxIsotropicFinset_iff I).mp hI
    obtain ⟨k2, rfl⟩ := (mem_nonLocalMaxIsotropicFinset_iff I').mp hI'
    obtain ⟨⟨i, j⟩, hext⟩ := hbwd k1 k2 hcard
    exact ⟨i, j, Finset.ext hext⟩

/-- There are $9$ $\bar T_2$ cnc sets. -/
theorem card_t2BarCncFinset : t2BarCncFinset.card = 9 := by
  rw [t2BarCncFinset, Finset.card_image_of_injective _ t2BarCncOf_injective]
  decide

/-- Every $\bar T_2$ cnc set has cardinality $6$. -/
lemma card_eq_six_of_mem_t2BarCncFinset {Ω : Finset PauliIdx} (hΩ : Ω ∈ t2BarCncFinset) :
    Ω.card = 6 := by
  obtain ⟨i, j, rfl⟩ := (mem_t2BarCncFinset_iff_exists Ω).mp hΩ
  exact card_t2BarCncOf i j

/-- `t1BarCncFinset` and `t2BarCncFinset` are disjoint. -/
lemma disjoint_t1BarCncFinset_t2BarCncFinset : Disjoint t1BarCncFinset t2BarCncFinset := by
  rw [Finset.disjoint_left]
  intro Ω h1 h2
  have hc1 := card_eq_four_of_mem_t1BarCncFinset h1
  have hc2 := card_eq_six_of_mem_t2BarCncFinset h2
  omega

/-- Finite set of all $15$ maximal non-local cnc sets ($6$ of type $\bar T_1$ and $9$ of type
$\bar T_2$). -/
def maxNonLocalCncFinset : Finset (Finset PauliIdx) :=
  t1BarCncFinset ∪ t2BarCncFinset

/-- Membership in `maxNonLocalCncFinset`. -/
@[simp, grind =]
lemma mem_maxNonLocalCncFinset_iff (Ω : Finset PauliIdx) :
    Ω ∈ maxNonLocalCncFinset ↔ IsT1BarCncSet Ω ∨ IsT2BarCncSet Ω := by
  simp [maxNonLocalCncFinset]

/-- There are $15$ maximal non-local cnc sets in total. -/
theorem card_maxNonLocalCncFinset : maxNonLocalCncFinset.card = 15 := by
  rw [maxNonLocalCncFinset, Finset.card_union_of_disjoint disjoint_t1BarCncFinset_t2BarCncFinset,
    card_t1BarCncFinset, card_t2BarCncFinset]

/-! ### 3. Pauli Subset Operators and Non-Local Expectation Vectors -/

/-- Operator expansion $A_\Gamma^\chi = \frac{1}{4}\sum_{a \in \Gamma} (-1)^{\chi(a)} T_a$ for any
finite subset $\Gamma \subseteq E$ and sign assignment $\chi : E \to \mathbb{Z}_2$. -/
noncomputable def pauliSubsetOp (Γ : Finset PauliIdx) (χ : PauliIdx → ZMod 2) : Qubit2Op :=
  (1 / 4 : ℂ) • ∑ a ∈ Γ, (-1 : ℂ) ^ (χ a).val • pauli2Op a

/-- Unapplied definitional expansion of `pauliSubsetOp`. -/
lemma pauliSubsetOp_def (Γ : Finset PauliIdx) (χ : PauliIdx → ZMod 2) :
    pauliSubsetOp Γ χ = (1 / 4 : ℂ) • ∑ a ∈ Γ, (-1 : ℂ) ^ (χ a).val • pauli2Op a := by rfl

/-- `pauliSubsetOp Γ χ` is always Hermitian. -/
lemma pauliSubsetOp_isHermitian (Γ : Finset PauliIdx) (χ : PauliIdx → ZMod 2) :
    (pauliSubsetOp Γ χ).IsHermitian := by
  rw [Matrix.IsHermitian, pauliSubsetOp_def, Matrix.conjTranspose_smul, star_div₀, star_one,
    star_ofNat, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, pauli2Op_conjTranspose]
  have hstar : star ((-1 : ℂ) ^ (χ a).val) = (-1 : ℂ) ^ (χ a).val := by
    rcases zmod2_cases (χ a) with h | h <;> simp [h]
  rw [hstar]

/-- Trace of `pauliSubsetOp Γ χ`: equals $(-1)^{\chi(0)}$ when $0 \in \Gamma$ and $0$ otherwise. -/
lemma trace_pauliSubsetOp (Γ : Finset PauliIdx) (χ : PauliIdx → ZMod 2) :
    Matrix.trace (pauliSubsetOp Γ χ) = if (0 : PauliIdx) ∈ Γ then (-1 : ℂ) ^ (χ 0).val else 0 := by
  rw [pauliSubsetOp_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  by_cases h0 : (0 : PauliIdx) ∈ Γ
  · rw [Finset.sum_eq_single 0]
    · simp [h0]; ring
    · intro a _ ha0
      simp [trace_pauli2Op, ha0]
    · intro h; exact absurd h0 h
  · simp only [h0, ↓reduceIte]
    have hsum : (∑ a ∈ Γ, Matrix.trace ((-1 : ℂ) ^ (χ a).val • pauli2Op a)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
      simp [trace_pauli2Op, ha0]
    rw [hsum, mul_zero]

/-- Non-local expectation vector $v_{(\Omega, \gamma)} \in \mathbb{R}^9$ associated with a subset
$\Omega \subseteq E$ and assignment $\gamma : E \to \mathbb{Z}_2$, with coordinates
$(-1)^{\gamma(a)}$ for $a \in \Omega$ and $0$ otherwise. -/
noncomputable def merminVertexOf (Ω : Finset PauliIdx) (γ : PauliIdx → ZMod 2) : NonLocalVec :=
  fun a => if a.1 ∈ Ω then (-1 : ℝ) ^ (γ a.1).val else 0

/-- Unapplied definitional expansion of `merminVertexOf`. -/
lemma merminVertexOf_def (Ω : Finset PauliIdx) (γ : PauliIdx → ZMod 2) :
    merminVertexOf Ω γ = fun a => if a.1 ∈ Ω then (-1 : ℝ) ^ (γ a.1).val else 0 := by rfl

/-- Coordinate evaluation of `merminVertexOf`. -/
@[simp, grind =]
lemma merminVertexOf_apply (Ω : Finset PauliIdx) (γ : PauliIdx → ZMod 2) (a : NonLocalPauli) :
    merminVertexOf Ω γ a = if a.1 ∈ Ω then (-1 : ℝ) ^ (γ a.1).val else 0 := by rfl

/-- `merminVertexOf Ω γ` equals the non-local Pauli projection of `pauliSubsetOp Ω γ`. -/
lemma piProj_expectationVecOfOp_pauliSubsetOp (Ω : Finset PauliIdx) (γ : PauliIdx → ZMod 2) :
    piProj (expectationVecOfOp (pauliSubsetOp Ω γ)) = merminVertexOf Ω γ := by
  ext b
  rw [piProj_apply, expectationVecOfOp_apply, NonLocalPauli.coe_toNonZeroPauli,
    pauliSubsetOp_def, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
    Matrix.trace_sum, merminVertexOf_apply]
  by_cases hb : b.1 ∈ Ω
  · rw [Finset.sum_eq_single b.1]
    · rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op]
      simp only [hb, ↓reduceIte]
      rcases zmod2_cases (γ b.1) with h | h <;> simp [h]
    · intro a _ hab
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op]
      simp [hab]
    · intro h; exact absurd hb h
  · simp only [hb, ↓reduceIte]
    have hsum :
        (∑ a ∈ Ω, Matrix.trace (((-1 : ℂ) ^ (γ a).val • pauli2Op a) * pauli2Op b.1)) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hab : a ≠ b.1 := fun h => hb (h ▸ ha)
        rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op]
        simp [hab]
    rw [hsum, mul_zero, Complex.zero_re]

end Papers.arxiv_2312_10734
