module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Knot-Free Vertex Deletion (`arXiv:2303.10866`)

This module defines finite loopless directed graphs (built on Mathlib's `Digraph V`), induced
subgraphs on a vertex subset `W : Finset V`, directed reachability, strongly connected components,
knots, knot-free digraphs, knot-free vertex deletion sets, potential functions (`Definition 1`),
feasible solutions (`Definition 2`), reachability sets `R⁻`, `R`, `R⁺`, the potential drop
function `ψ`, surviving sets `𝒮ₓ`, candidate sink sets `𝒞ₓ`, and the instance update operation
(`Algorithm 1`, `update`) from `arXiv:2303.10866` (`main.tex`).

## Main definitions

* `InducedAdj`, `ReachesIn`, `StronglyConnectedIn`, `sccIn`: induced adjacency, directed
  reachability, and strongly connected components in `D[W]`.
* `IsSinkIn`, `sinksIn`, `IsKnotIn`, `IsKnotFreeIn`, `IsKnotFree`: sinks, knots, and
  knot-freeness.
* `IsKFVDIn`, `IsKFVD`, `IsMinimalKFVDIn`, `IsMinimalKFVD`, `IsOptimalKFVDIn`, `kfvdNum`:
  knot-free vertex deletion sets, minimal and optimal solutions, and optimal solution size.
* `phiVal`, `phiSet`, `phi4Val`, `phi4`: the potential function `φ : V → {1/4, 1}` and its
  exact integer scaling `4 * φ`.
* `IsFeasible`, `IsMinimalFeasible`, `IsOptimalFeasible`, `kfvdOpt`: feasible solutions and
  optimum for `(D[W], U)`.
* `IsPlainMinimalWithSinksIn`: minimal plain KFVD sets whose sinks lie in `U`.
* `outNbrs`, `inNbrs`, `nbrs`, `closedNbrs`, `outNbrsSet`: directed neighborhoods.
* `inReach`, `reachSet`, `outReach`, `dropVal`, `drop4`, `survivingSet`, `candSinkSet`:
  branching sets and potential drop function `ψ`.
* `updateSink`, `updateNonSinks`, `updateInstance`: `Algorithm 1` (`update(D, φ, s, NS)`).
-/

public section

namespace Papers.arxiv_2303_10866

variable {V : Type*}

/-! ### Induced adjacency, reachability, and knots -/

/-- The adjacency relation of the induced sub-digraph `D[W]` on a vertex subset `W : Finset V`. -/
@[expose] def InducedAdj (D : Digraph V) (W : Finset V) (u v : V) : Prop :=
  u ∈ W ∧ v ∈ W ∧ D.Adj u v

/-- Directed reachability in the induced sub-digraph `D[W]` (allowing zero-length paths). -/
@[expose] def ReachesIn (D : Digraph V) (W : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (InducedAdj D W) u v

/-- Mutual directed reachability in `D[W]`. -/
structure StronglyConnectedIn (D : Digraph V) (W : Finset V) (u v : V) : Prop where
  /-- `u` reaches `v` in `D[W]`. -/
  fwd : ReachesIn D W u v
  /-- `v` reaches `u` in `D[W]`. -/
  bwd : ReachesIn D W v u

/-- The strongly connected component of `v` in `D[W]`. -/
noncomputable def sccIn (D : Digraph V) (W : Finset V) (v : V) : Finset V := by
  classical
  exact W.filter fun w ↦ StronglyConnectedIn D W v w

/-- `v` is a sink in `D[W]` when `v ∈ W` and `v` has no outgoing arc inside `W`. -/
structure IsSinkIn (D : Digraph V) (W : Finset V) (v : V) : Prop where
  /-- `v` belongs to the vertex set `W`. -/
  mem : v ∈ W
  /-- `v` has no out-neighbor in `W`. -/
  no_out : ∀ w ∈ W, ¬ D.Adj v w

/-- The finset of sinks in `D[W]`. -/
def sinksIn (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) : Finset V :=
  W.filter fun v ↦ ∀ w ∈ W, ¬ D.Adj v w

/-- `K` is a *knot* in `D[W]` if `K` is a strongly connected component of `D[W]` of size at least
`2` with no arc `(u, w)` from `u ∈ K` to `w ∈ W \ K`. -/
structure IsKnotIn (D : Digraph V) (W K : Finset V) : Prop where
  /-- `K` is a subset of `W`. -/
  subset : K ⊆ W
  /-- `K` has size at least `2`. -/
  two_le_card : 2 ≤ K.card
  /-- Every pair of vertices in `K` is mutually reachable in `D[W]`. -/
  stronglyConnected : ∀ u ∈ K, ∀ v ∈ K, StronglyConnectedIn D W u v
  /-- No arc leaves `K` inside `D[W]`. -/
  closed_out : ∀ u ∈ K, ∀ w ∈ W, D.Adj u w → w ∈ K

/-- `D[W]` is *knot-free* when it contains no knot. -/
@[expose] def IsKnotFreeIn (D : Digraph V) (W : Finset V) : Prop :=
  ∀ K : Finset V, ¬ IsKnotIn D W K

/-- A finite digraph `D` on `V` is *knot-free* when `D[Finset.univ]` is knot-free. -/
@[expose] def IsKnotFree [Fintype V] (D : Digraph V) : Prop :=
  IsKnotFreeIn D Finset.univ

/-! ### Basic reachability and sink lemmas -/

theorem inducedAdj_mono {D : Digraph V} {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) {u v : V}
    (h : InducedAdj D W₁ u v) : InducedAdj D W₂ u v :=
  ⟨hW h.1, hW h.2.1, h.2.2⟩

theorem reachesIn_refl (D : Digraph V) (W : Finset V) (u : V) : ReachesIn D W u u :=
  Relation.ReflTransGen.refl

theorem reachesIn_single {D : Digraph V} {W : Finset V} {u v : V}
    (hu : u ∈ W) (hv : v ∈ W) (hadj : D.Adj u v) : ReachesIn D W u v :=
  Relation.ReflTransGen.single ⟨hu, hv, hadj⟩

theorem reachesIn_trans {D : Digraph V} {W : Finset V} {u v w : V}
    (h₁ : ReachesIn D W u v) (h₂ : ReachesIn D W v w) : ReachesIn D W u w :=
  Relation.ReflTransGen.trans h₁ h₂

theorem reachesIn_mono {D : Digraph V} {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) {u v : V}
    (h : ReachesIn D W₁ u v) : ReachesIn D W₂ u v :=
  Relation.ReflTransGen.mono (fun _ _ hadj ↦ inducedAdj_mono hW hadj) _ _ h

theorem reachesIn_mem_right {D : Digraph V} {W : Finset V} {u v : V}
    (hu : u ∈ W) (h : ReachesIn D W u v) : v ∈ W := by
  induction h with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.1

theorem reachesIn_mem_left {D : Digraph V} {W : Finset V} {u v : V}
    (hv : v ∈ W) (h : ReachesIn D W u v) : u ∈ W := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hstep _ _ => exact hstep.1

theorem reachesIn_eq_of_isSinkIn {D : Digraph V} {W : Finset V} {s v : V}
    (hs : IsSinkIn D W s) (h : ReachesIn D W s v) : v = s := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact (hs.no_out _ hstep.2.1 hstep.2.2).elim

theorem exists_step_of_reachesIn_ne {D : Digraph V} {W : Finset V} {u v : V}
    (h : ReachesIn D W u v) (hne : u ≠ v) :
    ∃ w ∈ W, D.Adj u w ∧ ReachesIn D W w v := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | head hstep hrest => exact ⟨_, hstep.2.1, hstep.2.2, hrest⟩

theorem exists_prev_of_reachesIn_ne {D : Digraph V} {W : Finset V} {u v : V}
    (h : ReachesIn D W u v) (hne : u ≠ v) :
    ∃ w ∈ W, ReachesIn D W u w ∧ D.Adj w v := by
  cases h with
  | refl => exact (hne rfl).elim
  | tail hrest hstep => exact ⟨_, hstep.1, hrest, hstep.2.2⟩

theorem not_isSinkIn_iff {D : Digraph V} {W : Finset V} {v : V} (hv : v ∈ W) :
    ¬ IsSinkIn D W v ↔ ∃ w ∈ W, D.Adj v w := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    exact h ⟨hv, hno⟩
  · rintro ⟨w, hw, hadj⟩ hs
    exact hs.no_out w hw hadj

theorem stronglyConnectedIn_refl (D : Digraph V) (W : Finset V) (u : V) :
    StronglyConnectedIn D W u u :=
  ⟨reachesIn_refl D W u, reachesIn_refl D W u⟩

theorem stronglyConnectedIn_symm {D : Digraph V} {W : Finset V} {u v : V}
    (h : StronglyConnectedIn D W u v) : StronglyConnectedIn D W v u :=
  ⟨h.bwd, h.fwd⟩

theorem stronglyConnectedIn_trans {D : Digraph V} {W : Finset V} {u v w : V}
    (h₁ : StronglyConnectedIn D W u v) (h₂ : StronglyConnectedIn D W v w) :
    StronglyConnectedIn D W u w :=
  ⟨reachesIn_trans h₁.fwd h₂.fwd, reachesIn_trans h₂.bwd h₁.bwd⟩

theorem mem_sinksIn_iff {D : Digraph V} [DecidableRel D.Adj] {W : Finset V} {v : V} :
    v ∈ sinksIn D W ↔ IsSinkIn D W v := by
  simp only [sinksIn, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.mem, h.no_out⟩⟩

theorem isKnotFreeIn_empty (D : Digraph V) : IsKnotFreeIn D ∅ := by
  intro K hK
  have h0 : K = ∅ := Finset.subset_empty.mp hK.subset
  have h2 := hK.two_le_card
  rw [h0, Finset.card_empty] at h2
  omega

/-! ### Knot-free vertex deletion sets, potentials, and feasible solutions -/

/-- `S` is a knot-free vertex deletion set of `D[W]` (`S ⊆ W` and `D[W \ S]` is knot-free). -/
structure IsKFVDIn [DecidableEq V] (D : Digraph V) (W S : Finset V) : Prop where
  /-- `S` is a subset of `W`. -/
  subset : S ⊆ W
  /-- Removing `S` leaves a knot-free induced sub-digraph `D[W \ S]`. -/
  knotFree : IsKnotFreeIn D (W \ S)

/-- `S` is a knot-free vertex deletion set of a finite digraph `D`. -/
@[expose] def IsKFVD [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) : Prop :=
  IsKnotFreeIn D (Finset.univ \ S)

/-- `S` is an inclusion-wise minimal knot-free vertex deletion set of `D[W]`. -/
structure IsMinimalKFVDIn [DecidableEq V] (D : Digraph V) (W S : Finset V) : Prop where
  /-- `S` is a KFVD of `D[W]`. -/
  kfvd : IsKFVDIn D W S
  /-- No proper subset of `S` is a KFVD of `D[W]`. -/
  minimal : ∀ S' : Finset V, S' ⊂ S → ¬ IsKFVDIn D W S'

/-- `S` is an inclusion-wise minimal knot-free vertex deletion set of `D`. -/
structure IsMinimalKFVD [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) : Prop where
  /-- `S` is a KFVD of `D`. -/
  kfvd : IsKFVD D S
  /-- No proper subset of `S` is a KFVD of `D`. -/
  minimal : ∀ S' : Finset V, S' ⊂ S → ¬ IsKFVD D S'

/-- `S` is an optimal (minimum-cardinality) knot-free vertex deletion set of `D[W]`. -/
structure IsOptimalKFVDIn [DecidableEq V] (D : Digraph V) (W S : Finset V) : Prop where
  /-- `S` is a KFVD of `D[W]`. -/
  kfvd : IsKFVDIn D W S
  /-- Every KFVD of `D[W]` has cardinality at least `S.card`. -/
  optimal : ∀ S' : Finset V, IsKFVDIn D W S' → S.card ≤ S'.card

theorem isKnotFree_iff_isKnotFreeIn [Fintype V] {D : Digraph V} :
    IsKnotFree D ↔ IsKnotFreeIn D Finset.univ := Iff.rfl

theorem isKFVD_iff_isKnotFreeIn [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V} :
    IsKFVD D S ↔ IsKnotFreeIn D (Finset.univ \ S) := Iff.rfl

theorem isKFVD_empty_iff_isKnotFree [Fintype V] [DecidableEq V] {D : Digraph V} :
    IsKFVD D ∅ ↔ IsKnotFree D := by
  simp [IsKFVD, IsKnotFree]

/-- The finset of all inclusion-wise minimal knot-free vertex deletion sets of `D`. -/
noncomputable def minimalKFVDs [Fintype V] [DecidableEq V] (D : Digraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S ↦ IsMinimalKFVD D S

theorem mem_minimalKFVDs_iff [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V} :
    S ∈ minimalKFVDs D ↔ IsMinimalKFVD D S := by
  classical
  simp [minimalKFVDs]

theorem isKFVD_iff_isKFVDIn [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V} :
    IsKFVD D S ↔ IsKFVDIn D Finset.univ S :=
  ⟨fun h ↦ ⟨Finset.subset_univ S, h⟩, fun h ↦ h.knotFree⟩

theorem isMinimalKFVD_iff_isMinimalKFVDIn [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} : IsMinimalKFVD D S ↔ IsMinimalKFVDIn D Finset.univ S := by
  constructor
  · intro h
    exact ⟨isKFVD_iff_isKFVDIn.mp h.kfvd,
      fun S' hss hS' ↦ h.minimal S' hss (isKFVD_iff_isKFVDIn.mpr hS')⟩
  · intro h
    exact ⟨isKFVD_iff_isKFVDIn.mpr h.kfvd,
      fun S' hss hS' ↦ h.minimal S' hss (isKFVD_iff_isKFVDIn.mp hS')⟩

theorem isKFVDIn_self [DecidableEq V] (D : Digraph V) (W : Finset V) : IsKFVDIn D W W :=
  ⟨Finset.Subset.refl W, by simpa using isKnotFreeIn_empty D⟩

theorem isMinimalKFVDIn_of_isOptimalKFVDIn [DecidableEq V] {D : Digraph V} {W S : Finset V}
    (hopt : IsOptimalKFVDIn D W S) : IsMinimalKFVDIn D W S := by
  refine ⟨hopt.kfvd, fun S' hss hkfvd ↦ ?_⟩
  have hlt : S'.card < S.card := Finset.card_lt_card hss
  have hle : S.card ≤ S'.card := hopt.optimal S' hkfvd
  omega

/-- Minimum size of a knot-free vertex deletion set of `D` (`KFVD(D)`). -/
noncomputable def kfvdNum [Fintype V] [DecidableEq V] (D : Digraph V) : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card V, Finset.univ, by
    simpa [IsKFVD] using isKnotFreeIn_empty D, Finset.card_univ⟩ :
      ∃ k, ∃ S : Finset V, IsKFVD D S ∧ S.card = k)

theorem exists_isKFVD_card_eq_kfvdNum [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∃ S : Finset V, IsKFVD D S ∧ S.card = kfvdNum D := by
  classical
  exact Nat.find_spec (⟨Fintype.card V, Finset.univ, by
    simpa [IsKFVD] using isKnotFreeIn_empty D, Finset.card_univ⟩ :
      ∃ k, ∃ S : Finset V, IsKFVD D S ∧ S.card = k)

theorem kfvdNum_le_card [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hS : IsKFVD D S) : kfvdNum D ≤ S.card := by
  classical
  exact Nat.find_min' _ ⟨S, hS, rfl⟩

/-- `Definition 1` (Potential function): `φ(v) = 1` if `v ∈ U` (undecided) and `φ(v) = 1/4`
if `v ∉ U` (semi-decided). -/
def phiVal [DecidableEq V] (U : Finset V) (v : V) : ℚ :=
  if v ∈ U then 1 else 1 / 4

/-- Sum of potential values over a vertex set `W`: `φ(W) = ∑_{x ∈ W} φ(x)`. -/
def phiSet [DecidableEq V] (W U : Finset V) : ℚ :=
  ∑ x ∈ W, phiVal U x

/-- Integer-scaled potential `4 * φ(v) ∈ {1, 4}` (`4` for undecided, `1` for semi-decided). -/
def phi4Val [DecidableEq V] (U : Finset V) (v : V) : ℕ :=
  if v ∈ U then 4 else 1

/-- Integer-scaled total potential `4 * φ(W) = ∑_{x ∈ W} 4 * φ(x)`. -/
def phi4 [DecidableEq V] (W U : Finset V) : ℕ :=
  ∑ x ∈ W, phi4Val U x

theorem phi4_eq_sum [DecidableEq V] (W U : Finset V) :
    phi4 W U = ∑ x ∈ W, phi4Val U x := by rfl

theorem phi4Val_of_mem [DecidableEq V] {U : Finset V} {v : V} (hv : v ∈ U) :
    phi4Val U v = 4 := by
  simp [phi4Val, hv]

theorem phi4Val_of_not_mem [DecidableEq V] {U : Finset V} {v : V} (hv : v ∉ U) :
    phi4Val U v = 1 := by
  simp [phi4Val, hv]

theorem phi4Val_ge_one [DecidableEq V] (U : Finset V) (v : V) : 1 ≤ phi4Val U v := by
  by_cases hv : v ∈ U <;> simp [phi4Val, hv]

theorem phiSet_eq_phi4_div_four [DecidableEq V] (W U : Finset V) :
    phiSet W U = (phi4 W U : ℚ) / 4 := by
  unfold phiSet phi4
  rw [Nat.cast_sum, eq_div_iff (by norm_num : (4 : ℚ) ≠ 0), Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ U <;> simp [phiVal, phi4Val, hx]

theorem phi4_eq_three_mul_card_add [DecidableEq V] {W U : Finset V} (hU : U ⊆ W) :
    phi4 W U = 3 * U.card + W.card := by
  have hsplit : W = U ∪ (W \ U) := (Finset.union_sdiff_of_subset hU).symm
  have hdisj : Disjoint U (W \ U) := Finset.disjoint_sdiff
  unfold phi4
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ x ∈ U, phi4Val U x = 4 * U.card := by
    calc ∑ x ∈ U, phi4Val U x = ∑ _x ∈ U, 4 :=
          Finset.sum_congr rfl fun x hx ↦ by simp [phi4Val, hx]
      _ = 4 * U.card := by simp [mul_comm]
  have h2 : ∑ x ∈ W \ U, phi4Val U x = (W \ U).card := by
    calc ∑ x ∈ W \ U, phi4Val U x = ∑ _x ∈ W \ U, 1 :=
          Finset.sum_congr rfl fun x hx ↦ by simp [phi4Val, (Finset.mem_sdiff.mp hx).2]
      _ = (W \ U).card := by simp
  rw [h1, h2, Finset.card_sdiff_of_subset hU]
  have hle : U.card ≤ W.card := Finset.card_le_card hU
  omega

theorem phi4_congr_inter [DecidableEq V] (W U : Finset V) :
    phi4 W U = phi4 W (U ∩ W) := by
  unfold phi4
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  by_cases hvU : v ∈ U <;> simp [phi4Val, hv, hvU]

theorem phi4_mono [DecidableEq V] {W₁ W₂ U₁ U₂ : Finset V} (hW : W₁ ⊆ W₂) (hU : U₁ ⊆ U₂) :
    phi4 W₁ U₁ ≤ phi4 W₂ U₂ := by
  unfold phi4
  calc ∑ x ∈ W₁, phi4Val U₁ x
      ≤ ∑ x ∈ W₁, phi4Val U₂ x := Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : x ∈ U₁
        · simp [phi4Val, hx, hU hx]
        · by_cases hx2 : x ∈ U₂ <;> simp [phi4Val, hx, hx2]
    _ ≤ ∑ x ∈ W₂, phi4Val U₂ x := Finset.sum_le_sum_of_subset hW

/-- `Definition 2` (Feasible solution): `S ⊆ W` is feasible for `(D[W], U)` if `D[W \ S]` is
knot-free and every sink `s` of `D[W \ S]` is undecided (`s ∈ U`, i.e., `φ(s) = 1`). -/
structure IsFeasible [DecidableEq V] (D : Digraph V) (W U S : Finset V) : Prop where
  /-- `S` is a plain KFVD of `D[W]`. -/
  kfvd : IsKFVDIn D W S
  /-- Every sink of `D[W \ S]` is undecided (`∈ U`). -/
  sinks_mem : ∀ s : V, IsSinkIn D (W \ S) s → s ∈ U

/-- `S` is an inclusion-wise minimal feasible solution for `(D[W], U)`. -/
structure IsMinimalFeasible [DecidableEq V] (D : Digraph V) (W U S : Finset V) : Prop where
  /-- `S` is feasible for `(D[W], U)`. -/
  feasible : IsFeasible D W U S
  /-- No proper subset of `S` is feasible for `(D[W], U)`. -/
  minimal : ∀ S' : Finset V, S' ⊂ S → ¬ IsFeasible D W U S'

/-- `S` is an optimal (minimum-size) feasible solution for `(D[W], U)`. -/
structure IsOptimalFeasible [DecidableEq V] (D : Digraph V) (W U S : Finset V) : Prop where
  /-- `S` is feasible for `(D[W], U)`. -/
  feasible : IsFeasible D W U S
  /-- Every feasible solution has cardinality at least `S.card`. -/
  optimal : ∀ S' : Finset V, IsFeasible D W U S' → S.card ≤ S'.card

/-- A minimal plain KFVD of `D[W]` whose sinks in `D[W \ S]` all belong to `U`.
This is the exact family preserved along branches of Algorithm `KFVD`. -/
structure IsPlainMinimalWithSinksIn [DecidableEq V] (D : Digraph V) (W U S : Finset V) : Prop where
  /-- `S` is an inclusion-wise minimal plain KFVD of `D[W]`. -/
  minimalKFVD : IsMinimalKFVDIn D W S
  /-- Every sink of `D[W \ S]` belongs to `U`. -/
  sinks_mem : ∀ s : V, IsSinkIn D (W \ S) s → s ∈ U

theorem isFeasible_self [DecidableEq V] (D : Digraph V) (W U : Finset V) :
    IsFeasible D W U W := by
  refine ⟨isKFVDIn_self D W, fun s hs ↦ ?_⟩
  have hmem := hs.mem
  simp at hmem

theorem isFeasible_mono_undecided [DecidableEq V] {D : Digraph V} {W U₁ U₂ S : Finset V}
    (hU : U₁ ⊆ U₂) (h : IsFeasible D W U₁ S) : IsFeasible D W U₂ S :=
  ⟨h.kfvd, fun s hs ↦ hU (h.sinks_mem s hs)⟩

theorem isMinimalFeasible_of_isOptimalFeasible [DecidableEq V] {D : Digraph V}
    {W U S : Finset V} (hopt : IsOptimalFeasible D W U S) : IsMinimalFeasible D W U S := by
  refine ⟨hopt.feasible, fun S' hss hfeas ↦ ?_⟩
  have hlt : S'.card < S.card := Finset.card_lt_card hss
  have hle : S.card ≤ S'.card := hopt.optimal S' hfeas
  omega

theorem isFeasible_of_isPlainMinimalWithSinksIn [DecidableEq V] {D : Digraph V}
    {W U S : Finset V} (h : IsPlainMinimalWithSinksIn D W U S) : IsFeasible D W U S :=
  ⟨h.minimalKFVD.kfvd, h.sinks_mem⟩

theorem isMinimalFeasible_of_isPlainMinimalWithSinksIn [DecidableEq V] {D : Digraph V}
    {W U S : Finset V} (h : IsPlainMinimalWithSinksIn D W U S) : IsMinimalFeasible D W U S :=
  ⟨isFeasible_of_isPlainMinimalWithSinksIn h,
    fun S' hss hfeas ↦ h.minimalKFVD.minimal S' hss hfeas.kfvd⟩

/-- Optimal feasible solution size `KFVD(D[W], φ)` (`Definition 2`). -/
noncomputable def kfvdOpt [DecidableEq V] (D : Digraph V) (W U : Finset V) : ℕ := by
  classical
  exact Nat.find (⟨W.card, W, isFeasible_self D W U, rfl⟩ :
    ∃ k, ∃ S : Finset V, IsFeasible D W U S ∧ S.card = k)

theorem exists_isOptimalFeasible [DecidableEq V] (D : Digraph V) (W U : Finset V) :
    ∃ S : Finset V, IsOptimalFeasible D W U S ∧ S.card = kfvdOpt D W U := by
  classical
  have hspec := Nat.find_spec (⟨W.card, W, isFeasible_self D W U, rfl⟩ :
    ∃ k, ∃ S : Finset V, IsFeasible D W U S ∧ S.card = k)
  obtain ⟨S, hS, hcard⟩ := hspec
  refine ⟨S, ⟨hS, fun S' hS' ↦ ?_⟩, hcard⟩
  rw [hcard]
  exact Nat.find_min' _ ⟨S', hS', rfl⟩

theorem kfvdOpt_le_card [DecidableEq V] {D : Digraph V} {W U S : Finset V}
    (hS : IsFeasible D W U S) : kfvdOpt D W U ≤ S.card := by
  classical
  exact Nat.find_min' _ ⟨S, hS, rfl⟩

theorem kfvdOpt_eq_card_of_isOptimalFeasible [DecidableEq V] {D : Digraph V} {W U S : Finset V}
    (hopt : IsOptimalFeasible D W U S) : kfvdOpt D W U = S.card := by
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_isOptimalFeasible D W U
  exact le_antisymm (kfvdOpt_le_card hopt.feasible) (hcard₀ ▸ hopt.optimal S₀ hS₀.feasible)

theorem kfvdOpt_univ_eq_kfvdNum [Fintype V] [DecidableEq V] (D : Digraph V) :
    kfvdOpt D Finset.univ Finset.univ = kfvdNum D := by
  obtain ⟨S₁, hS₁, hcard₁⟩ := exists_isOptimalFeasible D Finset.univ Finset.univ
  obtain ⟨S₂, hS₂, hcard₂⟩ := exists_isKFVD_card_eq_kfvdNum D
  apply le_antisymm
  · rw [← hcard₂]
    exact kfvdOpt_le_card ⟨isKFVD_iff_isKFVDIn.mp hS₂, fun _ _ ↦ Finset.mem_univ _⟩
  · rw [← hcard₁]
    exact kfvdNum_le_card (isKFVD_iff_isKFVDIn.mpr hS₁.feasible.kfvd)

theorem exists_isMinimalKFVDIn_subset [DecidableEq V] {D : Digraph V} {W S : Finset V}
    (hS : IsKFVDIn D W S) : ∃ M : Finset V, M ⊆ S ∧ IsMinimalKFVDIn D W M := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hmin : ∀ S' : Finset V, S' ⊂ S → ¬ IsKFVDIn D W S'
    · exact ⟨S, Finset.Subset.refl S, hS, hmin⟩
    · push Not at hmin
      obtain ⟨S', hss, hS'⟩ := hmin
      have hlt : S'.card < n := hn ▸ Finset.card_lt_card hss
      obtain ⟨M, hMS', hM⟩ := ih S'.card hlt hS' rfl
      exact ⟨M, hMS'.trans hss.subset, hM⟩

/-! ### Directed neighborhoods, reachability sets, drop function, and `update` -/

/-- Out-neighborhood `N⁺(v)` of `v` inside `D[W]`. -/
def outNbrs (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) (v : V) : Finset V :=
  W.filter fun w ↦ D.Adj v w

/-- In-neighborhood `N⁻(v)` of `v` inside `D[W]`. -/
def inNbrs (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) (v : V) : Finset V :=
  W.filter fun u ↦ D.Adj u v

/-- Open neighborhood `N(v) = N⁺(v) ∪ N⁻(v)` of `v` inside `D[W]`. -/
def nbrs [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) (v : V) : Finset V :=
  outNbrs D W v ∪ inNbrs D W v

/-- Closed neighborhood `N[v] = {v} ∪ N(v)` of `v` inside `D[W]`. -/
def closedNbrs [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) (v : V) :
    Finset V :=
  insert v (nbrs D W v)

/-- Union of out-neighborhoods `N⁺(Z) = ⋃_{z ∈ Z} N⁺(z)` inside `D[W]`. -/
def outNbrsSet [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W Z : Finset V) : Finset V :=
  Z.biUnion (outNbrs D W)

/-- One backward BFS relaxation step inside `allowed`: adds every `u ∈ allowed` with an arc to
the current frontier `acc`. -/
def revReachStep [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (allowed acc : Finset V) : Finset V :=
  acc ∪ allowed.filter fun u ↦ ∃ w ∈ acc, D.Adj u w

/-- Computable backward reachability in `D[allowed]` to `v` via `allowed.card` relaxations. -/
def revReachFinset [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (allowed : Finset V) (v : V) : Finset V :=
  if v ∈ allowed then (revReachStep D allowed)^[allowed.card] {v} else ∅

/-- In-reachability set `R⁻(v)`: vertices in `W` that reach `v` in `D[W \ N⁺(v)]`. -/
def inReach [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) (v : V) :
    Finset V :=
  revReachFinset D (W \ outNbrs D W v) v

/-- Combined reachability set `R(v) = N⁺(v) ∪ R⁻(v)` inside `D[W]`. -/
def reachSet [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) (v : V) :
    Finset V :=
  outNbrs D W v ∪ inReach D W v

/-- Out-reachability set `R⁺(v) = {u ∈ U | v ∈ R⁻(u)}` inside `(D[W], U)`. -/
def outReach [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W U : Finset V) (v : V) :
    Finset V :=
  U.filter fun u ↦ v ∈ inReach D W u

/-- Scaled drop function `4 * ψ(x) = φ₄(R(x)) + 3 * |R⁺(x) \ R(x)|`. -/
def drop4 [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W U : Finset V) (x : V) : ℕ :=
  phi4 (reachSet D W x) U + 3 * (outReach D W U x \ reachSet D W x).card

/-- Potential drop function `ψ(x) = φ(R(x)) + 0.75 * |R⁺(x) \ R(x)|` (`Section 2.1`). -/
def dropVal [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W U : Finset V) (x : V) : ℚ :=
  phiSet (reachSet D W x) U + (3 / 4 : ℚ) * ((outReach D W U x \ reachSet D W x).card : ℚ)

/-- Surviving set `𝒮ₓ = {u ∈ N⁺(x) | N⁻(u) ∩ U = {x}}`. -/
def survivingSet [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W U : Finset V) (x : V) :
    Finset V :=
  (outNbrs D W x).filter fun u ↦ inNbrs D W u ∩ U = {x}

/-- Candidate sink set `𝒞ₓ = ⋃_{y ∈ N⁺(x)} R⁺(y)`. -/
def candSinkSet [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W U : Finset V) (x : V) :
    Finset V :=
  (outNbrs D W x).biUnion (outReach D W U)

/-- `Algorithm 1` (`update(D, φ, s, -)`): deletes `R(s)` and marks `R⁺(s)` semi-decided. -/
def updateSink [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W U : Finset V) (s : V) :
    Finset V × Finset V :=
  (W \ reachSet D W s, (U \ reachSet D W s) \ outReach D W U s)

/-- `Algorithm 1` (`update(D, φ, -, NS)`): marks all vertices in `NS` semi-decided. -/
def updateNonSinks [DecidableEq V] (W U NS : Finset V) : Finset V × Finset V :=
  (W, U \ NS)

/-- Full `Algorithm 1` (`update(D, φ, s, NS)`): optionally commits sink `s` and marks `NS` as
non-sinks. -/
def updateInstance [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (W U : Finset V)
    (s : Option V) (NS : Finset V) : Finset V × Finset V :=
  match s with
  | none => (W, U \ NS)
  | some v =>
    let p := updateSink D W U v
    (p.1, p.2 \ NS)

/-! ### Semantic equation lemmas for neighborhoods, reachability sets, and `update` -/

theorem mem_outNbrs_iff {D : Digraph V} [DecidableRel D.Adj] {W : Finset V} {v w : V} :
    w ∈ outNbrs D W v ↔ w ∈ W ∧ D.Adj v w := by
  simp [outNbrs]

theorem mem_inNbrs_iff {D : Digraph V} [DecidableRel D.Adj] {W : Finset V} {v u : V} :
    u ∈ inNbrs D W v ↔ u ∈ W ∧ D.Adj u v := by
  simp [inNbrs]

theorem mem_nbrs_iff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj] {W : Finset V}
    {v u : V} : u ∈ nbrs D W v ↔ u ∈ W ∧ (D.Adj v u ∨ D.Adj u v) := by
  simp only [nbrs, Finset.mem_union, mem_outNbrs_iff, mem_inNbrs_iff]
  tauto

theorem mem_closedNbrs_iff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj] {W : Finset V}
    {v u : V} : u ∈ closedNbrs D W v ↔ u = v ∨ u ∈ nbrs D W v := by
  simp [closedNbrs]

theorem mem_outNbrsSet_iff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W Z : Finset V} {w : V} :
    w ∈ outNbrsSet D W Z ↔ w ∈ W ∧ ∃ z ∈ Z, D.Adj z w := by
  simp only [outNbrsSet, Finset.mem_biUnion, mem_outNbrs_iff]
  tauto

theorem mem_reachSet_iff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W : Finset V} {v u : V} :
    u ∈ reachSet D W v ↔ u ∈ outNbrs D W v ∨ u ∈ inReach D W v := by
  simp [reachSet]

theorem drop4_eq [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U : Finset V) (x : V) :
    drop4 D W U x = phi4 (reachSet D W x) U + 3 * (outReach D W U x \ reachSet D W x).card := by
  rfl

theorem updateSink_fst [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U : Finset V) (s : V) :
    (updateSink D W U s).1 = W \ reachSet D W s := by rfl

theorem updateSink_snd [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U : Finset V) (s : V) :
    (updateSink D W U s).2 = (U \ reachSet D W s) \ outReach D W U s := by rfl

theorem updateInstance_none_fst [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U NS : Finset V) :
    (updateInstance D W U none NS).1 = W := by rfl

theorem updateInstance_none_snd [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U NS : Finset V) :
    (updateInstance D W U none NS).2 = U \ NS := by rfl

theorem updateInstance_some_fst [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U NS : Finset V) (s : V) :
    (updateInstance D W U (some s) NS).1 = (updateSink D W U s).1 := by rfl

theorem updateInstance_some_snd [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U NS : Finset V) (s : V) :
    (updateInstance D W U (some s) NS).2 = (updateSink D W U s).2 \ NS := by rfl

theorem outNbrs_subset (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) (v : V) :
    outNbrs D W v ⊆ W :=
  Finset.filter_subset _ W

theorem inNbrs_subset (D : Digraph V) [DecidableRel D.Adj] (W : Finset V) (v : V) :
    inNbrs D W v ⊆ W :=
  Finset.filter_subset _ W

theorem not_mem_outNbrs_self {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    (W : Finset V) (v : V) : v ∉ outNbrs D W v := by
  simp [outNbrs, irrefl]

theorem not_mem_inNbrs_self {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    (W : Finset V) (v : V) : v ∉ inNbrs D W v := by
  simp [inNbrs, irrefl]

private theorem revReachStep_subset [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {allowed acc : Finset V} (hacc : acc ⊆ allowed) :
    revReachStep D allowed acc ⊆ allowed :=
  Finset.union_subset hacc (Finset.filter_subset _ _)

private theorem subset_revReachStep [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (allowed acc : Finset V) : acc ⊆ revReachStep D allowed acc :=
  Finset.subset_union_left

private theorem revReachStep_iter_subset [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {allowed acc : Finset V} (hacc : acc ⊆ allowed) (k : ℕ) :
    (revReachStep D allowed)^[k] acc ⊆ allowed := by
  induction k with
  | zero => exact hacc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact revReachStep_subset D ih

private theorem revReachStep_iter_mono [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (allowed acc : Finset V) {j k : ℕ} (hjk : j ≤ k) :
    (revReachStep D allowed)^[j] acc ⊆ (revReachStep D allowed)^[k] acc := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (subset_revReachStep D allowed _)

private theorem revReachStep_iter_fixed [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {allowed acc : Finset V} (hacc : acc ⊆ allowed) (hacc_ne : acc.Nonempty) :
    revReachStep D allowed ((revReachStep D allowed)^[allowed.card] acc) =
      (revReachStep D allowed)^[allowed.card] acc := by
  by_contra hne
  have hstrict : ∀ k ≤ allowed.card,
      ((revReachStep D allowed)^[k] acc).card <
        ((revReachStep D allowed)^[k + 1] acc).card := by
    intro k hk
    by_contra hnot
    have hsub := subset_revReachStep D allowed ((revReachStep D allowed)^[k] acc)
    have hle : ((revReachStep D allowed)^[k] acc).card ≤
        ((revReachStep D allowed)^[k + 1] acc).card := by
      rw [Function.iterate_succ_apply']
      exact Finset.card_le_card hsub
    have heq_card : ((revReachStep D allowed)^[k] acc).card =
        ((revReachStep D allowed)^[k + 1] acc).card := by omega
    have hle_step : (revReachStep D allowed ((revReachStep D allowed)^[k] acc)).card ≤
        ((revReachStep D allowed)^[k] acc).card := by
      rw [← Function.iterate_succ_apply' (revReachStep D allowed) k acc, Nat.succ_eq_add_one]
      omega
    have heq : (revReachStep D allowed)^[k] acc =
        revReachStep D allowed ((revReachStep D allowed)^[k] acc) :=
      Finset.eq_of_subset_of_card_le hsub hle_step
    have hfix : ∀ m, (revReachStep D allowed)^[k + m] acc =
        (revReachStep D allowed)^[k] acc := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm, ← heq]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hcard_eq : (revReachStep D allowed)^[allowed.card] acc =
        (revReachStep D allowed)^[k] acc := by rw [hd, hfix d]
    rw [hcard_eq] at hne
    exact hne heq.symm
  have hgrow : ∀ k ≤ allowed.card,
      acc.card + k ≤ ((revReachStep D allowed)^[k] acc).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ allowed.card := by omega
      have h1 := ih hk'
      have h2 := hstrict k hk'
      omega
  have hbig := hgrow allowed.card le_rfl
  have hbound : ((revReachStep D allowed)^[allowed.card] acc).card ≤ allowed.card :=
    Finset.card_le_card (revReachStep_iter_subset D hacc allowed.card)
  have hpos : 0 < acc.card := Finset.card_pos.mpr hacc_ne
  omega

private theorem revReachStep_iter_sound [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {allowed : Finset V} {v : V} (hv : v ∈ allowed) (k : ℕ) :
    ∀ u ∈ (revReachStep D allowed)^[k] {v}, ReachesIn D allowed u v := by
  induction k with
  | zero =>
    intro u hu
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hu
    subst hu
    exact reachesIn_refl D allowed u
  | succ k ih =>
    intro u hu
    rw [Function.iterate_succ_apply', revReachStep, Finset.mem_union] at hu
    rcases hu with hu | hu
    · exact ih u hu
    · rw [Finset.mem_filter] at hu
      obtain ⟨hu_mem, w, hw_acc, hadj⟩ := hu
      have hw_mem : w ∈ allowed :=
        revReachStep_iter_subset D (Finset.singleton_subset_iff.mpr hv) k hw_acc
      exact reachesIn_trans (reachesIn_single hu_mem hw_mem hadj) (ih w hw_acc)

theorem mem_revReachFinset_iff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {allowed : Finset V} {u v : V} :
    u ∈ revReachFinset D allowed v ↔ v ∈ allowed ∧ ReachesIn D allowed u v := by
  unfold revReachFinset
  split_ifs with hv
  · constructor
    · intro hu
      exact ⟨hv, revReachStep_iter_sound D hv allowed.card u hu⟩
    · rintro ⟨_, hreach⟩
      have hfix := revReachStep_iter_fixed D (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
      induction hreach using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact revReachStep_iter_mono D allowed {v} (Nat.zero_le _) (Finset.mem_singleton_self v)
      | head hstep _ ih =>
        rw [← hfix, revReachStep, Finset.mem_union]
        right
        exact Finset.mem_filter.mpr ⟨hstep.1, _, ih, hstep.2.2⟩
  · simp [hv]

theorem mem_inReach_iff [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    {W : Finset V} {u v : V} :
    u ∈ inReach D W v ↔ v ∈ W ∧ ReachesIn D (W \ outNbrs D W v) u v := by
  unfold inReach
  rw [mem_revReachFinset_iff, Finset.mem_sdiff]
  simp [not_mem_outNbrs_self]

theorem self_mem_inReach [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    {W : Finset V} {v : V} (hv : v ∈ W) : v ∈ inReach D W v :=
  mem_inReach_iff.mpr ⟨hv, reachesIn_refl D _ v⟩

theorem inReach_subset [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    (W : Finset V) (v : V) : inReach D W v ⊆ W := by
  intro u hu
  rw [mem_inReach_iff] at hu
  exact (Finset.mem_sdiff.mp (reachesIn_mem_left
    (Finset.mem_sdiff.mpr ⟨hu.1, not_mem_outNbrs_self W v⟩) hu.2)).1

theorem inReach_disjoint_outNbrs [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] (W : Finset V) (v : V) : Disjoint (inReach D W v) (outNbrs D W v) := by
  rw [Finset.disjoint_left]
  intro u hu
  rw [mem_inReach_iff] at hu
  exact (Finset.mem_sdiff.mp (reachesIn_mem_left
    (Finset.mem_sdiff.mpr ⟨hu.1, not_mem_outNbrs_self W v⟩) hu.2)).2

theorem reachSet_subset [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    (W : Finset V) (v : V) : reachSet D W v ⊆ W :=
  Finset.union_subset (outNbrs_subset D W v) (inReach_subset W v)

theorem self_mem_reachSet [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj] [DecidableRel D.Adj]
    {W : Finset V} {v : V} (hv : v ∈ W) : v ∈ reachSet D W v :=
  Finset.mem_union_right _ (self_mem_inReach hv)

theorem outNbrs_subset_reachSet [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W : Finset V) (v : V) : outNbrs D W v ⊆ reachSet D W v :=
  Finset.subset_union_left

theorem inReach_subset_reachSet [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W : Finset V) (v : V) : inReach D W v ⊆ reachSet D W v :=
  Finset.subset_union_right

theorem inNbrs_subset_reachSet [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W : Finset V} {v : V} (hv : v ∈ W) :
    inNbrs D W v ⊆ reachSet D W v := by
  intro u hu
  rw [mem_inNbrs_iff] at hu
  by_cases hout : u ∈ outNbrs D W v
  · exact Finset.mem_union_left _ hout
  · refine Finset.mem_union_right _ (mem_inReach_iff.mpr ⟨hv, ?_⟩)
    exact reachesIn_single (Finset.mem_sdiff.mpr ⟨hu.1, hout⟩)
      (Finset.mem_sdiff.mpr ⟨hv, not_mem_outNbrs_self W v⟩) hu.2

theorem closedNbrs_subset_reachSet [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W : Finset V} {v : V} (hv : v ∈ W) :
    closedNbrs D W v ⊆ reachSet D W v := by
  intro u hu
  simp only [closedNbrs, nbrs, Finset.mem_insert, Finset.mem_union] at hu
  rcases hu with rfl | hu | hu
  · exact self_mem_reachSet hv
  · exact outNbrs_subset_reachSet D W v hu
  · exact inNbrs_subset_reachSet hv hu

theorem mem_outReach_iff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W U : Finset V} {v u : V} :
    u ∈ outReach D W U v ↔ u ∈ U ∧ v ∈ inReach D W u := by
  simp [outReach]

theorem dropVal_eq_drop4_div_four [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U : Finset V) (x : V) :
    dropVal D W U x = (drop4 D W U x : ℚ) / 4 := by
  unfold dropVal drop4
  rw [phiSet_eq_phi4_div_four, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem mem_survivingSet_iff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W U : Finset V} {x u : V} :
    u ∈ survivingSet D W U x ↔ u ∈ outNbrs D W x ∧ inNbrs D W u ∩ U = {x} := by
  simp [survivingSet]

theorem mem_candSinkSet_iff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W U : Finset V} {x s : V} :
    s ∈ candSinkSet D W U x ↔ ∃ y ∈ outNbrs D W x, s ∈ outReach D W U y := by
  simp [candSinkSet]

theorem candSinkSet_subset_U [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U : Finset V) (x : V) : candSinkSet D W U x ⊆ U := by
  intro s hs
  rw [mem_candSinkSet_iff] at hs
  obtain ⟨_, _, hs⟩ := hs
  exact (mem_outReach_iff.mp hs).1

theorem not_mem_candSinkSet_self [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] (W U : Finset V) (x : V) : x ∉ candSinkSet D W U x := by
  intro hx
  rw [mem_candSinkSet_iff] at hx
  obtain ⟨y, hy_out, hx_in⟩ := hx
  rw [mem_outReach_iff] at hx_in
  exact Finset.disjoint_left.mp (inReach_disjoint_outNbrs W x) hx_in.2 hy_out

theorem candSinkSet_subset_inNbrs_union_outReach [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U : Finset V} {x : V} (hx : x ∈ W) :
    candSinkSet D W U x ⊆ inNbrs D W x ∪ outReach D W U x := by
  intro s hs
  rw [mem_candSinkSet_iff] at hs
  obtain ⟨y, hy_out, hs_out⟩ := hs
  rw [mem_outReach_iff] at hs_out
  obtain ⟨hsU, hy_in⟩ := hs_out
  rw [mem_inReach_iff] at hy_in
  by_cases hxs : x ∈ outNbrs D W s
  · refine Finset.mem_union_left _ (mem_inNbrs_iff.mpr ?_)
    exact ⟨hy_in.1, (mem_outNbrs_iff.mp hxs).2⟩
  · refine Finset.mem_union_right _
      (mem_outReach_iff.mpr ⟨hsU, mem_inReach_iff.mpr ⟨hy_in.1, ?_⟩⟩)
    have hy_mem : y ∈ W \ outNbrs D W s :=
      reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hy_in.1, not_mem_outNbrs_self W s⟩) hy_in.2
    exact reachesIn_trans
      (reachesIn_single (Finset.mem_sdiff.mpr ⟨hx, hxs⟩) hy_mem (mem_outNbrs_iff.mp hy_out).2)
      hy_in.2

theorem updateSink_snd_subset_fst [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {W U : Finset V} (hU : U ⊆ W) (s : V) :
    (updateSink D W U s).2 ⊆ (updateSink D W U s).1 := by
  intro v hv
  simp only [updateSink, Finset.mem_sdiff] at hv ⊢
  exact ⟨hU hv.1.1, hv.1.2⟩

theorem updateInstance_snd_subset_fst [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {W U : Finset V} (hU : U ⊆ W) (s : Option V) (NS : Finset V) :
    (updateInstance D W U s NS).2 ⊆ (updateInstance D W U s NS).1 := by
  cases s with
  | none =>
    intro v hv
    exact hU (Finset.mem_sdiff.mp hv).1
  | some v =>
    intro w hw
    exact updateSink_snd_subset_fst D hU v (Finset.mem_sdiff.mp hw).1

end Papers.arxiv_2303_10866
