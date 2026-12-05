module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt DeVos, "Longer cycles in vertex
   transitive graphs", arXiv:2302.04255, https://arxiv.org/abs/2302.04255. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Transitive Group Action Double-Counting Lemma and Longest-Cycle Hitting Sets

This module formalizes **Lemma 2** (`\label{thelemma}`, `main.tex:84-91`) of Matt DeVos,
*Longer cycles in vertex transitive graphs* (`arXiv:2302.04255`), together with its
double-counting proof via the Orbit-Stabilizer Theorem and its immediate application to hitting
sets for longest cycles in connected vertex-transitive graphs (`main.tex:93`).

## Main declarations

- `Papers.arxiv_2302_04255.doubleCountFinset`: the double-counting incidence set
  $S = \{ (g, y) \in G \times V \mid y \in B \cap g \cdot C \}$ (`main.tex:90`).
- `Papers.arxiv_2302_04255.card_doubleCountFinset_eq`: for any element $y_0 \in V$ under a
  transitive action of a finite group $G$ on $V$,
  $|S| = |B| \cdot |C| \cdot |G_{y_0}|$ (`main.tex:90`).
- `Papers.arxiv_2302_04255.mul_le_card_doubleCountFinset`: if $|B \cap g \cdot C| \ge k$ for all
  $g \in G$, then $|S| \ge k \cdot |G|$ (`main.tex:90`).
- `Papers.arxiv_2302_04255.card_mul_card_ge_of_forall_inter_smul_ge`: **Lemma 2**
  (`\label{thelemma}`, `main.tex:84-87`) for `Finset V` under a transitive group action:
  if $|B \cap g \cdot C| \ge k$ for all $g \in G$, then $|B| \cdot |C| \ge k \cdot |V|$.
- `Papers.arxiv_2302_04255.ncard_mul_ncard_ge_of_forall_inter_smul_ge`: **Lemma 2** for `Set V`
  stated with `Set.ncard` and `Nat.card V`.
- `Papers.arxiv_2302_04255.IsLongestCycleSet`: predicate on `C : Finset V` stating that `C` is
  the vertex set of a longest cycle (of length `X.circumference`) in a simple graph `X`.
- `Papers.arxiv_2302_04255.IsLongestCycleHittingSet`: predicate on `B : Finset V` stating that
  $|B \cap C| \ge k$ for every longest-cycle vertex set $C$ of $X$ (`main.tex:93`).
- `Papers.arxiv_2302_04255.mul_natCard_le_card_mul_circumference_of_isLongestCycleHittingSet`:
  the hitting-set circumference lower bound $|B| \cdot c(X) \ge k \cdot |V|$ (and over $\mathbb{R}$,
  $\frac{k |V|}{|B|} \le c(X)$) for vertex-transitive graphs (`main.tex:93`).
-/

public section

namespace Papers.arxiv_2302_04255

open scoped Pointwise
open SimpleGraph Finset

variable {G V : Type*}

section TransitiveDoubleCounting

variable [Group G] [MulAction G V]

/-- For a transitive group action of `G` on `V`, the orbit of any point `y₀ : V` is `Set.univ`. -/
theorem orbit_eq_univ_of_isPretransitive [MulAction.IsPretransitive G V] (y₀ : V) :
    MulAction.orbit G y₀ = Set.univ := by
  ext x
  simp only [MulAction.mem_orbit_iff, Set.mem_univ, iff_true]
  exact MulAction.exists_smul_eq G y₀ x

/-- **Orbit-Stabilizer Theorem for transitive group actions** (`main.tex:90-91`):
if a finite group $G$ acts transitively on $V$, then $|G| = |V| \cdot |G_{y_0}|$ for every
$y_0 \in V$. -/
theorem card_group_eq_card_mul_card_stabilizer [Fintype G] [Fintype V] [DecidableEq V]
    [MulAction.IsPretransitive G V] (y₀ : V) :
    Fintype.card G = Fintype.card V * Fintype.card (MulAction.stabilizer G y₀) := by
  classical
  have horb : Fintype.card (MulAction.orbit G y₀) = Fintype.card V := by
    rw [Fintype.card_of_subtype Finset.univ
      (fun x ↦ by simp [orbit_eq_univ_of_isPretransitive y₀]), Finset.card_univ]
  rw [← horb, MulAction.card_orbit_mul_card_stabilizer_eq_card_group G y₀]

/-- For any two elements $x, y \in V$ under a transitive action of a finite group $G$ on $V$, the
number of group elements $g \in G$ satisfying $g \cdot x = y$ equals the stabilizer cardinality
$|G_y|$ (`main.tex:90`). -/
theorem card_filter_smul_eq_card_stabilizer [Fintype G] [DecidableEq V]
    [MulAction.IsPretransitive G V] (x y : V) :
    #{g : G | g • x = y} = Fintype.card (MulAction.stabilizer G y) := by
  classical
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x y
  rw [Fintype.card_subtype]
  refine Finset.card_bij
    (fun (g : G) (_ : g ∈ Finset.filter (fun g : G ↦ g • x = y) Finset.univ) ↦ g * g₀⁻¹)
    ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff] at hg ⊢
    rw [mul_smul, ← hg₀, inv_smul_smul, hg, hg₀]
  · intro g₁ _ g₂ _ h
    exact mul_right_cancel h
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff] at hh ⊢
    refine ⟨h * g₀, ?_, by group⟩
    rw [mul_smul, hg₀, hh]

/-- All point stabilizers in a transitive finite group action have the same cardinality. -/
theorem card_stabilizer_eq_card_stabilizer [Fintype G] [DecidableEq V]
    [MulAction.IsPretransitive G V] (y y₀ : V) :
    Fintype.card (MulAction.stabilizer G y) = Fintype.card (MulAction.stabilizer G y₀) := by
  classical
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y₀ y
  exact Fintype.card_congr
    (MulAction.stabilizerEquivStabilizer (rfl : g • y₀ = g • y₀)).toEquiv.symm

/-- The double-counting incidence set $S = \{ (g, y) \in G \times V \mid y \in B \cap g \cdot C \}$
from the proof of Lemma 2 (`main.tex:90`). -/
def doubleCountFinset [Fintype G] [DecidableEq V]
    (B C : Finset V) : Finset (G × V) :=
  (Finset.univ ×ˢ B).filter fun p ↦ p.2 ∈ p.1 • C

/-- Definitional expansion of `doubleCountFinset`. -/
theorem doubleCountFinset_def [Fintype G] [DecidableEq V]
    (B C : Finset V) :
    doubleCountFinset (G := G) B C =
      (Finset.univ ×ˢ B).filter fun p ↦ p.2 ∈ p.1 • C := by
  rfl

@[simp]
theorem mem_doubleCountFinset [Fintype G] [DecidableEq V]
    {B C : Finset V} {p : G × V} :
    p ∈ doubleCountFinset (G := G) B C ↔ p.2 ∈ B ∧ p.2 ∈ p.1 • C := by
  simp [doubleCountFinset_def]

/-- For fixed $y \in V$ and $C \subseteq V$, the fiber
$\{ g \in G \mid y \in g \cdot C \}$ has cardinality $|C| \cdot |G_y|$ (`main.tex:90`). -/
theorem card_filter_mem_smul_eq [Fintype G] [DecidableEq V]
    [MulAction.IsPretransitive G V] (C : Finset V) (y : V) :
    #{g : G | y ∈ g • C} = #C * Fintype.card (MulAction.stabilizer G y) := by
  classical
  have hbij : #{g : G | y ∈ g • C} = ∑ x ∈ C, #{g : G | g • x = y} := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_smul_finset]
    · intro x₁ _ x₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro g hg₁ hg₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
      exact hne (MulAction.injective g (hg₁.trans hg₂.symm))
  rw [hbij]
  simp [card_filter_smul_eq_card_stabilizer]

/-- **First double-counting identity** (`main.tex:90`):
$|S| = |B| \cdot |C| \cdot |G_{y_0}|$ for any basepoint $y_0 \in V$. -/
theorem card_doubleCountFinset_eq [Fintype G] [DecidableEq V]
    [MulAction.IsPretransitive G V] (B C : Finset V) (y₀ : V) :
    #(doubleCountFinset (G := G) B C) =
      #B * #C * Fintype.card (MulAction.stabilizer G y₀) := by
  classical
  have hfib : #(doubleCountFinset (G := G) B C) =
      ∑ y ∈ B, #{g : G | y ∈ g • C} := by
    rw [doubleCountFinset_def, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hfib]
  have hterm : ∀ y ∈ B, #{g : G | y ∈ g • C} =
      #C * Fintype.card (MulAction.stabilizer G y₀) := by
    intro y _
    rw [card_filter_mem_smul_eq C y, card_stabilizer_eq_card_stabilizer y y₀]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_assoc]

/-- **Second double-counting inequality** (`main.tex:90`):
if $|B \cap g \cdot C| \ge k$ for all $g \in G$, then $|S| \ge k \cdot |G|$. -/
theorem mul_le_card_doubleCountFinset [Fintype G] [DecidableEq V]
    {B C : Finset V} {k : ℕ} (h : ∀ g : G, k ≤ #(B ∩ g • C)) :
    k * Fintype.card G ≤ #(doubleCountFinset (G := G) B C) := by
  classical
  have hfib : #(doubleCountFinset (G := G) B C) =
      ∑ g : G, #(B ∩ g • C) := by
    rw [doubleCountFinset_def, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.card_eq_sum_ones, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  rw [hfib, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun g _ ↦ h g

/-- **Lemma 2** (`\label{thelemma}`, `main.tex:84-87`, `Finset` version):
Let $G$ be a finite group acting transitively on $V$, let $B, C \subseteq V$, and let $k \ge 0$.
If $|B \cap g \cdot C| \ge k$ holds for every $g \in G$, then $|B| \cdot |C| \ge k \cdot |V|$. -/
theorem card_mul_card_ge_of_forall_inter_smul_ge [Finite G] [Fintype V] [DecidableEq V]
    [MulAction.IsPretransitive G V] {B C : Finset V} {k : ℕ}
    (h : ∀ g : G, k ≤ #(B ∩ g • C)) :
    k * Fintype.card V ≤ #B * #C := by
  cases nonempty_fintype G
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero]
  · obtain ⟨y₀⟩ := hV
    have h1 := mul_le_card_doubleCountFinset h
    rw [card_doubleCountFinset_eq B C y₀,
      card_group_eq_card_mul_card_stabilizer (G := G) y₀, ← mul_assoc] at h1
    have hpos : 0 < Fintype.card (MulAction.stabilizer G y₀) := Fintype.card_pos
    exact Nat.le_of_mul_le_mul_right h1 hpos

/-- **Lemma 2** (`\label{thelemma}`, `main.tex:84-87`, right-action / inverse-translate form):
under the right-action convention $v^g = g^{-1} \cdot v$ (or any reindexing by group inversion),
if $|B \cap g^{-1} \cdot C| \ge k$ holds for every $g \in G$, then
$|B| \cdot |C| \ge k \cdot |V|$. -/
theorem card_mul_card_ge_of_forall_inter_inv_smul_ge [Finite G] [Fintype V] [DecidableEq V]
    [MulAction.IsPretransitive G V] {B C : Finset V} {k : ℕ}
    (h : ∀ g : G, k ≤ #(B ∩ g⁻¹ • C)) :
    k * Fintype.card V ≤ #B * #C :=
  card_mul_card_ge_of_forall_inter_smul_ge fun g ↦ by simpa using h g⁻¹

/-- **Lemma 2** (`\label{thelemma}`, `main.tex:84-87`, `Set` and `Nat.card` form):
Let $G$ be a finite group acting transitively on a finite type $V$, let $B, C \subseteq V$, and
let $k \in \mathbb{N}$. If $(B \cap g \cdot C).\mathrm{ncard} \ge k$ for every $g \in G$, then
$B.\mathrm{ncard} \cdot C.\mathrm{ncard} \ge k \cdot \mathrm{Nat.card}\, V$. -/
theorem ncard_mul_ncard_ge_of_forall_inter_smul_ge [Finite G] [Finite V]
    [MulAction.IsPretransitive G V] {B C : Set V} {k : ℕ}
    (h : ∀ g : G, k ≤ (B ∩ g • C).ncard) :
    k * Nat.card V ≤ B.ncard * C.ncard := by
  cases nonempty_fintype V
  classical
  have hfin : ∀ g : G, k ≤ #(B.toFinset ∩ g • C.toFinset) := by
    intro g
    have h1 := h g
    rw [← Set.ncard_coe_finset, Finset.coe_inter, Finset.coe_smul_finset,
      Set.coe_toFinset, Set.coe_toFinset]
    exact h1
  have h2 := card_mul_card_ge_of_forall_inter_smul_ge hfin
  simpa [Nat.card_eq_fintype_card, ← Set.ncard_coe_finset] using h2

end TransitiveDoubleCounting

section GraphAutomorphismAndLongestCycles

variable {X : SimpleGraph V}

/-- Scoped group structure on graph automorphisms `X ≃g X` via `Equiv.Perm` composition. -/
local instance instGroupSimpleGraphAut (X : SimpleGraph V) : Group (X ≃g X) where
  mul φ ψ := ψ.trans φ
  one := SimpleGraph.Iso.refl
  inv φ := φ.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel φ := by
    ext x
    exact φ.symm_apply_apply x

/-- Scoped multiplicative action of the automorphism group `X ≃g X` on the vertex type `V`. -/
local instance instMulActionSimpleGraphAut (X : SimpleGraph V) : MulAction (X ≃g X) V where
  smul φ v := φ v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[local simp]
theorem aut_smul_vertex_apply (φ : X ≃g X) (v : V) : φ • v = φ v := rfl

@[local simp]
theorem aut_smul_finset [DecidableEq V] (φ : X ≃g X) (S : Finset V) :
    φ • S = S.map φ.toEquiv.toEmbedding := by
  ext v
  simp only [Finset.mem_smul_finset, aut_smul_vertex_apply, Finset.mem_map,
    Equiv.toEmbedding_apply]
  rfl

/-- If `V` is finite, then the automorphism group `X ≃g X` is also finite. -/
local instance instFiniteSimpleGraphAut [Finite V] (X : SimpleGraph V) :
    Finite (X ≃g X) :=
  Finite.of_injective (fun φ : X ≃g X ↦ (φ : V → V)) fun φ ψ h ↦ by
    ext x
    exact congr_fun h x

/-- A simple graph `X` is vertex-transitive (`X.IsVertexTransitive`) if and only if its
automorphism group `X ≃g X` acts pretransitively on `V`. -/
theorem isVertexTransitive_iff_isPretransitive_aut :
    X.IsVertexTransitive ↔ MulAction.IsPretransitive (X ≃g X) V := by
  rw [SimpleGraph.isVertexTransitive_iff]
  exact ⟨fun h ↦ ⟨fun u v ↦ h u v⟩, fun h u v ↦ h.exists_smul_eq u v⟩

/-- For a closed walk `p : X.Walk u u` that is a cycle (`p.IsCycle`), its vertex set as a `Finset`
has cardinality equal to its length `p.length`. -/
theorem card_support_toFinset_of_isCycle [DecidableEq V] {u : V} {p : X.Walk u u}
    (hp : p.IsCycle) : #p.support.toFinset = p.length := by
  have h1 : p.support.toFinset = p.support.tail.toFinset := by
    cases p with
    | nil => exact (hp.not_nil Walk.Nil.nil).elim
    | cons _ q =>
      ext x
      simp only [Walk.support_cons, List.tail_cons, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset]
      exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ q.end_mem_support) id, Or.inr⟩
  rw [h1, List.toFinset_card_of_nodup hp.support_nodup, List.length_tail,
    p.length_support, Nat.add_sub_cancel]

/-- A finite vertex set `C : Finset V` is the vertex set of a longest cycle in `X`
(`main.tex:93, 99`) if there exists a cycle `p : X.Walk u u` in `X` of length `X.circumference`
whose vertex set `p.support.toFinset` equals `C`. -/
def IsLongestCycleSet [DecidableEq V] (X : SimpleGraph V) (C : Finset V) : Prop :=
  ∃ (u : V) (p : X.Walk u u), p.IsCycle ∧ p.length = X.circumference ∧ p.support.toFinset = C

/-- Definitional expansion of `IsLongestCycleSet`. -/
theorem isLongestCycleSet_def [DecidableEq V] (X : SimpleGraph V) (C : Finset V) :
    IsLongestCycleSet X C =
      ∃ (u : V) (p : X.Walk u u),
        p.IsCycle ∧ p.length = X.circumference ∧ p.support.toFinset = C := by
  rfl

@[simp]
theorem isLongestCycleSet_iff [DecidableEq V] {C : Finset V} :
    IsLongestCycleSet X C ↔
      ∃ (u : V) (p : X.Walk u u),
        p.IsCycle ∧ p.length = X.circumference ∧ p.support.toFinset = C := Iff.rfl

/-- Every longest-cycle vertex set in `X` has cardinality equal to `X.circumference`. -/
theorem IsLongestCycleSet.card_eq_circumference [DecidableEq V] {C : Finset V}
    (hC : IsLongestCycleSet X C) : #C = X.circumference := by
  obtain ⟨_, p, hp, hlen, rfl⟩ := hC
  rw [card_support_toFinset_of_isCycle hp, hlen]

/-- Every longest-cycle vertex set in `X` has cardinality at least `3`. -/
theorem IsLongestCycleSet.three_le_card [DecidableEq V] {C : Finset V}
    (hC : IsLongestCycleSet X C) : 3 ≤ #C := by
  obtain ⟨_, p, hp, _, rfl⟩ := hC
  rw [card_support_toFinset_of_isCycle hp]
  exact hp.three_le_length

/-- Every finite non-acyclic simple graph possesses at least one longest-cycle vertex set. -/
theorem exists_isLongestCycleSet [Finite V] [DecidableEq V] (h : ¬ X.IsAcyclic) :
    ∃ C : Finset V, IsLongestCycleSet X C := by
  obtain ⟨u, p, hp, hlen⟩ := X.hasCycleOfLength_circumference h
  exact ⟨p.support.toFinset, u, p, hp, hlen, rfl⟩

/-- Graph automorphisms `φ : X ≃g X` preserve longest-cycle vertex sets (`main.tex:93`). -/
theorem IsLongestCycleSet.smul [DecidableEq V] {C : Finset V}
    (hC : IsLongestCycleSet X C) (φ : X ≃g X) :
    IsLongestCycleSet X (φ • C) := by
  obtain ⟨u, p, hp, hlen, rfl⟩ := hC
  refine ⟨φ u, p.map φ.toHom, hp.map φ.injective, by simpa using hlen, ?_⟩
  ext v
  simp only [Walk.support_map, List.mem_toFinset, List.mem_map, Finset.mem_smul_finset,
    aut_smul_vertex_apply]
  rfl

/-- A vertex subset `B : Finset V` is a **$k$-hitting set for longest cycles** of `X`
(`main.tex:93, 100`) if $|B \cap C| \ge k$ for every longest-cycle vertex set `C` of `X`. -/
def IsLongestCycleHittingSet [DecidableEq V] (X : SimpleGraph V) (B : Finset V) (k : ℕ) : Prop :=
  ∀ ⦃C : Finset V⦄, IsLongestCycleSet X C → k ≤ #(B ∩ C)

/-- Definitional expansion of `IsLongestCycleHittingSet`. -/
theorem isLongestCycleHittingSet_def [DecidableEq V] (X : SimpleGraph V) (B : Finset V) (k : ℕ) :
    IsLongestCycleHittingSet X B k =
      ∀ ⦃C : Finset V⦄, IsLongestCycleSet X C → k ≤ #(B ∩ C) := by
  rfl

@[simp]
theorem isLongestCycleHittingSet_iff [DecidableEq V] {B : Finset V} {k : ℕ} :
    IsLongestCycleHittingSet X B k ↔
      ∀ ⦃C : Finset V⦄, IsLongestCycleSet X C → k ≤ #(B ∩ C) := Iff.rfl

/-- **Hitting-set circumference bound in vertex-transitive graphs** (`main.tex:93`):
If $X$ is a finite non-acyclic vertex-transitive graph and $B \subseteq V$ hits every longest
cycle of $X$ in at least $k$ vertices, then $|B| \cdot c(X) \ge k \cdot |V|$. -/
theorem mul_natCard_le_card_mul_circumference_of_isLongestCycleHittingSet
    [Finite V] [DecidableEq V] (hvt : X.IsVertexTransitive) (hacyc : ¬ X.IsAcyclic)
    {B : Finset V} {k : ℕ} (hB : IsLongestCycleHittingSet X B k) :
    k * Nat.card V ≤ #B * X.circumference := by
  cases nonempty_fintype V
  have : MulAction.IsPretransitive (X ≃g X) V :=
    isVertexTransitive_iff_isPretransitive_aut.mp hvt
  obtain ⟨C, hC⟩ := exists_isLongestCycleSet hacyc
  have h1 : k * Fintype.card V ≤ #B * #C :=
    card_mul_card_ge_of_forall_inter_smul_ge (G := X ≃g X) fun φ ↦ hB (hC.smul φ)
  rw [Nat.card_eq_fintype_card, ← hC.card_eq_circumference]
  exact h1

/-- Real-division form of the hitting-set circumference lower bound (`main.tex:93`):
if $B \subseteq V$ is a nonempty $k$-hitting set for longest cycles in a finite non-acyclic
vertex-transitive graph $X$, then $\frac{k |V|}{|B|} \le c(X)$. -/
theorem div_le_circumference_of_isLongestCycleHittingSet
    [Finite V] [DecidableEq V] (hvt : X.IsVertexTransitive) (hacyc : ¬ X.IsAcyclic)
    {B : Finset V} {k : ℕ} (hB_ne : B.Nonempty) (hB : IsLongestCycleHittingSet X B k) :
    (k : ℝ) * (Nat.card V : ℝ) / (#B : ℝ) ≤ (X.circumference : ℝ) := by
  have hpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
  rw [div_le_iff₀ hpos, mul_comm (X.circumference : ℝ)]
  exact_mod_cast mul_natCard_le_card_mul_circumference_of_isLongestCycleHittingSet hvt hacyc hB

end GraphAutomorphismAndLongestCycles

end Papers.arxiv_2302_04255
