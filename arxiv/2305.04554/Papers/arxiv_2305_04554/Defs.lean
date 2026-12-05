module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Chunlei Xu, "On Sombor
   Index of Graphs", arXiv:2305.04554, https://arxiv.org/abs/2305.04554. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions and Basic Sombor Index Identities for arXiv:2305.04554

This module defines the auxiliary functions, graph predicates, graph transformations, and extremal
graph families used throughout Batmend Horoldagva and Chunlei Xu, *"On Sombor Index of Graphs"*
(`arXiv:2305.04554`), built on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`,
`SimpleGraph.somborIndex`, `SimpleGraph.IsUnicyclic`, `SimpleGraph.IsPendant`,
`SimpleGraph.attachPendants`, `SimpleGraph.IsBridge`, `SimpleGraph.girth`, and
`SimpleGraph.cycleGraph`).
-/

public section

namespace Papers.arxiv_2305_04554

open SimpleGraph Finset

/-! ### 1. Auxiliary real function `theta` and Sombor edge weight -/

/-- The auxiliary function $\theta(t) = \sqrt{t^2 + 4} - \sqrt{t^2 + 1}$ from Section 2
(`main.tex:132`). -/
noncomputable def theta (t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + 4) - Real.sqrt (t ^ 2 + 1)

theorem theta_def (t : ℝ) :
    theta t = Real.sqrt (t ^ 2 + 4) - Real.sqrt (t ^ 2 + 1) := by rfl

@[simp]
theorem theta_apply (t : ℝ) :
    theta t = Real.sqrt (t ^ 2 + 4) - Real.sqrt (t ^ 2 + 1) := by rfl

theorem theta_eq_div (t : ℝ) :
    theta t = 3 / (Real.sqrt (t ^ 2 + 4) + Real.sqrt (t ^ 2 + 1)) := by
  rw [theta_def]
  have h1 : 0 < Real.sqrt (t ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hden : Real.sqrt (t ^ 2 + 4) + Real.sqrt (t ^ 2 + 1) ≠ 0 := by linarith
  rw [eq_div_iff hden]
  have hsq1 : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  nlinarith

theorem strictAntiOn_theta : StrictAntiOn theta (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [theta_eq_div, theta_eq_div]
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  have h1 : Real.sqrt (x ^ 2 + 4) < Real.sqrt (y ^ 2 + 4) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h2 : Real.sqrt (x ^ 2 + 1) < Real.sqrt (y ^ 2 + 1) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hpos : 0 < Real.sqrt (x ^ 2 + 4) + Real.sqrt (x ^ 2 + 1) := by positivity
  exact div_lt_div_of_pos_left (by norm_num) hpos (by linarith)

/-- Sombor weight of an edge whose endpoints have natural-number degrees `a` and `b`. -/
noncomputable def somborTerm (a b : ℕ) : ℝ :=
  Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)

theorem somborTerm_def (a b : ℕ) :
    somborTerm a b = Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by rfl

theorem somborTerm_comm (a b : ℕ) : somborTerm a b = somborTerm b a := by
  simp [somborTerm_def, add_comm]

theorem somborTerm_nonneg (a b : ℕ) : 0 ≤ somborTerm a b :=
  Real.sqrt_nonneg _

theorem somborTerm_pos_of_pos_left {a b : ℕ} (ha : 0 < a) : 0 < somborTerm a b := by
  rw [somborTerm_def]
  apply Real.sqrt_pos.mpr
  have : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  positivity

theorem somborTerm_strictMono_left {a₁ a₂ b : ℕ} (h : a₁ < a₂) :
    somborTerm a₁ b < somborTerm a₂ b := by
  rw [somborTerm_def, somborTerm_def]
  apply Real.sqrt_lt_sqrt (by positivity)
  have h' : (a₁ : ℝ) < (a₂ : ℝ) := Nat.cast_lt.mpr h
  have hnn : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg a₁
  nlinarith

theorem somborTerm_strictMono_right {a b₁ b₂ : ℕ} (h : b₁ < b₂) :
    somborTerm a b₁ < somborTerm a b₂ := by
  rw [somborTerm_comm a b₁, somborTerm_comm a b₂]
  exact somborTerm_strictMono_left h

theorem somborTerm_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    somborTerm a₁ b₁ ≤ somborTerm a₂ b₂ := by
  rw [somborTerm_def, somborTerm_def]
  apply Real.sqrt_le_sqrt
  have ha' : (a₁ : ℝ) ≤ a₂ := Nat.cast_le.mpr ha
  have hb' : (b₁ : ℝ) ≤ b₂ := Nat.cast_le.mpr hb
  have ha0 : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg a₁
  have hb0 : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg b₁
  nlinarith

/-! ### 2. Sombor index edge-sum identities and strict monotonicity -/

section SomborBasic

variable {V : Type*} [Fintype V]

theorem somborIndex_eq_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.somborIndex = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
        fun _ _ ↦ somborTerm_comm _ _⟩ e := by
  rw [SimpleGraph.somborIndex_def, SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => rfl

/-- Strict monotonicity of the Sombor index under strict subgraph inclusion: if `H < G`, then
`H.somborIndex < G.somborIndex`. -/
theorem somborIndex_lt_of_lt {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H < G) : H.somborIndex < G.somborIndex := by
  have hle : H ≤ G := hHG.le
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  have hssub : H.edgeFinset ⊂ G.edgeFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, fun heq ↦ hHG.ne ?_⟩
    ext u v
    have := Finset.ext_iff.mp heq s(u, v)
    simpa [mem_edgeFinset] using this
  obtain ⟨e₀, he₀G, he₀H⟩ := Finset.exists_of_ssubset hssub
  rw [somborIndex_eq_sum_edgeFinset H, somborIndex_eq_sum_edgeFinset G]
  have hdeg : ∀ v : V, H.degree v ≤ G.degree v := fun v ↦
    Finset.card_le_card fun w hw ↦ by
      simp only [mem_neighborFinset] at hw ⊢
      exact hle hw
  have h1 : ∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ somborTerm (H.degree u) (H.degree v),
          fun _ _ ↦ somborTerm_comm _ _⟩ e ≤
      ∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
          fun _ _ ↦ somborTerm_comm _ _⟩ e := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => exact somborTerm_mono (hdeg u) (hdeg v)
  have hpos : 0 < Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
      fun _ _ ↦ somborTerm_comm _ _⟩ e₀ := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he₀G
      exact somborTerm_pos_of_pos_left
        (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩)
  have h2 : ∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
          fun u v ↦ somborTerm_comm _ _⟩ e <
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
          fun u v ↦ somborTerm_comm _ _⟩ e := by
    classical
    have hnn : ∀ e ∈ G.edgeFinset, 0 ≤ Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
        fun u v ↦ somborTerm_comm _ _⟩ e := fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact somborTerm_nonneg _ _
    have hsplit : ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
            fun u v ↦ somborTerm_comm _ _⟩ e =
        ∑ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
            fun u v ↦ somborTerm_comm _ _⟩ e +
        ∑ e ∈ G.edgeFinset \ H.edgeFinset,
          Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
            fun u v ↦ somborTerm_comm _ _⟩ e :=
      (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    have hrem : 0 < ∑ e ∈ G.edgeFinset \ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
          fun u v ↦ somborTerm_comm _ _⟩ e :=
      Finset.sum_pos' (fun e he ↦ hnn e (Finset.sdiff_subset he))
        ⟨e₀, Finset.mem_sdiff.mpr ⟨he₀G, he₀H⟩, hpos⟩
    linarith
  exact lt_of_le_of_lt h1 h2

/-- Deleting an edge from a finite simple graph strictly decreases its Sombor index. -/
theorem somborIndex_deleteEdge_lt [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).somborIndex < G.somborIndex := by
  apply somborIndex_lt_of_lt
  refine lt_of_le_of_ne (SimpleGraph.deleteEdges_le _) fun heq ↦ ?_
  have h1 : (G.deleteEdges {s(u, v)}).Adj u v := heq.symm ▸ huv
  simp [SimpleGraph.deleteEdges_adj] at h1

/-- Adding a non-edge between distinct vertices strictly increases the Sombor index. -/
theorem somborIndex_lt_addEdge [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.somborIndex < (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).somborIndex := by
  apply somborIndex_lt_of_lt
  refine lt_of_le_of_ne le_sup_left fun heq ↦ hnadj ?_
  have h1 : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
    Or.inr ⟨Set.mem_singleton _, hne⟩
  exact heq ▸ h1

end SomborBasic

/-! ### 3. Graph predicates and extremal classes -/

section Predicates

variable {V : Type*} [Fintype V]

/-- A **pendent path** $P = u u_1 \cdots u_k$ in $G$ (`main.tex:129-131`): a path of length
$k \ge 1$ from origin $u$ ($d_G(u) \ge 3$) to pendent vertex $y$ ($d_G(y) = 1$) whose internal
vertices all have degree $2$. -/
def IsPendantPath (G : SimpleGraph V) [DecidableRel G.Adj] {u y : V} (p : G.Walk u y) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ 3 ≤ G.degree u ∧ G.degree y = 1 ∧
    ∀ v ∈ p.support, v ≠ u → v ≠ y → G.degree v = 2

theorem isPendantPath_def (G : SimpleGraph V) [DecidableRel G.Adj] {u y : V} (p : G.Walk u y) :
    IsPendantPath G p ↔ p.IsPath ∧ 1 ≤ p.length ∧ 3 ≤ G.degree u ∧ G.degree y = 1 ∧
      ∀ v ∈ p.support, v ≠ u → v ≠ y → G.degree v = 2 := by rfl

/-- A **star-like tree** (`main.tex:172`): a tree with exactly one vertex of degree at least `3`. -/
def IsStarLikeTree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsTree ∧ ∃! w : V, 3 ≤ G.degree w

theorem isStarLikeTree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsStarLikeTree G ↔ G.IsTree ∧ ∃! w : V, 3 ≤ G.degree w := by rfl

/-- Number of pendent (degree-1) vertices in `G`. -/
noncomputable def pendantVertexCount (G : SimpleGraph V) : ℕ := by
  classical exact (Finset.univ.filter G.IsPendant).card

theorem pendantVertexCount_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendantVertexCount G = (Finset.univ.filter G.IsPendant).card := by
  unfold pendantVertexCount
  congr 1
  ext v
  simp [SimpleGraph.isPendant_iff, SimpleGraph.degree, SimpleGraph.neighborFinset]

/-- Number of cut edges (bridges) in `G`. -/
noncomputable def cutEdgeCount (G : SimpleGraph V) : ℕ := by
  classical exact (G.edgeFinset.filter G.IsBridge).card

theorem cutEdgeCount_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred G.IsBridge] :
    cutEdgeCount G = (G.edgeFinset.filter G.IsBridge).card := by
  unfold cutEdgeCount
  congr 1
  ext e
  simp

/-- An edge `e` of `G` is **pendent** if it lies in `E(G)` and is incident to a pendent vertex. -/
def IsPendantEdge (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∃ v ∈ e, G.IsPendant v

theorem isPendantEdge_def (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    IsPendantEdge G e ↔ e ∈ G.edgeSet ∧ ∃ v ∈ e, G.IsPendant v := Iff.rfl

/-- `G` minimizes the Sombor index among all graphs on `V` satisfying predicate `P`. -/
def IsMinSomborIn (P : SimpleGraph V → Prop) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  P G ∧ ∀ (H : SimpleGraph V) [DecidableRel H.Adj], P H → G.somborIndex ≤ H.somborIndex

theorem isMinSomborIn_def (P : SimpleGraph V → Prop) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMinSomborIn P G ↔
      P G ∧ ∀ (H : SimpleGraph V) [DecidableRel H.Adj], P H → G.somborIndex ≤ H.somborIndex :=
  Iff.rfl

/-- `G` maximizes the Sombor index among all graphs on `V` satisfying predicate `P`. -/
def IsMaxSomborIn (P : SimpleGraph V → Prop) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  P G ∧ ∀ (H : SimpleGraph V) [DecidableRel H.Adj], P H → H.somborIndex ≤ G.somborIndex

theorem isMaxSomborIn_def (P : SimpleGraph V → Prop) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMaxSomborIn P G ↔
      P G ∧ ∀ (H : SimpleGraph V) [DecidableRel H.Adj], P H → H.somborIndex ≤ G.somborIndex :=
  Iff.rfl

end Predicates

/-! ### 4. Graph transformations: `moveEdge` (Lemma 2.1) and `contractAttach` (Lemma 3.1) -/

section GraphTransforms

variable {V : Type*}

/-- The graph $G' = G - ux + xy$ from Lemma 2.1 (`main.tex:134`). -/
def moveEdge (G : SimpleGraph V) (u x y : V) : SimpleGraph V :=
  G.deleteEdges {s(u, x)} ⊔ SimpleGraph.fromEdgeSet {s(x, y)}

theorem moveEdge_def (G : SimpleGraph V) (u x y : V) :
    moveEdge G u x y = G.deleteEdges {s(u, x)} ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by rfl

theorem moveEdge_adj (G : SimpleGraph V) (u x y a b : V) :
    (moveEdge G u x y).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u, x)) ∨ (s(a, b) = s(x, y) ∧ a ≠ b) := by
  simp [moveEdge_def, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
    SimpleGraph.fromEdgeSet_adj]

/-- Decidable adjacency for `moveEdge`. -/
scoped instance instDecidableRelMoveEdge [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u x y : V) : DecidableRel (moveEdge G u x y).Adj :=
  fun a b ↦ decidable_of_iff' _ (moveEdge_adj G u x y a b)

/-- The graph $G'$ from Lemma 3.1 (`main.tex:237`) obtained by contracting the cut edge $uv$ onto
$u$ and attaching $v$ as a pendent vertex to $u$. On the same vertex type `V`, every neighbor
$w \ne u$ of $v$ is rewired from $v$ to $u$, while edge $uv$ is kept. -/
@[expose]
def contractAttach (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
    ((a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨
     (a ≠ v ∧ b ≠ v ∧ (G.Adj a b ∨ (a = u ∧ G.Adj v b) ∨ (b = u ∧ G.Adj v a))))
  symm := ⟨by
    intro a b ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hav, hbv, h3⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr ⟨hbv, hav, ?_⟩)
      rcases h3 with hab | ⟨rfl, hvb⟩ | ⟨rfl, hva⟩
      · exact Or.inl hab.symm
      · exact Or.inr (Or.inr ⟨rfl, hvb⟩)
      · exact Or.inr (Or.inl ⟨rfl, hva⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `contractAttach`. -/
scoped instance instDecidableRelContractAttach [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (contractAttach G u v).Adj := by
  intro a b
  unfold contractAttach
  infer_instance

theorem contractAttach_adj (G : SimpleGraph V) (u v a b : V) :
    (contractAttach G u v).Adj a b ↔
      a ≠ b ∧
      ((a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨
       (a ≠ v ∧ b ≠ v ∧ (G.Adj a b ∨ (a = u ∧ G.Adj v b) ∨ (b = u ∧ G.Adj v a)))) := Iff.rfl

theorem contractAttach_adj_v_iff (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (w : V) : (contractAttach G u v).Adj v w ↔ w = u := by
  rw [contractAttach_adj]
  constructor
  · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨hv, _, _⟩⟩
    · exact (huv rfl).elim
    · rfl
    · exact (hv rfl).elim
  · rintro rfl
    exact ⟨huv.symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem contractAttach_adj_u_iff (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    {w : V} (hwu : w ≠ u) :
    (contractAttach G u v).Adj u w ↔ w = v ∨ G.Adj u w ∨ G.Adj v w := by
  rw [contractAttach_adj]
  by_cases hwv : w = v
  · subst hwv
    simp [huv]
  · simp [huv, hwu, hwu.symm, hwv]

theorem contractAttach_adj_other_iff (G : SimpleGraph V) {u v a b : V}
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    (contractAttach G u v).Adj a b ↔ G.Adj a b := by
  rw [contractAttach_adj]
  constructor
  · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, h | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩
    · exact (hau rfl).elim
    · exact (hav rfl).elim
    · exact h
    · exact (hau rfl).elim
    · exact (hbu rfl).elim
  · intro hab
    exact ⟨hab.ne, Or.inr (Or.inr ⟨hav, hbv, Or.inl hab⟩)⟩

end GraphTransforms

/-! ### 5. Extremal graph families -/

section ExtremalFamilies

/-- Attaching `k` pendent edges to a designated vertex `v₀` of a base graph `B`, defined using the
canonical `SimpleGraph.attachPendants` carrier from `PaperLib`. -/
@[expose]
def attachPendantsAt {W : Type*} [DecidableEq W] (B : SimpleGraph W) (v₀ : W) (k : ℕ) :
    SimpleGraph (W ⊕ Σ w : W, Fin (if w = v₀ then k else 0)) :=
  B.attachPendants (fun w ↦ if w = v₀ then k else 0)

theorem attachPendantsAt_def {W : Type*} [DecidableEq W] (B : SimpleGraph W) (v₀ : W) (k : ℕ) :
    attachPendantsAt B v₀ k = B.attachPendants (fun w ↦ if w = v₀ then k else 0) := rfl

/-- Decidable adjacency for `attachPendantsAt`. -/
scoped instance instDecidableRelAttachPendantsAt {W : Type*} [DecidableEq W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (v₀ : W) (k : ℕ) : DecidableRel (attachPendantsAt B v₀ k).Adj :=
  SimpleGraph.instDecidableRelAttachPendants B _

/-- The unicyclic graph $U_{g+k, g}$ (`main.tex:274`) obtained by attaching `k` pendent edges to
vertex `0` of the cycle $C_g$ (for `g > 0`). In particular, $C_{n,1}$ (`main.tex:212`) is
`unicyclicStar (n - 1) 1 _`. -/
@[expose]
def unicyclicStar (g k : ℕ) (hg : 0 < g) :
    SimpleGraph (Fin g ⊕ Σ w : Fin g, Fin (if w = ⟨0, hg⟩ then k else 0)) :=
  attachPendantsAt (cycleGraph g) ⟨0, hg⟩ k

theorem unicyclicStar_def (g k : ℕ) (hg : 0 < g) :
    unicyclicStar g k hg = attachPendantsAt (cycleGraph g) ⟨0, hg⟩ k := rfl

/-- Decidable adjacency for `unicyclicStar`. -/
scoped instance instDecidableRelUnicyclicStar (g k : ℕ) (hg : 0 < g) :
    DecidableRel (unicyclicStar g k hg).Adj :=
  instDecidableRelAttachPendantsAt (cycleGraph g) ⟨0, hg⟩ k

/-- The graph $K_m^k$ (`main.tex:363, 402`) obtained by attaching `k` pendent edges to vertex `0`
of the complete graph $K_m$ (for `m > 0`). -/
@[expose]
def cliqueWithPendants (m k : ℕ) (hm : 0 < m) :
    SimpleGraph (Fin m ⊕ Σ w : Fin m, Fin (if w = ⟨0, hm⟩ then k else 0)) :=
  attachPendantsAt (⊤ : SimpleGraph (Fin m)) ⟨0, hm⟩ k

theorem cliqueWithPendants_def (m k : ℕ) (hm : 0 < m) :
    cliqueWithPendants m k hm = attachPendantsAt (⊤ : SimpleGraph (Fin m)) ⟨0, hm⟩ k := rfl

/-- Decidable adjacency for `cliqueWithPendants`. -/
scoped instance instDecidableRelCliqueWithPendants (m k : ℕ) (hm : 0 < m) :
    DecidableRel (cliqueWithPendants m k hm).Adj :=
  instDecidableRelAttachPendantsAt (⊤ : SimpleGraph (Fin m)) ⟨0, hm⟩ k

/-- The tadpole (lollipop) graph $T_{g, l}$ on `Fin g ⊕ Fin l`: a cycle $C_g$ with a pendent path
of length `l` attached to vertex `0` of $C_g$ (for `g ≥ 3`). -/
@[expose]
def tadpoleGraph (g l : ℕ) : SimpleGraph (Fin g ⊕ Fin l) where
  Adj a b :=
    match a, b with
    | Sum.inl i, Sum.inl j => (cycleGraph g).Adj i j
    | Sum.inl i, Sum.inr j => i.val = 0 ∧ j.val = 0
    | Sum.inr i, Sum.inl j => i.val = 0 ∧ j.val = 0
    | Sum.inr i, Sum.inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact (cycleGraph g).loopless.irrefl i h
    · omega⟩

/-- Decidable adjacency for `tadpoleGraph`. -/
scoped instance instDecidableRelTadpoleGraph (g l : ℕ) : DecidableRel (tadpoleGraph g l).Adj := by
  intro a b
  cases a <;> cases b <;> unfold tadpoleGraph <;> infer_instance

theorem tadpoleGraph_adj_inl_inl (g l : ℕ) (i j : Fin g) :
    (tadpoleGraph g l).Adj (Sum.inl i) (Sum.inl j) ↔ (cycleGraph g).Adj i j := Iff.rfl

theorem tadpoleGraph_adj_inl_inr (g l : ℕ) (i : Fin g) (j : Fin l) :
    (tadpoleGraph g l).Adj (Sum.inl i) (Sum.inr j) ↔ i.val = 0 ∧ j.val = 0 := Iff.rfl

theorem tadpoleGraph_adj_inr_inr (g l : ℕ) (i j : Fin l) :
    (tadpoleGraph g l).Adj (Sum.inr i) (Sum.inr j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  Iff.rfl

theorem somborIndex_attachPendantsAt_eq {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (v₀ : W) (k : ℕ) :
    (attachPendantsAt B v₀ k).somborIndex =
      (k : ℝ) * somborTerm (B.degree v₀ + k) 1 +
      ∑ e ∈ B.edgeFinset,
        Sym2.lift ⟨fun u w ↦ somborTerm
            (B.degree u + if u = v₀ then k else 0)
            (B.degree w + if w = v₀ then k else 0),
          fun _ _ ↦ somborTerm_comm _ _⟩ e := by
  let c : W → ℕ := fun w ↦ if w = v₀ then k else 0
  have hcv₀ : k = c v₀ := by simp [c]
  have hdeg_inl : ∀ w : W, (attachPendantsAt B v₀ k).degree (Sum.inl w) = B.degree w + c w :=
    fun w ↦ SimpleGraph.degree_attachPendants_inl B c w
  have hdeg_inr : ∀ p : Σ w : W, Fin (c w), (attachPendantsAt B v₀ k).degree (Sum.inr p) = 1 :=
    fun p ↦ SimpleGraph.degree_attachPendants_inr B c p
  rw [somborIndex_eq_sum_edgeFinset (attachPendantsAt B v₀ k)]
  let fB : Sym2 W ↪ Sym2 (W ⊕ Σ w : W, Fin (c w)) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let fP : Fin k ↪ Sym2 (W ⊕ Σ w : W, Fin (c w)) :=
    ⟨fun i ↦ s(Sum.inl v₀, Sum.inr ⟨v₀, Fin.cast hcv₀ i⟩), fun i j hij ↦ by
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hsig := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2
        exact Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val hsig)
      · exact (Sum.inl_ne_inr h1).elim⟩
  have hfP : ∀ i : Fin k, fP i = s(Sum.inl v₀, Sum.inr ⟨v₀, Fin.cast hcv₀ i⟩) := fun _ ↦ rfl
  have hdisj : Disjoint (B.edgeFinset.map fB) (Finset.univ.map fP) := by
    rw [Finset.disjoint_left]
    intro e heB heP
    rcases Finset.mem_map.mp heB with ⟨e', _, rfl⟩
    rcases Finset.mem_map.mp heP with ⟨i, _, hi⟩
    induction e' using Sym2.ind with
    | _ u w =>
      rw [hfP] at hi
      change s(Sum.inl v₀, Sum.inr _) = s(Sum.inl u, Sum.inl w) at hi
      rw [Sym2.eq_iff] at hi
      rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Sum.inr_ne_inl h
  have hunion :
      (attachPendantsAt B v₀ k).edgeFinset = B.edgeFinset.map fB ∪ Finset.univ.map fP := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        true_and]
      rcases x with u | ⟨u, iu⟩ <;> rcases y with w | ⟨w, iw⟩
      · constructor
        · intro hadj
          exact Or.inl ⟨s(u, w), (SimpleGraph.attachPendants_adj_inl_inl B c u w).mp hadj, rfl⟩
        · rintro (⟨e', he', hmap⟩ | ⟨i, hi⟩)
          · induction e' using Sym2.ind with
            | _ u' w' =>
              change s(Sum.inl u', Sum.inl w') = s(Sum.inl u, Sum.inl w) at hmap
              rw [Sym2.eq_iff] at hmap
              rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases Sum.inl.inj h1; cases Sum.inl.inj h2
                exact (SimpleGraph.attachPendants_adj_inl_inl B c _ _).mpr he'
              · cases Sum.inl.inj h1; cases Sum.inl.inj h2
                exact ((SimpleGraph.attachPendants_adj_inl_inl B c _ _).mpr he').symm
          · rw [hfP] at hi
            rw [Sym2.eq_iff] at hi
            rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;> exact (Sum.inr_ne_inl h).elim
      · constructor
        · intro hadj
          have huw : u = w := (SimpleGraph.attachPendants_adj_inl_inr B c u ⟨w, iw⟩).mp hadj
          subst huw
          have hwv : u = v₀ := by
            by_contra hne
            have h0 : c u = 0 := ite_eq_right_iff.mpr fun h ↦ (hne h).elim
            exact Fin.elim0 (h0 ▸ iw)
          refine Or.inr ⟨⟨iw.val, by simpa [c, hwv] using iw.isLt⟩, ?_⟩
          rw [hfP, Sym2.eq_iff]
          left
          refine ⟨congrArg Sum.inl hwv.symm, congrArg Sum.inr (Sigma.ext hwv.symm ?_)⟩
          exact (Fin.heq_ext_iff (by simp [c, hwv])).mpr rfl
        · rintro (⟨e', _, hmap⟩ | ⟨i, hi⟩)
          · induction e' using Sym2.ind with
            | _ u' w' =>
              change s(Sum.inl u', Sum.inl w') = s(Sum.inl u, Sum.inr _) at hmap
              rw [Sym2.eq_iff] at hmap
              rcases hmap with ⟨_, h⟩ | ⟨h, _⟩ <;> exact (Sum.inl_ne_inr h).elim
          · rw [hfP, Sym2.eq_iff] at hi
            rcases hi with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have hu : v₀ = u := Sum.inl.inj h1
              have hw : v₀ = w := (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).1
              exact (SimpleGraph.attachPendants_adj_inl_inr B c u ⟨w, iw⟩).mpr (hu.symm.trans hw)
            · exact (Sum.inl_ne_inr h1).elim
      · constructor
        · intro hadj
          have huw : w = u := (SimpleGraph.attachPendants_adj_inr_inl B c ⟨u, iu⟩ w).mp hadj
          subst huw
          have hwv : w = v₀ := by
            by_contra hne
            have h0 : c w = 0 := ite_eq_right_iff.mpr fun h ↦ (hne h).elim
            exact Fin.elim0 (h0 ▸ iu)
          refine Or.inr ⟨⟨iu.val, by simpa [c, hwv] using iu.isLt⟩, ?_⟩
          rw [hfP, Sym2.eq_iff]
          right
          refine ⟨congrArg Sum.inl hwv.symm, congrArg Sum.inr (Sigma.ext hwv.symm ?_)⟩
          exact (Fin.heq_ext_iff (by simp [c, hwv])).mpr rfl
        · rintro (⟨e', _, hmap⟩ | ⟨i, hi⟩)
          · induction e' using Sym2.ind with
            | _ u' w' =>
              change s(Sum.inl u', Sum.inl w') = s(Sum.inr _, Sum.inl w) at hmap
              rw [Sym2.eq_iff] at hmap
              rcases hmap with ⟨h, _⟩ | ⟨_, h⟩ <;> exact (Sum.inl_ne_inr h).elim
          · rw [hfP, Sym2.eq_iff] at hi
            rcases hi with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact (Sum.inl_ne_inr h1).elim
            · have hw : v₀ = w := Sum.inl.inj h1
              have hu : v₀ = u := (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).1
              exact (SimpleGraph.attachPendants_adj_inr_inl B c ⟨u, iu⟩ w).mpr (hw.symm.trans hu)
      · constructor
        · intro hadj
          exact ((SimpleGraph.attachPendants_adj_inr_inr B c _ _).mp hadj).elim
        · rintro (⟨e', _, hmap⟩ | ⟨i, hi⟩)
          · induction e' using Sym2.ind with
            | _ u' w' =>
              change s(Sum.inl u', Sum.inl w') = s(Sum.inr _, Sum.inr _) at hmap
              rw [Sym2.eq_iff] at hmap
              rcases hmap with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Sum.inl_ne_inr h).elim
          · rw [hfP, Sym2.eq_iff] at hi
            rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Sum.inl_ne_inr h).elim
  rw [hunion, Finset.sum_union hdisj, add_comm, Finset.sum_map, Finset.sum_map]
  congr 1
  · have hconst : ∀ i : Fin k,
        Sym2.lift ⟨fun u v ↦ somborTerm ((attachPendantsAt B v₀ k).degree u)
            ((attachPendantsAt B v₀ k).degree v), fun _ _ ↦ somborTerm_comm _ _⟩
          (fP i) = somborTerm (B.degree v₀ + k) 1 := fun i ↦ by
      change somborTerm ((attachPendantsAt B v₀ k).degree (Sum.inl v₀))
        ((attachPendantsAt B v₀ k).degree (Sum.inr _)) = _
      rw [hdeg_inl v₀, hdeg_inr]
      simp [c]
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u w =>
      change somborTerm ((attachPendantsAt B v₀ k).degree (Sum.inl u))
        ((attachPendantsAt B v₀ k).degree (Sum.inl w)) = _
      rw [hdeg_inl u, hdeg_inl w]
      rfl

/-- Exact Sombor index of $U_{n,g}$ (`unicyclicStar g (n - g)`) for $3 \le g \le n$
(`main.tex:269, 274`). -/
theorem somborIndex_unicyclicStar (g k : ℕ) (hg : 3 ≤ g) :
    (unicyclicStar g k (by omega)).somborIndex =
      2 * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 4) +
      (k : ℝ) * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 1) +
      2 * Real.sqrt 2 * ((g : ℝ) - 2) := by
  have hg0 : 0 < g := by omega
  let v₀ : Fin g := ⟨0, hg0⟩
  change (attachPendantsAt (cycleGraph g) v₀ k).somborIndex = _
  rw [somborIndex_attachPendantsAt_eq]
  have hdeg : ∀ w : Fin g, (cycleGraph g).degree w = 2 := by
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
    intro w
    have hnb : (cycleGraph (g' + 2)).neighborFinset w = {w - 1, w + 1} := by
      ext u
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, SimpleGraph.cycleGraph_adj]
      constructor
      · rintro (h | h)
        · left
          have h1 : w = 1 + u := eq_add_of_sub_eq h
          rw [h1]; abel_nf
        · right
          exact eq_add_of_sub_eq' h
      · rintro (rfl | rfl)
        · left; abel_nf
        · right; abel_nf
    have hne : w - 1 ≠ w + 1 := by
      intro heq
      have h2 : (1 : Fin (g' + 2)) + 1 = 0 := by
        have h1 : (w + 1) - (w - 1) = 0 := sub_eq_zero.mpr heq.symm
        have h3 : (w + 1) - (w - 1) = (1 : Fin (g' + 2)) + 1 := by abel
        exact h3.symm.trans h1
      have hval : ((1 : Fin (g' + 2)) + 1).val = 0 := congrArg Fin.val h2
      have h2lt : 2 < g' + 2 := by omega
      simp [Fin.val_add, Nat.mod_eq_of_lt h2lt] at hval
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]
  have hv0 : (cycleGraph g).degree v₀ = 2 := hdeg v₀
  have hcardE : (cycleGraph g).edgeFinset.card = g := by
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (cycleGraph g)
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
    omega
  let inc : Finset (Sym2 (Fin g)) := (cycleGraph g).edgeFinset.filter (fun e ↦ v₀ ∈ e)
  let noninc : Finset (Sym2 (Fin g)) := (cycleGraph g).edgeFinset.filter (fun e ↦ v₀ ∉ e)
  have hinc_card : inc.card = 2 := by
    have hbij : inc = (cycleGraph g).incidenceFinset v₀ := by
      ext e
      simp [inc, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    rw [hbij, SimpleGraph.card_incidenceFinset_eq_degree, hv0]
  have hnoninc_card : noninc.card = g - 2 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (cycleGraph g).edgeFinset) (p := fun e ↦ v₀ ∈ e)
    change inc.card + noninc.card = (cycleGraph g).edgeFinset.card at hadd
    omega
  have hsplit : ∑ e ∈ (cycleGraph g).edgeFinset,
      Sym2.lift ⟨fun u w ↦ somborTerm
          ((cycleGraph g).degree u + if u = v₀ then k else 0)
          ((cycleGraph g).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e =
      ∑ e ∈ inc, Sym2.lift ⟨fun u w ↦ somborTerm
          ((cycleGraph g).degree u + if u = v₀ then k else 0)
          ((cycleGraph g).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e +
      ∑ e ∈ noninc, Sym2.lift ⟨fun u w ↦ somborTerm
          ((cycleGraph g).degree u + if u = v₀ then k else 0)
          ((cycleGraph g).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e := by
    simpa [inc, noninc] using
      (Finset.sum_filter_add_sum_filter_not (cycleGraph g).edgeFinset (fun e ↦ v₀ ∈ e) _).symm
  have hinc_sum : ∑ e ∈ inc, Sym2.lift ⟨fun u w ↦ somborTerm
        ((cycleGraph g).degree u + if u = v₀ then k else 0)
        ((cycleGraph g).degree w + if w = v₀ then k else 0),
      fun _ _ ↦ somborTerm_comm _ _⟩ e = 2 * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 4) := by
    have hval : ∀ e ∈ inc, Sym2.lift ⟨fun u w ↦ somborTerm
          ((cycleGraph g).degree u + if u = v₀ then k else 0)
          ((cycleGraph g).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e = Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 4) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hv0e⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hne : u ≠ w := ((cycleGraph g).mem_edgeFinset.mp heE).ne
        simp only [Sym2.lift_mk, hdeg]
        rcases Sym2.mem_iff.mp hv0e with rfl | rfl
        · simp only [↓reduceIte, hne.symm, add_zero, somborTerm_def]
          rw [add_comm 2 k]
          norm_num
        · simp only [↓reduceIte, hne, add_zero, somborTerm_def]
          rw [add_comm 2 k, add_comm]
          norm_num
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hinc_card, nsmul_eq_mul]
    norm_num
  have hnoninc_sum : ∑ e ∈ noninc, Sym2.lift ⟨fun u w ↦ somborTerm
        ((cycleGraph g).degree u + if u = v₀ then k else 0)
        ((cycleGraph g).degree w + if w = v₀ then k else 0),
      fun _ _ ↦ somborTerm_comm _ _⟩ e = 2 * Real.sqrt 2 * ((g : ℝ) - 2) := by
    have hval : ∀ e ∈ noninc, Sym2.lift ⟨fun u w ↦ somborTerm
          ((cycleGraph g).degree u + if u = v₀ then k else 0)
          ((cycleGraph g).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e = 2 * Real.sqrt 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hv0e⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hu : u ≠ v₀ := fun h ↦ hv0e (by simp [h])
        have hw : w ≠ v₀ := fun h ↦ hv0e (by simp [h])
        simp only [Sym2.lift_mk, hdeg, hu, hw, ↓reduceIte, add_zero, somborTerm_def]
        have h8 : (2 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 2 ^ 2 * 2 := by norm_num
        rw [Nat.cast_ofNat, h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hnoninc_card, nsmul_eq_mul]
    have hg2 : ((g - 2 : ℕ) : ℝ) = (g : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hg2]
    ring
  rw [hsplit, hinc_sum, hnoninc_sum, hv0, somborTerm_def]
  have hk2 : ((2 + k : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
  rw [hk2]
  norm_num
  ring

/-- Exact Sombor index of $K_m^k$ (`cliqueWithPendants m k`) for $m \ge 1$ (`main.tex:361`). -/
theorem somborIndex_cliqueWithPendants (m k : ℕ) (hm : 1 ≤ m) :
    (cliqueWithPendants m k (by omega)).somborIndex =
      (((m : ℝ) - 2) * ((m : ℝ) - 1) ^ 2) / Real.sqrt 2 +
      (k : ℝ) * Real.sqrt (((m + k : ℝ) - 1) ^ 2 + 1) +
      ((m : ℝ) - 1) * Real.sqrt (((m + k : ℝ) - 1) ^ 2 + ((m : ℝ) - 1) ^ 2) := by
  have hm0 : 0 < m := by omega
  let v₀ : Fin m := ⟨0, hm0⟩
  change (attachPendantsAt (⊤ : SimpleGraph (Fin m)) v₀ k).somborIndex = _
  rw [somborIndex_attachPendantsAt_eq]
  have hdeg : ∀ w : Fin m, (⊤ : SimpleGraph (Fin m)).degree w = m - 1 := fun w ↦ by
    have hnb : (⊤ : SimpleGraph (Fin m)).neighborFinset w = Finset.univ.erase w := by
      ext u
      simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
  have hv0 : (⊤ : SimpleGraph (Fin m)).degree v₀ = m - 1 := hdeg v₀
  have hcardE : (⊤ : SimpleGraph (Fin m)).edgeFinset.card = m * (m - 1) / 2 := by
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin m))
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
    omega
  let inc : Finset (Sym2 (Fin m)) := (⊤ : SimpleGraph (Fin m)).edgeFinset.filter (fun e ↦ v₀ ∈ e)
  let noninc : Finset (Sym2 (Fin m)) :=
    (⊤ : SimpleGraph (Fin m)).edgeFinset.filter (fun e ↦ v₀ ∉ e)
  have hinc_card : inc.card = m - 1 := by
    have hbij : inc = (⊤ : SimpleGraph (Fin m)).incidenceFinset v₀ := by
      ext e
      simp [inc, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    rw [hbij, SimpleGraph.card_incidenceFinset_eq_degree, hv0]
  have hnoninc_card : noninc.card = (m - 1) * (m - 2) / 2 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (⊤ : SimpleGraph (Fin m)).edgeFinset) (p := fun e ↦ v₀ ∈ e)
    change inc.card + noninc.card = (⊤ : SimpleGraph (Fin m)).edgeFinset.card at hadd
    rw [hinc_card, hcardE] at hadd
    have heven1 : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have hmul1 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' heven1
    have h2 : 2 * noninc.card = (m - 1) * (m - 2) := by
      rcases m with _ | m'
      · omega
      · rcases m' with _ | m''
        · simp only [Nat.sub_self, zero_add, mul_zero, Nat.zero_div] at hadd
          simp [hadd]
        · have hsub1 : m'' + 1 + 1 - 1 = m'' + 1 := by omega
          have hsub2 : m'' + 1 + 1 - 2 = m'' := by omega
          rw [hsub1] at hadd hmul1 ⊢
          rw [hsub2]
          have hring : (m'' + 1 + 1) * (m'' + 1) = 2 * (m'' + 1) + (m'' + 1) * m'' := by ring
          omega
    rw [← h2]; omega
  have hsplit : ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
      Sym2.lift ⟨fun u w ↦ somborTerm
          ((⊤ : SimpleGraph (Fin m)).degree u + if u = v₀ then k else 0)
          ((⊤ : SimpleGraph (Fin m)).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e =
      ∑ e ∈ inc, Sym2.lift ⟨fun u w ↦ somborTerm
          ((⊤ : SimpleGraph (Fin m)).degree u + if u = v₀ then k else 0)
          ((⊤ : SimpleGraph (Fin m)).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e +
      ∑ e ∈ noninc, Sym2.lift ⟨fun u w ↦ somborTerm
          ((⊤ : SimpleGraph (Fin m)).degree u + if u = v₀ then k else 0)
          ((⊤ : SimpleGraph (Fin m)).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e := by
    simpa [inc, noninc] using
      (Finset.sum_filter_add_sum_filter_not (⊤ : SimpleGraph (Fin m)).edgeFinset
        (fun e ↦ v₀ ∈ e) _).symm
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; norm_num
  have hmk1 : ((m - 1 + k : ℕ) : ℝ) = (m + k : ℝ) - 1 := by
    push_cast [hm1]; ring
  have hinc_sum : ∑ e ∈ inc, Sym2.lift ⟨fun u w ↦ somborTerm
        ((⊤ : SimpleGraph (Fin m)).degree u + if u = v₀ then k else 0)
        ((⊤ : SimpleGraph (Fin m)).degree w + if w = v₀ then k else 0),
      fun _ _ ↦ somborTerm_comm _ _⟩ e =
      ((m : ℝ) - 1) * Real.sqrt (((m + k : ℝ) - 1) ^ 2 + ((m : ℝ) - 1) ^ 2) := by
    have hval : ∀ e ∈ inc, Sym2.lift ⟨fun u w ↦ somborTerm
          ((⊤ : SimpleGraph (Fin m)).degree u + if u = v₀ then k else 0)
          ((⊤ : SimpleGraph (Fin m)).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e =
        Real.sqrt (((m + k : ℝ) - 1) ^ 2 + ((m : ℝ) - 1) ^ 2) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hv0e⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hne : u ≠ w := by simpa [SimpleGraph.mem_edgeFinset] using heE
        simp only [Sym2.lift_mk, hdeg]
        rcases Sym2.mem_iff.mp hv0e with rfl | rfl
        · simp only [↓reduceIte, hne.symm, add_zero, somborTerm_def, hmk1, hm1]
        · simp only [↓reduceIte, hne, add_zero, somborTerm_def, hmk1, hm1]
          rw [add_comm]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hinc_card, nsmul_eq_mul, hm1]
  have hnoninc_sum : ∑ e ∈ noninc, Sym2.lift ⟨fun u w ↦ somborTerm
        ((⊤ : SimpleGraph (Fin m)).degree u + if u = v₀ then k else 0)
        ((⊤ : SimpleGraph (Fin m)).degree w + if w = v₀ then k else 0),
      fun _ _ ↦ somborTerm_comm _ _⟩ e =
      (((m : ℝ) - 2) * ((m : ℝ) - 1) ^ 2) / Real.sqrt 2 := by
    have hval : ∀ e ∈ noninc, Sym2.lift ⟨fun u w ↦ somborTerm
          ((⊤ : SimpleGraph (Fin m)).degree u + if u = v₀ then k else 0)
          ((⊤ : SimpleGraph (Fin m)).degree w + if w = v₀ then k else 0),
        fun _ _ ↦ somborTerm_comm _ _⟩ e =
        Real.sqrt 2 * ((m : ℝ) - 1) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hv0e⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hu : u ≠ v₀ := fun h ↦ hv0e (by simp [h])
        have hw : w ≠ v₀ := fun h ↦ hv0e (by simp [h])
        simp only [Sym2.lift_mk, hdeg, hu, hw, ↓reduceIte, add_zero, somborTerm_def, hm1]
        have hnn : 0 ≤ (m : ℝ) - 1 := by
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
          linarith
        rw [show ((m : ℝ) - 1) ^ 2 + ((m : ℝ) - 1) ^ 2 = 2 * ((m : ℝ) - 1) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hnn]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hnoninc_card, nsmul_eq_mul]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [eq_div_iff hsq2]
    have hsq2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hcast : (((m - 1) * (m - 2) / 2 : ℕ) : ℝ) * 2 = ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      rcases m with _ | m'
      · omega
      · rcases m' with _ | m''
        · simp
        · have heven : 2 ∣ (m'' + 1) * m'' := by
            simpa [mul_comm] using (Nat.even_mul_pred_self (m'' + 1)).two_dvd
          have hdiv : ((m'' + 1) * m'' / 2) * 2 = (m'' + 1) * m'' := Nat.div_mul_cancel heven
          have hcast' : ((((m'' + 1) * m'' / 2) * 2 : ℕ) : ℝ) = (((m'' + 1) * m'' : ℕ) : ℝ) :=
            congrArg Nat.cast hdiv
          simp only [Nat.add_sub_cancel, show m'' + 1 + 1 - 2 = m'' by omega]
          push_cast at hcast' ⊢
          linarith
    calc (((m - 1) * (m - 2) / 2 : ℕ) : ℝ) * (Real.sqrt 2 * ((m : ℝ) - 1)) * Real.sqrt 2
        = ((((m - 1) * (m - 2) / 2 : ℕ) : ℝ) * (Real.sqrt 2 * Real.sqrt 2)) * ((m : ℝ) - 1) := by
          ring
      _ = ((((m - 1) * (m - 2) / 2 : ℕ) : ℝ) * 2) * ((m : ℝ) - 1) := by rw [hsq2_mul]
      _ = (((m : ℝ) - 1) * ((m : ℝ) - 2)) * ((m : ℝ) - 1) := by rw [hcast]
      _ = ((m : ℝ) - 2) * ((m : ℝ) - 1) ^ 2 := by ring
  rw [hsplit, hinc_sum, hnoninc_sum, hv0, somborTerm_def, hmk1]
  norm_num
  ring

end ExtremalFamilies

end Papers.arxiv_2305_04554

end
