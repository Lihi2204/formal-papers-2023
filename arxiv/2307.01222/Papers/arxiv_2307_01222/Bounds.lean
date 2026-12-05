module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning, "The
   minmin coalition number in graphs", arXiv:2307.01222, https://arxiv.org/abs/2307.01222.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01222.Defs
public import PaperLib.Combinatorics.Domination.Join
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Sharp Bounds and Characterization of Graphs with $c_{\min}(G) = n$

Sharp lower and upper bounds on the minmin coalition number $c_{\min}(G)$ and the structural
characterization of connected graphs of order $n \ge 3$ achieving $c_{\min}(G) = n$:
- General bounds `2 ≤ minCoalitionNumber G ≤ Fintype.card V` (`minCoalitionNumber_bounds`), with
  sharpness witnessed by path graphs `pathGraph n` for `n ≥ 4` (`minCoalitionNumber_pathGraph`),
  edgeless graphs for `n = 2, 3` (`exists_graph_minCoalitionNumber_eq_two`), and balanced
  complete multipartite graphs `K_{2,\dots,2}` and complete graphs
  (`minCoalitionNumber_completeMultipartiteGraph_two`, `exists_graph_minCoalitionNumber_eq_card`).
- The recursive graph family $\mathcal{M}$ generated from $K_1$, $K_2$, and $\overline{K_2}$ via
  joins $K_1 \vee H$ and $\overline{K_2} \vee H$ (`InFamilyM`), closure and isomorphism lemmas,
  and small cycle examples (`cycleGraph 4`, $\overline{K_2} \vee C_4$, $K_1 \vee C_4$, and
  $K_1 \vee (K_1 \vee C_4)$).
- Pairwise non-universal domination (`HasPairwiseNonUniversalDomination`), sufficiency of
  `InFamilyM G` for connectedness and `minCoalitionNumber G = Fintype.card V`
  (`InFamilyM.minCoalitionNumber_eq`), and the full characterization
  `minCoalitionNumber_eq_card_iff_inFamilyM`.
-/

@[expose] public section

namespace Papers.arxiv_2307_01222

open SimpleGraph

/-! ### Sharp Bounds on the Minmin Coalition Number -/

section Bounds

/-- For every finite simple graph `G` of order at least `2`,
`2 ≤ minCoalitionNumber G ≤ Fintype.card V`. -/
theorem minCoalitionNumber_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    2 ≤ minCoalitionNumber G ∧ minCoalitionNumber G ≤ Fintype.card V :=
  ⟨two_le_minCoalitionNumber G hV, minCoalitionNumber_le_card G⟩

/-- Every path graph on `n ≥ 4` vertices has minmin coalition number `2`. -/
theorem minCoalitionNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    minCoalitionNumber (pathGraph n) = 2 := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using by omega
  refine le_antisymm ?_ (two_le_minCoalitionNumber (pathGraph n) hcard)
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩
  let A : Finset (Fin n) := {v₀, v₁}
  let B : Finset (Fin n) := Finset.univ \ A
  have hv₂B : v₂ ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₂, ?_⟩
    simp [A, v₀, v₁, v₂, Fin.ext_iff]
  let π : Finpartition (Finset.univ : Finset (Fin n)) := {
    parts := {A, B}
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro X hX Y hY hXY
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact absurd rfl hXY
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left
      · exact absurd rfl hXY
    sup_parts := by
      rw [Finset.sup_insert, Finset.sup_singleton, id_eq]
      exact Finset.union_sdiff_of_subset (Finset.subset_univ A)
    bot_notMem := by
      simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm (Finset.Nonempty.ne_empty ⟨v₀, by simp [A]⟩),
        Ne.symm (Finset.Nonempty.ne_empty ⟨v₂, hv₂B⟩)⟩ }
  have hnA : ¬ (pathGraph n).IsDominatingSet (A : Set (Fin n)) := by
    intro hdom
    have hv₃A : v₃ ∉ (A : Set (Fin n)) := by
      simp [A, v₀, v₁, v₃, Fin.ext_iff]
    obtain ⟨u, huA, hadj⟩ := hdom v₃ hv₃A
    rw [pathGraph_adj] at hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, A] at huA
    rcases huA with rfl | rfl
    · simp [v₀, v₃] at hadj
    · simp [v₁, v₃] at hadj
  have hnB : ¬ (pathGraph n).IsDominatingSet (B : Set (Fin n)) := by
    intro hdom
    have hv₀B : v₀ ∉ (B : Set (Fin n)) := by simp [B, A]
    obtain ⟨u, huB, hadj⟩ := hdom v₀ hv₀B
    rw [pathGraph_adj] at hadj
    have huA : u ∉ A := (Finset.mem_sdiff.mp (Finset.mem_coe.mp huB)).2
    have hu1 : u = v₁ := Fin.ext (by simp [v₀, v₁] at hadj ⊢; omega)
    exact huA (hu1 ▸ by simp [A])
  have hdomAB : (pathGraph n).IsDominatingSet ((A : Set (Fin n)) ∪ (B : Set (Fin n))) := by
    have huniv : (A : Set (Fin n)) ∪ (B : Set (Fin n)) = Set.univ := by
      ext x
      by_cases hx : x ∈ A <;> simp [B]
    rw [huniv]
    exact (pathGraph n).isDominatingSet_univ
  have hcoalAB : (pathGraph n).IsCoalition (A : Set (Fin n)) (B : Set (Fin n)) :=
    ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, hnA, hnB, hdomAB⟩
  have hπ : (pathGraph n).IsCoalitionPartition π := by
    refine ⟨fun X hX hnX ↦ ?_, fun X hX hdomX ↦ ?_⟩
    · simp only [π, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact ⟨B, by simp [π], hcoalAB⟩
      · exact ⟨A, by simp [π], hcoalAB.symm⟩
    · simp only [π, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact absurd hdomX hnA
      · exact absurd hdomX hnB
  have hle : π.parts.card ≤ 2 := (Finset.card_insert_le A {B}).trans (by simp)
  exact (minCoalitionNumber_le_card_parts hπ).trans hle

private lemma completeMultipartiteGraph_two_isDominatingSet_pair {k : ℕ}
    {x y : Σ _ : Fin k, Fin 2} (hxy : x ≠ y) :
    (completeMultipartiteGraph (fun _ : Fin k ↦ Fin 2)).IsDominatingSet {x, y} := by
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  rcases hw with ⟨hwx, hwy⟩
  by_cases h1 : w.1 = x.1
  · by_cases h2 : x.1 = y.1
    · exfalso
      have hwx2 : w.2.val ≠ x.2.val := fun h ↦ hwx (Sigma.ext h1 (heq_of_eq (Fin.ext h)))
      have hwy2 : w.2.val ≠ y.2.val :=
        fun h ↦ hwy (Sigma.ext (h1.trans h2) (heq_of_eq (Fin.ext h)))
      have hxy2 : x.2.val ≠ y.2.val := fun h ↦ hxy (Sigma.ext h2 (heq_of_eq (Fin.ext h)))
      have hwlt := w.2.isLt
      have hxlt := x.2.isLt
      have hylt := y.2.isLt
      omega
    · exact ⟨y, Set.mem_insert_of_mem x rfl, h1.trans_ne h2⟩
  · exact ⟨x, Set.mem_insert x {y}, h1⟩

private lemma minCoalitionNumber_completeMultipartiteGraph_two_aux (k : ℕ) :
    minCoalitionNumber (completeMultipartiteGraph (fun _ : Fin k ↦ Fin 2)) = 2 * k := by
  classical
  let V := Σ _ : Fin k, Fin 2
  let G := completeMultipartiteGraph (fun _ : Fin k ↦ Fin 2)
  have hcardV : Fintype.card V = 2 * k := by
    simp [V, mul_comm]
  refine le_antisymm ((minCoalitionNumber_le_card G).trans_eq hcardV) ?_
  obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition G
  have hπ : G.IsCoalitionPartition π := hπ_min.isCoalitionPartition
  have hcard_one : ∀ A ∈ π.parts, A.card = 1 := by
    intro A hA
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
    by_contra hne
    obtain ⟨x, hxA, y, hyA, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hdom_pair : G.IsDominatingSet {x, y} :=
      completeMultipartiteGraph_two_isDominatingSet_pair hxy
    have hsub : ({x, y} : Set V) ⊆ (A : Set V) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    exact hne (hπ.2 A hA (hdom_pair.mono hsub))
  let f : V → π.parts := fun v ↦ ⟨{v}, by
    obtain ⟨A, hA, hvA⟩ := π.exists_mem (Finset.mem_univ v)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard_one A hA)
    obtain rfl := Finset.mem_singleton.mp hvA
    exact hA⟩
  have hf : Function.Injective f := fun u v huv ↦
    Finset.singleton_injective (Subtype.ext_iff.mp huv)
  have hle : Fintype.card V ≤ π.parts.card := by
    simpa using Fintype.card_le_of_injective f hf
  rw [← hπ_card, ← hcardV]
  exact hle

/-- The complete multipartite graph with `k ≥ 2` parts each of size `2` has minmin coalition
number `2 * k`. -/
theorem minCoalitionNumber_completeMultipartiteGraph_two {k : ℕ} (_hk : 2 ≤ k) :
    minCoalitionNumber (completeMultipartiteGraph (fun _ : Fin k ↦ Fin 2)) = 2 * k :=
  minCoalitionNumber_completeMultipartiteGraph_two_aux k

private lemma minCoalitionNumber_bot {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    minCoalitionNumber (⊥ : SimpleGraph V) = 2 := by
  classical
  refine le_antisymm ?_ (two_le_minCoalitionNumber (⊥ : SimpleGraph V) hV)
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let A : Finset V := {v₀}
  let B : Finset V := Finset.univ \ A
  have hBcard : 1 ≤ B.card := by
    have hsub : A ⊆ Finset.univ := Finset.subset_univ A
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    change B.card + A.card = Fintype.card V at hsd
    have hAcard : A.card = 1 := Finset.card_singleton v₀
    omega
  obtain ⟨v₁, hv₁B⟩ := Finset.card_pos.mp hBcard
  let π : Finpartition (Finset.univ : Finset V) := {
    parts := {A, B}
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro X hX Y hY hXY
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact absurd rfl hXY
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left
      · exact absurd rfl hXY
    sup_parts := by
      rw [Finset.sup_insert, Finset.sup_singleton, id_eq]
      exact Finset.union_sdiff_of_subset (Finset.subset_univ A)
    bot_notMem := by
      simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm (Finset.singleton_ne_empty v₀),
        Ne.symm (Finset.Nonempty.ne_empty ⟨v₁, hv₁B⟩)⟩ }
  have hnA : ¬ (⊥ : SimpleGraph V).IsDominatingSet (A : Set V) := by
    intro hdom
    have hv₁A : v₁ ∉ (A : Set V) := (Finset.mem_sdiff.mp hv₁B).2
    obtain ⟨_, _, hadj⟩ := hdom v₁ hv₁A
    exact hadj
  have hnB : ¬ (⊥ : SimpleGraph V).IsDominatingSet (B : Set V) := by
    intro hdom
    have hv₀B : v₀ ∉ (B : Set V) := by simp [B, A]
    obtain ⟨_, _, hadj⟩ := hdom v₀ hv₀B
    exact hadj
  have hdomAB : (⊥ : SimpleGraph V).IsDominatingSet ((A : Set V) ∪ (B : Set V)) := by
    have huniv : (A : Set V) ∪ (B : Set V) = Set.univ := by
      ext x
      by_cases hx : x ∈ A <;> simp [B]
    rw [huniv]
    exact (⊥ : SimpleGraph V).isDominatingSet_univ
  have hcoalAB : (⊥ : SimpleGraph V).IsCoalition (A : Set V) (B : Set V) :=
    ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, hnA, hnB, hdomAB⟩
  have hπ : (⊥ : SimpleGraph V).IsCoalitionPartition π := by
    refine ⟨fun X hX hnX ↦ ?_, fun X hX hdomX ↦ ?_⟩
    · simp only [π, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact ⟨B, by simp [π], hcoalAB⟩
      · exact ⟨A, by simp [π], hcoalAB.symm⟩
    · simp only [π, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact absurd hdomX hnA
      · exact absurd hdomX hnB
  have hle : π.parts.card ≤ 2 := (Finset.card_insert_le A {B}).trans (by simp)
  exact (minCoalitionNumber_le_card_parts hπ).trans hle

/-- For every order `n ≥ 2`, there exists a graph on `n` vertices with minmin coalition
number `2`. -/
theorem exists_graph_minCoalitionNumber_eq_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), minCoalitionNumber G = 2 := by
  by_cases hn4 : 4 ≤ n
  · exact ⟨pathGraph n, minCoalitionNumber_pathGraph hn4⟩
  · exact ⟨⊥, minCoalitionNumber_bot (by simpa using hn)⟩

/-- For every order `n ≥ 2`, there exists a graph on `n` vertices with minmin coalition
number `n`. -/
theorem exists_graph_minCoalitionNumber_eq_card {n : ℕ} (_hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), minCoalitionNumber G = n :=
  ⟨⊤, by simp⟩

end Bounds

end Papers.arxiv_2307_01222

end

/-! ### Recursive Graph Family and Large Minmin Coalition Number -/

public section

namespace Papers.arxiv_2307_01222

private inductive InFamilyM0 : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop
  | k1 : InFamilyM0 (⊤ : SimpleGraph (Fin 1))
  | k2 : InFamilyM0 (⊤ : SimpleGraph (Fin 2))
  | k2Compl : InFamilyM0 (⊥ : SimpleGraph (Fin 2))
  | joinK1 {W : Type} [Fintype W] {H : SimpleGraph W} :
      InFamilyM0 H → InFamilyM0 ((⊤ : SimpleGraph Unit).join H)
  | joinK2Compl {W : Type} [Fintype W] {H : SimpleGraph W} :
      InFamilyM0 H → InFamilyM0 ((⊥ : SimpleGraph Bool).join H)

/-- The recursive family of graphs generated from $K_1$, $K_2$, and $\overline{K_2}$ by
repeatedly taking joins with $K_1$ or $\overline{K_2}$ (up to graph isomorphism). -/
def InFamilyM {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), InFamilyM0 H ∧ Nonempty (G ≃g H)

end Papers.arxiv_2307_01222

end

@[expose] public section

namespace Papers.arxiv_2307_01222

open SimpleGraph

section FamilyM

/-- Membership in the recursive family is invariant under graph isomorphism. -/
lemma inFamilyM_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    InFamilyM G ↔ InFamilyM H := by
  refine ⟨fun ⟨U, instU, K, hK, ⟨f⟩⟩ ↦ ⟨U, instU, K, hK, ⟨e.symm.trans f⟩⟩,
    fun ⟨U, instU, K, hK, ⟨f⟩⟩ ↦ ⟨U, instU, K, hK, ⟨e.trans f⟩⟩⟩

@[simp]
lemma inFamilyM_k1 : InFamilyM (⊤ : SimpleGraph (Fin 1)) :=
  ⟨Fin 1, inferInstance, ⊤, InFamilyM0.k1, ⟨SimpleGraph.Iso.refl⟩⟩

@[simp]
lemma inFamilyM_k2 : InFamilyM (⊤ : SimpleGraph (Fin 2)) :=
  ⟨Fin 2, inferInstance, ⊤, InFamilyM0.k2, ⟨SimpleGraph.Iso.refl⟩⟩

@[simp]
lemma inFamilyM_k2Compl : InFamilyM (⊥ : SimpleGraph (Fin 2)) :=
  ⟨Fin 2, inferInstance, ⊥, InFamilyM0.k2Compl, ⟨SimpleGraph.Iso.refl⟩⟩

@[simp]
lemma inFamilyM_joinK1 {W : Type*} {H : SimpleGraph W} (hH : InFamilyM H) :
    InFamilyM ((⊤ : SimpleGraph Unit).join H) := by
  obtain ⟨U, instU, K, hK, ⟨e⟩⟩ := hH
  exact ⟨Unit ⊕ U, inferInstance, (⊤ : SimpleGraph Unit).join K, InFamilyM0.joinK1 hK,
    ⟨SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl e⟩⟩

@[simp]
lemma inFamilyM_joinK2Compl {W : Type*} {H : SimpleGraph W} (hH : InFamilyM H) :
    InFamilyM ((⊥ : SimpleGraph Bool).join H) := by
  obtain ⟨U, instU, K, hK, ⟨e⟩⟩ := hH
  exact ⟨Bool ⊕ U, inferInstance, (⊥ : SimpleGraph Bool).join K, InFamilyM0.joinK2Compl hK,
    ⟨SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl e⟩⟩

/-- Every graph on a `1`-element vertex type belongs to the recursive family. -/
lemma inFamilyM_of_card_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 1) : InFamilyM G := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let eqv : V ≃ Fin 1 := Fintype.equivFinOfCardEq hV
  let iso : G ≃g (⊤ : SimpleGraph (Fin 1)) := {
    toEquiv := eqv
    map_rel_iff' := by
      intro a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      simp }
  exact (inFamilyM_iff_of_iso iso).mpr inFamilyM_k1

private lemma inFamilyM_of_card_eq_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 2) : InFamilyM G := by
  classical
  let eqv : V ≃ Fin 2 := Fintype.equivFinOfCardEq hV
  let H : SimpleGraph (Fin 2) := G.comap eqv.symm
  have iso : G ≃g H := {
    toEquiv := eqv
    map_rel_iff' := by
      intro a b
      simp [H] }
  rw [inFamilyM_iff_of_iso iso]
  by_cases h01 : H.Adj 0 1
  · have h10 : H.Adj 1 0 := H.adj_symm h01
    have htop : H = ⊤ := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [h01, h10]
    rw [htop]
    exact inFamilyM_k2
  · have h10 : ¬ H.Adj 1 0 := fun h ↦ h01 (H.adj_symm h)
    have hbot : H = ⊥ := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [h01, h10]
    rw [hbot]
    exact inFamilyM_k2Compl

/-- Structural induction principle for graphs in the recursive family. -/
@[elab_as_elim]
lemma InFamilyM.induction
    {P : ∀ {W : Type}, SimpleGraph W → Prop}
    (hk1 : P (⊤ : SimpleGraph (Fin 1)))
    (hk2 : P (⊤ : SimpleGraph (Fin 2)))
    (hk2Compl : P (⊥ : SimpleGraph (Fin 2)))
    (hjoinK1 : ∀ {W : Type} [Fintype W] {H : SimpleGraph W},
      InFamilyM H → P H → P ((⊤ : SimpleGraph Unit).join H))
    (hjoinK2Compl : ∀ {W : Type} [Fintype W] {H : SimpleGraph W},
      InFamilyM H → P H → P ((⊥ : SimpleGraph Bool).join H))
    (hiso : ∀ {A B : Type} {GA : SimpleGraph A} {GB : SimpleGraph B},
      (GA ≃g GB) → P GB → P GA)
    {V : Type} {G : SimpleGraph V} (hG : InFamilyM G) : P G := by
  obtain ⟨W, _, H, h0, he⟩ := hG
  have hPH : P H := by
    clear he
    induction h0 with
    | k1 => exact hk1
    | k2 => exact hk2
    | k2Compl => exact hk2Compl
    | joinK1 hH0 ih =>
      exact hjoinK1 ⟨_, inferInstance, _, hH0, ⟨SimpleGraph.Iso.refl⟩⟩ ih
    | joinK2Compl hH0 ih =>
      exact hjoinK2Compl ⟨_, inferInstance, _, hH0, ⟨SimpleGraph.Iso.refl⟩⟩ ih
  obtain ⟨e⟩ := he
  exact hiso e hPH

private def cycleGraphFourIsoJoinK2Compl :
    cycleGraph 4 ≃g ((⊥ : SimpleGraph Bool).join (⊥ : SimpleGraph (Fin 2))) where
  toFun
    | 0 => Sum.inl false
    | 1 => Sum.inr 0
    | 2 => Sum.inl true
    | 3 => Sum.inr 1
  invFun
    | Sum.inl false => 0
    | Sum.inl true => 2
    | Sum.inr 0 => 1
    | Sum.inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with (b | y) <;> [cases b <;> rfl; fin_cases y <;> rfl]
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> decide

/-- The `4`-cycle is isomorphic to the join of two edgeless `2`-vertex graphs. -/
lemma cycleGraph_four_iso_join_k2Compl :
    Nonempty (cycleGraph 4 ≃g ((⊥ : SimpleGraph Bool).join (⊥ : SimpleGraph (Fin 2)))) :=
  ⟨cycleGraphFourIsoJoinK2Compl⟩

/-- The `4`-cycle belongs to the recursive family. -/
lemma cycleGraph_four_inFamilyM : InFamilyM (cycleGraph 4) :=
  (inFamilyM_iff_of_iso cycleGraphFourIsoJoinK2Compl).mpr
    (inFamilyM_joinK2Compl inFamilyM_k2Compl)

/-- The join $\overline{K_2} \vee C_4$ belongs to the recursive family. -/
lemma join_k2Compl_cycleGraph_four_inFamilyM :
    InFamilyM ((⊥ : SimpleGraph Bool).join (cycleGraph 4)) :=
  inFamilyM_joinK2Compl cycleGraph_four_inFamilyM

/-- The cone $K_1 \vee C_4$ belongs to the recursive family. -/
lemma join_k1_cycleGraph_four_inFamilyM :
    InFamilyM ((⊤ : SimpleGraph Unit).join (cycleGraph 4)) :=
  inFamilyM_joinK1 cycleGraph_four_inFamilyM

/-- The iterated cone $K_1 \vee (K_1 \vee C_4)$ belongs to the recursive family. -/
lemma join_k1_join_k1_cycleGraph_four_inFamilyM :
    InFamilyM ((⊤ : SimpleGraph Unit).join ((⊤ : SimpleGraph Unit).join (cycleGraph 4))) :=
  inFamilyM_joinK1 join_k1_cycleGraph_four_inFamilyM

/-- Property that every pair of distinct non-universal vertices of `G` forms a dominating set. -/
def HasPairwiseNonUniversalDomination {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y : V, x ≠ y → ¬ G.IsUniversal x → ¬ G.IsUniversal y → G.IsDominatingSet {x, y}

lemma hasPairwiseNonUniversalDomination_def {V : Type*} (G : SimpleGraph V) :
    HasPairwiseNonUniversalDomination G =
      (∀ x y : V, x ≠ y → ¬ G.IsUniversal x → ¬ G.IsUniversal y → G.IsDominatingSet {x, y}) :=
  rfl

@[simp, grind =]
lemma hasPairwiseNonUniversalDomination_iff {V : Type*} (G : SimpleGraph V) :
    HasPairwiseNonUniversalDomination G ↔
      ∀ x y : V, x ≠ y → ¬ G.IsUniversal x → ¬ G.IsUniversal y → G.IsDominatingSet {x, y} :=
  Iff.rfl

private lemma isUniversal_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.IsUniversal (e v) ↔ G.IsUniversal v := by
  refine ⟨fun h u huv ↦ ?_, fun h w hvw ↦ ?_⟩
  · exact e.map_adj_iff.mp (h (e.injective.ne huv))
  · have hve : v ≠ e.symm w := fun heq ↦ hvw (by simp [heq])
    simpa using e.map_adj_iff.mpr (h hve)

private lemma hasPairwiseNonUniversalDomination_iso_imp {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hH : HasPairwiseNonUniversalDomination H) :
    HasPairwiseNonUniversalDomination G := by
  intro x y hxy hx hy
  have hexy : e x ≠ e y := e.injective.ne hxy
  have hex : ¬ H.IsUniversal (e x) := fun h ↦ hx ((isUniversal_iso_iff e x).mp h)
  have hey : ¬ H.IsUniversal (e y) := fun h ↦ hy ((isUniversal_iso_iff e y).mp h)
  have hdom : H.IsDominatingSet (e '' ({x, y} : Set V)) := by
    simpa [Set.image_pair] using hH (e x) (e y) hexy hex hey
  exact (e.isDominatingSet_image_iff {x, y}).mp hdom

private lemma hasPairwiseNonUniversalDomination_iso_iff {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasPairwiseNonUniversalDomination G ↔ HasPairwiseNonUniversalDomination H :=
  ⟨hasPairwiseNonUniversalDomination_iso_imp e.symm,
    hasPairwiseNonUniversalDomination_iso_imp e⟩

private lemma isUniversal_join_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G.join H).IsUniversal (Sum.inl u) ↔ G.IsUniversal u := by
  refine ⟨fun h v huv ↦ ?_, fun h y hy ↦ ?_⟩
  · exact join_adj_inl.mp (h (fun heq ↦ huv (Sum.inl.inj heq)))
  · rcases y with v | w
    · exact join_adj_inl.mpr (h (fun heq ↦ hy (congrArg Sum.inl heq)))
    · exact join_adj_inl_inr u w

private lemma isUniversal_join_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G.join H).IsUniversal (Sum.inr w) ↔ H.IsUniversal w := by
  refine ⟨fun h w' hw ↦ ?_, fun h y hy ↦ ?_⟩
  · exact join_adj_inr.mp (h (fun heq ↦ hw (Sum.inr.inj heq)))
  · rcases y with u | w'
    · exact join_adj_inr_inl w u
    · exact join_adj_inr.mpr (h (fun heq ↦ hy (congrArg Sum.inr heq)))

private lemma nonempty_of_inFamilyM_type0 {V : Type} {G : SimpleGraph V}
    (hG : InFamilyM G) : Nonempty V := by
  refine InFamilyM.induction ?_ ?_ ?_ ?_ ?_ ?_ hG
  · exact ⟨0⟩
  · exact ⟨0⟩
  · exact ⟨0⟩
  · intro _ _ _ _ _; exact ⟨Sum.inl ()⟩
  · intro _ _ _ _ _; exact ⟨Sum.inl false⟩
  · intro _ _ _ _ e ih; exact ⟨e.symm (Classical.arbitrary _)⟩

/-- Every graph in the recursive family has a nonempty vertex set. -/
lemma InFamilyM.nonempty {V : Type*} {G : SimpleGraph V} (hG : InFamilyM G) :
    Nonempty V := by
  obtain ⟨W, instW, H, h0, ⟨e⟩⟩ := hG
  have : Nonempty W :=
    nonempty_of_inFamilyM_type0 ⟨W, instW, H, h0, ⟨SimpleGraph.Iso.refl⟩⟩
  exact ⟨e.symm (Classical.arbitrary W)⟩

private lemma hasPairwiseNonUniversalDomination_join_top_unit {W : Type*}
    (H : SimpleGraph W) (hH : HasPairwiseNonUniversalDomination H) :
    HasPairwiseNonUniversalDomination ((⊤ : SimpleGraph Unit).join H) := by
  intro x y hxy hx hy
  rcases x with u₁ | w₁
  · exfalso
    exact hx ((isUniversal_join_inl (⊤ : SimpleGraph Unit) H u₁).mpr IsUniversal.top)
  · rcases y with u₂ | w₂
    · exfalso
      exact hy ((isUniversal_join_inl (⊤ : SimpleGraph Unit) H u₂).mpr IsUniversal.top)
    · have hw12 : w₁ ≠ w₂ := fun heq ↦ hxy (congrArg Sum.inr heq)
      have hw1 : ¬ H.IsUniversal w₁ := fun h ↦
        hx ((isUniversal_join_inr (⊤ : SimpleGraph Unit) H w₁).mpr h)
      have hw2 : ¬ H.IsUniversal w₂ := fun h ↦
        hy ((isUniversal_join_inr (⊤ : SimpleGraph Unit) H w₂).mpr h)
      have hdomH : H.IsDominatingSet {w₁, w₂} := hH w₁ w₂ hw12 hw1 hw2
      rw [isDominatingSet_join_iff]
      have hpre : Sum.inr ⁻¹' ({Sum.inr w₁, Sum.inr w₂} : Set (Unit ⊕ W)) = {w₁, w₂} := by
        ext w; simp
      rw [hpre]
      exact ⟨Or.inl ⟨w₁, Set.mem_insert w₁ {w₂}⟩, Or.inr hdomH⟩

private lemma hasPairwiseNonUniversalDomination_join_bot_bool {W : Type*}
    (H : SimpleGraph W) (hH : HasPairwiseNonUniversalDomination H) :
    HasPairwiseNonUniversalDomination ((⊥ : SimpleGraph Bool).join H) := by
  intro x y hxy hx hy
  rw [isDominatingSet_join_iff]
  rcases x with b₁ | w₁ <;> rcases y with b₂ | w₂
  · have hb12 : b₁ ≠ b₂ := fun heq ↦ hxy (congrArg Sum.inl heq)
    have hpreL : Sum.inl ⁻¹' ({Sum.inl b₁, Sum.inl b₂} : Set (Bool ⊕ W)) = Set.univ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
        Set.mem_univ, iff_true]
      cases b <;> cases b₁ <;> cases b₂ <;> simp_all
    rw [hpreL]
    exact ⟨Or.inr ((⊥ : SimpleGraph Bool).isDominatingSet_univ), Or.inl ⟨b₁, trivial⟩⟩
  · have hpreL : Sum.inl ⁻¹' ({Sum.inl b₁, Sum.inr w₂} : Set (Bool ⊕ W)) = {b₁} := by
      ext b; simp
    have hpreR : Sum.inr ⁻¹' ({Sum.inl b₁, Sum.inr w₂} : Set (Bool ⊕ W)) = {w₂} := by
      ext w; simp
    rw [hpreL, hpreR]
    exact ⟨Or.inl ⟨w₂, rfl⟩, Or.inl ⟨b₁, rfl⟩⟩
  · have hpreL : Sum.inl ⁻¹' ({Sum.inr w₁, Sum.inl b₂} : Set (Bool ⊕ W)) = {b₂} := by
      ext b; simp
    have hpreR : Sum.inr ⁻¹' ({Sum.inr w₁, Sum.inl b₂} : Set (Bool ⊕ W)) = {w₁} := by
      ext w; simp
    rw [hpreL, hpreR]
    exact ⟨Or.inl ⟨w₁, rfl⟩, Or.inl ⟨b₂, rfl⟩⟩
  · have hw12 : w₁ ≠ w₂ := fun heq ↦ hxy (congrArg Sum.inr heq)
    have hw1 : ¬ H.IsUniversal w₁ := fun h ↦
      hx ((isUniversal_join_inr (⊥ : SimpleGraph Bool) H w₁).mpr h)
    have hw2 : ¬ H.IsUniversal w₂ := fun h ↦
      hy ((isUniversal_join_inr (⊥ : SimpleGraph Bool) H w₂).mpr h)
    have hdomH : H.IsDominatingSet {w₁, w₂} := hH w₁ w₂ hw12 hw1 hw2
    have hpreR : Sum.inr ⁻¹' ({Sum.inr w₁, Sum.inr w₂} : Set (Bool ⊕ W)) = {w₁, w₂} := by
      ext w; simp
    rw [hpreR]
    exact ⟨Or.inl ⟨w₁, Set.mem_insert w₁ {w₂}⟩, Or.inr hdomH⟩

private lemma hasPairwiseNonUniversalDomination_of_inFamilyM_type0 {V : Type}
    {G : SimpleGraph V} (hG : InFamilyM G) : HasPairwiseNonUniversalDomination G := by
  refine InFamilyM.induction ?_ ?_ ?_ ?_ ?_ ?_ hG
  · intro x _ _ hx _
    exact absurd IsUniversal.top hx
  · intro x _ _ hx _
    exact absurd IsUniversal.top hx
  · intro x y hxy _ _
    have huniv : ({x, y} : Set (Fin 2)) = Set.univ := by
      ext z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    rw [huniv]
    exact (⊥ : SimpleGraph (Fin 2)).isDominatingSet_univ
  · intro _ _ _ _ ih
    exact hasPairwiseNonUniversalDomination_join_top_unit _ ih
  · intro _ _ _ _ ih
    exact hasPairwiseNonUniversalDomination_join_bot_bool _ ih
  · intro _ _ _ _ e ih
    exact (hasPairwiseNonUniversalDomination_iso_iff e).mpr ih

/-- Every graph in the recursive family satisfies pairwise non-universal domination. -/
theorem InFamilyM.hasPairwiseNonUniversalDomination {V : Type*}
    {G : SimpleGraph V} (hG : InFamilyM G) : HasPairwiseNonUniversalDomination G := by
  obtain ⟨W, instW, H, h0, ⟨e⟩⟩ := hG
  exact (hasPairwiseNonUniversalDomination_iso_iff e).mpr
    (hasPairwiseNonUniversalDomination_of_inFamilyM_type0
      ⟨W, instW, H, h0, ⟨SimpleGraph.Iso.refl⟩⟩)

private lemma connected_of_hasPairwiseNonUniversalDomination {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hW : 3 ≤ Fintype.card W) (hH : HasPairwiseNonUniversalDomination H) :
    H.Connected := by
  classical
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun a b ↦ ?_⟩
  by_contra hab
  have hab_ne : a ≠ b := fun heq ↦ hab (heq ▸ Reachable.refl a)
  have hno_univ : ∀ u : W, ¬ H.IsUniversal u := by
    intro u hu
    have hua : H.Reachable u a := by
      rcases eq_or_ne u a with rfl | hne'
      · exact Reachable.refl u
      · exact (hu hne').reachable
    have hub : H.Reachable u b := by
      rcases eq_or_ne u b with rfl | hne'
      · exact Reachable.refl u
      · exact (hu hne').reachable
    exact hab (hua.symm.trans hub)
  have hrem_pos : 1 ≤ (Finset.univ \ ({a, b} : Finset W)).card := by
    have hsub : ({a, b} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    have hpair : ({a, b} : Finset W).card ≤ 2 := (Finset.card_insert_le a {b}).trans (by simp)
    rw [Finset.card_univ] at hsd
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hrem_pos
  have hc_ne : c ≠ a ∧ c ≠ b := by
    simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hc
  rcases hc_ne with ⟨hca, hcb⟩
  by_cases hac : H.Reachable a c
  · have hbc : ¬ H.Reachable b c := fun h ↦ hab (hac.trans h.symm)
    have hdom := hH a c hca.symm (hno_univ a) (hno_univ c)
    have hb_not : b ∉ ({a, c} : Set W) := by simp [hcb.symm, hab_ne.symm]
    obtain ⟨z, hz, hadj⟩ := hdom b hb_not
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hab hadj.symm.reachable
    · exact hbc hadj.reachable
  · have hdom := hH b c hcb.symm (hno_univ b) (hno_univ c)
    have ha_not : a ∉ ({b, c} : Set W) := by simp [hca.symm, hab_ne]
    obtain ⟨z, hz, hadj⟩ := hdom a ha_not
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hab hadj.reachable
    · exact hac hadj.reachable

/-- Every graph in the recursive family of order at least `3` is connected. -/
theorem InFamilyM.connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InFamilyM G) (hV : 3 ≤ Fintype.card V) : G.Connected :=
  connected_of_hasPairwiseNonUniversalDomination G hV hG.hasPairwiseNonUniversalDomination

/-- Every finite graph satisfying pairwise non-universal domination has minmin coalition
number equal to its order. -/
theorem minCoalitionNumber_eq_card_of_hasPairwiseNonUniversalDomination
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasPairwiseNonUniversalDomination G) :
    minCoalitionNumber G = Fintype.card V := by
  classical
  refine le_antisymm (minCoalitionNumber_le_card G) ?_
  obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition G
  have hπ : G.IsCoalitionPartition π := hπ_min.isCoalitionPartition
  have hcard_one : ∀ A ∈ π.parts, A.card = 1 := by
    intro A hA
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
    by_contra hne
    by_cases huniv : ∃ u ∈ A, G.IsUniversal u
    · obtain ⟨u, huA, hu⟩ := huniv
      have hdom_sing : G.IsDominatingSet ({u} : Set V) := fun w hw ↦
        ⟨u, rfl, (hu (fun heq ↦ hw (heq ▸ rfl))).symm⟩
      have hsub : ({u} : Set V) ⊆ (A : Set V) :=
        Finset.coe_singleton u ▸ Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr huA)
      exact hne (hπ.2 A hA (hdom_sing.mono hsub))
    · push Not at huniv
      obtain ⟨x, hxA, y, hyA, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      have hdom_pair : G.IsDominatingSet {x, y} :=
        hG x y hxy (huniv x hxA) (huniv y hyA)
      have hsub : ({x, y} : Set V) ⊆ (A : Set V) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption
      exact hne (hπ.2 A hA (hdom_pair.mono hsub))
  let f : V → π.parts := fun v ↦ ⟨{v}, by
    obtain ⟨A, hA, hvA⟩ := π.exists_mem (Finset.mem_univ v)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard_one A hA)
    obtain rfl := Finset.mem_singleton.mp hvA
    exact hA⟩
  have hf : Function.Injective f := fun u v huv ↦
    Finset.singleton_injective (Subtype.ext_iff.mp huv)
  have hle : Fintype.card V ≤ π.parts.card := by
    simpa using Fintype.card_le_of_injective f hf
  omega

/-- Every graph in the recursive family of order at least `3` is connected and has minmin
coalition number equal to its order. -/
theorem InFamilyM.minCoalitionNumber_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InFamilyM G) (hV : 3 ≤ Fintype.card V) :
    G.Connected ∧ minCoalitionNumber G = Fintype.card V :=
  ⟨hG.connected hV,
    minCoalitionNumber_eq_card_of_hasPairwiseNonUniversalDomination
      hG.hasPairwiseNonUniversalDomination⟩

private lemma inFamilyM_top_of_pos :
    ∀ m : ℕ, ∀ {V : Type*} [Fintype V], Fintype.card V = m + 1 →
      InFamilyM (⊤ : SimpleGraph V)
  | 0, V, _, hcard => inFamilyM_of_card_eq_one ⊤ hcard
  | k + 1, V, _, hcard => by
    classical
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let V' := {w : V // w ≠ v}
    have hcard' : Fintype.card V' = k + 1 := by
      simp [V', Fintype.card_subtype_compl, hcard]
    have hM' : InFamilyM (⊤ : SimpleGraph V') := inFamilyM_top_of_pos k hcard'
    let eqv : V ≃ Unit ⊕ V' := {
      toFun := fun w ↦ if h : w = v then Sum.inl () else Sum.inr ⟨w, h⟩
      invFun := fun
        | Sum.inl () => v
        | Sum.inr w => w.1
      left_inv := fun w ↦ by
        dsimp only
        split_ifs <;> simp_all
      right_inv := fun
        | Sum.inl () => by simp
        | Sum.inr w => by simp [w.2] }
    have iso : (⊤ : SimpleGraph V) ≃g ((⊤ : SimpleGraph Unit).join (⊤ : SimpleGraph V')) := {
      toEquiv := eqv
      map_rel_iff' := by
        intro x y
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx hy; simp [eqv]
        · subst hx; simp [eqv, hy, Ne.symm hy]
        · subst hy; simp [eqv, hx]
        · have hx' : eqv x = Sum.inr ⟨x, hx⟩ := dite_eq_right hx
          have hy' : eqv y = Sum.inr ⟨y, hy⟩ := dite_eq_right hy
          rw [hx', hy']
          exact not_congr Subtype.ext_iff }
    exact (inFamilyM_iff_of_iso iso).mpr (inFamilyM_joinK1 hM')

private lemma hasPairwiseNonUniversalDomination_of_minCoalitionNumber_eq_card
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hV : 4 ≤ Fintype.card V)
    (hmin : minCoalitionNumber G = Fintype.card V) :
    HasPairwiseNonUniversalDomination G := by
  classical
  obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition G
  have hπ : G.IsCoalitionPartition π := hπ_min.isCoalitionPartition
  have hcard_parts : π.parts.card = Fintype.card V := hπ_card.trans hmin
  have hcard_one : ∀ A ∈ π.parts, A.card = 1 := by
    intro A₀ hA₀
    have hpos : 1 ≤ A₀.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA₀)
    by_contra hne
    obtain ⟨x₀, hx₀A₀, y₀, hy₀A₀, hxy₀⟩ := Finset.one_lt_card.mp (by omega : 1 < A₀.card)
    let rep : π.parts → V := fun A ↦ (π.nonempty_of_mem_parts A.2).choose
    have hrep_mem : ∀ A : π.parts, rep A ∈ A.1 := fun A ↦
      (π.nonempty_of_mem_parts A.2).choose_spec
    have hrep_inj : Function.Injective rep := by
      intro A B hab
      exact Subtype.ext (π.eq_of_mem_parts A.2 B.2 (hrep_mem A) (hab ▸ hrep_mem B))
    let z₀ : V := if x₀ = rep ⟨A₀, hA₀⟩ then y₀ else x₀
    have hz₀_mem : z₀ ∈ A₀ := by
      change (if x₀ = rep ⟨A₀, hA₀⟩ then y₀ else x₀) ∈ A₀
      split_ifs
      · exact hy₀A₀
      · exact hx₀A₀
    have hz₀_ne : z₀ ≠ rep ⟨A₀, hA₀⟩ := by
      change (if x₀ = rep ⟨A₀, hA₀⟩ then y₀ else x₀) ≠ rep ⟨A₀, hA₀⟩
      split_ifs with h
      · exact h ▸ hxy₀.symm
      · exact h
    have hz₀_not_range : ∀ A : π.parts, rep A ≠ z₀ := by
      intro A heq
      have hAA₀ : A.1 = A₀ := π.eq_of_mem_parts A.2 hA₀ (heq ▸ hrep_mem A) hz₀_mem
      exact hz₀_ne (heq.symm.trans (congrArg rep (Subtype.ext hAA₀)))
    let g : Option π.parts → V
      | none => z₀
      | some A => rep A
    have hg_inj : Function.Injective g := by
      rintro (_ | A) (_ | B) hab
      · rfl
      · exact absurd hab.symm (hz₀_not_range B)
      · exact absurd hab (hz₀_not_range A)
      · exact congrArg some (hrep_inj hab)
    have hle : π.parts.card + 1 ≤ Fintype.card V := by
      simpa using Fintype.card_le_of_injective g hg_inj
    omega
  have hsing_mem : ∀ v : V, ({v} : Finset V) ∈ π.parts := by
    intro v
    obtain ⟨A, hA, hvA⟩ := π.exists_mem (Finset.mem_univ v)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard_one A hA)
    obtain rfl := Finset.mem_singleton.mp hvA
    exact hA
  intro x y hxy _ _
  by_contra hndom
  have hx_mem : ({x} : Finset V) ∈ π.parts := hsing_mem x
  have hy_mem : ({y} : Finset V) ∈ π.parts := hsing_mem y
  have hne_parts : ({x} : Finset V) ≠ {y} := Finset.singleton_injective.ne hxy
  have hndom' : ¬ G.IsDominatingSet ((({x} ∪ {y} : Finset V) : Finset V) : Set V) := by
    simpa [Finset.coe_union] using hndom
  obtain ⟨hcoal', _⟩ := isCoalitionPartition_mergeParts hπ hx_mem hy_mem hne_parts hndom'
  have hle := (minCoalitionNumber_le_card_parts hcoal').trans_eq
    (card_parts_mergeParts π hx_mem hy_mem hne_parts)
  omega

private lemma exists_isUniversal_of_connected_card_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : Fintype.card V = 3) :
    ∃ v : V, G.IsUniversal v := by
  classical
  by_contra hno
  simp only [IsUniversal] at hno
  push Not at hno
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨y₀, hxy₀, hnadj_xy⟩ := hno x₀
  have hrem : (Finset.univ \ ({x₀, y₀} : Finset V)).card = 1 := by
    have hsub : ({x₀, y₀} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    have hpair : ({x₀, y₀} : Finset V).card = 2 := Finset.card_pair hxy₀
    rw [Finset.card_univ, hcard, hpair] at hsd
    omega
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hrem
  have hz₀_mem : z₀ ∈ Finset.univ \ ({x₀, y₀} : Finset V) := hz₀_eq ▸ Finset.mem_singleton_self z₀
  have hz₀_ne : z₀ ≠ x₀ ∧ z₀ ≠ y₀ := by
    simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hz₀_mem
  have hall : ∀ w : V, w = x₀ ∨ w = y₀ ∨ w = z₀ := by
    intro w
    by_cases hwx : w = x₀
    · exact Or.inl hwx
    · by_cases hwy : w = y₀
      · exact Or.inr (Or.inl hwy)
      · have hw_mem : w ∈ Finset.univ \ ({x₀, y₀} : Finset V) := by
          simp [hwx, hwy]
        rw [hz₀_eq, Finset.mem_singleton] at hw_mem
        exact Or.inr (Or.inr hw_mem)
  obtain ⟨u, hzu, hnadj_zu⟩ := hno z₀
  rcases hall u with hux | huy | huz
  · have hnadj_zx : ¬ G.Adj z₀ x₀ := hux ▸ hnadj_zu
    have hno_adj : ∀ w : V, ¬ G.Adj x₀ w := by
      intro w hadj
      rcases hall w with hwx | hwy | hwz
      · subst w; exact G.loopless.irrefl x₀ hadj
      · subst w; exact hnadj_xy hadj
      · subst w; exact hnadj_zx hadj.symm
    obtain ⟨p⟩ := hconn.preconnected x₀ y₀
    cases p with
    | nil => exact hxy₀ rfl
    | @cons _ w _ hadj _ => exact hno_adj w hadj
  · have hnadj_zy : ¬ G.Adj z₀ y₀ := huy ▸ hnadj_zu
    have hno_adj : ∀ w : V, ¬ G.Adj y₀ w := by
      intro w hadj
      rcases hall w with hwx | hwy | hwz
      · subst w; exact hnadj_xy hadj.symm
      · subst w; exact G.loopless.irrefl y₀ hadj
      · subst w; exact hnadj_zy hadj.symm
    obtain ⟨p⟩ := hconn.preconnected y₀ x₀
    cases p with
    | nil => exact hxy₀.symm rfl
    | @cons _ w _ hadj _ => exact hno_adj w hadj
  · exact hzu huz.symm

private lemma inFamilyM_of_connected_card_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : Fintype.card V = 3) :
    InFamilyM G := by
  classical
  obtain ⟨v, hv⟩ := exists_isUniversal_of_connected_card_three G hconn hcard
  let V' := {w : V // w ≠ v}
  let G' := G.induce {w : V | w ≠ v}
  have hcard' : Fintype.card V' = 2 := by
    simp [V', Fintype.card_subtype_compl, hcard]
  have hM' : InFamilyM G' := inFamilyM_of_card_eq_two G' hcard'
  let eqv : V ≃ Unit ⊕ V' := {
    toFun := fun w ↦ if h : w = v then Sum.inl () else Sum.inr ⟨w, h⟩
    invFun := fun
      | Sum.inl () => v
      | Sum.inr w => w.1
    left_inv := fun w ↦ by
      dsimp only
      split_ifs <;> simp_all
    right_inv := fun
      | Sum.inl () => by simp
      | Sum.inr w => by simp [w.2] }
  have iso : G ≃g ((⊤ : SimpleGraph Unit).join G') := {
    toEquiv := eqv
    map_rel_iff' := by
      intro x y
      by_cases hx : x = v <;> by_cases hy : y = v
      · subst hx hy; simp [eqv]
      · subst hx; simp [eqv, hy, hv (Ne.symm hy)]
      · subst hy; simp [eqv, hx, (hv (Ne.symm hx)).symm]
      · simp [eqv, hx, hy, G'] }
  exact (inFamilyM_iff_of_iso iso).mpr (inFamilyM_joinK1 hM')

private lemma inFamilyM_of_minCoalitionNumber_eq_card_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.Connected → 3 ≤ n →
        minCoalitionNumber G = n → InFamilyM G := by
  refine Nat.strongRecOn (motive := fun k ↦
    ∀ {V : Type _} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = k → G.Connected → 3 ≤ k →
        minCoalitionNumber G = k → InFamilyM G) n fun m ih V _ G hcard hconn hm hmin ↦ ?_
  classical
  by_cases hm3 : m = 3
  · exact inFamilyM_of_connected_card_three G hconn (hcard.trans hm3)
  · have hm4 : 4 ≤ m := by omega
    have hdom : HasPairwiseNonUniversalDomination G :=
      hasPairwiseNonUniversalDomination_of_minCoalitionNumber_eq_card G
        (hcard ▸ hm4) (hmin.trans hcard.symm)
    by_cases htop : G = ⊤
    · subst htop
      obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨m - 1, by omega⟩
      exact inFamilyM_top_of_pos k hk
    · have hex_nu : ∃ v : V, ¬ G.IsUniversal v := by
        simpa [eq_top_iff_forall_isUniversal] using htop
      obtain ⟨v, hv⟩ := hex_nu
      let S : Finset V := Finset.univ.filter fun w : V ↦ w ≠ v ∧ ¬ G.Adj v w
      have hS_pos : 1 ≤ S.card := by
        have hv' := hv
        rw [IsUniversal] at hv'
        push Not at hv'
        obtain ⟨w₀, hvw₀, hnadj⟩ := hv'
        exact Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hvw₀.symm, hnadj⟩⟩
      have hS_le : S.card ≤ 1 := by
        by_contra hlt
        obtain ⟨x, hxS, y, hyS, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        obtain ⟨_, hxv, hnvx⟩ := Finset.mem_filter.mp hxS
        obtain ⟨_, hyv, hnvy⟩ := Finset.mem_filter.mp hyS
        have hnx_univ : ¬ G.IsUniversal x := fun hx_u ↦ hnvx (hx_u hxv).symm
        have hny_univ : ¬ G.IsUniversal y := fun hy_u ↦ hnvy (hy_u hyv).symm
        have hdom_xy := hdom x y hxy hnx_univ hny_univ
        have hv_not : v ∉ ({x, y} : Set V) := by simp [hxv.symm, hyv.symm]
        obtain ⟨z, hz, hadj⟩ := hdom_xy v hv_not
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hnvx hadj
        · exact hnvy hadj
      obtain ⟨v', hv'S⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      have hv'_mem : v' ∈ S := hv'S ▸ Finset.mem_singleton_self v'
      obtain ⟨_, hv'v, hnvv'⟩ := Finset.mem_filter.mp hv'_mem
      have hnv'v : ¬ G.Adj v' v := fun h ↦ hnvv' h.symm
      have hS_iff : ∀ w : V, (w ≠ v ∧ ¬ G.Adj v w) ↔ w = v' := by
        intro w
        have hmem : w ∈ S ↔ w = v' := by rw [hv'S, Finset.mem_singleton]
        simpa [S] using hmem
      have hv'_adj : ∀ u : V, G.Adj v u → G.Adj v' u := by
        intro u hvu
        by_cases hu_univ : G.IsUniversal u
        · have huv' : u ≠ v' := fun heq ↦ hnvv' (heq ▸ hvu)
          exact (hu_univ huv').symm
        · have huv : u ≠ v := hvu.ne.symm
          have hv'u : v' ≠ u := fun heq ↦ hnvv' (heq ▸ hvu)
          have hdom_uv := hdom u v huv hu_univ hv
          have hv'_not : v' ∉ ({u, v} : Set V) := by simp [hv'u, hv'v]
          obtain ⟨z, hz, hadj⟩ := hdom_uv v' hv'_not
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact hadj
          · exact absurd hadj hnv'v
      let N := G.neighborSet v
      let G' := G.induce N
      have hcases : ∀ w : V, w = v ∨ w = v' ∨ w ∈ N := by
        intro w
        by_cases hwv : w = v
        · exact Or.inl hwv
        · by_cases hadj : G.Adj v w
          · exact Or.inr (Or.inr hadj)
          · exact Or.inr (Or.inl ((hS_iff w).mp ⟨hwv, hadj⟩))
      let eqv : V ≃ Bool ⊕ N := {
        toFun := fun w ↦
          if h1 : w = v then Sum.inl false
          else if h2 : w = v' then Sum.inl true
          else Sum.inr ⟨w, by
            rcases hcases w with rfl | rfl | hwN
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact hwN⟩
        invFun := fun
          | Sum.inl false => v
          | Sum.inl true => v'
          | Sum.inr u => u.1
        left_inv := fun w ↦ by
          dsimp only
          split_ifs <;> simp_all
        right_inv := fun
          | Sum.inl false => by simp
          | Sum.inl true => by simp [hv'v]
          | Sum.inr ⟨u, hu⟩ => by
            have huv : u ≠ v := hu.ne.symm
            have huv' : u ≠ v' := fun heq ↦ hnvv' (heq ▸ hu)
            simp [huv, huv'] }
      have heqv_v : eqv v = Sum.inl false := dite_eq_left rfl
      have heqv_v' : eqv v' = Sum.inl true := by simp [eqv, hv'v]
      have heqv_N : ∀ {w : V} (hw : w ∈ N), eqv w = Sum.inr ⟨w, hw⟩ := by
        intro w hw
        have h1 : w ≠ v := hw.ne.symm
        have h2 : w ≠ v' := fun h ↦ hnvv' (h ▸ hw)
        simp [eqv, h1, h2]
      have iso : G ≃g ((⊥ : SimpleGraph Bool).join G') := {
        toEquiv := eqv
        map_rel_iff' := by
          intro x y
          rcases hcases x with rfl | rfl | hxN <;> rcases hcases y with rfl | rfl | hyN
          · rw [heqv_v]; simp
          · rw [heqv_v, heqv_v']; simp [hnvv']
          · rw [heqv_v, heqv_N hyN]; simp only [join_adj_inl_inr, true_iff]; exact hyN
          · rw [heqv_v', heqv_v]; simp [hnv'v]
          · rw [heqv_v']; simp
          · rw [heqv_v', heqv_N hyN]; simp only [join_adj_inl_inr, true_iff]
            exact hv'_adj y hyN
          · rw [heqv_N hxN, heqv_v]; simp only [join_adj_inr_inl, true_iff]; exact hxN.symm
          · rw [heqv_N hxN, heqv_v']; simp only [join_adj_inr_inl, true_iff]
            exact (hv'_adj x hxN).symm
          · rw [heqv_N hxN, heqv_N hyN]; rfl }
      have hcard_sum : Fintype.card V = 2 + Fintype.card N := by
        simpa using Fintype.card_congr eqv
      have hcard' : Fintype.card N = m - 2 := by omega
      have hM' : InFamilyM G' := by
        by_cases hm6 : m - 2 = 2
        · exact inFamilyM_of_card_eq_two G' (hcard'.trans hm6)
        · have hm3' : 3 ≤ m - 2 := by omega
          have hdom' : HasPairwiseNonUniversalDomination G' := by
            intro x y hxy hx' hy'
            have hxy1 : x.1 ≠ y.1 := Subtype.ext_iff.ne.mp hxy
            have hx_nu : ¬ G.IsUniversal x.1 := fun hx_u ↦
              hx' fun z hxz ↦ hx_u (Subtype.ext_iff.ne.mp hxz)
            have hy_nu : ¬ G.IsUniversal y.1 := fun hy_u ↦
              hy' fun z hyz ↦ hy_u (Subtype.ext_iff.ne.mp hyz)
            have hdom_xy := hdom x.1 y.1 hxy1 hx_nu hy_nu
            intro z hz
            have hz1 : z.1 ∉ ({x.1, y.1} : Set V) := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨fun h ↦ hz (by simp [Subtype.ext h]),
                fun h ↦ hz (by simp [Subtype.ext h])⟩
            obtain ⟨w, hw, hadj⟩ := hdom_xy z.1 hz1
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with hwx | hwy
            · exact ⟨x, Set.mem_insert x {y}, by simpa [G', hwx] using hadj⟩
            · exact ⟨y, Set.mem_insert_of_mem x rfl, by simpa [G', hwy] using hadj⟩
          have hconn' : G'.Connected :=
            connected_of_hasPairwiseNonUniversalDomination G' (hcard' ▸ hm3') hdom'
          have hmin' : minCoalitionNumber G' = m - 2 :=
            (minCoalitionNumber_eq_card_of_hasPairwiseNonUniversalDomination hdom').trans hcard'
          exact ih (m - 2) (by omega) hcard' hconn' hm3' hmin'
      exact (inFamilyM_iff_of_iso iso).mpr (inFamilyM_joinK2Compl hM')

/-- A connected finite graph of order `n ≥ 3` has minmin coalition number `n` if and only if
it belongs to the recursive family. -/
theorem minCoalitionNumber_eq_card_iff_inFamilyM {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hV : 3 ≤ Fintype.card V) :
    minCoalitionNumber G = Fintype.card V ↔ InFamilyM G :=
  ⟨fun hmin ↦ inFamilyM_of_minCoalitionNumber_eq_card_aux (Fintype.card V) rfl hconn hV hmin,
    fun hM ↦ (hM.minCoalitionNumber_eq hV).2⟩

end FamilyM

end Papers.arxiv_2307_01222

end
