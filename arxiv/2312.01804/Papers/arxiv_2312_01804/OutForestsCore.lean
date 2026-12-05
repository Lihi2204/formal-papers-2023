module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Structural Core and Subtree DP Recurrences on Out-Forests (Theorem 8)

This module formalizes the mathematical core of **Theorem 8 (`th:same-tree-const-MINMAX`)** of
arXiv:2312.01804:

1. The **depth-at-most-`k` preprocessing lemma** (`main.tex:829-832`): in any out-forest, every
   allocation can be transformed without increasing any agent's dissatisfaction into an allocation
   assigning only vertices of depth at most `k`.
2. The **exact subtree dissatisfaction-profile DP recurrences** (`ProfileSet`): Minkowski sum
   across pairwise-disjoint child subtrees and root transition for `T_u = succClosed G u`.

## Main definitions

* `Papers.arxiv_2312_01804.vertexDepth`: depth of a vertex in an out-forest (`|pred[v]|`).
* `Papers.arxiv_2312_01804.IsSuccClosed`: successor-closed subset of vertices.
* `Papers.arxiv_2312_01804.subDissat`, `Papers.arxiv_2312_01804.ProfileSet`: dissatisfaction
  profiles achievable on a successor-closed subset `S`.

## Main results

* `Papers.arxiv_2312_01804.outForest_exists_le_depth_le`: depth-at-most-`k` preprocessing lemma.
* `Papers.arxiv_2312_01804.mem_profileSet_union_iff`,
  `Papers.arxiv_2312_01804.mem_profileSet_succClosed_iff`: exact DP recurrences.
-/

public section

namespace Papers.arxiv_2312_01804

/-! ### Out-Forest Tree Structure and Depth-at-Most-`k` Preprocessing -/

section OutForestMath

variable {V : Type*} [Fintype V]

/-- Depth of a vertex `v` in an out-forest: the number of vertices in `predClosed G v` (which
equals the number of vertices on the unique maximal directed path ending at `v`). -/
noncomputable def vertexDepth (G : Digraph V) (v : V) : ℕ :=
  (predClosed G v).card

omit [Fintype V] in
private theorem exists_pred_adj_of_strictReaches [Finite V] {G : Digraph V} (hDAG : IsDAG G)
    {x v : V} (hst : StrictReaches G x v) : ∃ p : V, Reaches G x p ∧ G.Adj p v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ n (u : V), (succClosed G u).card = n → StrictReaches G u v →
      ∃ p : V, Reaches G u p ∧ G.Adj p v from
    this (succClosed G x).card x rfl hst
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hcard hst_u
    obtain ⟨w, huw, hwv⟩ := strictReaches_iff_exists_adj_reaches.mp hst_u
    by_cases hweq : w = v
    · exact ⟨u, reaches_refl G u, hweq ▸ huw⟩
    · have hssub : succClosed G w ⊂ succClosed G u := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => mem_succClosed.mpr
          (reaches_trans (reaches_single huw) (mem_succClosed.mp hz)), fun heq => ?_⟩
        have hu_mem : u ∈ succClosed G w := heq ▸ mem_succClosed.mpr (reaches_refl G u)
        exact isDAG_iff.mp hDAG u (strictReaches_of_strictReaches_of_reaches
          (strictReaches_single huw) (mem_succClosed.mp hu_mem))
      obtain ⟨p, hwp, hpv⟩ := ih (succClosed G w).card (hcard ▸ Finset.card_lt_card hssub) w rfl
        ((strictReaches_iff_ne_and_reaches hDAG).mpr ⟨hweq, hwv⟩)
      exact ⟨p, reaches_trans (reaches_single huw) hwp, hpv⟩

/-- In an out-forest, if both `u` and `w` reach `v`, then `u` and `w` are comparable. -/
theorem outForest_pred_comparable {G : Digraph V} (hG : IsOutForest G) {u w v : V}
    (huv : Reaches G u v) (hwv : Reaches G w v) :
    Reaches G u w ∨ Reaches G w u := by
  classical
  have hDAG := (isOutForest_iff.mp hG).1
  have hmax1 := maxInDegreeLe_iff.mp (isOutForest_iff.mp hG).2
  have huniq : ∀ x y z : V, G.Adj x z → G.Adj y z → x = y := by
    intro x y z hxz hyz
    by_contra hne
    have hsub : ({x, y} : Finset V) ⊆ inNeighbors G z := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_inNeighbors.mpr hxz
      · exact mem_inNeighbors.mpr hyz
    have h2 : 2 ≤ (inNeighbors G z).card :=
      (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have h1 : (inNeighbors G z).card ≤ 1 := by
      rw [← inDegree_eq_card_inNeighbors]; exact hmax1 z
    omega
  suffices ∀ n (v : V), (predClosed G v).card = n →
      ∀ u w, Reaches G u v → Reaches G w v → Reaches G u w ∨ Reaches G w u from
    this (predClosed G v).card v rfl u w huv hwv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hcard u w huv hwv
    by_cases huv_eq : u = v
    · subst huv_eq; exact Or.inr hwv
    · by_cases hwv_eq : w = v
      · subst hwv_eq; exact Or.inl huv
      · obtain ⟨pu, hupu, hpuv⟩ := exists_pred_adj_of_strictReaches hDAG
          ((strictReaches_iff_ne_and_reaches hDAG).mpr ⟨huv_eq, huv⟩)
        obtain ⟨pw, hwpw, hpwv⟩ := exists_pred_adj_of_strictReaches hDAG
          ((strictReaches_iff_ne_and_reaches hDAG).mpr ⟨hwv_eq, hwv⟩)
        have hp_eq : pu = pw := huniq pu pw v hpuv hpwv
        subst hp_eq
        have hssub : predClosed G pu ⊂ predClosed G v := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => mem_predClosed.mpr
            (reaches_trans (mem_predClosed.mp hx) (reaches_single hpuv)), fun heq => ?_⟩
          have hv_mem : v ∈ predClosed G pu :=
            heq ▸ mem_predClosed.mpr (reaches_refl G v)
          exact isDAG_iff.mp hDAG v (strictReaches_of_reaches_of_strictReaches
            (mem_predClosed.mp hv_mem) (strictReaches_single hpuv))
        have hlt : (predClosed G pu).card < n := hcard ▸ Finset.card_lt_card hssub
        exact ih (predClosed G pu).card hlt pu rfl u w hupu hwpw

/-- In an out-forest, `predClosed G v` is always a chain. -/
theorem outForest_isChain_predClosed {G : Digraph V} (hG : IsOutForest G) (v : V) :
    IsChain G (predClosed G v) := by
  rw [isChain_iff]
  intro u hu w hw
  exact outForest_pred_comparable hG (mem_predClosed.mp hu) (mem_predClosed.mp hw)

/-- **Depth-at-most-`k` preprocessing lemma (`main.tex:829-832`)**: in any finite out-forest `G`,
any allocation `π` for `k` agents can be transformed without increasing any agent's dissatisfaction
into an allocation `π'` assigning only vertices of depth `vertexDepth G v ≤ k`. -/
theorem outForest_exists_le_depth_le {G : Digraph V} (hG : IsOutForest G) {k : ℕ}
    (π : Allocation V k) :
    ∃ π' : Allocation V k,
      (∀ i : Fin k, dissatisfaction G π' i ≤ dissatisfaction G π i) ∧
      (∀ i : Fin k, ∀ v ∈ π'.items i, vertexDepth G v ≤ k) := by
  classical
  have hDAG := (isOutForest_iff.mp hG).1
  let reduceAlloc (π₀ : Allocation V k) : Allocation V k :=
    { items := fun i => antichainReduce G (π₀.items i)
      pairwiseDisjoint := fun a b hab =>
        (π₀.pairwiseDisjoint a b hab).mono (antichainReduce_subset G _)
          (antichainReduce_subset G _) }
  have hred_diss : ∀ (π₀ : Allocation V k) (i : Fin k),
      dissatisfaction G (reduceAlloc π₀) i = dissatisfaction G π₀ i := fun π₀ i => by
    rw [dissatisfaction_eq_card_sdiff, dissatisfaction_eq_card_sdiff]
    dsimp only [reduceAlloc]
    rw [dominatedSet_antichainReduce hDAG]
  suffices ∀ (M : ℕ) (π₀ : Allocation V k),
      (∀ i : Fin k, IsAntichain G (π₀.items i)) →
      (∑ i : Fin k, ∑ v ∈ π₀.items i, vertexDepth G v) ≤ M →
      ∃ π' : Allocation V k,
        (∀ i : Fin k, dissatisfaction G π' i ≤ dissatisfaction G π₀ i) ∧
        (∀ i : Fin k, ∀ v ∈ π'.items i, vertexDepth G v ≤ k) by
    let πA := reduceAlloc π
    have hdisjA : ∀ i : Fin k, IsAntichain G (πA.items i) := fun i =>
      isAntichain_antichainReduce hDAG (π.items i)
    obtain ⟨π', hle, hdep⟩ := this _ πA hdisjA le_rfl
    refine ⟨π', fun i => (hle i).trans (le_of_eq (hred_diss π i)), hdep⟩
  intro M
  induction M with
  | zero =>
    intro π₀ _ hsum
    refine ⟨π₀, fun _ => le_rfl, fun i v hv => ?_⟩
    have hpos : 0 < vertexDepth G v :=
      Finset.card_pos.mpr ⟨v, mem_predClosed.mpr (reaches_refl G v)⟩
    have hv_le : vertexDepth G v ≤ ∑ j : Fin k, ∑ u ∈ π₀.items j, vertexDepth G u := by
      calc vertexDepth G v ≤ ∑ u ∈ π₀.items i, vertexDepth G u :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
        _ ≤ ∑ j : Fin k, ∑ u ∈ π₀.items j, vertexDepth G u :=
            Finset.single_le_sum (f := fun j => ∑ u ∈ π₀.items j, vertexDepth G u)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ M ih =>
    intro π₀ hanti hsum
    by_cases hall : ∀ i : Fin k, ∀ v ∈ π₀.items i, vertexDepth G v ≤ k
    · exact ⟨π₀, fun _ => le_rfl, hall⟩
    · push Not at hall
      obtain ⟨i₀, w, hw_mem, hw_gt⟩ := hall
      have hcard_inter : ∀ j : Fin k, (π₀.items j ∩ predClosed G w).card ≤ 1 := by
        intro j
        by_contra hgt1
        have hgt1' : 1 < (π₀.items j ∩ predClosed G w).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1'
        have hcomp := outForest_pred_comparable hG
          (mem_predClosed.mp (Finset.mem_inter.mp ha).2)
          (mem_predClosed.mp (Finset.mem_inter.mp hb).2)
        rcases hcomp with h | h
        · exact (isAntichain_iff.mp (hanti j)) a (Finset.mem_inter.mp ha).1
            b (Finset.mem_inter.mp hb).1 hab h
        · exact (isAntichain_iff.mp (hanti j)) b (Finset.mem_inter.mp hb).1
            a (Finset.mem_inter.mp ha).1 hab.symm h
      let allocPred := Finset.univ.biUnion fun j : Fin k => π₀.items j ∩ predClosed G w
      have halloc_card : allocPred.card ≤ k := by
        calc allocPred.card
            ≤ ∑ j : Fin k, (π₀.items j ∩ predClosed G w).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ => hcard_inter j
          _ = k := by simp
      have hdiff_ne : (predClosed G w \ allocPred).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : allocPred ⊆ predClosed G w := by
          intro x hx; obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_inter.mp hmem).2
        rw [Finset.card_sdiff_of_subset hsub]
        change 0 < vertexDepth G w - allocPred.card
        omega
      obtain ⟨v, hv_diff⟩ := hdiff_ne
      obtain ⟨hv_pred, hv_notalloc⟩ := Finset.mem_sdiff.mp hv_diff
      have hv_reach_w : Reaches G v w := mem_predClosed.mp hv_pred
      have hv_unalloc : ∀ j : Fin k, v ∉ π₀.items j := fun j hj =>
        hv_notalloc (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr ⟨hj, hv_pred⟩⟩)
      have hv_ne_w : v ≠ w := fun heq => hv_unalloc i₀ (heq ▸ hw_mem)
      have hv_depth_lt : vertexDepth G v < vertexDepth G w := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro x hx; exact mem_predClosed.mpr (reaches_trans (mem_predClosed.mp hx) hv_reach_w)
        · intro heq
          have hw_in : w ∈ predClosed G v := heq ▸ mem_predClosed.mpr (reaches_refl G w)
          exact hv_ne_w (hDAG.antisymm hv_reach_w (mem_predClosed.mp hw_in))
      let π₁ : Allocation V k :=
        { items := fun j => if j = i₀ then insert v (π₀.items i₀ \ succClosed G v) else π₀.items j
          pairwiseDisjoint := fun a b hab => by
            by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;> simp only [ha, hb, ↓reduceIte]
            · exact absurd (ha.trans hb.symm) hab
            · rw [Finset.disjoint_insert_left]
              exact ⟨hv_unalloc b, (π₀.pairwiseDisjoint a b hab).mono_left
                (ha ▸ Finset.sdiff_subset)⟩
            · rw [Finset.disjoint_insert_right]
              exact ⟨hv_unalloc a, (π₀.pairwiseDisjoint a b hab).mono_right
                (hb ▸ Finset.sdiff_subset)⟩
            · exact π₀.pairwiseDisjoint a b hab }
      have hdom_sub : ∀ j : Fin k, dominatedSet G (π₀.items j) ⊆ dominatedSet G (π₁.items j) := by
        intro j x hx
        obtain ⟨u, hu, hux⟩ := mem_dominatedSet.mp hx
        dsimp only [π₁]
        by_cases hj : j = i₀
        · subst hj
          by_cases huv : Reaches G v u
          · exact mem_dominatedSet.mpr ⟨v, by simp, reaches_trans huv hux⟩
          · exact mem_dominatedSet.mpr
              ⟨u, by simp [Finset.mem_sdiff, mem_succClosed, hu, huv], hux⟩
        · exact mem_dominatedSet.mpr ⟨u, by simp [hj, hu], hux⟩
      have hdiss_le1 : ∀ j : Fin k, dissatisfaction G π₁ j ≤ dissatisfaction G π₀ j := fun j => by
        rw [dissatisfaction_eq_card_sdiff, dissatisfaction_eq_card_sdiff]
        exact Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl (hdom_sub j))
      let π₂ := reduceAlloc π₁
      have hsum_lt : (∑ j : Fin k, ∑ u ∈ π₂.items j, vertexDepth G u) <
          (∑ j : Fin k, ∑ u ∈ π₀.items j, vertexDepth G u) := by
        have h21 : (∑ j : Fin k, ∑ u ∈ π₂.items j, vertexDepth G u) ≤
            (∑ j : Fin k, ∑ u ∈ π₁.items j, vertexDepth G u) :=
          Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum_of_subset (antichainReduce_subset G (π₁.items j))
        have h10 : (∑ u ∈ π₁.items i₀, vertexDepth G u) <
            (∑ u ∈ π₀.items i₀, vertexDepth G u) := by
          have hw_in_succ : w ∈ succClosed G v := mem_succClosed.mpr hv_reach_w
          have hv_not_sdiff : v ∉ π₀.items i₀ \ succClosed G v :=
            fun h => hv_unalloc i₀ (Finset.mem_sdiff.mp h).1
          have hsub_er : π₀.items i₀ \ succClosed G v ⊆ (π₀.items i₀).erase w := by
            intro x hx
            obtain ⟨hx0, hxn⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_erase.mpr ⟨fun h => hxn (h ▸ hw_in_succ), hx0⟩
          have hle_er : ∑ u ∈ π₀.items i₀ \ succClosed G v, vertexDepth G u ≤
              ∑ u ∈ (π₀.items i₀).erase w, vertexDepth G u :=
            Finset.sum_le_sum_of_subset hsub_er
          have hsum_i₀ : ∑ u ∈ π₀.items i₀, vertexDepth G u =
              vertexDepth G w + ∑ u ∈ (π₀.items i₀).erase w, vertexDepth G u :=
            (Finset.add_sum_erase (π₀.items i₀) _ hw_mem).symm
          dsimp only [π₁]
          rw [ite_eq_left rfl, Finset.sum_insert hv_not_sdiff, hsum_i₀]
          omega
        have hsum_strict : (∑ j : Fin k, ∑ u ∈ π₁.items j, vertexDepth G u) <
            (∑ j : Fin k, ∑ u ∈ π₀.items j, vertexDepth G u) := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i₀, Finset.mem_univ i₀, h10⟩
          by_cases hj : j = i₀
          · subst hj; exact h10.le
          · simp [π₁, hj]
        exact lt_of_le_of_lt h21 hsum_strict
      obtain ⟨π', hle', hdep'⟩ :=
        ih π₂ (fun j => isAntichain_antichainReduce hDAG (π₁.items j)) (by omega)
      refine ⟨π', fun j => ?_, hdep'⟩
      calc dissatisfaction G π' j ≤ dissatisfaction G π₂ j := hle' j
        _ = dissatisfaction G π₁ j := hred_diss π₁ j
        _ ≤ dissatisfaction G π₀ j := hdiss_le1 j

/-! ### Subtree Dissatisfaction Profiles and Exact DP Recurrences -/

/-- A subset `S ⊆ V` is successor-closed if every vertex reachable from `S` lies in `S`. -/
def IsSuccClosed (G : Digraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, succClosed G u ⊆ S

/-- Dissatisfaction of agent `j` restricted to the induced subgraph on `S`. -/
noncomputable def subDissat (G : Digraph V) (S : Finset V) {k : ℕ}
    (π : Allocation V k) (j : Fin k) : ℕ := by
  classical exact (S \ (π.items j ∩ S).biUnion (succClosed G)).card

/-- The set of all `k`-tuples of dissatisfactions achievable on `S` by some allocation on `V`. -/
def ProfileSet (G : Digraph V) (k : ℕ) (S : Finset V) : Set (Fin k → ℕ) :=
  {d | ∃ π : Allocation V k, ∀ j : Fin k, subDissat G S π j = d j}

/-- Every entry of any achievable dissatisfaction profile on `S` is at most `|V|`. -/
theorem le_card_of_mem_profileSet {G : Digraph V} {k : ℕ} {S : Finset V} {d : Fin k → ℕ}
    (hd : d ∈ ProfileSet G k S) (j : Fin k) : d j ≤ Fintype.card V := by
  classical
  obtain ⟨π, hπ⟩ := hd
  rw [← hπ j]
  exact Finset.card_le_univ _

/-- On `Finset.univ`, `subDissat` agrees with `dissatisfaction`. -/
theorem subDissat_univ (G : Digraph V) {k : ℕ} (π : Allocation V k) (j : Fin k) :
    subDissat G Finset.univ π j = dissatisfaction G π j := by
  classical
  simp only [subDissat, Finset.inter_univ, dissatisfaction_eq_card_sdiff, dominatedSet_eq_biUnion]

/-- `MinMaxFeasible` holds iff `ProfileSet G k Finset.univ` contains a profile bounded by `d`. -/
theorem minMaxFeasible_iff_exists_profile (G : Digraph V) (k d : ℕ) :
    MinMaxFeasible G k d ↔ ∃ prof ∈ ProfileSet G k Finset.univ, ∀ j : Fin k, prof j ≤ d := by
  rw [minMaxFeasible_iff]
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨fun j => dissatisfaction G π j, ⟨π, fun j => subDissat_univ G π j⟩, hπ⟩
  · rintro ⟨prof, ⟨π, hπ⟩, hle⟩
    exact ⟨π, fun j => by rw [← subDissat_univ G π j, hπ j]; exact hle j⟩

/-- `succClosed G u` is always successor-closed. -/
theorem isSuccClosed_succClosed (G : Digraph V) (u : V) :
    IsSuccClosed G (succClosed G u) := by
  intro v hv w hw
  exact mem_succClosed.mpr (reaches_trans (mem_succClosed.mp hv) (mem_succClosed.mp hw))

/-- The empty set is successor-closed. -/
theorem isSuccClosed_empty (G : Digraph V) : IsSuccClosed G ∅ :=
  fun _ h => absurd h (Finset.notMem_empty _)

/-- The only profile achievable on `∅` is the all-zero tuple. -/
theorem mem_profileSet_empty_iff (G : Digraph V) (k : ℕ) (d : Fin k → ℕ) :
    d ∈ ProfileSet G k ∅ ↔ ∀ j : Fin k, d j = 0 := by
  classical
  constructor
  · rintro ⟨π, hπ⟩ j; rw [← hπ j]; simp [subDissat]
  · intro h0
    refine ⟨{ items := fun _ => ∅
              pairwiseDisjoint := fun _ _ _ => Finset.disjoint_empty_left _ }, fun j => ?_⟩
    simp [subDissat, h0 j]

variable [DecidableEq V]

private theorem subDissat_eq (G : Digraph V) (S : Finset V) {k : ℕ}
    (π : Allocation V k) (j : Fin k) :
    subDissat G S π j = (S \ (π.items j ∩ S).biUnion (succClosed G)).card := by
  unfold subDissat
  congr 1
  ext x
  simp

/-- The union of two successor-closed subsets is successor-closed. -/
theorem isSuccClosed_union {G : Digraph V} {S₁ S₂ : Finset V}
    (h₁ : IsSuccClosed G S₁) (h₂ : IsSuccClosed G S₂) :
    IsSuccClosed G (S₁ ∪ S₂) := by
  intro u hu w hw
  rcases Finset.mem_union.mp hu with h | h
  · exact Finset.mem_union_left _ (h₁ u h hw)
  · exact Finset.mem_union_right _ (h₂ u h hw)

/-- **DP Recurrence 1 (Disjoint union / Minkowski sum)**: for disjoint successor-closed subsets
`S₁, S₂`, the achievable dissatisfaction profiles on `S₁ ∪ S₂` are precisely the pointwise sums of
profiles on `S₁` and `S₂`. -/
theorem mem_profileSet_union_iff {G : Digraph V} {k : ℕ} {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (h₁ : IsSuccClosed G S₁) (h₂ : IsSuccClosed G S₂)
    (d : Fin k → ℕ) :
    d ∈ ProfileSet G k (S₁ ∪ S₂) ↔
      ∃ d₁ ∈ ProfileSet G k S₁, ∃ d₂ ∈ ProfileSet G k S₂, ∀ j : Fin k, d j = d₁ j + d₂ j := by
  have hsub_split : ∀ (π : Allocation V k) (j : Fin k),
      subDissat G (S₁ ∪ S₂) π j = subDissat G S₁ π j + subDissat G S₂ π j := by
    intro π j
    set D₁ := (π.items j ∩ S₁).biUnion (succClosed G)
    set D₂ := (π.items j ∩ S₂).biUnion (succClosed G)
    have hD₁_sub : D₁ ⊆ S₁ := by
      intro x hx; obtain ⟨u, hu, hux⟩ := Finset.mem_biUnion.mp hx
      exact h₁ u (Finset.mem_inter.mp hu).2 hux
    have hD₂_sub : D₂ ⊆ S₂ := by
      intro x hx; obtain ⟨u, hu, hux⟩ := Finset.mem_biUnion.mp hx
      exact h₂ u (Finset.mem_inter.mp hu).2 hux
    have hdom_un : (π.items j ∩ (S₁ ∪ S₂)).biUnion (succClosed G) = D₁ ∪ D₂ := by
      rw [Finset.inter_union_distrib_left, Finset.union_biUnion]
    have hsdiff_eq : (S₁ ∪ S₂) \ (D₁ ∪ D₂) = (S₁ \ D₁) ∪ (S₂ \ D₂) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hnd⟩
        · exact Or.inl ⟨hx1, fun h => hnd (Or.inl h)⟩
        · exact Or.inr ⟨hx2, fun h => hnd (Or.inr h)⟩
      · rintro (⟨hx1, hnd1⟩ | ⟨hx2, hnd2⟩)
        · refine ⟨Or.inl hx1, fun h => ?_⟩
          rcases h with h | h
          · exact hnd1 h
          · exact Finset.disjoint_left.mp hdisj hx1 (hD₂_sub h)
        · refine ⟨Or.inr hx2, fun h => ?_⟩
          rcases h with h | h
          · exact Finset.disjoint_left.mp hdisj (hD₁_sub h) hx2
          · exact hnd2 h
    have hdisj_sdiff : Disjoint (S₁ \ D₁) (S₂ \ D₂) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    rw [subDissat_eq, subDissat_eq, subDissat_eq, hdom_un, hsdiff_eq]
    exact Finset.card_union_of_disjoint hdisj_sdiff
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨fun j => subDissat G S₁ π j, ⟨π, fun _ => rfl⟩,
      fun j => subDissat G S₂ π j, ⟨π, fun _ => rfl⟩,
      fun j => by rw [← hπ j, hsub_split π j]⟩
  · rintro ⟨d₁, ⟨π₁, hπ₁⟩, d₂, ⟨π₂, hπ₂⟩, hsum⟩
    let π : Allocation V k :=
      { items := fun j => (π₁.items j ∩ S₁) ∪ (π₂.items j ∩ S₂)
        pairwiseDisjoint := fun a b hab => by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨(π₁.pairwiseDisjoint a b hab).mono Finset.inter_subset_left
              Finset.inter_subset_left,
            hdisj.mono Finset.inter_subset_right Finset.inter_subset_right⟩,
            ⟨hdisj.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
            (π₂.pairwiseDisjoint a b hab).mono Finset.inter_subset_left
              Finset.inter_subset_left⟩⟩ }
    refine ⟨π, fun j => ?_⟩
    rw [hsub_split π j, hsum j, ← hπ₁ j, ← hπ₂ j]
    have h1eq' : π.items j ∩ S₁ = π₁.items j ∩ S₁ := by
      ext x; simp only [π, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨⟨hx, _⟩ | ⟨_, hx2⟩, hx1⟩
        · exact ⟨hx, hx1⟩
        · exact absurd hx2 (Finset.disjoint_left.mp hdisj hx1)
      · rintro ⟨hx, hx1⟩; exact ⟨Or.inl ⟨hx, hx1⟩, hx1⟩
    have h2eq' : π.items j ∩ S₂ = π₂.items j ∩ S₂ := by
      ext x; simp only [π, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨⟨_, hx1⟩ | ⟨hx, _⟩, hx2⟩
        · exact absurd hx2 (Finset.disjoint_left.mp hdisj hx1)
        · exact ⟨hx, hx2⟩
      · rintro ⟨hx, hx2⟩; exact ⟨Or.inr ⟨hx, hx2⟩, hx2⟩
    rw [subDissat_eq, subDissat_eq, subDissat_eq, subDissat_eq, h1eq', h2eq']

/-- In an out-forest, the subtrees `succClosed G v` of distinct out-neighbors of `u` are pairwise
disjoint, do not contain `u`, and cover `succClosed G u \ {u}`. -/
theorem outForest_succClosed_decomp {G : Digraph V} (hG : IsOutForest G) (u : V) :
    (∀ v ∈ outNeighbors G u, u ∉ succClosed G v) ∧
    Set.PairwiseDisjoint (outNeighbors G u : Set V) (succClosed G) ∧
    succClosed G u = insert u ((outNeighbors G u).biUnion (succClosed G)) := by
  have hDAG := (isOutForest_iff.mp hG).1
  refine ⟨?_, ?_, ?_⟩
  · intro v hv hu_mem
    exact isDAG_iff.mp hDAG u (strictReaches_of_strictReaches_of_reaches
      (strictReaches_single (mem_outNeighbors.mp hv)) (mem_succClosed.mp hu_mem))
  · intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (succClosed G v₁) (succClosed G v₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hcomp := outForest_pred_comparable hG (mem_succClosed.mp hx1) (mem_succClosed.mp hx2)
    have hmax1 := maxInDegreeLe_iff.mp (isOutForest_iff.mp hG).2
    have hno_reach : ∀ a b : V, G.Adj u a → G.Adj u b → a ≠ b → ¬ Reaches G a b := by
      intro a b hua hub hab hrab
      obtain ⟨p, hap, hpb⟩ := exists_pred_adj_of_strictReaches hDAG
        ((strictReaches_iff_ne_and_reaches hDAG).mpr ⟨hab, hrab⟩)
      have hpu : p = u := by
        by_contra hne_pu
        have hsub : ({p, u} : Finset V) ⊆ inNeighbors G b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inNeighbors.mpr hpb
          · exact mem_inNeighbors.mpr hub
        have h2 : 2 ≤ (inNeighbors G b).card :=
          (Finset.card_pair hne_pu).symm.trans_le (Finset.card_le_card hsub)
        have h1 : (inNeighbors G b).card ≤ 1 := by
          rw [← inDegree_eq_card_inNeighbors]; exact hmax1 b
        omega
      subst hpu
      exact isDAG_iff.mp hDAG p
        (strictReaches_of_strictReaches_of_reaches (strictReaches_single hua) hap)
    rcases hcomp with h | h
    · exact hno_reach v₁ v₂ (mem_outNeighbors.mp hv₁) (mem_outNeighbors.mp hv₂) hne h
    · exact hno_reach v₂ v₁ (mem_outNeighbors.mp hv₂) (mem_outNeighbors.mp hv₁) hne.symm h
  · ext x
    simp only [mem_succClosed, Finset.mem_insert, Finset.mem_biUnion, mem_outNeighbors]
    constructor
    · intro hux
      by_cases heq : x = u
      · exact Or.inl heq
      · right
        obtain ⟨v, huv, hvx⟩ := strictReaches_iff_exists_adj_reaches.mp
          ((strictReaches_iff_ne_and_reaches hDAG).mpr ⟨Ne.symm heq, hux⟩)
        exact ⟨v, huv, hvx⟩
    · rintro (rfl | ⟨v, huv, hvx⟩)
      · exact reaches_refl G _
      · exact reaches_trans (reaches_single huv) hvx

/-- In an out-forest, the subtrees `succClosed G r` of distinct sources are pairwise disjoint and
partition `Finset.univ`. -/
theorem outForest_sources_decomp {G : Digraph V} (hG : IsOutForest G) :
    Set.PairwiseDisjoint (sources G : Set V) (succClosed G) ∧
    (sources G).biUnion (succClosed G) = Finset.univ := by
  have hDAG := (isOutForest_iff.mp hG).1
  refine ⟨?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (succClosed G r₁) (succClosed G r₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases outForest_pred_comparable hG (mem_succClosed.mp hx1) (mem_succClosed.mp hx2) with h | h
    · exact hne ((reaches_iff_eq_of_isSource (mem_sources.mp hr₂)).mp h)
    · exact hne ((reaches_iff_eq_of_isSource (mem_sources.mp hr₁)).mp h).symm
  · ext v
    simp only [Finset.mem_biUnion, mem_sources, mem_succClosed, Finset.mem_univ, iff_true]
    exact exists_source_reaches hDAG v

/-- **DP Recurrence 2 (Root transition for `T_u`)**: in an out-forest `G`, letting `C_u` be the
union of the child subtrees of `u`, a profile `d` is achievable on `T_u = succClosed G u` iff
there is `d_S ∈ ProfileSet G k C_u` such that either `d = d_S + 1` (root `u` unassigned) or
`d[j₀] = 0` and `d[j] = d_S[j] + 1` for all `j ≠ j₀` (root `u` assigned to agent `j₀`). -/
theorem mem_profileSet_succClosed_iff {G : Digraph V} (hG : IsOutForest G) (k : ℕ) (u : V)
    (d : Fin k → ℕ) :
    let C := (outNeighbors G u).biUnion (succClosed G)
    d ∈ ProfileSet G k (succClosed G u) ↔
      ∃ dS ∈ ProfileSet G k C,
        (∀ j : Fin k, d j = dS j + 1) ∨
        (∃ j₀ : Fin k, d j₀ = 0 ∧ ∀ j : Fin k, j ≠ j₀ → d j = dS j + 1) := by
  set C := (outNeighbors G u).biUnion (succClosed G)
  obtain ⟨hu_notC_all, _, hTu_eq⟩ := outForest_succClosed_decomp hG u
  have hu_notC : u ∉ C := by
    intro hmem
    obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hmem
    exact hu_notC_all v hv huv
  have hC_succ : IsSuccClosed G C := by
    intro x hx y hy
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨v, hv, isSuccClosed_succClosed G v x hxv hy⟩
  have hsub_of_not_u : ∀ (π : Allocation V k) (j : Fin k), u ∉ π.items j →
      subDissat G (succClosed G u) π j = subDissat G C π j + 1 := by
    intro π j hunot
    have hdom_eq : (π.items j ∩ succClosed G u).biUnion (succClosed G) =
        (π.items j ∩ C).biUnion (succClosed G) := by
      congr 1; rw [hTu_eq, Finset.inter_insert_of_notMem hunot]
    have hu_notdom : u ∉ (π.items j ∩ C).biUnion (succClosed G) := by
      intro hmem
      obtain ⟨x, hx, hxu⟩ := Finset.mem_biUnion.mp hmem
      exact hu_notC (hC_succ x (Finset.mem_inter.mp hx).2 hxu)
    have hsdiff_eq : succClosed G u \ (π.items j ∩ C).biUnion (succClosed G) =
        insert u (C \ (π.items j ∩ C).biUnion (succClosed G)) := by
      rw [hTu_eq, Finset.insert_sdiff_of_notMem _ hu_notdom]
    rw [subDissat_eq, subDissat_eq, hdom_eq, hsdiff_eq,
      Finset.card_insert_of_notMem (fun h => hu_notC (Finset.mem_sdiff.mp h).1)]
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨fun j => subDissat G C π j, ⟨π, fun _ => rfl⟩, ?_⟩
    by_cases halloc : ∃ j₀ : Fin k, u ∈ π.items j₀
    · right
      obtain ⟨j₀, hj₀⟩ := halloc
      refine ⟨j₀, ?_, fun j hj => ?_⟩
      · rw [← hπ j₀, subDissat_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨hj₀,
          mem_succClosed.mpr (reaches_refl G u)⟩, hx⟩
      · have hunot : u ∉ π.items j :=
          fun h => Finset.disjoint_left.mp (π.pairwiseDisjoint j₀ j hj.symm) hj₀ h
        rw [← hπ j, hsub_of_not_u π j hunot]
    · left
      push Not at halloc
      intro j
      rw [← hπ j, hsub_of_not_u π j (halloc j)]
  · rintro ⟨dS, ⟨πS, hπS⟩, hcases⟩
    let πC : Allocation V k :=
      { items := fun j => πS.items j ∩ C
        pairwiseDisjoint := fun a b hab =>
          (πS.pairwiseDisjoint a b hab).mono Finset.inter_subset_left Finset.inter_subset_left }
    have hπC_sub : ∀ j : Fin k, subDissat G C πC j = dS j := fun j => by
      have hcap : πC.items j ∩ C = πS.items j ∩ C := by simp [πC]
      rw [← hπS j, subDissat_eq, subDissat_eq, hcap]
    rcases hcases with hall | ⟨j₀, hj₀, hrest⟩
    · refine ⟨πC, fun j => ?_⟩
      have hunot : u ∉ πC.items j := fun h => hu_notC (Finset.mem_inter.mp h).2
      rw [hsub_of_not_u πC j hunot, hπC_sub j, hall j]
    · let π' : Allocation V k :=
        { items := fun j => if j = j₀ then insert u (πC.items j) else πC.items j
          pairwiseDisjoint := fun a b hab => by
            have hunot : ∀ c : Fin k, u ∉ πC.items c := fun c h => hu_notC (Finset.mem_inter.mp h).2
            by_cases ha : a = j₀ <;> by_cases hb : b = j₀ <;> simp only [ha, hb, ↓reduceIte]
            · exact absurd (ha.trans hb.symm) hab
            · exact Finset.disjoint_insert_left.mpr ⟨hunot b, ha ▸ πC.pairwiseDisjoint a b hab⟩
            · exact Finset.disjoint_insert_right.mpr ⟨hunot a, hb ▸ πC.pairwiseDisjoint a b hab⟩
            · exact πC.pairwiseDisjoint a b hab }
      refine ⟨π', fun j => ?_⟩
      by_cases hj : j = j₀
      · subst hj
        rw [hj₀, subDissat_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨by simp [π'],
          mem_succClosed.mpr (reaches_refl G u)⟩, hx⟩
      · have hunot : u ∉ π'.items j := fun h => by
          simp only [π', hj, ↓reduceIte, πC, Finset.mem_inter] at h; exact hu_notC h.2
        have heqC : π'.items j ∩ C = πC.items j ∩ C := by simp [π', hj]
        rw [hsub_of_not_u π' j hunot, hrest j hj, ← hπC_sub j, subDissat_eq, subDissat_eq, heqC]

end OutForestMath

end Papers.arxiv_2312_01804
