module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.TreeCompletion
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Insert

/-!
# Greedy Algorithm Step Invariants and Edge Selection (Lemmas 6–7)

Formalizes the single-step transfer-addition subroutines and invariants of Algorithm 2
(`TransferAdditionGreedy`) of López Sánchez and Lafond
(`arXiv:2312.02962v1`, Section 4):

- `exists_subdivide_edge_of_firstAppearance`: Lemma 6, existence of a valid subdivision edge
  `(w', w)` in the subtree of `a₁`
  with `τ(w') > τ(a₂) ≥ τ(w)` and `(w', w) ≠ (a'₂, a₂)`.
- `Papers.arxiv_2312_02962.subdivideGreedyStep_invariants`: Lemma 7,
  preservation of time-consistency, leaf-zero timing, base-tree embedding, pre-labeling values,
  no-loss property, unique origins for completed characters, first-appearance invariants, and
  single-component reachability under `G ▲ (w, a₂)`.
- `Papers.arxiv_2312_02962.transportTreeBasedNetwork`: transport of a `TreeBasedNetwork W`
  across an equivalence `W ≃ Fin (Fintype.card W)` preserving transfer arc count, support
  reachability, leaves, and unique character origins.

## Source correspondence

- `preprint_ptn.tex` (`arXiv:2312.02962v1`, Section 4:
  Algorithm 2 `\label{alg:greedy}`, Lemma 6 `\label{lem:timec}`, Lemma 7 `\label{lem:ok-labeling}`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section TimeOrderAndEdgeSelection

/-- Total order on `Fin n` sorting vertices in non-increasing order of time `τ`, breaking ties
by vertex index. -/
def timeOrder {n : ℕ} (τ : Fin n → ℝ) (x y : Fin n) : Prop :=
  τ y < τ x ∨ (τ y = τ x ∧ x ≤ y)

/-- Decidability instance for the total order induced by `timeOrder`. -/
noncomputable local instance instDecidableRelTimeOrder {n : ℕ} (τ : Fin n → ℝ) :
    DecidableRel (timeOrder τ) := fun x y ↦
  inferInstanceAs (Decidable (τ y < τ x ∨ (τ y = τ x ∧ x ≤ y)))

local instance instIsTransTimeOrder {n : ℕ} (τ : Fin n → ℝ) :
    IsTrans (Fin n) (timeOrder τ) where
  trans x y z hxy hyz := by
    rcases hxy with h1 | ⟨e1, l1⟩ <;> rcases hyz with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e2.trans e1, le_trans l1 l2⟩

local instance instStdAntisymmTimeOrder {n : ℕ} (τ : Fin n → ℝ) :
    Std.Antisymm (timeOrder τ) where
  antisymm x y hxy hyx := by
    rcases hxy with h1 | ⟨e1, l1⟩ <;> rcases hyx with h2 | ⟨_, l2⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm l1 l2

local instance instStdTotalTimeOrder {n : ℕ} (τ : Fin n → ℝ) :
    Std.Total (timeOrder τ) where
  total x y := by
    rcases lt_trichotomy (τ y) (τ x) with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨h2, hxy⟩)
      · exact Or.inr (Or.inr ⟨h2.symm, hyx⟩)
    · exact Or.inr (Or.inl h3)

/-- Monotonicity of `τ` under `timeOrder τ`. -/
lemma timeOrder_le {n : ℕ} {τ : Fin n → ℝ} {x y : Fin n} (h : timeOrder τ x y) :
    τ y ≤ τ x := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Lemma 6 (`\label{lem:timec}`, line 673): given two distinct first-appearance nodes `a₁` and
`a₂` for `c` with `τ(a₂) ≤ τ(a₁)` in a time-consistent tree-based network `G` whose leaves all
have time `0`, there exists a support edge `(w', w)` in the subtree `sup(G)(a₁)` such that
`τ(w') > τ(a₂) ≥ τ(w)`, `(w', w) ≠ (a'₂, a₂)`, `c ∈ l(w)`, and `w' = a'₁ ↔ w = a₁`. -/
theorem exists_subdivide_edge_of_firstAppearance {W C : Type*} [Fintype W]
    {G : TreeBasedNetwork W} {τ : W → ℝ} {l : CharLabeling W C} {c : C}
    (hτ : IsTimeConsistentMap G τ) (hleaf0 : ∀ u ∈ networkLeaves G.support, τ u = 0)
    (hnonneg : ∀ u : W, 0 ≤ τ u) (hnoLoss : IsNoLoss G.support l)
    {a₁ a₂ : W} (hne : a₁ ≠ a₂)
    (ha₁ : IsFirstAppearance G.support l c a₁) (ha₂ : IsFirstAppearance G.support l c a₂)
    (hle : τ a₂ ≤ τ a₁) :
    ∃ a'₁ a'₂ w' w : W,
      G.support.Adj a'₁ a₁ ∧ c ∉ l a'₁ ∧
      G.support.Adj a'₂ a₂ ∧ c ∉ l a'₂ ∧
      G.support.Adj w' w ∧
      ReflTransGen G.support.Adj a₁ w ∧
      τ a₂ < τ w' ∧
      τ w ≤ τ a₂ ∧
      ¬ (w' = a'₂ ∧ w = a₂) ∧
      c ∈ l w ∧
      (w' = a'₁ ↔ w = a₁) := by
  classical
  obtain ⟨a'₁, ha'₁a₁, ha'₁_not⟩ := ha₁.1
  obtain ⟨a'₂, ha'₂a₂, ha'₂_not⟩ := ha₂.1
  have hcard_ne1 : Fintype.card W ≠ 1 := by
    intro h1
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    exact hne (Subsingleton.elim a₁ a₂)
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine ⟨a'₁, a'₂, a'₁, a₁, ha'₁a₁, ha'₁_not, ha'₂a₂, ha'₂_not, ha'₁a₁,
      ReflTransGen.refl, ?_, le_of_eq heq.symm, fun h ↦ hne h.2,
      ha₁.mem_self, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    rw [heq]
    exact hτ.1 ha'₁a₁
  · let S : Finset W := Finset.univ.filter fun u ↦ ReflTransGen G.support.Adj a₁ u ∧ τ a₂ < τ u
    have ha₁_mem : a₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl, hlt⟩
    obtain ⟨w', hw'_mem, hw'_min⟩ := Finset.exists_min_image S τ ⟨a₁, ha₁_mem⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw'_mem
    have hw'_not_leaf : w' ∉ networkLeaves G.support := by
      intro hleaf
      have h0 : τ w' = 0 := hleaf0 w' hleaf
      have hnn : 0 ≤ τ a₂ := hnonneg a₂
      linarith
    rw [mem_networkLeaves_iff_of_card_ne_one hcard_ne1] at hw'_not_leaf
    have hpos : 0 < G.support.outDegree w' := by
      by_cases hin0 : G.support.inDegree w' = 0
      · have hroot_eq : w' = networkRoot G.isBinaryNetwork_digraph := by
          have hreach := G.reflTransGen_support_networkRoot w'
          rcases reflTransGen_iff_eq_or_transGen.mp hreach with heq_r | htr_r
          · exact heq_r
          · obtain ⟨p, _, hpw'⟩ := TransGen.tail'_iff.mp htr_r
            have hpos_in : 0 < G.support.inDegree w' := Digraph.inDegree_pos_iff.mpr ⟨p, hpw'⟩
            omega
        have hcard_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w'⟩
        have h1_lt : 1 < Fintype.card W := by omega
        obtain ⟨z, hzw'⟩ := Fintype.exists_ne_of_one_lt_card h1_lt w'
        have hreach_z : ReflTransGen G.support.Adj w' z :=
          hroot_eq ▸ G.reflTransGen_support_networkRoot z
        rcases reflTransGen_iff_eq_or_transGen.mp hreach_z with heq_z | htr_z
        · exact (hzw' heq_z).elim
        · obtain ⟨y, hw'y, _⟩ := TransGen.head'_iff.mp htr_z
          exact Digraph.outDegree_pos_iff.mpr ⟨y, hw'y⟩
      · have hin_le1 : G.support.inDegree w' ≤ 1 := by
          rw [Digraph.inDegree_def]
          by_cases hemp : G.support.inNeighborSet w' = ∅
          · simp [hemp]
          · obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hemp
            have heq_s : G.support.inNeighborSet w' = {u} := by
              ext x; exact ⟨fun hx ↦ G.isRootedTree_support.2 w' hx hu, fun hx ↦ hx ▸ hu⟩
            rw [heq_s]; simp
        have hin1 : G.support.inDegree w' = 1 := by omega
        have hout_ne0 : G.support.outDegree w' ≠ 0 := fun h0 ↦ hw'_not_leaf ⟨hin1, h0⟩
        omega
    obtain ⟨w, hw'w⟩ := Digraph.outDegree_pos_iff.mp hpos
    have ha₁_w : ReflTransGen G.support.Adj a₁ w := hw'_mem.1.tail hw'w
    have hw_le : τ w ≤ τ a₂ := by
      by_contra hgt
      push Not at hgt
      have hw_mem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁_w, hgt⟩
      have hle_min := hw'_min w hw_mem
      have hlt_step := hτ.1 hw'w
      linarith
    have hw_not_a₂ : w ≠ a₂ := by
      rintro rfl
      exact (firstAppearance_pairwise_incomparable
        G.isRootedTree_support.isRootedForest ha₁ ha₂ hne).1 ha₁_w
    have hw'_ne_a'₁ : w' ≠ a'₁ := by
      intro hweq
      subst hweq
      exact G.isRootedTree_support.isAcyclic w' (TransGen.head' ha'₁a₁ hw'_mem.1)
    have hw_ne_a₁ : w ≠ a₁ := by
      intro hweq
      subst hweq
      exact G.isRootedTree_support.isAcyclic w' (TransGen.head' hw'w hw'_mem.1)
    refine ⟨a'₁, a'₂, w', w, ha'₁a₁, ha'₁_not, ha'₂a₂, ha'₂_not, hw'w, ha₁_w,
      hw'_mem.2, hw_le, fun h ↦ hw_not_a₂ h.2,
      hnoLoss.subset_of_reflTransGen ha₁_w ha₁.mem_self,
      ⟨fun h ↦ (hw'_ne_a'₁ h).elim, fun h ↦ (hw_ne_a₁ h).elim⟩⟩

end TimeOrderAndEdgeSelection

section SubdivisionReachability

private lemma subdivideSupport_reach_inr_false {W : Type*} {support : Digraph W}
    {w' w a' a x : W} (hw' : support.Adj w' w) (ha' : support.Adj a' a) :
    ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl x) (.inr false) ↔
      ReflTransGen support.Adj x w' := by
  constructor
  · intro h
    have hgen : ∀ p q : W ⊕ Bool,
        ReflTransGen (subdivideSupport support w' w a' a).Adj p q →
        ∀ u : W, p = .inl u → q = .inr false →
        ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl u) (.inl w') := by
      intro p q hpq
      induction hpq with
      | refl => intro _ hp hq; rw [hp] at hq; cases hq
      | @tail d e hpd hde _ =>
        intro u hp hq
        subst hq
        rcases d with z | b <;> rw [subdivideSupport_def] at hde <;> dsimp only at hde
        · subst hde
          exact hp ▸ hpd
        · cases b <;> simp at hde
    exact reflTransGen_support_of_subdivideSupport_inl hw' ha' (hgen _ _ h x rfl rfl)
  · intro h
    exact (reflTransGen_subdivideSupport_inl h).tail
      (show (subdivideSupport support w' w a' a).Adj (.inl w') (.inr false) from rfl)

private lemma subdivideSupport_reach_inr_true {W : Type*} {support : Digraph W}
    {w' w a' a x : W} (hw' : support.Adj w' w) (ha' : support.Adj a' a) :
    ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl x) (.inr true) ↔
      ReflTransGen support.Adj x a' := by
  constructor
  · intro h
    have hgen : ∀ p q : W ⊕ Bool,
        ReflTransGen (subdivideSupport support w' w a' a).Adj p q →
        ∀ u : W, p = .inl u → q = .inr true →
        ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl u) (.inl a') := by
      intro p q hpq
      induction hpq with
      | refl => intro _ hp hq; rw [hp] at hq; cases hq
      | @tail d e hpd hde _ =>
        intro u hp hq
        subst hq
        rcases d with z | b <;> rw [subdivideSupport_def] at hde <;> dsimp only at hde
        · subst hde
          exact hp ▸ hpd
        · cases b <;> simp at hde
    exact reflTransGen_support_of_subdivideSupport_inl hw' ha' (hgen _ _ h x rfl rfl)
  · intro h
    exact (reflTransGen_subdivideSupport_inl h).tail
      (show (subdivideSupport support w' w a' a).Adj (.inl a') (.inr true) from rfl)

private lemma subdivideSupport_reach_from_inr_false {W : Type*} {support : Digraph W}
    {w' w a' a y : W} (hw' : support.Adj w' w) (ha' : support.Adj a' a) :
    ReflTransGen (subdivideSupport support w' w a' a).Adj (.inr false) (.inl y) ↔
      ReflTransGen support.Adj w y := by
  constructor
  · intro h
    have hgen : ∀ p q : W ⊕ Bool,
        ReflTransGen (subdivideSupport support w' w a' a).Adj p q →
        ∀ v : W, p = .inr false → q = .inl v →
        ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl w) (.inl v) := by
      intro p q hpq
      induction hpq with
      | refl => intro _ hp hq; rw [hp] at hq; cases hq
      | @tail d e hpd hde _ =>
        intro v hp hq
        subst hp hq
        rcases reflTransGen_iff_eq_or_transGen.mp hpd with heq | htr
        · subst heq
          rw [subdivideSupport_def] at hde; dsimp only at hde
          subst hde
          exact ReflTransGen.refl
        · obtain ⟨z, hfz, hzd⟩ := TransGen.head'_iff.mp htr
          rcases z with u | b <;> rw [subdivideSupport_def] at hfz <;> dsimp only at hfz
          · subst hfz
            exact hzd.tail hde
    exact reflTransGen_support_of_subdivideSupport_inl hw' ha' (hgen _ _ h y rfl rfl)
  · intro h
    exact ReflTransGen.head
      (show (subdivideSupport support w' w a' a).Adj (.inr false) (.inl w) from rfl)
      (reflTransGen_subdivideSupport_inl h)

private lemma subdivideSupport_reach_from_inr_true {W : Type*} {support : Digraph W}
    {w' w a' a y : W} (hw' : support.Adj w' w) (ha' : support.Adj a' a) :
    ReflTransGen (subdivideSupport support w' w a' a).Adj (.inr true) (.inl y) ↔
      ReflTransGen support.Adj a y := by
  constructor
  · intro h
    have hgen : ∀ p q : W ⊕ Bool,
        ReflTransGen (subdivideSupport support w' w a' a).Adj p q →
        ∀ v : W, p = .inr true → q = .inl v →
        ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl a) (.inl v) := by
      intro p q hpq
      induction hpq with
      | refl => intro _ hp hq; rw [hp] at hq; cases hq
      | @tail d e hpd hde _ =>
        intro v hp hq
        subst hp hq
        rcases reflTransGen_iff_eq_or_transGen.mp hpd with heq | htr
        · subst heq
          rw [subdivideSupport_def] at hde; dsimp only at hde
          subst hde
          exact ReflTransGen.refl
        · obtain ⟨z, htz, hzd⟩ := TransGen.head'_iff.mp htr
          rcases z with u | b <;> rw [subdivideSupport_def] at htz <;> dsimp only at htz
          · subst htz
            exact hzd.tail hde
    exact reflTransGen_support_of_subdivideSupport_inl hw' ha' (hgen _ _ h y rfl rfl)
  · intro h
    exact ReflTransGen.head
      (show (subdivideSupport support w' w a' a).Adj (.inr true) (.inl a) from rfl)
      (reflTransGen_subdivideSupport_inl h)

end SubdivisionReachability

section TransportEquiv

/-- Transport a `TreeBasedNetwork W` along an equivalence `e : W ≃ Fin (Fintype.card W)`. -/
def transportTreeBasedNetwork {W : Type*} [Fintype W]
    (G : TreeBasedNetwork W) (e : W ≃ Fin (Fintype.card W)) :
    TreeBasedNetwork (Fin (Fintype.card W)) where
  support := { Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) }
  transfer := { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) }
  disjoint_edges := by
    rw [disjoint_iff]
    ext i j
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
    exact fun ⟨h1, h2⟩ ↦ G.not_transfer_of_support h1 h2
  isBinaryNetwork_digraph := by
    have hadj : ∀ i j : Fin (Fintype.card W),
        ({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
         { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
          Digraph (Fin (Fintype.card W))).Adj i j ↔ G.digraph.Adj (e.symm i) (e.symm j) :=
      fun _ _ ↦ Iff.rfl
    have hinSet : ∀ i,
        ({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
         { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
          Digraph (Fin (Fintype.card W))).inNeighborSet i =
          e '' G.digraph.inNeighborSet (e.symm i) := by
      intro i; ext x
      simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, hadj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    have houtSet : ∀ i,
        ({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
         { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
          Digraph (Fin (Fintype.card W))).outNeighborSet i =
          e '' G.digraph.outNeighborSet (e.symm i) := by
      intro i; ext x
      simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, hadj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    have hinDeg : ∀ i,
        ({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
         { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
          Digraph (Fin (Fintype.card W))).inDegree i = G.digraph.inDegree (e.symm i) := by
      intro i
      rw [Digraph.inDegree_def, Digraph.inDegree_def, hinSet,
        Set.ncard_image_of_injective _ e.injective]
    have houtDeg : ∀ i,
        ({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
         { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
          Digraph (Fin (Fintype.card W))).outDegree i = G.digraph.outDegree (e.symm i) := by
      intro i
      rw [Digraph.outDegree_def, Digraph.outDegree_def, houtSet,
        Set.ncard_image_of_injective _ e.injective]
    refine ⟨?_, ?_⟩
    · intro i hi
      have hgen : ∀ a b : Fin (Fintype.card W),
          TransGen ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } ⊔
            { Adj := fun p q ↦ G.transfer.Adj (e.symm p) (e.symm q) } :
              Digraph (Fin (Fintype.card W))).Adj a b →
          TransGen G.digraph.Adj (e.symm a) (e.symm b) := by
        intro a b hab
        induction hab with
        | single h => exact TransGen.single h
        | @tail _ _ _ hbc ih => exact ih.tail hbc
      exact G.isBinaryNetwork_digraph.1 (e.symm i) (hgen i i hi)
    · rcases G.isBinaryNetwork_digraph.2 with h1 | ⟨⟨r, ⟨hr0, hr2⟩, huniq⟩, hdeg⟩
      · left; simp [h1]
      · right
        refine ⟨⟨e r, ?_, ?_⟩, ?_⟩
        · change (({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
            { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
              Digraph (Fin (Fintype.card W))).inDegree (e r) = 0 ∧
            ({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
            { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
              Digraph (Fin (Fintype.card W))).outDegree (e r) = 2)
          rw [hinDeg, houtDeg, e.symm_apply_apply]; exact ⟨hr0, hr2⟩
        · intro y hy
          change (({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
            { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
              Digraph (Fin (Fintype.card W))).inDegree y = 0 ∧
            ({ Adj := fun i j ↦ G.support.Adj (e.symm i) (e.symm j) } ⊔
            { Adj := fun i j ↦ G.transfer.Adj (e.symm i) (e.symm j) } :
              Digraph (Fin (Fintype.card W))).outDegree y = 2) at hy
          rw [hinDeg, houtDeg] at hy
          have h := huniq (e.symm y) hy
          exact e.symm.injective (by simp [h])
        · intro i
          have hdi := hdeg (e.symm i)
          rw [← hinDeg i, ← houtDeg i] at hdi
          exact hdi
  no_subdivision_digraph := by
    rw [hasNoSubdivisionNodes_iff]
    intro i
    have hadj : ∀ p q : Fin (Fintype.card W),
        ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } ⊔
         { Adj := fun p q ↦ G.transfer.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).Adj p q ↔ G.digraph.Adj (e.symm p) (e.symm q) :=
      fun _ _ ↦ Iff.rfl
    have hinSet : ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } ⊔
         { Adj := fun p q ↦ G.transfer.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).inNeighborSet i =
          e '' G.digraph.inNeighborSet (e.symm i) := by
      ext x; simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, hadj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    have houtSet : ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } ⊔
         { Adj := fun p q ↦ G.transfer.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).outNeighborSet i =
          e '' G.digraph.outNeighborSet (e.symm i) := by
      ext x; simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, hadj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    rw [Digraph.inDegree_def, Digraph.outDegree_def, hinSet, houtSet,
      Set.ncard_image_of_injective _ e.injective, Set.ncard_image_of_injective _ e.injective,
      ← Digraph.inDegree_def, ← Digraph.outDegree_def]
    exact hasNoSubdivisionNodes_iff.mp G.no_subdivision_digraph (e.symm i)
  isRootedTree_support := by
    classical
    have hne : Nonempty W := ⟨networkRoot G.isBinaryNetwork_digraph⟩
    obtain ⟨r, ⟨hrsrc, hreach⟩, _⟩ := G.isRootedTree_support.existsUnique_root
    let parent : Fin (Fintype.card W) → Fin (Fintype.card W) := fun i ↦
      if h : ∃ u : W, G.support.Adj u (e.symm i) then e h.choose else i
    let rank : Fin (Fintype.card W) → ℕ := fun i ↦
      (Finset.univ.filter fun z : W ↦ ReflTransGen G.support.Adj z (e.symm i)).card
    have hadj : ∀ i j : Fin (Fintype.card W),
        ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).reverse.Adj i j ↔ i ≠ e r ∧ parent i = j := by
      intro i j
      simp only [Digraph.reverse_adj, parent]
      by_cases hex : ∃ u : W, G.support.Adj u (e.symm i)
      · simp only [hex, ↓reduceDIte]
        have hir : i ≠ e r := by
          intro h
          have hsymm : e.symm i = r := by rw [h, e.symm_apply_apply]
          obtain ⟨u, hu⟩ := hex
          rw [hsymm] at hu
          exact hrsrc u hu
        simp only [hir, not_false_eq_true, ne_eq, true_and]
        constructor
        · intro h
          have heq_u : hex.choose = e.symm j :=
            G.isRootedTree_support.isRootedForest.eq_of_adj_right hex.choose_spec h
          exact e.symm.injective (by rw [e.symm_apply_apply, heq_u])
        · intro h
          rw [← h, e.symm_apply_apply]
          exact hex.choose_spec
      · simp only [hex, ↓reduceDIte]
        have hir : i = e r := by
          rcases reflTransGen_iff_eq_or_transGen.mp (hreach (e.symm i)) with heq | htr
          · exact e.symm.injective (by rw [e.symm_apply_apply, heq])
          · obtain ⟨u, _, hux⟩ := TransGen.tail'_iff.mp htr
            exact (hex ⟨u, hux⟩).elim
        subst hir
        simp only [ne_eq, not_true_eq_false, false_and, iff_false]
        intro h
        rw [e.symm_apply_apply] at h
        exact hrsrc (e.symm j) h
    have hrank : ∀ i : Fin (Fintype.card W), i ≠ e r → rank (parent i) < rank i := by
      intro i hir
      have hex : ∃ u : W, G.support.Adj u (e.symm i) := by
        rcases reflTransGen_iff_eq_or_transGen.mp (hreach (e.symm i)) with heq | htr
        · exact (hir (e.symm.injective (by rw [e.symm_apply_apply, heq]))).elim
        · obtain ⟨u, _, hux⟩ := TransGen.tail'_iff.mp htr
          exact ⟨u, hux⟩
      simp only [parent, hex, ↓reduceDIte, rank, e.symm_apply_apply]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz.tail hex.choose_spec
      · intro heq
        have hmem : e.symm i ∈
            Finset.univ.filter fun z : W ↦ ReflTransGen G.support.Adj z (e.symm i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact G.isRootedTree_support.isAcyclic hex.choose (TransGen.head' hex.choose_spec hmem)
    exact Digraph.isRootedTree_reverse_of_parentMap
      ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } :
        Digraph (Fin (Fintype.card W))).reverse (e r) parent rank hadj hrank
  leaves_eq := by
    have hcard_eq : Fintype.card (Fin (Fintype.card W)) = Fintype.card W := Fintype.card_fin _
    have hinSetS : ∀ i,
        ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).inNeighborSet i =
          e '' G.support.inNeighborSet (e.symm i) := by
      intro i; ext x; simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    have houtSetS : ∀ i,
        ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).outNeighborSet i =
          e '' G.support.outNeighborSet (e.symm i) := by
      intro i; ext x; simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    have hadj : ∀ p q : Fin (Fintype.card W),
        ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } ⊔
         { Adj := fun p q ↦ G.transfer.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).Adj p q ↔ G.digraph.Adj (e.symm p) (e.symm q) :=
      fun _ _ ↦ Iff.rfl
    have hinSetD : ∀ i,
        ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } ⊔
         { Adj := fun p q ↦ G.transfer.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).inNeighborSet i =
          e '' G.digraph.inNeighborSet (e.symm i) := by
      intro i; ext x; simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, hadj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    have houtSetD : ∀ i,
        ({ Adj := fun p q ↦ G.support.Adj (e.symm p) (e.symm q) } ⊔
         { Adj := fun p q ↦ G.transfer.Adj (e.symm p) (e.symm q) } :
          Digraph (Fin (Fintype.card W))).outNeighborSet i =
          e '' G.digraph.outNeighborSet (e.symm i) := by
      intro i; ext x; simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, hadj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    by_cases h1 : Fintype.card W = 1
    · rw [networkLeaves_eq_univ_of_card_eq_one (hcard_eq.trans h1),
        networkLeaves_eq_univ_of_card_eq_one (hcard_eq.trans h1)]
    · ext i
      rw [mem_networkLeaves_iff_of_card_ne_one (by omega),
        mem_networkLeaves_iff_of_card_ne_one (by omega),
        Digraph.inDegree_def, Digraph.outDegree_def,
        Digraph.inDegree_def, Digraph.outDegree_def,
        hinSetD, houtSetD, hinSetS, houtSetS,
        Set.ncard_image_of_injective _ e.injective,
        Set.ncard_image_of_injective _ e.injective,
        Set.ncard_image_of_injective _ e.injective,
        Set.ncard_image_of_injective _ e.injective,
        ← Digraph.inDegree_def, ← Digraph.outDegree_def,
        ← Digraph.inDegree_def, ← Digraph.outDegree_def]
      have hle := Set.ext_iff.mp G.leaves_eq (e.symm i)
      rwa [mem_networkLeaves_iff_of_card_ne_one h1,
        mem_networkLeaves_iff_of_card_ne_one h1] at hle

/-- Transfer arc count is preserved under `transportTreeBasedNetwork`. -/
lemma transport_arcCount {W : Type*} [Fintype W]
    (G : TreeBasedNetwork W) (e : W ≃ Fin (Fintype.card W)) :
    (transportTreeBasedNetwork G e).transfer.arcCount = G.transfer.arcCount := by
  classical
  rw [Digraph.arcCount_def, Digraph.arcCount_def]
  have heq : (transportTreeBasedNetwork G e).transfer.arcSet =
      Prod.map e e '' G.transfer.arcSet := by
    ext ⟨i, j⟩
    simp only [Digraph.arcSet_def, transportTreeBasedNetwork, Set.mem_ofPred_eq, Set.mem_image,
      Prod.exists, Prod.map_apply, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨e.symm i, e.symm j, h, e.apply_symm_apply i, e.apply_symm_apply j⟩,
      fun ⟨u, v, huv, hui, hvj⟩ ↦ by subst hui hvj; simpa using huv⟩
  rw [heq, Set.ncard_image_of_injective _ (e.injective.prodMap e.injective)]

/-- Support reachability is preserved under `transportTreeBasedNetwork`. -/
lemma transport_support_reach_iff {W : Type*} [Fintype W]
    (G : TreeBasedNetwork W) (e : W ≃ Fin (Fintype.card W)) (i j : Fin (Fintype.card W)) :
    ReflTransGen (transportTreeBasedNetwork G e).support.Adj i j ↔
      ReflTransGen G.support.Adj (e.symm i) (e.symm j) := by
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | @tail _ _ _ hab ih => exact ih.tail hab
  · intro h
    have hgen : ∀ x y : W, ReflTransGen G.support.Adj x y →
        ∀ a b : Fin (Fintype.card W), e.symm a = x → e.symm b = y →
        ReflTransGen (transportTreeBasedNetwork G e).support.Adj a b := by
      intro x y hxy
      induction hxy with
      | refl =>
        intro a b ha hb
        have hab : a = b := e.symm.injective (ha.trans hb.symm)
        subst hab; exact ReflTransGen.refl
      | @tail u v _ huv ih =>
        intro a b ha hb
        refine (ih a (e u) ha (e.symm_apply_apply u)).tail ?_
        change G.support.Adj (e.symm (e u)) (e.symm b)
        rw [e.symm_apply_apply, hb]; exact huv
    exact hgen _ _ h i j rfl rfl

/-- Support leaf membership is preserved under `transportTreeBasedNetwork`. -/
lemma transport_mem_leaves_iff {W : Type*} [Fintype W]
    (G : TreeBasedNetwork W) (e : W ≃ Fin (Fintype.card W)) (i : Fin (Fintype.card W)) :
    i ∈ networkLeaves (transportTreeBasedNetwork G e).support ↔
      e.symm i ∈ networkLeaves G.support := by
  have hcard_eq : Fintype.card (Fin (Fintype.card W)) = Fintype.card W := Fintype.card_fin _
  by_cases h1 : Fintype.card W = 1
  · rw [networkLeaves_eq_univ_of_card_eq_one (hcard_eq.trans h1),
      networkLeaves_eq_univ_of_card_eq_one h1]
    simp
  · rw [mem_networkLeaves_iff_of_card_ne_one (by omega),
      mem_networkLeaves_iff_of_card_ne_one h1]
    have hinSet : (transportTreeBasedNetwork G e).support.inNeighborSet i =
        e '' G.support.inNeighborSet (e.symm i) := by
      ext x; simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, transportTreeBasedNetwork,
        Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    have houtSet : (transportTreeBasedNetwork G e).support.outNeighborSet i =
        e '' G.support.outNeighborSet (e.symm i) := by
      ext x; simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, transportTreeBasedNetwork,
        Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ by subst hux; rw [e.symm_apply_apply]; exact hu⟩
    rw [Digraph.inDegree_def, Digraph.outDegree_def,
      Digraph.inDegree_def, Digraph.outDegree_def,
      hinSet, houtSet,
      Set.ncard_image_of_injective _ e.injective,
      Set.ncard_image_of_injective _ e.injective]

/-- `HasUniqueOrigin` is preserved under `transportTreeBasedNetwork`. -/
lemma transport_hasUniqueOrigin {W C : Type*} [Fintype W]
    {G : TreeBasedNetwork W} {l : CharLabeling W C} {d : C}
    (e : W ≃ Fin (Fintype.card W)) (h : HasUniqueOrigin G.digraph (charVerts l d)) :
    HasUniqueOrigin (transportTreeBasedNetwork G e).digraph
      (charVerts (fun i ↦ l (e.symm i)) d) := by
  obtain ⟨r, ⟨hr_mem, hr_reach⟩, hr_uniq⟩ := h
  have her_mem : e r ∈ charVerts (fun i ↦ l (e.symm i)) d := by
    change d ∈ l (e.symm (e r))
    rw [e.symm_apply_apply]; exact hr_mem
  refine ⟨e r, ⟨her_mem, ?_⟩, ?_⟩
  · intro j hj
    have hj' : e.symm j ∈ charVerts l d := hj
    have hpath := hr_reach (e.symm j) hj'
    have hgen : ∀ a b : charVerts l d,
        ReflTransGen (G.digraph.induce (charVerts l d)).Adj a b →
        ∀ i₁ i₂ : charVerts (fun i ↦ l (e.symm i)) d,
          e.symm i₁.1 = a.1 → e.symm i₂.1 = b.1 →
          ReflTransGen
            ((transportTreeBasedNetwork G e).digraph.induce
              (charVerts (fun i ↦ l (e.symm i)) d)).Adj i₁ i₂ := by
      intro a b hab
      induction hab with
      | refl =>
        intro i₁ i₂ h1 h2
        have heq : i₁ = i₂ := Subtype.ext (e.symm.injective (h1.trans h2.symm))
        subst heq; exact ReflTransGen.refl
      | @tail u v _ huv ih =>
        intro i₁ i₂ h1 h2
        have hu : e u.1 ∈ charVerts (fun i ↦ l (e.symm i)) d := by
          change d ∈ l (e.symm (e u.1))
          rw [e.symm_apply_apply]; exact u.2
        refine (ih i₁ ⟨e u.1, hu⟩ h1 (e.symm_apply_apply u.1)).tail ?_
        rw [Digraph.induce_adj] at huv ⊢
        change G.digraph.Adj (e.symm (e u.1)) (e.symm i₂.1)
        rw [e.symm_apply_apply, h2]; exact huv
    exact hgen ⟨r, hr_mem⟩ ⟨e.symm j, hj'⟩ hpath ⟨e r, her_mem⟩ ⟨j, hj⟩
      (e.symm_apply_apply r) rfl
  · intro r' ⟨hr'_mem, hr'_reach⟩
    have hr'_symm : e.symm r' ∈ charVerts l d := hr'_mem
    have hsub := hr_uniq (e.symm r') ⟨hr'_symm, ?_⟩
    · exact e.symm.injective (by simp [hsub])
    · intro u hu
      have heu : e u ∈ charVerts (fun i ↦ l (e.symm i)) d := by
        change d ∈ l (e.symm (e u))
        rw [e.symm_apply_apply]; exact hu
      have hpath := hr'_reach (e u) heu
      have hgen : ∀ a b : charVerts (fun i ↦ l (e.symm i)) d,
          ReflTransGen
            ((transportTreeBasedNetwork G e).digraph.induce
              (charVerts (fun i ↦ l (e.symm i)) d)).Adj a b →
          ReflTransGen (G.digraph.induce (charVerts l d)).Adj
            ⟨e.symm a.1, a.2⟩ ⟨e.symm b.1, b.2⟩ := by
        intro a b hab
        induction hab with
        | refl => exact ReflTransGen.refl
        | @tail _ _ _ huv ih =>
          rw [Digraph.induce_adj] at huv
          exact ih.tail ((Digraph.induce_adj ..).mpr huv)
      have hres := hgen ⟨r', hr'_mem⟩ ⟨e u, heu⟩ hpath
      have heq : (⟨e.symm (e u), heu⟩ : charVerts l d) = ⟨u, hu⟩ :=
        Subtype.ext (e.symm_apply_apply u)
      rwa [heq] at hres

end TransportEquiv

section GreedyStepInvariants

/-- Lemma 7 (`\label{lem:ok-labeling}`, line 701): one subdivision-and-transfer step
`G ▲ (w, a₂)` on `Fin m ⊕ Bool` preserves all outer and inner invariants of Algorithm 2. -/
theorem subdivideGreedyStep_invariants {V C : Type*} [Fintype V] [DecidableEq C]
    {T : Digraph V} {lam : CharLabeling V C} {m : ℕ}
    (G : TreeBasedNetwork (Fin m)) (τ : Fin m → ℝ) (l : CharLabeling (Fin m) C)
    (emb : V → Fin m) (done : Finset C) (c : C)
    (hτ : IsTimeConsistentMap G τ) (hleaf0 : ∀ u ∈ networkLeaves G.support, τ u = 0)
    (hnonneg : ∀ u : Fin m, 0 ≤ τ u) (hbase : IsBaseTreeEmbedding T G emb)
    (hpres : ∀ v : V, l (emb v) = lam v) (hnoLoss_G : IsNoLoss G.support l)
    (hdone : ∀ d ∈ done, HasUniqueOrigin G.digraph (charVerts l d))
    (hrem : ∀ d ∉ insert c done, ∀ u : Fin m,
      d ∈ l u ↔ ∃ v : V, d ∈ lam v ∧ ReflTransGen G.support.Adj (emb v) u)
    (hc_not_done : c ∉ done)
    {rc a'₁ a'₂ w' w a₁ a₂ : Fin m}
    (hrc_mem : c ∈ l rc)
    (ha₁_fa : IsFirstAppearance G.support l c a₁)
    (ha₂_fa : IsFirstAppearance G.support l c a₂)
    (ha'₁a₁ : G.support.Adj a'₁ a₁)
    (ha'₂a₂ : G.support.Adj a'₂ a₂) (ha'₂_not : c ∉ l a'₂)
    (hw'w : G.support.Adj w' w) (ha₁_w : ReflTransGen G.support.Adj a₁ w)
    (hw'_gt : τ a₂ < τ w') (hw_le : τ w ≤ τ a₂) (ha'₂_gt : τ a₂ < τ a'₂)
    (hne_edge : ¬ (w' = a'₂ ∧ w = a₂)) (hcw : c ∈ l w)
    (hw'_iff : w' = a'₁ ↔ w = a₁)
    (hrc_eq_of_w : w = a₁ → rc = a₁)
    (hrc_to_a₁ : ReflTransGen (G.digraph.induce (charVerts l c)).Adj
      ⟨rc, hrc_mem⟩ ⟨a₁, ha₁_fa.mem_self⟩) :
    let G' := subdivideNetwork G τ hτ hw'w ha'₂a₂ hne_edge hw'_gt hw_le ha'₂_gt
    let τ' : Fin m ⊕ Bool → ℝ := fun p ↦
      match p with
      | .inl x => τ x
      | .inr _ => (min (τ w') (τ a'₂) + τ a₂) / 2
    let l' : CharLabeling (Fin m ⊕ Bool) C := fun p ↦
      match p with
      | .inl x => l x
      | .inr false => (l w ∩ l w') ∪ {c}
      | .inr true => (l a'₂ ∩ l a₂) ∪ {c}
    let rc' : Fin m ⊕ Bool := if w' = a'₁ then .inr false else .inl rc
    IsTimeConsistentMap G' τ' ∧
    (∀ u ∈ networkLeaves G'.support, τ' u = 0) ∧
    (∀ u : Fin m ⊕ Bool, 0 ≤ τ' u) ∧
    IsBaseTreeEmbedding T G' (Sum.inl ∘ emb) ∧
    (∀ v : V, l' (.inl (emb v)) = lam v) ∧
    IsNoLoss G'.support l' ∧
    (∀ d ∈ done, HasUniqueOrigin G'.digraph (charVerts l' d)) ∧
    (∀ d ∉ insert c done, ∀ u : Fin m ⊕ Bool,
      d ∈ l' u ↔ ∃ v : V, d ∈ lam v ∧ ReflTransGen G'.support.Adj (.inl (emb v)) u) ∧
    IsFirstAppearance G'.support l' c (.inr true) ∧
    (∀ x : Fin m, IsFirstAppearance G.support l c x → x ≠ a₁ → x ≠ a₂ →
      IsFirstAppearance G'.support l' c (.inl x)) ∧
    (∃ hrc' : c ∈ l' rc',
      (∀ u : Fin m, ∀ hu : c ∈ l u,
        ReflTransGen (G.digraph.induce (charVerts l c)).Adj ⟨rc, hrc_mem⟩ ⟨u, hu⟩ →
        ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj ⟨rc', hrc'⟩ ⟨.inl u, hu⟩) ∧
      (∀ u : Fin m ⊕ Bool,
        (u = .inr false ∨ u = .inr true ∨
          ∃ y : Fin m, u = .inl y ∧ ReflTransGen G.support.Adj a₂ y) →
        ∃ hu : c ∈ l' u,
          ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj ⟨rc', hrc'⟩ ⟨u, hu⟩)) := by
  intro G' τ' l' rc'
  have hcard_ne1 : Fintype.card (Fin m ⊕ Bool) ≠ 1 := by
    simp only [Fintype.card_sum, Fintype.card_bool]; omega
  have hcardm_ne1 : Fintype.card (Fin m) ≠ 1 := by
    intro h1
    have hsub : Subsingleton (Fin m) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    exact G.isRootedTree_support.isAcyclic.isLoopless w' (Subsingleton.elim w w' ▸ hw'w)
  obtain ⟨hsif, hsof, hsit, hsot, _, _, _, _⟩ := subdivide_inr_degrees G w' w a'₂ a₂
  have hleaf_inl : ∀ x : Fin m,
      (.inl x : Fin m ⊕ Bool) ∈ networkLeaves G'.support ↔ x ∈ networkLeaves G.support := by
    intro x
    rw [mem_networkLeaves_iff_of_card_ne_one hcard_ne1,
      mem_networkLeaves_iff_of_card_ne_one hcardm_ne1]
    change (subdivideSupport G.support w' w a'₂ a₂).inDegree (.inl x) = 1 ∧
      (subdivideSupport G.support w' w a'₂ a₂).outDegree (.inl x) = 0 ↔
      G.support.inDegree x = 1 ∧ G.support.outDegree x = 0
    rw [subdivideSupport_inDegree_inl G hw'w ha'₂a₂ hne_edge,
      subdivideSupport_outDegree_inl G hw'w ha'₂a₂ hne_edge]
  have hleaf_inr : ∀ b : Bool, (.inr b : Fin m ⊕ Bool) ∉ networkLeaves G'.support := by
    intro b hb
    rw [mem_networkLeaves_iff_of_card_ne_one hcard_ne1] at hb
    cases b <;> simp only [G', subdivideNetwork_support, hsof, hsot] at hb <;> omega
  have htc : IsTimeConsistentMap G' τ' := by
    have htc_raw := timeConsistent_subdivide_step G τ hτ hw'_gt hw_le ha'₂_gt
    exact ⟨fun p q h ↦ by cases p <;> cases q <;> exact htc_raw.1 h,
      fun p q h ↦ by cases p <;> cases q <;> exact htc_raw.2 h⟩
  have hleaf0' : ∀ u ∈ networkLeaves G'.support, τ' u = 0 := by
    intro u hu
    cases u with
    | inl x => exact hleaf0 x ((hleaf_inl x).mp hu)
    | inr b => exact (hleaf_inr b hu).elim
  have hnonneg' : ∀ u : Fin m ⊕ Bool, 0 ≤ τ' u := by
    intro u
    cases u with
    | inl x => exact hnonneg x
    | inr _ =>
      have h1 := hnonneg w'
      have h2 := hnonneg a'₂
      have h3 := hnonneg a₂
      have hmin : 0 ≤ min (τ w') (τ a'₂) := le_min h1 h2
      dsimp [τ']; linarith
  have hbase' : IsBaseTreeEmbedding T G' (Sum.inl ∘ emb) := by
    refine ⟨hbase.1, Sum.inl_injective.comp hbase.2.1, ?_, ?_, ?_⟩
    · intro w₀
      exact (hbase.2.2.1 w₀).trans (hleaf_inl (emb w₀)).symm
    · intro x y
      refine (hbase.2.2.2.1 x y).trans ⟨?_, ?_⟩
      · exact reflTransGen_subdivideSupport_inl
      · exact reflTransGen_support_of_subdivideSupport_inl hw'w ha'₂a₂
    · intro p hp
      cases p with
      | inl x =>
        have hx_not : x ∉ Set.range emb := fun ⟨v, hv⟩ ↦ hp ⟨v, congrArg Sum.inl hv⟩
        have hsub := hbase.2.2.2.2 x hx_not
        rw [mem_subdivisionNodes_iff] at hsub ⊢
        change (subdivideSupport G.support w' w a'₂ a₂).inDegree (.inl x) = 1 ∧
          (subdivideSupport G.support w' w a'₂ a₂).outDegree (.inl x) = 1
        rw [subdivideSupport_inDegree_inl G hw'w ha'₂a₂ hne_edge,
          subdivideSupport_outDegree_inl G hw'w ha'₂a₂ hne_edge]
        exact hsub
      | inr b =>
        rw [mem_subdivisionNodes_iff]
        cases b
        · exact ⟨hsif, hsof⟩
        · exact ⟨hsit, hsot⟩
  have hnoLoss' : IsNoLoss G'.support l' := by
    intro p q hpq
    cases p with
    | inl x =>
      cases q with
      | inl y => exact hnoLoss_G hpq.1
      | inr b =>
        cases b <;> dsimp [G'] at hpq <;>
          rw [subdivideSupport_def] at hpq <;> dsimp only at hpq <;> subst hpq
        · intro d hd
          simp only [l', Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
          exact Or.inl ⟨hnoLoss_G hw'w hd, hd⟩
        · intro d hd
          simp only [l', Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
          exact Or.inl ⟨hd, hnoLoss_G ha'₂a₂ hd⟩
    | inr b =>
      cases b with
      | false =>
        cases q with
        | inl y =>
          dsimp [G'] at hpq
          rw [subdivideSupport_def] at hpq
          dsimp only at hpq; subst hpq
          intro d hd
          simp only [l', Finset.mem_union, Finset.mem_inter, Finset.mem_singleton] at hd
          rcases hd with ⟨hdw, _⟩ | rfl
          · exact hdw
          · exact hcw
        | inr _ => exact hpq.elim
      | true =>
        cases q with
        | inl y =>
          dsimp [G'] at hpq
          rw [subdivideSupport_def] at hpq
          dsimp only at hpq; subst hpq
          intro d hd
          simp only [l', Finset.mem_union, Finset.mem_inter, Finset.mem_singleton] at hd
          rcases hd with ⟨_, hda⟩ | rfl
          · exact hda
          · exact ha₂_fa.mem_self
        | inr _ => exact hpq.elim
  have hrem' : ∀ d ∉ insert c done, ∀ u : Fin m ⊕ Bool,
      d ∈ l' u ↔ ∃ v : V, d ∈ lam v ∧ ReflTransGen G'.support.Adj (.inl (emb v)) u := by
    intro d hd_not u
    have hdc : d ≠ c := fun h ↦ hd_not (Finset.mem_insert.mpr (Or.inl h))
    cases u with
    | inl x =>
      rw [hrem d hd_not x]
      refine ⟨fun ⟨v, hdv, hvx⟩ ↦ ⟨v, hdv, reflTransGen_subdivideSupport_inl hvx⟩,
        fun ⟨v, hdv, hvx⟩ ↦ ⟨v, hdv, reflTransGen_support_of_subdivideSupport_inl hw'w ha'₂a₂ hvx⟩⟩
    | inr b =>
      cases b
      · simp only [l', Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, hdc, or_false]
        change d ∈ l w ∧ d ∈ l w' ↔ ∃ v : V, d ∈ lam v ∧
          ReflTransGen (subdivideSupport G.support w' w a'₂ a₂).Adj (.inl (emb v)) (.inr false)
        simp only [subdivideSupport_reach_inr_false hw'w ha'₂a₂, ← hrem d hd_not w']
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnoLoss_G hw'w h, h⟩⟩
      · simp only [l', Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, hdc, or_false]
        change d ∈ l a'₂ ∧ d ∈ l a₂ ↔ ∃ v : V, d ∈ lam v ∧
          ReflTransGen (subdivideSupport G.support w' w a'₂ a₂).Adj (.inl (emb v)) (.inr true)
        simp only [subdivideSupport_reach_inr_true hw'w ha'₂a₂, ← hrem d hd_not a'₂]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnoLoss_G ha'₂a₂ h⟩⟩
  have hdone' : ∀ d ∈ done, HasUniqueOrigin G'.digraph (charVerts l' d) := by
    intro d hd_mem
    have hdc : d ≠ c := fun h ↦ hc_not_done (h ▸ hd_mem)
    obtain ⟨r, ⟨hr_mem, hr_reach⟩, hr_uniq⟩ := hdone d hd_mem
    have hlift_path : ∀ p q : charVerts l d,
        ReflTransGen (G.digraph.induce (charVerts l d)).Adj p q →
        ReflTransGen (G'.digraph.induce (charVerts l' d)).Adj
          ⟨.inl p.1, p.2⟩ ⟨.inl q.1, q.2⟩ := by
      intro p q hpq
      induction hpq with
      | refl => exact ReflTransGen.refl
      | @tail u v _ huv ih =>
        rw [Digraph.induce_adj] at huv
        rcases huv with hs | ht
        · by_cases h1 : u.1 = w' ∧ v.1 = w
          · rcases h1 with ⟨huw', hvw⟩
            have hmem_f : (.inr false : Fin m ⊕ Bool) ∈ charVerts l' d := by
              simp only [mem_charVerts_iff, l', Finset.mem_union, Finset.mem_inter,
                Finset.mem_singleton]
              exact Or.inl ⟨hvw ▸ v.2, huw' ▸ u.2⟩
            refine (ih.tail (c := ⟨.inr false, hmem_f⟩) ?_).tail ?_
            · rw [Digraph.induce_adj]; exact Or.inl huw'
            · rw [Digraph.induce_adj]; exact Or.inl hvw
          · by_cases h2 : u.1 = a'₂ ∧ v.1 = a₂
            · rcases h2 with ⟨hua', hva⟩
              have hmem_t : (.inr true : Fin m ⊕ Bool) ∈ charVerts l' d := by
                simp only [mem_charVerts_iff, l', Finset.mem_union, Finset.mem_inter,
                  Finset.mem_singleton]
                exact Or.inl ⟨hua' ▸ u.2, hva ▸ v.2⟩
              refine (ih.tail (c := ⟨.inr true, hmem_t⟩) ?_).tail ?_
              · rw [Digraph.induce_adj]; exact Or.inl hua'
              · rw [Digraph.induce_adj]; exact Or.inl hva
            · refine ih.tail ?_
              rw [Digraph.induce_adj]
              exact Or.inl ⟨hs, h1, h2⟩
        · refine ih.tail ?_
          rw [Digraph.induce_adj]
          exact Or.inr ht
    have hreach_inl : ∀ u : Fin m ⊕ Bool, ∀ hu : u ∈ charVerts l' d,
        ReflTransGen (G'.digraph.induce (charVerts l' d)).Adj ⟨.inl r, hr_mem⟩ ⟨u, hu⟩ := by
      intro u hu
      cases u with
      | inl x => exact hlift_path ⟨r, hr_mem⟩ ⟨x, hu⟩ (hr_reach x hu)
      | inr b =>
        cases b
        · have hdw' : d ∈ l w' := by
            simp only [mem_charVerts_iff, l', Finset.mem_union, Finset.mem_inter,
              Finset.mem_singleton, hdc, or_false] at hu
            exact hu.2
          refine (hlift_path ⟨r, hr_mem⟩ ⟨w', hdw'⟩ (hr_reach w' hdw')).tail ?_
          rw [Digraph.induce_adj]; exact Or.inl rfl
        · have hda' : d ∈ l a'₂ := by
            simp only [mem_charVerts_iff, l', Finset.mem_union, Finset.mem_inter,
              Finset.mem_singleton, hdc, or_false] at hu
            exact hu.1
          refine (hlift_path ⟨r, hr_mem⟩ ⟨a'₂, hda'⟩ (hr_reach a'₂ hda')).tail ?_
          rw [Digraph.induce_adj]; exact Or.inl rfl
    refine ⟨.inl r, ⟨hr_mem, hreach_inl⟩, ?_⟩
    intro r' ⟨hr'_mem, hr'_reach⟩
    have hto_r := hr'_reach (.inl r) hr_mem
    rcases reflTransGen_iff_eq_or_transGen.mp hto_r with heq | htr
    · exact (congrArg Subtype.val heq).symm
    · have hfrom_r := hreach_inl r' hr'_mem
      have hgen_cyc : ∀ z : charVerts l' d,
          ReflTransGen (G'.digraph.induce (charVerts l' d)).Adj ⟨.inl r, hr_mem⟩ z →
          TransGen (G'.digraph.induce (charVerts l' d)).Adj z ⟨.inl r, hr_mem⟩ →
          TransGen (G'.digraph.induce (charVerts l' d)).Adj ⟨.inl r, hr_mem⟩
            ⟨.inl r, hr_mem⟩ := by
        intro z hrz hzr
        induction hrz with
        | refl => exact hzr
        | @tail a b _ hab ih =>
          exact ih (TransGen.head hab hzr)
      have hcycle_ind := hgen_cyc ⟨r', hr'_mem⟩ hfrom_r htr
      have hcycle : TransGen G'.digraph.Adj (.inl r) (.inl r) := by
        have hgen : ∀ a b : charVerts l' d,
            TransGen (G'.digraph.induce (charVerts l' d)).Adj a b →
            TransGen G'.digraph.Adj a.1 b.1 := by
          intro a b hab
          induction hab with
          | single h => rw [Digraph.induce_adj] at h; exact TransGen.single h
          | @tail _ _ _ hbc ih => rw [Digraph.induce_adj] at hbc; exact ih.tail hbc
        exact hgen _ _ hcycle_ind
      exact (G'.isBinaryNetwork_digraph.isAcyclic (.inl r) hcycle).elim
  have hfa_inr_true : IsFirstAppearance G'.support l' c (.inr true) := by
    refine ⟨⟨.inl a'₂, rfl, ha'₂_not⟩, ?_⟩
    intro q hq
    cases q with
    | inl y =>
      have hay : ReflTransGen G.support.Adj a₂ y :=
        (subdivideSupport_reach_from_inr_true hw'w ha'₂a₂).mp hq
      exact hnoLoss_G.subset_of_reflTransGen hay ha₂_fa.mem_self
    | inr b =>
      cases b
      · exfalso
        have hto_w' : ReflTransGen (subdivideSupport G.support w' w a'₂ a₂).Adj
            (.inr true) (.inl w') := by
          rcases reflTransGen_iff_eq_or_transGen.mp hq with heq_f | htr_f
          · cases heq_f
          · obtain ⟨p, htp, hpf⟩ := TransGen.tail'_iff.mp htr_f
            cases p with
            | inl z =>
              dsimp [G'] at hpf
              rw [subdivideSupport_def] at hpf; dsimp only at hpf
              subst hpf
              exact htp
            | inr d =>
              cases d <;> dsimp [G'] at hpf <;> simp [subdivideSupport_def] at hpf
        have h1 : ReflTransGen G.support.Adj a₂ w' :=
          (subdivideSupport_reach_from_inr_true hw'w ha'₂a₂).mp hto_w'
        have h4 : ∀ z : Fin m, ReflTransGen G.support.Adj a₂ z → τ z ≤ τ a₂ := by
          intro z haz
          induction haz with
          | refl => exact le_rfl
          | @tail _ _ _ hab ih => exact (le_of_lt (hτ.1 hab)).trans ih
        have hw'_le := h4 w' h1
        linarith
      · simp [l']
  have hfa_other : ∀ x : Fin m, IsFirstAppearance G.support l c x → x ≠ a₁ → x ≠ a₂ →
      IsFirstAppearance G'.support l' c (.inl x) := by
    intro x hx hxa₁ hxa₂
    have hx_ne_w : x ≠ w := by
      rintro rfl
      exact (firstAppearance_pairwise_incomparable
        G.isRootedTree_support.isRootedForest ha₁_fa hx hxa₁.symm).1 ha₁_w
    obtain ⟨⟨p, hpx, hp_not⟩, hdesc⟩ := hx
    refine ⟨⟨.inl p, ⟨hpx, fun h ↦ hx_ne_w h.2, fun h ↦ hxa₂ h.2⟩, hp_not⟩, ?_⟩
    intro q hq
    cases q with
    | inl y =>
      exact hdesc y (reflTransGen_support_of_subdivideSupport_inl hw'w ha'₂a₂ hq)
    | inr b =>
      cases b <;> simp only [l', Finset.mem_union, Finset.mem_singleton, or_true]
  have hrc'_mem : c ∈ l' rc' := by
    dsimp [rc']
    split_ifs <;> simp [l', hrc_mem]
  have hlift_c : ∀ u : Fin m, ∀ hu : c ∈ l u,
      ReflTransGen (G.digraph.induce (charVerts l c)).Adj ⟨rc, hrc_mem⟩ ⟨u, hu⟩ →
      ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj ⟨rc', hrc'_mem⟩ ⟨.inl u, hu⟩ := by
    intro u hu hpq
    have hgen : ∀ q : charVerts l c,
        ReflTransGen (G.digraph.induce (charVerts l c)).Adj ⟨rc, hrc_mem⟩ q →
        ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj
          ⟨.inl rc, hrc_mem⟩ ⟨.inl q.1, q.2⟩ := by
      intro q hq
      induction hq with
      | refl => exact ReflTransGen.refl
      | @tail a b _ hab ih =>
        rw [Digraph.induce_adj] at hab
        rcases hab with hs | ht
        · by_cases h1 : a.1 = w' ∧ b.1 = w
          · rcases h1 with ⟨haw', hbw⟩
            have hf_mem : (.inr false : Fin m ⊕ Bool) ∈ charVerts l' c := by
              simp [mem_charVerts_iff, l']
            refine (ih.tail (c := ⟨.inr false, hf_mem⟩) ?_).tail ?_
            · rw [Digraph.induce_adj]; exact Or.inl haw'
            · rw [Digraph.induce_adj]; exact Or.inl hbw
          · by_cases h2 : a.1 = a'₂ ∧ b.1 = a₂
            · rcases h2 with ⟨haa', hba⟩
              have ht_mem : (.inr true : Fin m ⊕ Bool) ∈ charVerts l' c := by
                simp [mem_charVerts_iff, l']
              refine (ih.tail (c := ⟨.inr true, ht_mem⟩) ?_).tail ?_
              · rw [Digraph.induce_adj]; exact Or.inl haa'
              · rw [Digraph.induce_adj]; exact Or.inl hba
            · refine ih.tail ?_
              rw [Digraph.induce_adj]; exact Or.inl ⟨hs, h1, h2⟩
        · refine ih.tail ?_
          rw [Digraph.induce_adj]; exact Or.inr ht
    have hinl_reach := hgen ⟨u, hu⟩ hpq
    by_cases hw'eq : w' = a'₁
    · have hrc'_eq : rc' = .inr false := by dsimp [rc']; simp [hw'eq]
      have hweq : w = a₁ := hw'_iff.mp hw'eq
      have hrceq : rc = a₁ := hrc_eq_of_w hweq
      have hstep : (G'.digraph.induce (charVerts l' c)).Adj
          ⟨rc', hrc'_mem⟩ ⟨.inl rc, hrc_mem⟩ := by
        rw [Digraph.induce_adj]
        change (subdivideSupport G.support w' w a'₂ a₂ ⊔ subdivideTransferGraph G.transfer).Adj
          rc' (.inl rc)
        rw [hrc'_eq, hrceq, hweq]
        exact Or.inl rfl
      exact ReflTransGen.head hstep hinl_reach
    · have hrc'_eq : rc' = .inl rc := by dsimp [rc']; simp [hw'eq]
      have hsub_eq : (⟨rc', hrc'_mem⟩ : charVerts l' c) = ⟨.inl rc, hrc_mem⟩ :=
        Subtype.ext hrc'_eq
      rw [hsub_eq]; exact hinl_reach
  have hf_mem : (.inr false : Fin m ⊕ Bool) ∈ charVerts l' c := by simp [mem_charVerts_iff, l']
  have ht_mem : (.inr true : Fin m ⊕ Bool) ∈ charVerts l' c := by simp [mem_charVerts_iff, l']
  have hrc'_to_f : ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj
      ⟨rc', hrc'_mem⟩ ⟨.inr false, hf_mem⟩ := by
    by_cases hw'eq : w' = a'₁
    · have hrc'_eq : rc' = .inr false := by dsimp [rc']; simp [hw'eq]
      have hsub_eq : (⟨rc', hrc'_mem⟩ : charVerts l' c) = ⟨.inr false, hf_mem⟩ :=
        Subtype.ext hrc'_eq
      rw [hsub_eq]
    · have ha₁_w' : ReflTransGen G.support.Adj a₁ w' := by
        rcases reflTransGen_iff_eq_or_transGen.mp ha₁_w with heq | htr
        · rw [heq] at hw'w
          exact (hw'eq (G.isRootedTree_support.isRootedForest.eq_of_adj_right hw'w ha'₁a₁)).elim
        · obtain ⟨p, ha₁p, hpw⟩ := TransGen.tail'_iff.mp htr
          rw [G.isRootedTree_support.isRootedForest.eq_of_adj_right hpw hw'w] at ha₁p
          exact ha₁p
      have hcw' : c ∈ l w' :=
        hnoLoss_G.subset_of_reflTransGen ha₁_w' ha₁_fa.mem_self
      have ha₁_to_w' : ReflTransGen (G.digraph.induce (charVerts l c)).Adj
          ⟨a₁, ha₁_fa.mem_self⟩ ⟨w', hcw'⟩ := by
        have hgen : ∀ z : Fin m, ReflTransGen G.support.Adj a₁ z →
            ∀ hz : c ∈ l z,
            ReflTransGen (G.digraph.induce (charVerts l c)).Adj
              ⟨a₁, ha₁_fa.mem_self⟩ ⟨z, hz⟩ := by
          intro z haz
          induction haz with
          | refl => intro _; exact ReflTransGen.refl
          | @tail d e had hde ih =>
            intro he
            have hcd : c ∈ l d := hnoLoss_G.subset_of_reflTransGen had ha₁_fa.mem_self
            refine (ih hcd).tail ?_
            rw [Digraph.induce_adj]; exact Or.inl hde
        exact hgen w' ha₁_w' hcw'
      have hrc_to_w' : ReflTransGen (G.digraph.induce (charVerts l c)).Adj
          ⟨rc, hrc_mem⟩ ⟨w', hcw'⟩ := hrc_to_a₁.trans ha₁_to_w'
      refine (hlift_c w' hcw' hrc_to_w').tail ?_
      rw [Digraph.induce_adj]; exact Or.inl rfl
  have hrc'_to_t : ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj
      ⟨rc', hrc'_mem⟩ ⟨.inr true, ht_mem⟩ := by
    refine hrc'_to_f.tail ?_
    rw [Digraph.induce_adj]; exact Or.inr trivial
  have hrc'_new : ∀ u : Fin m ⊕ Bool,
      (u = .inr false ∨ u = .inr true ∨
        ∃ y : Fin m, u = .inl y ∧ ReflTransGen G.support.Adj a₂ y) →
      ∃ hu : c ∈ l' u,
        ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj ⟨rc', hrc'_mem⟩ ⟨u, hu⟩ := by
    rintro u (rfl | rfl | ⟨y, rfl, ha₂y⟩)
    · exact ⟨hf_mem, hrc'_to_f⟩
    · exact ⟨ht_mem, hrc'_to_t⟩
    · have hcy : c ∈ l y := hnoLoss_G.subset_of_reflTransGen ha₂y ha₂_fa.mem_self
      refine ⟨hcy, ?_⟩
      have ha₂_to_y : ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj
          ⟨.inl a₂, ha₂_fa.mem_self⟩ ⟨.inl y, hcy⟩ := by
        have hgen : ∀ z : Fin m, ReflTransGen G.support.Adj a₂ z →
            ∀ hz : c ∈ l z,
            ReflTransGen (G'.digraph.induce (charVerts l' c)).Adj
              ⟨.inl a₂, ha₂_fa.mem_self⟩ ⟨.inl z, hz⟩ := by
          intro z haz
          induction haz with
          | refl => intro _; exact ReflTransGen.refl
          | @tail d e had hde ih =>
            intro he
            have hcd : c ∈ l d := hnoLoss_G.subset_of_reflTransGen had ha₂_fa.mem_self
            have had_lift := ih hcd
            by_cases h1 : d = w' ∧ e = w
            · rcases h1 with ⟨rfl, rfl⟩
              refine (had_lift.tail (c := ⟨.inr false, hf_mem⟩) ?_).tail ?_
              · rw [Digraph.induce_adj]; exact Or.inl rfl
              · rw [Digraph.induce_adj]; exact Or.inl rfl
            · by_cases h2 : d = a'₂ ∧ e = a₂
              · rcases h2 with ⟨rfl, rfl⟩
                refine (had_lift.tail (c := ⟨.inr true, ht_mem⟩) ?_).tail ?_
                · rw [Digraph.induce_adj]; exact Or.inl rfl
                · rw [Digraph.induce_adj]; exact Or.inl rfl
              · refine had_lift.tail ?_
                rw [Digraph.induce_adj]; exact Or.inl ⟨hde, h1, h2⟩
        exact hgen y ha₂y hcy
      refine (hrc'_to_t.tail ?_).trans ha₂_to_y
      rw [Digraph.induce_adj]; exact Or.inl rfl
  exact ⟨htc, hleaf0', hnonneg', hbase', fun v ↦ hpres v, hnoLoss', hdone', hrem',
    hfa_inr_true, hfa_other, hrc'_mem, hlift_c, hrc'_new⟩

end GreedyStepInvariants

end Papers.arxiv_2312_02962
