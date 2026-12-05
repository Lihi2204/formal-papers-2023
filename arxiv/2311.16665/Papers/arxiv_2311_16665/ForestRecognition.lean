module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16665.Defs
public import Papers.arxiv_2311_16665.GirthRecognition

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Adversary Recognition for Forests (`arXiv:2311.16665`, Section 4 & Appendix A.1)

This module formalizes Section 4 (*"Adversary recognition for forests"*) and Appendix A.1
(*"Components of cards of connected graphs"*) of Gabriëlle Zwaneveld, *"Recognizing Trees From
Incomplete Decks"*, `arXiv:2311.16665` (*Journal of Graph Theory*, 2025), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2311_16665.manyK2`: disjoint union of `m` isolated edges `K_2`.
* `Papers.arxiv_2311_16665.family1Forest`, `Papers.arxiv_2311_16665.family1Unicyclic`,
  `Papers.arxiv_2311_16665.hasCommonCards_family1`,
  `Papers.arxiv_2311_16665.not_isBipartite_family1Unicyclic`: Family 1
  (`P_k ∪ (k + 1) K_1` vs. `C_{k+1} ∪ k K_1`, sharing `k + 1` cards on `2k + 1` vertices).
* `Papers.arxiv_2311_16665.family2Forest`, `Papers.arxiv_2311_16665.family2Unicyclic`,
  `Papers.arxiv_2311_16665.hasCommonCards_family2`: Family 2
  (`P_{2k-1} ∪ k K_2` vs. `C_{2k} ∪ (k - 1) K_2 ∪ K_1`, sharing `2k` cards on `4k - 1` vertices).
* `Papers.arxiv_2311_16665.family3Forest`, `Papers.arxiv_2311_16665.family3Unicyclic`,
  `Papers.arxiv_2311_16665.hasCommonCards_family3`,
  `Papers.arxiv_2311_16665.not_isBipartite_family3Unicyclic`: Family 3
  (`S_1[P_k] ∪ K_1` vs. `S_1[C_{k+1}]'`, sharing `k + 1` cards on `2k + 1` vertices).
* `Papers.arxiv_2311_16665.component_iso_cards_le`,
  `Papers.arxiv_2311_16665.component_card_eq_cards_le`,
  `Papers.arxiv_2311_16665.exists_connected_component_iso_sharp`: Appendix A.1 component-card
  bounds and their sharpness construction.
* `Papers.arxiv_2311_16665.exists_commonCard_deg_two_and_comp_le`,
  `Papers.arxiv_2311_16665.card_connectedComponent_forest_le_add_one`:
  Lemma `\label{relation K_F}`.
* `Papers.arxiv_2311_16665.compIsoClass`, `Papers.arxiv_2311_16665.compSpectrum`,
  `Papers.arxiv_2311_16665.otherComps`: component spectrum API used by `ForestMain.lean` for
  Theorem `\label{main forest}`.

## Source correspondence (`main.tex`)

* Lines 359–406: `family1Forest`, `family1Unicyclic`, `family2Forest`,
  `family2Unicyclic`, `family3Forest`, `family3Unicyclic`, and `hasCommonCards_family1/2/3`.
* Lines 688–690 (`n ≡ 1 mod 4` bipartite vs. non-bipartite families):
  `isBipartite_family1Forest`, `not_isBipartite_family1Unicyclic`,
  `isBipartite_family3Forest`, `not_isBipartite_family3Unicyclic`.
* Lines 738–758 (Appendix A.1 `\label{component H in connected}`, Remark at L751–753):
  `component_iso_cards_le`, `component_card_eq_cards_le`,
  `exists_connected_component_iso_sharp`.
* Lines 411–420: `exists_commonCard_deg_two_and_comp_le`,
  `card_connectedComponent_forest_le_add_one`.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Disjoint Sum, Path/Cycle Deletion, and `starOf` Helpers -/

private lemma walk_induce_isCycle {W : Type*} {G : SimpleGraph W} {U : Set W}
    {u : W} {c : G.Walk u u} (hc : c.IsCycle) (hp : ∀ z ∈ c.support, z ∈ U) :
    (c.induce U hp).IsCycle := by
  have h : (c.induce U hp).map (Embedding.induce U).toHom = c := Walk.ext_support
    ((Walk.support_map _ _).trans (by rw [Walk.support_induce, List.map_attachWith]; simp))
  rw [← h] at hc; exact hc.of_map

private lemma isAcyclic_of_range_inl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph (V ⊕ W)} (hG : G.IsAcyclic)
    (hadj : ∀ u v : V, H.Adj (.inl u) (.inl v) → G.Adj u v)
    {u : V} {c : H.Walk (.inl u) (.inl u)} (hc : c.IsCycle)
    (hmem : ∀ z ∈ c.support, z ∈ Set.range (Sum.inl : V → V ⊕ W)) : False :=
  hG _ ((walk_induce_isCycle hc hmem).map (f := {
    toFun := fun z ↦ z.2.choose
    map_rel' := fun {z₁ z₂} h ↦ hadj _ _ (by
      change H.Adj z₁.1 z₂.1 at h; rwa [z₁.2.choose_spec, z₂.2.choose_spec]) })
    fun z₁ z₂ h ↦ Subtype.ext
      (z₁.2.choose_spec.symm.trans ((congrArg Sum.inl h).trans z₂.2.choose_spec)))

private lemma isAcyclic_sum_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) {a : V} {c : (G ⊕g H).Walk (.inl a) (.inl a)} (hc : c.IsCycle) : False := by
  classical
  exact isAcyclic_of_range_inl hG (fun _ _ h ↦ h) hc fun z hz ↦ match z with
    | .inl x => ⟨x, rfl⟩
    | .inr y => (not_reachable_sum_inl_inr a y (c.takeUntil (.inr y) hz).reachable).elim

private lemma isAcyclic_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) (hH : H.IsAcyclic) : (G ⊕g H).IsAcyclic := fun u _ hc ↦ by
  cases u with
  | inl _ => exact isAcyclic_sum_inl hG hc
  | inr _ =>
    let f : G ⊕g H →g H ⊕g G :=
      ⟨Equiv.sumComm V W, fun {x y} h ↦ by cases x <;> cases y <;> exact h⟩
    exact isAcyclic_sum_inl hH (hc.map (f := f) (Equiv.sumComm V W).injective)

private lemma isAcyclic_pathGraph (n : ℕ) : (pathGraph n).IsAcyclic :=
  isAcyclic_of_forall_adj_le_eq Fin.val fun _ _ _ hvu hvw _ _ ↦ by
    rw [pathGraph_adj] at hvu hvw; exact Fin.ext (by omega)

private lemma not_isAcyclic_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    ¬ (cycleGraph m).IsAcyclic := fun h ↦ by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact h (cycleGraph.cycle k) cycleGraph.isCycle_cycle

private lemma not_isAcyclic_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hG : ¬ G.IsAcyclic) : ¬ H.IsAcyclic := fun hH ↦ hG (hH.embedding f)

private def isoDeleteSumLeft {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    (G ⊕g H).deleteVertex (.inl v) ≃g G.deleteVertex v ⊕g H where
  toFun | ⟨.inl a, ha⟩ => .inl ⟨a, fun h ↦ ha (congrArg Sum.inl h)⟩ | ⟨.inr b, _⟩ => .inr b
  invFun | .inl ⟨a, ha⟩ => ⟨.inl a, fun h ↦ ha (Sum.inl.inj h)⟩ | .inr b => ⟨.inr b, by simp⟩
  left_inv := by rintro ⟨a | b, _⟩ <;> rfl
  right_inv := by rintro (⟨a, _⟩ | b) <;> rfl
  map_rel_iff' := by rintro ⟨a₁ | b₁, _⟩ ⟨a₂ | b₂, _⟩ <;> simp [deleteVertex_adj]

private def isoDeleteSumRight {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G ⊕g H).deleteVertex (.inr w) ≃g G ⊕g H.deleteVertex w where
  toFun | ⟨.inl a, _⟩ => .inl a | ⟨.inr b, hb⟩ => .inr ⟨b, fun h ↦ hb (congrArg Sum.inr h)⟩
  invFun | .inl a => ⟨.inl a, by simp⟩ | .inr ⟨b, hb⟩ => ⟨.inr b, fun h ↦ hb (Sum.inr.inj h)⟩
  left_inv := by rintro ⟨a | b, _⟩ <;> rfl
  right_inv := by rintro (a | ⟨b, _⟩) <;> rfl
  map_rel_iff' := by rintro ⟨a₁ | b₁, _⟩ ⟨a₂ | b₂, _⟩ <;> simp [deleteVertex_adj]

private lemma deleteVertex_bot_iso {V W : Type*} [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W + 1) (v : V) :
    Nonempty ((⊥ : SimpleGraph V).deleteVertex v ≃g (⊥ : SimpleGraph W)) := by
  classical
  exact ⟨⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega), by simp⟩⟩

private noncomputable def cycleGraphDeleteVertexIso {n m : ℕ} (hn : n = m + 1) (_hm : 1 ≤ m)
    (i : Fin n) : pathGraph m ≃g (cycleGraph n).deleteVertex i := by
  subst hn
  let f : Fin m → {x : Fin (m + 1) // x ≠ i} := fun j ↦
    ⟨i + ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, fun h ↦ by
      have hv := congrArg Fin.val (by simpa using congrArg (· - i) h :
        (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (m + 1)) = 0)
      simp only [Fin.val_zero] at hv; omega⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun j₁ j₂ h ↦ Fin.ext (by
      have hv := congrArg Fin.val (add_left_cancel (Subtype.mk.inj h)); dsimp only at hv; omega),
    by rw [Fintype.card_fin, Fintype.card_subtype_compl]; simp⟩
  refine ⟨Equiv.ofBijective f hbij, fun {a b} ↦ ?_⟩
  change (cycleGraph (m + 1)).Adj (f a).1 (f b).1 ↔ (pathGraph m).Adj a b
  rw [cycleGraph_adj', pathGraph_adj]
  have hsub : ∀ x y : Fin m,
      ((i + ⟨x.1 + 1, by omega⟩) - (i + ⟨y.1 + 1, by omega⟩)).val = 1 ↔ y.1 + 1 = x.1 :=
    fun x y ↦ by
      rw [add_sub_add_left_eq_sub]
      by_cases hle : (⟨y.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨x.1 + 1, by omega⟩
      · rw [Fin.sub_val_of_le hle]; have hle' : y.1 + 1 ≤ x.1 + 1 := Fin.le_def.mp hle
        dsimp only at hle' ⊢; omega
      · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)]
        have hlt : x.1 + 1 < y.1 + 1 := Fin.lt_def.mp (lt_of_not_ge hle); dsimp only at hlt ⊢; omega
  rw [hsub a b, hsub b a]; omega

private lemma cycleGraphDeleteVertex_apply (m : ℕ) (hm : 1 ≤ m) (i : Fin (m + 1)) (j : Fin m) :
    (cycleGraphDeleteVertexIso rfl hm i j).1 = i + ⟨j.1 + 1, by omega⟩ := rfl

private lemma starOf_adj_inr_eq {V : Type*} (G : SimpleGraph V) (v : V) :
    ∀ w : V ⊕ V, (starOf G).Adj (.inr v) w → w = .inl v
  | .inl x, h => congrArg Sum.inl ((starOf_adj_inr_inl G v x).mp h).symm
  | .inr x, h => ((starOf_adj_inr_inr G v x) h).elim

/-- Attaching a leaf to every vertex of an acyclic graph `G` preserves acyclicity. -/
theorem isAcyclic_starOf {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    (starOf G).IsAcyclic := by
  classical
  intro u c hc
  have hmem : ∀ z ∈ c.support, z ∈ Set.range (Sum.inl : V → V ⊕ V) := fun z hz ↦ by
    cases z with
    | inl x => exact ⟨x, rfl⟩
    | inr v =>
      let c' := c.rotate (.inr v) hz; have hc' : c'.IsCycle := hc.rotate hz
      exact (hc'.snd_ne_penultimate
        ((starOf_adj_inr_eq G v c'.snd (c'.adj_snd hc'.not_nil)).trans
          (starOf_adj_inr_eq G v c'.penultimate (c'.adj_penultimate hc'.not_nil).symm).symm)).elim
  obtain ⟨a, ha⟩ := hmem u c.start_mem_support; subst ha
  exact isAcyclic_of_range_inl hG (fun _ _ h ↦ (starOf_adj_inl_inl G _ _).mp h) hc hmem

/-! ### 2. Three Infinite Families Attaining `⌊n / 2⌋ + 1` Common Cards -/

/-- Disjoint union `m K_2` of `m` isolated edges on `Fin m × Fin 2`. -/
def manyK2 (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩

@[simp, grind =]
theorem manyK2_adj {m : ℕ} {u v : Fin m × Fin 2} :
    (manyK2 m).Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := Iff.rfl

/-- `m K_2` is acyclic. -/
theorem isAcyclic_manyK2 (m : ℕ) : (manyK2 m).IsAcyclic := fun u c hc ↦ by
  obtain ⟨h1s, h2s⟩ := manyK2_adj.mp (c.adj_snd hc.not_nil)
  obtain ⟨h1p, h2p⟩ := manyK2_adj.mp (c.adj_penultimate hc.not_nil).symm
  exact hc.snd_ne_penultimate (Prod.ext (h1s.symm.trans h1p) (Fin.ext (by
    have := u.2.isLt; have := c.snd.2.isLt; have := c.penultimate.2.isLt
    have hns : u.2.1 ≠ c.snd.2.1 := fun h ↦ h2s (Fin.ext h)
    have hnp : u.2.1 ≠ c.penultimate.2.1 := fun h ↦ h2p (Fin.ext h); omega)))

private noncomputable def manyK2DeleteVertexIso (m : ℕ) (_hm : 1 ≤ m) (x₀ : Fin m × Fin 2) :
    (manyK2 m).deleteVertex x₀ ≃g manyK2 (m - 1) ⊕g (⊥ : SimpleGraph (Fin 1)) := by
  classical
  let eIdx : Fin (m - 1) ≃ {i : Fin m // i ≠ x₀.1} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype_compl]; simp)
  let flip : Fin 2 := ⟨1 - x₀.2.1, by omega⟩
  have hflip : flip ≠ x₀.2 := fun h ↦ by
    have hv := congrArg Fin.val h; have := x₀.2.isLt; dsimp only [flip] at hv; omega
  let f : (Fin (m - 1) × Fin 2) ⊕ Fin 1 → {x : Fin m × Fin 2 // x ≠ x₀} := fun
    | .inl (j, b) => ⟨((eIdx j).1, b), fun h ↦ (eIdx j).2 (congrArg Prod.fst h)⟩
    | .inr _ => ⟨(x₀.1, flip), fun h ↦ hflip (congrArg Prod.snd h)⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    rintro (⟨j₁, b₁⟩ | r₁) (⟨j₂, b₂⟩ | r₂) h
    · exact congrArg Sum.inl (Prod.ext (eIdx.injective (Subtype.ext (congrArg (·.1.1) h)))
        (congrArg (·.1.2) h))
    · exact ((eIdx j₁).2 (congrArg (·.1.1) h)).elim
    · exact ((eIdx j₂).2 (congrArg (·.1.1) h).symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim r₁ r₂), by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_subtype_compl]
    simp only [Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin]; omega⟩
  refine (⟨Equiv.ofBijective f hbij, ?_⟩ :
    manyK2 (m - 1) ⊕g (⊥ : SimpleGraph (Fin 1)) ≃g (manyK2 m).deleteVertex x₀).symm
  rintro (⟨j₁, b₁⟩ | _) (⟨j₂, b₂⟩ | _) <;>
    simp [f, deleteVertex_adj, Subtype.val_inj, (eIdx _).2, (eIdx _).2.symm]

/-- Family 1 forest (`main.tex:372`): `P_k ∪ (k + 1) K_1` on `2k + 1` vertices. -/
def family1Forest (k : ℕ) : SimpleGraph (Fin k ⊕ Fin (k + 1)) :=
  pathGraph k ⊕g (⊥ : SimpleGraph (Fin (k + 1)))

/-- Family 1 unicyclic graph (`main.tex:372`): `C_{k+1} ∪ k K_1` on `2k + 1` vertices. -/
def family1Unicyclic (k : ℕ) : SimpleGraph (Fin (k + 1) ⊕ Fin k) :=
  cycleGraph (k + 1) ⊕g (⊥ : SimpleGraph (Fin k))

private lemma card_family1Forest (k : ℕ) : Fintype.card (Fin k ⊕ Fin (k + 1)) = 2 * k + 1 := by
  simp; omega

private lemma card_family1Unicyclic (k : ℕ) :
    Fintype.card (Fin (k + 1) ⊕ Fin k) = 2 * k + 1 := by
  simp; omega

theorem isAcyclic_family1Forest (k : ℕ) : (family1Forest k).IsAcyclic :=
  isAcyclic_sum (isAcyclic_pathGraph k) isAcyclic_bot

theorem not_isAcyclic_family1Unicyclic {k : ℕ} (hk : 2 ≤ k) : ¬ (family1Unicyclic k).IsAcyclic :=
  not_isAcyclic_of_embedding Embedding.sumInl (not_isAcyclic_cycleGraph (by omega))

private lemma hasCommonCards_of_injective_pair {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (f : Fin k → V) (hf : Function.Injective f)
    (g : Fin k → W) (hg : Function.Injective g)
    (hiso : ∀ i : Fin k, Nonempty (G.deleteVertex (f i) ≃g H.deleteVertex (g i))) :
    G.HasCommonCards H k := by
  classical
  let φ₀ : Fin k ≃ Finset.univ.map ⟨f, hf⟩ :=
    Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h ↦ hf (Subtype.mk.inj h),
       fun ⟨_, hx⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp hx; ⟨i, Subtype.ext hi⟩⟩
  let ψ₀ : Fin k ≃ Finset.univ.map ⟨g, hg⟩ :=
    Equiv.ofBijective (fun i ↦ ⟨g i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h ↦ hg (Subtype.mk.inj h),
       fun ⟨_, hx⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp hx; ⟨i, Subtype.ext hi⟩⟩
  refine ⟨_, _, φ₀.symm.trans ψ₀, by simp, fun v ↦ ?_⟩
  obtain ⟨i, rfl⟩ := φ₀.surjective v
  rw [show (φ₀.symm.trans ψ₀) (φ₀ i) = ψ₀ i by simp]; exact hiso i

/-- Family 1 shares `⌊(2k + 1) / 2⌋ + 1 = k + 1` common cards for all `k ≥ 2`. -/
theorem hasCommonCards_family1 {k : ℕ} (hk : 2 ≤ k) :
    (family1Forest k).HasCommonCards (family1Unicyclic k) ((2 * k + 1) / 2 + 1) := by
  rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega]
  refine hasCommonCards_of_injective_pair Sum.inr Sum.inr_injective Sum.inl Sum.inl_injective
    fun i ↦ ?_
  obtain ⟨eBot⟩ := deleteVertex_bot_iso (V := Fin (k + 1)) (W := Fin k) (by simp) i
  exact ⟨((isoDeleteSumRight _ _ i).trans (Iso.sumCongr Iso.refl eBot)).trans
    ((isoDeleteSumLeft _ _ i).trans
      (Iso.sumCongr (cycleGraphDeleteVertexIso rfl (by omega) i).symm Iso.refl)).symm⟩

theorem isBipartite_family1Forest (k : ℕ) : (family1Forest k).IsBipartite :=
  (isAcyclic_family1Forest k).isBipartite

/-- For even `k ≥ 2` (`n = 2k + 1 ≡ 1 mod 4`), `family1Unicyclic k` is non-bipartite
(`main.tex:688-689`). -/
theorem not_isBipartite_family1Unicyclic {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ¬ (family1Unicyclic k).IsBipartite := fun hbip ↦ by
  have hchr := hbip.of_sum_left.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd (k + 1) (by omega) heven.add_one] at hchr; norm_num at hchr

/-- Family 2 forest (`main.tex:373`): `P_{2k-1} ∪ k K_2` on `4k - 1` vertices. -/
def family2Forest (k : ℕ) : SimpleGraph (Fin (2 * k - 1) ⊕ (Fin k × Fin 2)) :=
  pathGraph (2 * k - 1) ⊕g manyK2 k

/-- Family 2 unicyclic graph (`main.tex:373`): `C_{2k} ∪ (k - 1) K_2 ∪ K_1` on `4k - 1`
vertices. -/
def family2Unicyclic (k : ℕ) : SimpleGraph (Fin (2 * k) ⊕ ((Fin (k - 1) × Fin 2) ⊕ Fin 1)) :=
  cycleGraph (2 * k) ⊕g (manyK2 (k - 1) ⊕g (⊥ : SimpleGraph (Fin 1)))

private lemma card_family2Forest {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Fin (2 * k - 1) ⊕ (Fin k × Fin 2)) = 4 * k - 1 := by simp; omega

private lemma card_family2Unicyclic {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Fin (2 * k) ⊕ ((Fin (k - 1) × Fin 2) ⊕ Fin 1)) = 4 * k - 1 := by simp; omega

theorem isAcyclic_family2Forest (k : ℕ) : (family2Forest k).IsAcyclic :=
  isAcyclic_sum (isAcyclic_pathGraph _) (isAcyclic_manyK2 k)

theorem not_isAcyclic_family2Unicyclic {k : ℕ} (hk : 2 ≤ k) :
    ¬ (family2Unicyclic k).IsAcyclic :=
  not_isAcyclic_of_embedding Embedding.sumInl (not_isAcyclic_cycleGraph (by omega))

/-- Family 2 shares `⌊(4k - 1) / 2⌋ + 1 = 2k` common cards for all `k ≥ 2`. -/
theorem hasCommonCards_family2 {k : ℕ} (hk : 2 ≤ k) :
    (family2Forest k).HasCommonCards (family2Unicyclic k) ((4 * k - 1) / 2 + 1) := by
  classical
  rw [show (4 * k - 1) / 2 + 1 = 2 * k by omega]
  let idxEquiv : (Fin k × Fin 2) ≃ Fin (2 * k) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  refine hasCommonCards_of_injective_pair (fun i ↦ .inr (idxEquiv.symm i))
    (Sum.inr_injective.comp idxEquiv.symm.injective) Sum.inl Sum.inl_injective fun i ↦ ?_
  have e1 := (isoDeleteSumRight (pathGraph (2 * k - 1)) (manyK2 k) (idxEquiv.symm i)).trans
    (Iso.sumCongr Iso.refl (manyK2DeleteVertexIso k (by omega) (idxEquiv.symm i)))
  have e2 := (isoDeleteSumLeft (cycleGraph (2 * k))
    (manyK2 (k - 1) ⊕g (⊥ : SimpleGraph (Fin 1))) i).trans
    (Iso.sumCongr (cycleGraphDeleteVertexIso (m := 2 * k - 1) (by omega) (by omega) i).symm
      Iso.refl)
  exact ⟨e1.trans e2.symm⟩

/-- Family 3 forest (`main.tex:374`): `S_1[P_k] ∪ K_1` on `2k + 1` vertices. -/
def family3Forest (k : ℕ) : SimpleGraph ((Fin k ⊕ Fin k) ⊕ Fin 1) :=
  starOf (pathGraph k) ⊕g (⊥ : SimpleGraph (Fin 1))

/-- Family 3 unicyclic graph (`main.tex:374`): `S_1[C_{k+1}]'` on `2k + 1` vertices. -/
def family3Unicyclic (k : ℕ) :
    SimpleGraph {x : Fin (k + 1) ⊕ Fin (k + 1) // x ≠ Sum.inr 0} :=
  starOfMinusLeaf (cycleGraph (k + 1)) 0

private lemma card_family3Forest (k : ℕ) :
    Fintype.card ((Fin k ⊕ Fin k) ⊕ Fin 1) = 2 * k + 1 := by simp; omega

private lemma card_family3Unicyclic (k : ℕ) :
    Fintype.card {x : Fin (k + 1) ⊕ Fin (k + 1) // x ≠ Sum.inr 0} = 2 * k + 1 := by
  rw [Fintype.card_subtype_compl]; simp; omega

theorem isAcyclic_family3Forest (k : ℕ) : (family3Forest k).IsAcyclic :=
  isAcyclic_sum (isAcyclic_starOf (isAcyclic_pathGraph k)) isAcyclic_bot

private def cycleGraphToFamily3Embedding (k : ℕ) :
    cycleGraph (k + 1) ↪g family3Unicyclic k where
  toFun i := ⟨.inl i, by simp⟩
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := by
    intro a b; change (starOfMinusLeaf (cycleGraph (k + 1)) 0).Adj ⟨.inl a, _⟩ ⟨.inl b, _⟩ ↔ _
    rw [starOfMinusLeaf_def, deleteVertex_adj, starOf_adj_inl_inl]

theorem not_isAcyclic_family3Unicyclic {k : ℕ} (hk : 2 ≤ k) : ¬ (family3Unicyclic k).IsAcyclic :=
  not_isAcyclic_of_embedding (cycleGraphToFamily3Embedding k) (not_isAcyclic_cycleGraph (by omega))

private noncomputable def family3CardZeroIso (k : ℕ) (hk : 2 ≤ k) :
    (family3Forest k).deleteVertex (.inr 0) ≃g
      (family3Unicyclic k).deleteVertex ⟨.inl 0, by simp⟩ := by
  classical
  let eC := cycleGraphDeleteVertexIso (n := k + 1) (m := k) rfl (by omega) 0
  let f : {x : (Fin k ⊕ Fin k) ⊕ Fin 1 // x ≠ .inr 0} →
      {y : {x : Fin (k + 1) ⊕ Fin (k + 1) // x ≠ Sum.inr 0} // y ≠ ⟨.inl 0, by simp⟩} := fun
    | ⟨.inl (.inl a), _⟩ =>
      ⟨⟨.inl (eC a).1, by simp⟩, fun h ↦ (eC a).2 (Sum.inl.inj (congrArg Subtype.val h))⟩
    | ⟨.inl (.inr b), _⟩ => ⟨⟨.inr (eC b).1, by simp [(eC b).2]⟩, by simp⟩
    | ⟨.inr r, hr⟩ => (hr (congrArg Sum.inr (Subsingleton.elim r 0))).elim
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    rintro ⟨(a₁ | b₁) | r₁, hr₁⟩ ⟨(a₂ | b₂) | r₂, hr₂⟩ h
    · exact Subtype.ext (congrArg (Sum.inl ∘ Sum.inl)
        (eC.injective (Subtype.ext (Sum.inl.inj (congrArg (fun p ↦ p.1.1) h)))))
    · cases congrArg (fun p ↦ p.1.1) h
    · exact (hr₂ (congrArg Sum.inr (Subsingleton.elim r₂ 0))).elim
    · cases congrArg (fun p ↦ p.1.1) h
    · exact Subtype.ext (congrArg (Sum.inl ∘ Sum.inr)
        (eC.injective (Subtype.ext (Sum.inr.inj (congrArg (fun p ↦ p.1.1) h)))))
    all_goals first | exact (hr₁ (congrArg Sum.inr (Subsingleton.elim r₁ 0))).elim |
      exact (hr₂ (congrArg Sum.inr (Subsingleton.elim r₂ 0))).elim, by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_subtype_eq]; rw [card_family3Forest, card_family3Unicyclic]⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  rintro ⟨(a₁ | b₁) | r₁, hr₁⟩ ⟨(a₂ | b₂) | r₂, hr₂⟩
  all_goals try exact (hr₁ (congrArg Sum.inr (Subsingleton.elim r₁ 0))).elim
  all_goals try exact (hr₂ (congrArg Sum.inr (Subsingleton.elim r₂ 0))).elim
  all_goals simp only [Equiv.ofBijective_apply, f]; dsimp only [family3Unicyclic]
  all_goals rw [starOfMinusLeaf_def, deleteVertex_adj, deleteVertex_adj, deleteVertex_adj]
  · simp only [family3Forest, sum_adj, starOf_adj_inl_inl]
    exact (eC.map_rel_iff' (a := a₁) (b := a₂) :
      ((cycleGraph (k + 1)).deleteVertex 0).Adj (eC a₁) (eC a₂) ↔ _)
  · simp only [family3Forest, sum_adj, starOf_adj_inl_inr]
    exact Subtype.val_injective.eq_iff.trans eC.injective.eq_iff
  · simp only [family3Forest, sum_adj, starOf_adj_inr_inl]
    exact Subtype.val_injective.eq_iff.trans eC.injective.eq_iff
  · simp [family3Forest]

private noncomputable def family3CardPosIso (k : ℕ) (hk : 2 ≤ k) (i : Fin (k + 1)) (hi : i ≠ 0) :
    (family3Forest k).deleteVertex (.inl (.inr ⟨k - i.1, by
      have := Fin.pos_iff_ne_zero.mpr hi; have := i.isLt; omega⟩)) ≃g
      (family3Unicyclic k).deleteVertex ⟨.inl i, by simp⟩ := by
  classical
  have := Fin.pos_iff_ne_zero.mpr hi; have := i.isLt
  let j₀ : Fin k := ⟨k - i.1, by omega⟩
  let eC := cycleGraphDeleteVertexIso (n := k + 1) (m := k) rfl (by omega) i
  have heC_j0 : (eC j₀).1 = 0 := by
    rw [cycleGraphDeleteVertex_apply]; apply Fin.ext; change (i.1 + (j₀.1 + 1)) % (k + 1) = 0
    rw [show i.1 + (j₀.1 + 1) = k + 1 by dsimp [j₀]; omega, Nat.mod_self]
  let f : {x : (Fin k ⊕ Fin k) ⊕ Fin 1 // x ≠ .inl (.inr j₀)} →
      {y : {x : Fin (k + 1) ⊕ Fin (k + 1) // x ≠ Sum.inr 0} // y ≠ ⟨.inl i, by simp⟩} := fun
    | ⟨.inl (.inl a), _⟩ =>
      ⟨⟨.inl (eC a).1, by simp⟩, fun h ↦ (eC a).2 (Sum.inl.inj (congrArg Subtype.val h))⟩
    | ⟨.inl (.inr b), hb⟩ => ⟨⟨.inr (eC b).1, by
      simp only [ne_eq, Sum.inr.injEq]; intro h0
      exact hb (by rw [eC.injective (Subtype.ext (h0.trans heC_j0.symm))])⟩, by simp⟩
    | ⟨.inr _, _⟩ => ⟨⟨.inr i, by simp [hi]⟩, by simp⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    rintro ⟨(a₁ | b₁) | r₁, _⟩ ⟨(a₂ | b₂) | r₂, _⟩ h <;> have h1 := congrArg (fun p ↦ p.1.1) h
    · exact Subtype.ext (congrArg (Sum.inl ∘ Sum.inl) (eC.injective (Subtype.ext (Sum.inl.inj h1))))
    · cases h1
    · cases h1
    · cases h1
    · exact Subtype.ext (congrArg (Sum.inl ∘ Sum.inr) (eC.injective (Subtype.ext (Sum.inr.inj h1))))
    · exact ((eC b₁).2 (Sum.inr.inj h1)).elim
    · cases h1
    · exact ((eC b₂).2 (Sum.inr.inj h1).symm).elim
    · exact Subtype.ext (congrArg Sum.inr (Subsingleton.elim r₁ r₂)), by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_subtype_eq]; rw [card_family3Forest, card_family3Unicyclic]⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  rintro ⟨(a₁ | b₁) | _, _⟩ ⟨(a₂ | b₂) | _, _⟩ <;> simp only [Equiv.ofBijective_apply, f] <;>
    dsimp only [family3Unicyclic] <;>
    rw [starOfMinusLeaf_def, deleteVertex_adj, deleteVertex_adj, deleteVertex_adj]
  · simp only [family3Forest, sum_adj, starOf_adj_inl_inl]
    exact (eC.map_rel_iff' (a := a₁) (b := a₂) :
      ((cycleGraph (k + 1)).deleteVertex i).Adj (eC a₁) (eC a₂) ↔ _)
  · simp only [family3Forest, sum_adj, starOf_adj_inl_inr]
    exact Subtype.val_injective.eq_iff.trans eC.injective.eq_iff
  · simp [family3Forest, (eC a₁).2]
  · simp only [family3Forest, sum_adj, starOf_adj_inr_inl]
    exact Subtype.val_injective.eq_iff.trans eC.injective.eq_iff
  all_goals simp [family3Forest, (eC _).2.symm]

/-- Family 3 shares `⌊(2k + 1) / 2⌋ + 1 = k + 1` common cards for all `k ≥ 2`. -/
theorem hasCommonCards_family3 {k : ℕ} (hk : 2 ≤ k) :
    (family3Forest k).HasCommonCards (family3Unicyclic k) ((2 * k + 1) / 2 + 1) := by
  classical
  rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega]
  let f : Fin (k + 1) → (Fin k ⊕ Fin k) ⊕ Fin 1 := fun i ↦ if h0 : i = 0 then .inr 0
    else .inl (.inr ⟨k - i.1, by have := Fin.pos_iff_ne_zero.mpr h0; have := i.isLt; omega⟩)
  refine hasCommonCards_of_injective_pair f (fun i₁ i₂ h ↦ by
    by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0 <;> simp [f, h1, h2] at h
    · exact h1.trans h2.symm
    · have := Fin.pos_iff_ne_zero.mpr h1; have := Fin.pos_iff_ne_zero.mpr h2
      have := i₁.isLt; have := i₂.isLt; exact Fin.ext (by omega))
    (fun i ↦ ⟨.inl i, by simp⟩) (fun _ _ h ↦ by cases h; rfl) fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi; simpa [f] using ⟨family3CardZeroIso k hk⟩
  · have := Fin.pos_iff_ne_zero.mpr hi; have := i.isLt
    rw [show f i = .inl (.inr ⟨k - i.1, by omega⟩) by simp [f, hi]]
    exact ⟨family3CardPosIso k hk i hi⟩

theorem isBipartite_family3Forest (k : ℕ) : (family3Forest k).IsBipartite :=
  (isAcyclic_family3Forest k).isBipartite

/-- For even `k ≥ 2` (`n = 2k + 1 ≡ 1 mod 4`), `family3Unicyclic k` is non-bipartite
(`main.tex:690`). -/
theorem not_isBipartite_family3Unicyclic {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ¬ (family3Unicyclic k).IsBipartite := fun ⟨col⟩ ↦ by
  have hchr : (cycleGraph (k + 1)).chromaticNumber ≤ 2 :=
    Colorable.chromaticNumber_le ⟨col.comp (cycleGraphToFamily3Embedding k).toHom⟩
  rw [chromaticNumber_cycleGraph_of_odd (k + 1) (by omega) heven.add_one] at hchr; norm_num at hchr

/-- Sharpness of the `⌊n / 2⌋ + 2` threshold for odd `n ≥ 5`: `⌊n / 2⌋ + 1` cards do not
recognize whether an `n`-vertex graph is a forest. -/
theorem not_isRecognizableFromCards_isAcyclic_half_add_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsRecognizableFromCards.{0}
      (fun {V} [Fintype V] (G : SimpleGraph V) ↦ G.IsAcyclic) (2 * k + 1)
      ((2 * k + 1) / 2 + 1) := fun hrec ↦
  not_isAcyclic_family1Unicyclic hk ((hrec (card_family1Forest k) (card_family1Unicyclic k)
    (family1Forest k) (family1Unicyclic k) (hasCommonCards_family1 hk)).mp
    (isAcyclic_family1Forest k))

/-! ### 3. Appendix A.1: Components of Cards of Connected Graphs
(`\label{component H in connected}`, Remark) -/

/-- Lemma `\label{component H in connected}` (`main.tex:740-749`): if `G` and `H` are connected
finite graphs with `2 * |V(H)| < |V(G)|`, at most `⌊|V(G)| / (|V(H)| + 1)⌋` cards of `G` contain
a connected component isomorphic to `H`. -/
theorem component_iso_cards_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hkn : 2 * Fintype.card W < Fintype.card V) :
    {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent,
        Nonempty (c.toSimpleGraph ≃g H)}.ncard ≤ Fintype.card V / (Fintype.card W + 1) :=
  SimpleGraph.card_deleteVertex_component_iso_le hG hH hkn

/-- Corollary `\label{concom}` (`main.tex:756-758`): if `G` is a finite connected graph and
`1 ≤ k` with `2 * k < |V(G)|`, at most `⌊|V(G)| / (k + 1)⌋` cards of `G` contain a connected
component of cardinality `k`. -/
theorem component_card_eq_cards_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < Fintype.card V) :
    {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent, c.supp.ncard = k}.ncard ≤
      Fintype.card V / (k + 1) :=
  SimpleGraph.card_deleteVertex_component_card_eq_le hG hk hkn

private def sharpnessCycleWithCopies {W : Type*} (H : SimpleGraph W) (h₀ : W)
    (r m : ℕ) : SimpleGraph (Fin r ⊕ (Fin m × W)) where
  Adj x y := match x, y with
    | .inl a, .inl b => (cycleGraph r).Adj a b
    | .inr (i, w₁), .inr (j, w₂) => i = j ∧ H.Adj w₁ w₂
    | .inl a, .inr (i, w) => a.1 = i.1 ∧ w = h₀
    | .inr (i, w), .inl a => a.1 = i.1 ∧ w = h₀
  symm := ⟨by rintro (a | ⟨i, _⟩) (b | ⟨j, _⟩) h; exacts [h.symm, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by rintro (a | ⟨i, w⟩) h
                  exacts [(cycleGraph r).loopless.irrefl a h, H.loopless.irrefl w h.2]⟩

private lemma connected_sharpnessCycleWithCopies {W : Type*} (H : SimpleGraph W) (h₀ : W)
    (hH : H.Connected) (r m : ℕ) (hr : 1 ≤ r) (hmr : m ≤ r) :
    (sharpnessCycleWithCopies H h₀ r m).Connected := by
  let G := sharpnessCycleWithCopies H h₀ r m
  have : Nonempty (Fin r ⊕ (Fin m × W)) := ⟨.inl ⟨0, hr⟩⟩
  have hcyc : ∀ a b : Fin r, G.Reachable (.inl a) (.inl b) := fun a b ↦
    (preconnected_cycleGraph a b).map ⟨Sum.inl, fun {a b} (h : (cycleGraph r).Adj a b) ↦ h⟩
  have hleaf : ∀ (i : Fin m) (w : W),
      G.Reachable (.inr (i, w)) (.inl ⟨i.1, lt_of_lt_of_le i.2 hmr⟩) := fun i w ↦
    ((hH.preconnected w h₀).map (⟨fun u ↦ .inr (i, u), fun h ↦ ⟨rfl, h⟩⟩ : H →g G)).trans
      (Adj.reachable (show G.Adj (.inr (i, h₀)) (.inl ⟨i.1, _⟩) from ⟨rfl, rfl⟩))
  refine ⟨fun x y ↦ ?_⟩; rcases x with a | ⟨i, w₁⟩ <;> rcases y with b | ⟨j, w₂⟩
  · exact hcyc a b
  · exact (hcyc a ⟨j.1, lt_of_lt_of_le j.2 hmr⟩).trans (hleaf j w₂).symm
  · exact (hleaf i w₁).trans (hcyc ⟨i.1, lt_of_lt_of_le i.2 hmr⟩ b)
  · exact (hleaf i w₁).trans
      ((hcyc ⟨i.1, lt_of_lt_of_le i.2 hmr⟩ ⟨j.1, lt_of_lt_of_le j.2 hmr⟩).trans (hleaf j w₂).symm)

private lemma sharpness_deleteVertex_has_iso {W : Type*} (H : SimpleGraph W) (h₀ : W)
    (hH : H.Connected) (r m : ℕ) (hmr : m ≤ r) (i : Fin m) :
    ∃ c : ((sharpnessCycleWithCopies H h₀ r m).deleteVertex
        (.inl ⟨i.1, lt_of_lt_of_le i.2 hmr⟩)).ConnectedComponent,
      Nonempty (c.toSimpleGraph ≃g H) := by
  classical
  let G := sharpnessCycleWithCopies H h₀ r m; let vi : Fin r ⊕ (Fin m × W) := .inl ⟨i.1, by omega⟩
  let c := (G.deleteVertex vi).connectedComponentMk ⟨.inr (i, h₀), by simp [vi]⟩
  have hclosed : ∀ {a b : {z // z ≠ vi}}, (G.deleteVertex vi).Walk a b →
      (∃ w, a.1 = .inr (i, w)) → ∃ w, b.1 = .inr (i, w) := fun q ↦ by
    induction q with
    | nil => exact id
    | @cons a₁ a₂ _ hadj _ ih =>
      rintro ⟨w, ha₁⟩; apply ih; rcases a₂ with ⟨c₂ | ⟨j, w₂⟩, hc₂⟩
      · change G.Adj a₁.1 (.inl c₂) at hadj; rw [ha₁] at hadj
        exact (hc₂ (congrArg Sum.inl (Fin.ext hadj.1))).elim
      · change G.Adj a₁.1 (.inr (j, w₂)) at hadj; rw [ha₁] at hadj
        exact ⟨w₂, congrArg Sum.inr (Prod.ext hadj.1.symm rfl)⟩
  have hsupp : ∀ w : W, ⟨.inr (i, w), by simp [vi]⟩ ∈ c.supp := fun w ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ((hH.preconnected h₀ w).map
      (⟨fun u ↦ ⟨.inr (i, u), by simp [vi]⟩, fun h ↦ ⟨rfl, h⟩⟩ : H →g G.deleteVertex vi)).symm
  have hreach : ∀ {x : {z // z ≠ vi}}, x ∈ c.supp → ∃ w, x.1 = .inr (i, w) := fun hx ↦
    hclosed (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff c _).mp hx).symm).some
      ⟨h₀, rfl⟩
  refine ⟨c, ⟨{
    toFun := fun x ↦ (hreach x.2).choose, invFun := fun w ↦ ⟨⟨.inr (i, w), by simp⟩, hsupp w⟩
    left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Subtype.ext (hreach hx).choose_spec.symm)
    right_inv := fun w ↦ (congrArg Prod.snd (Sum.inr.inj (hreach (hsupp w)).choose_spec)).symm
    map_rel_iff' := fun {x y} ↦ by
      have hx := (hreach x.2).choose_spec; have hy := (hreach y.2).choose_spec
      change H.Adj _ _ ↔ G.Adj x.1.1 y.1.1; rw [hx, hy]; exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩ }⟩⟩

/-- Sharpness Remark (`main.tex:751-753`): for any connected graph `H` on `k = |V(H)| ≥ 1`
vertices and any `n` with `2 * k < n`, there exists a connected graph `G` on `Fin n` having
exactly `⌊n / (k + 1)⌋` cards with a connected component isomorphic to `H` (note that when
`n - k * ⌊n / (k + 1)⌋ = 2`, i.e. `n = 3, k = 1` or `n = 2 * k + 2`, `cycleGraph 2 = ⊤` serves
as `K_2`). -/
theorem exists_connected_component_iso_sharp {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.Connected) {n : ℕ} (hkn : 2 * Fintype.card W < n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧
      {v : Fin n | ∃ c : (G.deleteVertex v).ConnectedComponent,
        Nonempty (c.toSimpleGraph ≃g H)}.ncard = n / (Fintype.card W + 1) := by
  classical
  set k := Fintype.card W; set m := n / (k + 1); set r := n - k * m
  obtain ⟨h₀⟩ := hH.nonempty
  have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨h₀⟩
  have hm_pos : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr (by omega)
  have hmul : (k + 1) * m ≤ n := Nat.mul_div_le n (k + 1)
  have hmul_eq : k * m + m = (k + 1) * m := by ring
  have hmr : m ≤ r := by omega
  let G₀ := sharpnessCycleWithCopies H h₀ r m
  have hcard : Fintype.card (Fin r ⊕ (Fin m × W)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
    have : m * k = k * m := mul_comm m k; change r + m * k = n; omega
  let G : SimpleGraph (Fin n) := G₀.map (Fintype.equivFinOfCardEq hcard).toEmbedding
  have iso₀ : G₀ ≃g G :=
    { toEquiv := Fintype.equivFinOfCardEq hcard, map_rel_iff' := fun {_ _} ↦ G₀.map_adj_apply }
  have hG_conn : G.Connected :=
    iso₀.connected_iff.mp (connected_sharpnessCycleWithCopies H h₀ hH r m (by omega) hmr)
  have hle : {v : Fin n | ∃ c : (G.deleteVertex v).ConnectedComponent,
      Nonempty (c.toSimpleGraph ≃g H)}.ncard ≤ m := by
    simpa [Fintype.card_fin] using component_iso_cards_le hG_conn hH (by simpa [k] using hkn)
  let T : Finset (Fin n) := Finset.univ.map ⟨fun i : Fin m ↦ iso₀ (.inl ⟨i.1, by omega⟩),
    fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj (iso₀.injective h)))⟩
  have hT_sub : (T : Set (Fin n)) ⊆ {v : Fin n | ∃ c : (G.deleteVertex v).ConnectedComponent,
      Nonempty (c.toSimpleGraph ≃g H)} := fun v hv ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    obtain ⟨c₀, ⟨ec⟩⟩ := sharpness_deleteVertex_has_iso H h₀ hH r m hmr i
    let eDel := iso₀.deleteVertex (.inl ⟨i.1, lt_of_lt_of_le i.2 hmr⟩)
    obtain ⟨eComp⟩ := Iso.connectedComponent_toSimpleGraph_iso eDel c₀
    exact ⟨eDel.connectedComponentEquiv c₀, ⟨eComp.symm.trans ec⟩⟩
  have hge : m ≤ _ := (by simp [T] : m = T.card).trans_le
    ((Set.ncard_coe_finset T).symm.trans_le (Set.ncard_le_ncard hT_sub))
  exact ⟨G, hG_conn, le_antisymm hle hge⟩

/-! ### 4. Single-Cycle Structure, Forest Handshaking, and Lemma `\label{relation K_F}` -/

private lemma not_hasAtLeastTwoCycles_of_card_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V ≤ 3) : ¬ HasAtLeastTwoCycles G := by
  classical
  rw [hasAtLeastTwoCycles_iff]; rintro ⟨_, _, hne, h1, h2⟩
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := isCycleEdgeSet_iff.mp h1
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := isCycleEdgeSet_iff.mp h2
  have hG_edges : G.edgeFinset.card ≤ 3 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, 2 :=
      Finset.sum_le_sum fun v _ ↦ by have := G.degree_lt_card_verts v; omega
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle; omega
  have hsub : ∀ {u : V} (c : G.Walk u u), c.IsCycle → c.edges.toFinset = G.edgeFinset :=
    fun c hc ↦ Finset.eq_of_subset_of_card_le
      (fun _ he ↦ G.mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he)))
      (by rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
          have := hc.three_le_length; omega)
  refine hne (Set.ext fun e ↦ ?_)
  simpa only [Set.mem_ofPred_eq, List.mem_toFinset] using
    (by rw [hsub c₁ hc₁, hsub c₂ hc₂] : e ∈ c₁.edges.toFinset ↔ e ∈ c₂.edges.toFinset)

/-- Degree of a vertex inside a connected component equals its degree in the ambient graph. -/
theorem degree_toSimpleGraph_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype ↥c]
    [DecidableRel c.toSimpleGraph.Adj] (x : ↥c) :
    c.toSimpleGraph.degree x = G.degree x.1 := by
  rw [← c.toSimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun y _ ↦ y.1)
    (fun y hy ↦ (G.mem_neighborFinset x.1 y.1).mpr ((c.toSimpleGraph.mem_neighborFinset x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    fun y hy ↦ let hadj := (G.mem_neighborFinset x.1 y).mp hy
      ⟨⟨y, c.mem_supp_of_adj_mem_supp x.2 hadj⟩,
        (c.toSimpleGraph.mem_neighborFinset x _).mpr hadj, rfl⟩

/-- In any non-trivial tree component of an acyclic graph, the number of leaves is at least the
number of vertices of degree `≥ 3` plus `2`. -/
theorem card_deg_three_add_two_le_leaves_of_comp {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) (c : F.ConnectedComponent)
    (h2 : 2 ≤ c.supp.ncard) :
    {x : V | x ∈ c.supp ∧ 3 ≤ F.degree x}.ncard + 2 ≤
      {x : V | x ∈ c.supp ∧ F.degree x = 1}.ncard := by
  classical
  have : Fintype ↥c := Fintype.ofFinite ↥c
  have hcard2 : 2 ≤ Fintype.card ↥c := by
    rwa [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp]
  have htree : c.toSimpleGraph.IsTree :=
    ⟨c.connected_toSimpleGraph, hF.comap (Embedding.induce c.supp).toHom Subtype.val_injective⟩
  have hdeg_pos : ∀ x : ↥c, 1 ≤ c.toSimpleGraph.degree x := fun x ↦ by
    have : Nontrivial ↥c := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne x; obtain ⟨p⟩ := htree.connected.preconnected x y
    rw [← c.toSimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨p.snd, (c.toSimpleGraph.mem_neighborFinset x _).mpr
      (p.adj_snd (Walk.not_nil_of_ne hy.symm))⟩
  have hhand := c.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hcard_e := htree.card_edgeFinset
  have hsum_nat : ∑ x : ↥c, F.degree x.1 = 2 * Fintype.card ↥c - 2 := by
    rw [← Finset.sum_congr rfl fun x _ ↦ degree_toSimpleGraph_eq c x, hhand]; omega
  have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset ↥c)) ↦ show
      2 + (if 3 ≤ F.degree x.1 then 1 else 0) ≤
        (if F.degree x.1 = 1 then 1 else 0) + F.degree x.1 by
    have hpos : 1 ≤ F.degree x.1 := (degree_toSimpleGraph_eq c x) ▸ hdeg_pos x; split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id] at hsum_le
  have filt_nc : ∀ (P : V → Prop) [DecidablePred P],
      (Finset.univ.filter fun x : ↥c ↦ P x.1).card = {x : V | x ∈ c.supp ∧ P x}.ncard := by
    intro P _; let T := Finset.univ.filter fun x : V ↦ x ∈ c.supp ∧ P x
    have hb : (Finset.univ.filter fun x : ↥c ↦ P x.1).card = T.card :=
      Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩, rfl⟩
    rw [hb, ← Set.ncard_coe_finset T]; congr 1; ext x; simp [T]
  rw [filt_nc (fun x ↦ F.degree x = 1), filt_nc (fun x ↦ 3 ≤ F.degree x)] at hsum_le; omega

/-- Lemma `\label{relation K_F}` (`main.tex:411-420`): if an `n`-vertex forest `F` and an
`n`-vertex non-forest `G` share `k ≥ ⌊n / 2⌋ + 1` common cards, then `G` has at most one cycle,
there exists a common card `F - v ≃g G - w` with `w` of degree `2` on every cycle of `G`, and
`κ_F ≤ κ_G + 1`. -/
theorem exists_commonCard_deg_two_and_comp_le {V W : Type*} [Fintype V] [Fintype W]
    {n k : ℕ} (_hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {F : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hF : F.IsAcyclic) (hG : ¬ G.IsAcyclic) (hk : n / 2 + 1 ≤ k)
    (hcomm : F.HasCommonCards G k) :
    ¬ HasAtLeastTwoCycles G ∧
    (∃ (v : V) (w : W), G.degree w = 2 ∧
      (∀ (u : W) (c : G.Walk u u), c.IsCycle → w ∈ c.support) ∧
      Nonempty (F.deleteVertex v ≃g G.deleteVertex w)) ∧
    Nat.card F.ConnectedComponent ≤ Nat.card G.ConnectedComponent + 1 := by
  classical
  have h3n : 3 ≤ n := hW ▸ three_le_card_of_not_isAcyclic hG
  obtain ⟨S, _, φ, hScard, hiso⟩ := hcomm.symm
  have hcard_acyc : ∀ w ∈ S, (G.deleteVertex w).IsAcyclic := fun w hw ↦
    (hiso ⟨w, hw⟩).some.isAcyclic_iff.mpr
      (hF.comap (deleteVertexHom F (φ ⟨w, hw⟩).1) Subtype.val_injective)
  have h1 : ¬ HasAtLeastTwoCycles G := by
    by_cases hn3 : n ≤ 3
    · exact not_hasAtLeastTwoCycles_of_card_le_three (hW ▸ hn3)
    · intro h2; have hle2 := acard_le_two_of_hasAtLeastTwoCycles h2
      have hge3 : 3 ≤ {w : W | (G.deleteVertex w).IsAcyclic}.ncard :=
        (by omega : 3 ≤ n / 2 + 1).trans (hk.trans (hScard.symm ▸
          (Set.ncard_coe_finset S).symm ▸ Set.ncard_le_ncard fun w hw ↦
            hcard_acyc w (Finset.mem_coe.mp hw)))
      omega
  have hG' := hG; rw [isAcyclic_iff_forall_not_isCycle] at hG'; push Not at hG'
  obtain ⟨u₀, c, hc⟩ := hG'
  set C := c.support.toFinset; set L := c.length
  have hS_sub_C : S ⊆ C := fun w hw ↦
    List.mem_toFinset.mpr (mem_cycle_support_of_isAcyclic_deleteVertex hc (hcard_acyc w hw))
  have hC_card : C.card = L := support_toFinset_card_of_isCycle hc
  have hk_le_L : k ≤ L := hScard ▸ hC_card ▸ Finset.card_le_card hS_sub_C
  set C₂ := C.filter fun w ↦ G.degree w = 2; set S₂ := S.filter fun w ↦ G.degree w = 2
  have h2L : 2 * L ≤ C₂.card + n := hW ▸ two_mul_length_le_card_deg_two_add_card h1 hc
  have hS_inter : S ∩ C₂ = S₂ := Finset.ext fun w ↦ by
    simp only [S₂, C₂, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hwS, _, hd⟩ ↦ ⟨hwS, hd⟩, fun ⟨hwS, hd⟩ ↦ ⟨hwS, hS_sub_C hwS, hd⟩⟩
  have hSC₂_union : (S ∪ C₂).card ≤ L :=
    hC_card ▸ Finset.card_le_card (Finset.union_subset hS_sub_C (Finset.filter_subset _ _))
  have hinc := Finset.card_union_add_card_inter S C₂; rw [hS_inter, hScard] at hinc
  obtain ⟨w₀, hw₀_S₂⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hw₀S : w₀ ∈ S := (Finset.mem_filter.mp hw₀_S₂).1
  have hw₀_deg : G.degree w₀ = 2 := (Finset.mem_filter.mp hw₀_S₂).2
  have hw₀C : w₀ ∈ c.support := List.mem_toFinset.mp (hS_sub_C hw₀S)
  refine ⟨h1, ⟨(φ ⟨w₀, hw₀S⟩).1, w₀, hw₀_deg, ?_, ⟨(hiso ⟨w₀, hw₀S⟩).some.symm⟩⟩, ?_⟩
  · exact fun u' c' hc' ↦ (mem_support_iff_of_isCycle_of_not_hasAtLeastTwoCycles h1 hc hc').mp hw₀C
  · have hcomp_iso := Nat.card_congr (hiso ⟨w₀, hw₀S⟩).some.connectedComponentEquiv
    dsimp only at hcomp_iso
    have hcomp_G := card_connectedComponent_deleteVertex_eq_of_mem_cycle_degree_two hc hw₀C hw₀_deg
    have hle := card_connectedComponent_le_deleteVertex_add_one F (φ ⟨w₀, hw₀S⟩).1; omega

/-- Lemma `\label{relation K_F}` (`main.tex:411-413`): if an `n`-vertex forest `F` and an
`n`-vertex non-forest `G` have at least `⌊n / 2⌋ + 1` common cards, then `κ_F ≤ κ_G + 1`. -/
theorem card_connectedComponent_forest_le_add_one {V W : Type*} [Fintype V] [Fintype W]
    {n k : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {F : SimpleGraph V} {G : SimpleGraph W}
    (hF : F.IsAcyclic) (hG : ¬ G.IsAcyclic) (hk : n / 2 + 1 ≤ k)
    (hcomm : F.HasCommonCards G k) :
    Nat.card F.ConnectedComponent ≤ Nat.card G.ConnectedComponent + 1 := by
  classical
  exact (exists_commonCard_deg_two_and_comp_le hV hW hF hG hk hcomm).2.2

/-! ### 5. Component Spectra and Half-Size Complement Bounds -/

private lemma sigma_unlabeledGraphOf_eq_iff {U W : Type*} [Fintype U] [Fintype W]
    (G : SimpleGraph U) (H : SimpleGraph W) :
    (⟨Fintype.card U, SimpleGraph.unlabeledGraphOf G⟩ : Σ m, SimpleGraph.UnlabeledGraph m) =
      ⟨Fintype.card W, SimpleGraph.unlabeledGraphOf H⟩ ↔ Nonempty (G ≃g H) := by
  have h1 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (x : SimpleGraph.UnlabeledGraph m₁)
      (y : SimpleGraph.UnlabeledGraph m₂), HEq x y → x = hm ▸ y := fun hm x y h ↦ by
    cases hm; exact eq_of_heq h
  have h2 : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (x : SimpleGraph.UnlabeledGraph m₁)
      (y : SimpleGraph.UnlabeledGraph m₂),
      x = hm ▸ y → (⟨m₁, x⟩ : Σ m, SimpleGraph.UnlabeledGraph m) = ⟨m₂, y⟩ := fun hm x y h ↦ by
    cases hm; simpa using h
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨hm, hh⟩ := Sigma.ext_iff.mp h
    exact (SimpleGraph.unlabeledGraphOf_eq_iff hm).mp (h1 hm _ _ hh)
  · have hm : Fintype.card U = Fintype.card W := Fintype.card_congr e.toEquiv
    exact h2 hm _ _ ((SimpleGraph.unlabeledGraphOf_eq_iff hm).mpr ⟨e⟩)

/-- The canonical sized isomorphism class `⟨|V(c)|, [c]⟩` of a connected component `c`. -/
noncomputable def compIsoClass {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : Σ m : ℕ, SimpleGraph.UnlabeledGraph m :=
  let _ := Fintype.ofFinite ↥c; ⟨Fintype.card ↥c, SimpleGraph.unlabeledGraphOf c.toSimpleGraph⟩

/-- The first projection of `compIsoClass c` equals `c.supp.ncard`. -/
theorem compIsoClass_fst {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : (compIsoClass c).1 = c.supp.ncard := by
  let _ := Fintype.ofFinite ↥c; change Fintype.card ↥c = c.supp.ncard
  rw [← Nat.card_eq_fintype_card, ConnectedComponent.ncard_supp]

/-- Two connected components have equal `compIsoClass` iff their induced graphs are isomorphic. -/
theorem compIsoClass_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (c₁ : G.ConnectedComponent) (c₂ : H.ConnectedComponent) :
    compIsoClass c₁ = compIsoClass c₂ ↔ Nonempty (c₁.toSimpleGraph ≃g c₂.toSimpleGraph) := by
  let _ := Fintype.ofFinite ↥c₁; let _ := Fintype.ofFinite ↥c₂
  exact sigma_unlabeledGraphOf_eq_iff c₁.toSimpleGraph c₂.toSimpleGraph

/-- The multiset of sized isomorphism classes of all connected components of `G`. -/
noncomputable def compSpectrum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Multiset (Σ m : ℕ, SimpleGraph.UnlabeledGraph m) :=
  let _ := Fintype.ofFinite G.ConnectedComponent
  (Finset.univ : Finset G.ConnectedComponent).val.map compIsoClass

/-- The multiset of sized isomorphism classes of all connected components of `G` except `c₀`. -/
noncomputable def otherComps {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c₀ : G.ConnectedComponent) : Multiset (Σ m : ℕ, SimpleGraph.UnlabeledGraph m) :=
  let _ := Classical.decEq G.ConnectedComponent
  let _ := Fintype.ofFinite G.ConnectedComponent
  (Finset.univ.erase c₀).val.map compIsoClass

/-- Splitting `compSpectrum G` at a chosen connected component `c₀`. -/
theorem compSpectrum_eq_cons_otherComps {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c₀ : G.ConnectedComponent) : compSpectrum G = compIsoClass c₀ ::ₘ otherComps c₀ := by
  let _ := Classical.decEq G.ConnectedComponent; let _ := Fintype.ofFinite G.ConnectedComponent
  change (Finset.univ : Finset G.ConnectedComponent).val.map compIsoClass =
    compIsoClass c₀ ::ₘ (Finset.univ.erase c₀).val.map compIsoClass
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ c₀),
    Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons]

/-- Isomorphic finite graphs have equal `compSpectrum`. -/
theorem compSpectrum_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : compSpectrum G = compSpectrum H := by
  let _ := Fintype.ofFinite G.ConnectedComponent; let _ := Fintype.ofFinite H.ConnectedComponent
  have heqv := congrArg Finset.val (Finset.map_univ_equiv e.connectedComponentEquiv)
  change (Finset.univ : Finset G.ConnectedComponent).val.map compIsoClass =
    (Finset.univ : Finset H.ConnectedComponent).val.map compIsoClass
  rw [← heqv, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ ↦
    (compIsoClass_eq_iff c _).mpr (Iso.connectedComponent_toSimpleGraph_iso e c)

/-- Two finite graphs with equal `compSpectrum` are isomorphic. -/
theorem iso_of_compSpectrum_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hspec : compSpectrum G = compSpectrum H) :
    Nonempty (G ≃g H) := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent; let _ := Fintype.ofFinite H.ConnectedComponent
  have hcnt : ∀ x : Σ m : ℕ, SimpleGraph.UnlabeledGraph m,
      Fintype.card {c : G.ConnectedComponent // compIsoClass c = x} =
      Fintype.card {c : H.ConnectedComponent // compIsoClass c = x} := fun x ↦ by
    have h := congrArg (Multiset.count x) hspec; dsimp only [compSpectrum] at h
    simp only [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val,
      eq_comm] at h ⊢
    convert h
  let eqv (x : Σ m : ℕ, SimpleGraph.UnlabeledGraph m) := Fintype.equivOfCardEq (hcnt x)
  let ψ : G.ConnectedComponent ≃ H.ConnectedComponent :=
    (Equiv.sigmaFiberEquiv compIsoClass).symm.trans
      ((Equiv.sigmaCongrRight eqv).trans (Equiv.sigmaFiberEquiv compIsoClass))
  let φ : ∀ c : G.ConnectedComponent, c.toSimpleGraph ≃g (ψ c).toSimpleGraph := fun c ↦
    ((compIsoClass_eq_iff c (ψ c)).mp (eqv (compIsoClass c) ⟨c, rfl⟩).2.symm).some
  let e : V ≃ W := (Equiv.sigmaFiberEquiv G.connectedComponentMk).symm.trans
    ((Equiv.sigmaCongr ψ fun c ↦ (φ c).toEquiv).trans
      (Equiv.sigmaFiberEquiv H.connectedComponentMk))
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  have he_app : ∀ x : V, e x = (φ (G.connectedComponentMk x) ⟨x, rfl⟩).1 := fun _ ↦ rfl
  have hmk : ∀ x : V, H.connectedComponentMk (e x) = ψ (G.connectedComponentMk x) := fun x ↦
    (ConnectedComponent.mem_supp_iff _ _).mp (φ (G.connectedComponentMk x) ⟨x, rfl⟩).2
  have hphi : ∀ {x : V} {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂)
      (h₁ : x ∈ c₁.supp) (h₂ : x ∈ c₂.supp), (φ c₁ ⟨x, h₁⟩).1 = (φ c₂ ⟨x, h₂⟩).1 :=
    fun h _ _ ↦ by subst h; rfl
  constructor
  · intro huv
    have hcg := ψ.injective
      ((hmk u).symm.trans ((ConnectedComponent.sound huv.reachable).trans (hmk v)))
    have hv_c := (ConnectedComponent.mem_supp_iff (G.connectedComponentMk u) v).mpr hcg.symm
    have hve := (he_app v).trans (hphi hcg.symm rfl hv_c)
    exact (φ (G.connectedComponentMk u)).map_adj_iff.mp
      (show H.Adj (φ _ ⟨u, rfl⟩).1 (φ _ ⟨v, hv_c⟩).1 from by rwa [← he_app u, ← hve])
  · intro huv
    have hcg : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound huv.reachable
    have hv_c := (ConnectedComponent.mem_supp_iff (G.connectedComponentMk u) v).mpr hcg.symm
    have hadj := (φ (G.connectedComponentMk u)).map_adj_iff.mpr
      (show (G.connectedComponentMk u).toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hv_c⟩ from huv)
    have hve := (he_app v).trans (hphi hcg.symm rfl hv_c)
    change H.Adj (e u) (e v); rwa [he_app u, hve]

private lemma walk_lift_induce_deleteVertex {V : Type*} {G : SimpleGraph V}
    {c₀ : G.ConnectedComponent} {v : V} (hv : v ∈ c₀.supp) :
    ∀ {a b : {z : V // z ≠ v}}, (G.deleteVertex v).Walk a b → a.1 ∈ c₀.supp →
      ∃ (ha : a.1 ∈ c₀.supp) (hb : b.1 ∈ c₀.supp),
        ((G.induce c₀.supp).deleteVertex ⟨v, hv⟩).Reachable
          ⟨⟨a.1, ha⟩, fun h ↦ a.2 (congrArg Subtype.val h)⟩
          ⟨⟨b.1, hb⟩, fun h ↦ b.2 (congrArg Subtype.val h)⟩ := by
  intro a b p ha; induction p with
  | nil => exact ⟨ha, ha, Reachable.refl _⟩
  | @cons x y _ hadj _ ih =>
    have hy : y.1 ∈ c₀.supp := c₀.mem_supp_of_adj_mem_supp ha hadj
    obtain ⟨_, hz, hq⟩ := ih hy
    exact ⟨ha, hz, (show ((G.induce c₀.supp).deleteVertex ⟨v, hv⟩).Adj
      ⟨⟨x.1, ha⟩, fun h ↦ x.2 (congrArg Subtype.val h)⟩
      ⟨⟨y.1, hy⟩, fun h ↦ y.2 (congrArg Subtype.val h)⟩ from hadj).reachable.trans hq⟩

private lemma finset_univ_sum_val {α β : Type*} [Fintype α] [Fintype β] :
    (Finset.univ : Finset (α ⊕ β)).val =
      (Finset.univ : Finset α).val.map Sum.inl + (Finset.univ : Finset β).val.map Sum.inr := by
  refine (Multiset.Nodup.ext Finset.univ.nodup (Multiset.nodup_add.mpr
    ⟨Finset.univ.nodup.map Sum.inl_injective, Finset.univ.nodup.map Sum.inr_injective,
      Multiset.disjoint_left.mpr fun {x} h₁ h₂ ↦ by cases x <;> simp at h₁ h₂⟩)).mpr fun x ↦ ?_
  cases x <;> simp

/-- Deleting a vertex `v ∈ c₀.supp` leaves `otherComps c₀` unchanged and replaces `c₀` by
`compSpectrum ((G.induce c₀.supp).deleteVertex ⟨v, hv⟩)`. -/
theorem compSpectrum_deleteVertex_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (c₀ : G.ConnectedComponent) [Fintype ↥c₀] {v : V} (hv : v ∈ c₀.supp) :
    compSpectrum (G.deleteVertex v) =
      otherComps c₀ + compSpectrum ((G.induce c₀.supp).deleteVertex ⟨v, hv⟩) := by
  classical
  let G₀ := G.induce c₀.supp; let v₀ : ↥c₀ := ⟨v, hv⟩
  let emb₀ : G₀.deleteVertex v₀ →g G.deleteVertex v :=
    ⟨fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun h ↦ h⟩
  have hmem_ne : ∀ {c : G.ConnectedComponent}, c ≠ c₀ → ∀ {x}, x ∈ c.supp → x ≠ v :=
    fun {c} hc {x} hx h ↦ hc (by rw [← (ConnectedComponent.mem_supp_iff c _).mp hx, h,
      (ConnectedComponent.mem_supp_iff c₀ v).mp hv])
  have hwalk_out : ∀ {c : G.ConnectedComponent}, c ≠ c₀ → ∀ {x y : V}, x ∈ c.supp → y ∈ c.supp →
      ∃ (hx : x ≠ v) (hy : y ≠ v), (G.deleteVertex v).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro c hc x y hx hy; have hxv := hmem_ne hc hx; have hyv := hmem_ne hc hy
    obtain ⟨p⟩ := c.reachable_of_mem_supp hx hy
    exact ⟨hxv, hyv, ⟨liftWalkDeleteVertex p hxv hyv fun hvp ↦ hc (by
      rw [← (ConnectedComponent.mem_supp_iff c x).mp hx,
        ← (ConnectedComponent.mem_supp_iff c₀ v).mp hv]
      exact ConnectedComponent.sound (p.takeUntil v hvp).reachable)⟩⟩
  let toComp : {c : G.ConnectedComponent // c ≠ c₀} ⊕ (G₀.deleteVertex v₀).ConnectedComponent →
      (G.deleteVertex v).ConnectedComponent := fun
    | .inl c => (G.deleteVertex v).connectedComponentMk
      ⟨c.1.nonempty_supp.choose, hmem_ne c.2 c.1.nonempty_supp.choose_spec⟩
    | .inr d => d.map emb₀
  have hmap : ∀ c : {c : G.ConnectedComponent // c ≠ c₀},
      (toComp (.inl c)).map (deleteVertexHom G v) = c.1 := fun ⟨c, _⟩ ↦
    (ConnectedComponent.mem_supp_iff c _).mp c.nonempty_supp.choose_spec
  have hmap_r : ∀ d : (G₀.deleteVertex v₀).ConnectedComponent,
      (toComp (.inr d)).map (deleteVertexHom G v) = c₀ := ConnectedComponent.ind fun x ↦
    (ConnectedComponent.mem_supp_iff c₀ _).mp x.1.2
  have htoComp_bij : Function.Bijective toComp := ⟨by
    rintro (c₁ | d₁) (c₂ | d₂) h
    · exact congrArg Sum.inl (Subtype.ext ((hmap c₁).symm.trans
        ((congrArg (ConnectedComponent.map (deleteVertexHom G v)) h).trans (hmap c₂))))
    · exact (c₁.2 ((hmap c₁).symm.trans
        ((congrArg (ConnectedComponent.map (deleteVertexHom G v)) h).trans (hmap_r d₂)))).elim
    · exact (c₂.2 ((hmap c₂).symm.trans
        ((congrArg (ConnectedComponent.map (deleteVertexHom G v)) h.symm).trans (hmap_r d₁)))).elim
    · induction d₁, d₂ using ConnectedComponent.ind₂ with | h x y =>
      obtain ⟨q⟩ := ConnectedComponent.eq.mp h
      obtain ⟨_, _, hr⟩ := walk_lift_induce_deleteVertex hv q x.1.2
      exact congrArg Sum.inr (ConnectedComponent.sound (by convert hr)),
    ConnectedComponent.ind fun x ↦ by
      by_cases hx : G.connectedComponentMk x.1 = c₀
      · exact ⟨.inr ((G₀.deleteVertex v₀).connectedComponentMk
          ⟨⟨x.1, (ConnectedComponent.mem_supp_iff c₀ x.1).mpr hx⟩,
            fun h ↦ x.2 (congrArg Subtype.val h)⟩), rfl⟩
      · exact ⟨.inl ⟨G.connectedComponentMk x.1, hx⟩, ConnectedComponent.sound
          (hwalk_out hx (G.connectedComponentMk x.1).nonempty_supp.choose_spec
            ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)).2.2⟩⟩
  have hiso_inl : ∀ c : {c : G.ConnectedComponent // c ≠ c₀},
      Nonempty (c.1.toSimpleGraph ≃g (toComp (.inl c)).toSimpleGraph) := fun ⟨c, hc⟩ ↦ ⟨{
    toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hmem_ne hc hx⟩, ConnectedComponent.eq.mpr
      (hwalk_out hc hx c.nonempty_supp.choose_spec).2.2⟩
    invFun := fun ⟨y, hy⟩ ↦ ⟨y.1, (ConnectedComponent.mem_supp_iff c y.1).mpr
      ((ConnectedComponent.eq.mpr ((ConnectedComponent.eq.mp hy).map (deleteVertexHom G v))).trans
        ((ConnectedComponent.mem_supp_iff c _).mp c.nonempty_supp.choose_spec))⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl }⟩
  have hiso_inr : ∀ d : (G₀.deleteVertex v₀).ConnectedComponent,
      Nonempty (d.toSimpleGraph ≃g (toComp (.inr d)).toSimpleGraph) := fun d ↦ ⟨{
    toFun := fun ⟨x, hx⟩ ↦ ⟨emb₀ x, by
      have hx' : (G₀.deleteVertex v₀).connectedComponentMk x = d := hx
      change (G.deleteVertex v).connectedComponentMk (emb₀ x) = d.map emb₀
      rw [← hx', ConnectedComponent.map_mk]⟩
    invFun := fun ⟨y, hy⟩ ↦
      let x₀ := d.nonempty_supp.choose; let hx₀ := d.nonempty_supp.choose_spec
      let hreach : (G.deleteVertex v).Reachable (emb₀ x₀) y := ConnectedComponent.eq.mp (by
        have hy' : (G.deleteVertex v).connectedComponentMk y = d.map emb₀ := hy
        have h1 : (G₀.deleteVertex v₀).connectedComponentMk x₀ = d := hx₀
        rw [← h1, ConnectedComponent.map_mk] at hy'; exact hy'.symm)
      let hlift := walk_lift_induce_deleteVertex hv hreach.some x₀.1.2
      ⟨⟨⟨y.1, hlift.2.choose⟩, fun h ↦ y.2 (congrArg Subtype.val h)⟩,
        (ConnectedComponent.mem_supp_iff d _).mpr ((ConnectedComponent.sound
          (by convert hlift.2.choose_spec.symm)).trans
            ((ConnectedComponent.mem_supp_iff d _).mp hx₀))⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl }⟩
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite {c : G.ConnectedComponent // c ≠ c₀}
  let _ := Fintype.ofFinite (G₀.deleteVertex v₀).ConnectedComponent
  let _ := Fintype.ofFinite (G.deleteVertex v).ConnectedComponent
  dsimp only [compSpectrum, otherComps]
  have heqv := congrArg Finset.val (Finset.map_univ_equiv (Equiv.ofBijective toComp htoComp_bij))
  rw [← heqv, Finset.map_val, Multiset.map_map, finset_univ_sum_val, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]; congr 1
  · have herase : (Finset.univ.erase c₀).val =
        (Finset.univ : Finset {c : G.ConnectedComponent // c ≠ c₀}).val.map Subtype.val := by
      refine (Multiset.Nodup.ext (Finset.univ.erase c₀).nodup
        (Finset.univ.nodup.map Subtype.val_injective)).mpr fun c ↦ ?_
      change c ∈ Finset.univ.erase c₀ ↔ _; simp
    rw [herase, Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ ↦ (compIsoClass_eq_iff c.1 _).mpr (hiso_inl c)).symm
  · exact (Multiset.map_congr rfl fun d _ ↦ (compIsoClass_eq_iff d _).mpr (hiso_inr d)).symm

/-- The sum of component sizes in `compSpectrum G` equals `Fintype.card V`. -/
theorem sum_fst_compSpectrum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ((compSpectrum G).map Sigma.fst).sum = Fintype.card V := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent; dsimp only [compSpectrum]
  rw [Multiset.map_map, show (Sigma.fst ∘ compIsoClass : G.ConnectedComponent → ℕ) =
    fun c ↦ c.supp.ncard from funext compIsoClass_fst]
  have hsum : (Finset.univ.val.map fun c : G.ConnectedComponent ↦ c.supp.ncard).sum =
      ∑ c : G.ConnectedComponent, c.supp.toFinset.card := by
    rw [Finset.sum_eq_multiset_sum]; congr 1
    exact Multiset.map_congr rfl fun c _ ↦ by rw [← Set.ncard_coe_finset c.supp.toFinset]; simp
  rw [hsum, ← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂))]
  have huniv : (Finset.univ : Finset G.ConnectedComponent).biUnion (fun c ↦ c.supp.toFinset) =
      Finset.univ := Finset.ext fun x ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Set.mem_toFinset, true_and, iff_true]
    exact ⟨G.connectedComponentMk x, rfl⟩
  rw [huniv, Finset.card_univ]

/-- The sum of sizes in `otherComps c₀` plus `c₀.supp.ncard` equals `Fintype.card V`. -/
theorem sum_fst_otherComps {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c₀ : G.ConnectedComponent) :
    ((otherComps c₀).map Sigma.fst).sum + c₀.supp.ncard = Fintype.card V := by
  have h := congrArg (fun M : Multiset (Σ m : ℕ, SimpleGraph.UnlabeledGraph m) ↦
    (M.map Sigma.fst).sum) (compSpectrum_eq_cons_otherComps c₀)
  rw [sum_fst_compSpectrum, Multiset.map_cons, Multiset.sum_cons, compIsoClass_fst] at h; omega

/-- If `|V| < 2 * |c₀|`, then `c₀` is the unique component attaining `maxCompSize G` and every
other component has size at most `|V| - |c₀|`. -/
theorem maxCompSize_eq_of_two_mul_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c₀ : G.ConnectedComponent) (h2M : Fintype.card V < 2 * c₀.supp.ncard) :
    maxCompSize G = c₀.supp.ncard ∧
      ∀ c : G.ConnectedComponent, c ≠ c₀ → c.supp.ncard ≤ Fintype.card V - c₀.supp.ncard := by
  classical
  have hother : ∀ c : G.ConnectedComponent, c ≠ c₀ →
      c.supp.ncard ≤ Fintype.card V - c₀.supp.ncard := fun c hne ↦ by
    have hdisj : Disjoint c.supp.toFinset c₀.supp.toFinset :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at h1 h2
        exact hne (h1.symm.trans h2)
    have hle := Finset.card_le_univ (c.supp.toFinset ∪ c₀.supp.toFinset)
    rw [Finset.card_union_of_disjoint hdisj, ← Set.ncard_coe_finset c.supp.toFinset,
      ← Set.ncard_coe_finset c₀.supp.toFinset] at hle
    simp only [Set.coe_toFinset] at hle; omega
  obtain ⟨x, _⟩ := c₀.nonempty_supp; have : Nonempty V := ⟨x⟩
  obtain ⟨c₁, hc₁⟩ := exists_comp_ncard_eq_maxCompSize G
  have hle : c₀.supp.ncard ≤ maxCompSize G := ncard_le_maxCompSize c₀
  have hc₁_eq : c₁ = c₀ := by by_contra hne; have := hother c₁ hne; omega
  exact ⟨(hc₁_eq ▸ hc₁).symm, hother⟩

/-- Deleting a vertex from a graph on at least `2` vertices cannot increase `maxCompSize`. -/
theorem maxCompSize_deleteVertex_le {V : Type*} [Fintype V] (h2 : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) (v : V) : maxCompSize (G.deleteVertex v) ≤ maxCompSize G := by
  classical
  have hcard : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have : Nonempty {x : V // x ≠ v} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d, hd⟩ := exists_comp_ncard_eq_maxCompSize (G.deleteVertex v)
  have hle := (Set.ncard_le_ncard (fun _ ⟨x, hx, he⟩ ↦ by
    subst he; rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    exact congrArg (ConnectedComponent.map (deleteVertexHom G v)) hx :
    Subtype.val '' d.supp ⊆ (d.map (deleteVertexHom G v)).supp)).trans (ncard_le_maxCompSize _)
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hd] at hle

/-- When `|V| < 2 * |c₀|`, deleting `v` strictly decreases `maxCompSize` iff `v ∈ c₀.supp`. -/
theorem maxCompSize_deleteVertex_lt_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2 : 2 ≤ Fintype.card V) (c₀ : G.ConnectedComponent)
    (h2M : Fintype.card V < 2 * c₀.supp.ncard) (v : V) :
    (v ∈ c₀.supp → maxCompSize (G.deleteVertex v) ≤ c₀.supp.ncard - 1) ∧
    (v ∉ c₀.supp → maxCompSize (G.deleteVertex v) = c₀.supp.ncard) ∧
    (v ∈ c₀.supp ↔ maxCompSize (G.deleteVertex v) < c₀.supp.ncard) := by
  classical
  have ⟨hM_eq, hother⟩ := maxCompSize_eq_of_two_mul_gt c₀ h2M
  have hcard : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have : Nonempty {x : V // x ≠ v} := Fintype.card_pos_iff.mp (by omega)
  have h_in : v ∈ c₀.supp → maxCompSize (G.deleteVertex v) ≤ c₀.supp.ncard - 1 := fun hv ↦ by
    obtain ⟨d, hd⟩ := exists_comp_ncard_eq_maxCompSize (G.deleteVertex v); rw [← hd]
    let c := d.map (deleteVertexHom G v)
    have hsub : Subtype.val '' d.supp ⊆ c.supp := fun _ ⟨x, hx, he⟩ ↦ by
      subst he; rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact congrArg (ConnectedComponent.map (deleteVertexHom G v)) hx
    by_cases hcc : c = c₀
    · have hle := Set.ncard_le_ncard (fun z ⟨x, hx, heq⟩ ↦
        ⟨hcc ▸ hsub ⟨x, hx, heq⟩, heq ▸ x.2⟩ : Subtype.val '' d.supp ⊆ c₀.supp \ {v})
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_sdiff_singleton_of_mem hv] at hle
    · have hle := (Set.ncard_le_ncard hsub).trans (hother c hcc)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle; omega
  have h_out : v ∉ c₀.supp → maxCompSize (G.deleteVertex v) = c₀.supp.ncard := fun hv ↦ by
    refine le_antisymm (hM_eq ▸ maxCompSize_deleteVertex_le h2 G v) ?_
    obtain ⟨u, hu⟩ := c₀.nonempty_supp; have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    let d := (G.deleteVertex v).connectedComponentMk ⟨u, huv⟩
    have hsub : c₀.supp ⊆ Subtype.val '' d.supp := fun x hx ↦ by
      have hxv : x ≠ v := fun h ↦ hv (h ▸ hx); obtain ⟨p⟩ := c₀.reachable_of_mem_supp hx hu
      exact ⟨⟨x, hxv⟩, (ConnectedComponent.mem_supp_iff d _).mpr
        (ConnectedComponent.sound ⟨liftWalkDeleteVertex p hxv huv fun hmem ↦ hv (by
          rw [ConnectedComponent.mem_supp_iff] at hx ⊢
          exact (ConnectedComponent.sound (p.takeUntil v hmem).reachable.symm).trans hx)⟩), rfl⟩
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle
    exact hle.trans (ncard_le_maxCompSize d)
  exact ⟨h_in, h_out, ⟨fun hv ↦ by have := h_in hv; omega,
    fun hlt ↦ by by_contra hv; have := h_out hv; omega⟩⟩

/-- Deleting a degree-`1` vertex from a tree on at least `2` vertices leaves a connected graph. -/
theorem connected_deleteVertex_of_deg_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {v : V} (hdeg : T.degree v = 1)
    (h2 : 2 ≤ Fintype.card V) : (T.deleteVertex v).Connected := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have : Nonempty {x : V // x ≠ v} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, hdeg]; omega)
  have hcard_c : Nat.card (T.deleteVertex v).ConnectedComponent = 1 := by
    have heq := card_connectedComponent_deleteVertex_eq_of_adj_reachable T
      ⟨u, (T.mem_neighborFinset v u).mp hu⟩ fun a b ha hb ↦ by
        obtain ⟨z, hz⟩ :=
          Finset.card_eq_one.mp (by rw [T.card_neighborFinset_eq_degree]; exact hdeg)
        have ha' := Finset.mem_singleton.mp (hz ▸ (T.mem_neighborFinset v a.1).mpr ha)
        have hb' := Finset.mem_singleton.mp (hz ▸ (T.mem_neighborFinset v b.1).mpr hb)
        exact Subtype.ext (ha'.trans hb'.symm) ▸ Reachable.refl _
    rwa [card_connectedComponent_eq_one_iff.mpr hT.connected] at heq
  exact card_connectedComponent_eq_one_iff.mp hcard_c

/-- A connected finite graph has singleton `compSpectrum`. -/
theorem compSpectrum_eq_singleton_of_connected {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) (c : H.ConnectedComponent) :
    compSpectrum H = {compIsoClass c} := by
  let _ := Classical.decEq H.ConnectedComponent
  let _ := Fintype.ofFinite H.ConnectedComponent
  have huniq : ∀ d : H.ConnectedComponent, d = c := fun d ↦ by
    obtain ⟨u, hu⟩ := d.nonempty_supp; obtain ⟨v, hv⟩ := c.nonempty_supp
    rw [← (ConnectedComponent.mem_supp_iff d u).mp hu,
      ← (ConnectedComponent.mem_supp_iff c v).mp hv]
    exact ConnectedComponent.sound (hH.preconnected u v)
  have hemp : (Finset.univ.erase c : Finset H.ConnectedComponent) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun d hd ↦
      (Finset.mem_erase.mp hd).1 (huniq d)
  rw [compSpectrum_eq_cons_otherComps c]
  change compIsoClass c ::ₘ (Finset.univ.erase c).val.map compIsoClass = {compIsoClass c}
  rw [hemp]; rfl

/-- Every isomorphism class in `otherComps c₀` comes from a connected component `c ≠ c₀`. -/
theorem mem_otherComps_imp {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c₀ : G.ConnectedComponent} {x : Σ m : ℕ, SimpleGraph.UnlabeledGraph m}
    (hx : x ∈ otherComps c₀) : ∃ c : G.ConnectedComponent, c ≠ c₀ ∧ compIsoClass c = x := by
  let _ := Classical.decEq G.ConnectedComponent
  let _ := Fintype.ofFinite G.ConnectedComponent
  dsimp only [otherComps] at hx
  rw [Multiset.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨c, (Finset.mem_erase.mp hc).1, rfl⟩

/-- Every entry `x` in `compSpectrum G` is realized by a component of `G` of size `x.1`. -/
theorem exists_comp_ncard_eq_of_mem_compSpectrum {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x : Σ m : ℕ, SimpleGraph.UnlabeledGraph m} (hx : x ∈ compSpectrum G) :
    ∃ c : G.ConnectedComponent, c.supp.ncard = x.1 := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  dsimp only [compSpectrum] at hx
  rw [Multiset.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  exact ⟨c, (compIsoClass_fst c).symm⟩

/-- Every entry `x` in `compSpectrum G` has positive vertex cardinality `1 ≤ x.1`. -/
theorem fst_pos_of_mem_compSpectrum {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x : Σ m : ℕ, SimpleGraph.UnlabeledGraph m} (hx : x ∈ compSpectrum G) : 1 ≤ x.1 := by
  obtain ⟨c, hc⟩ := exists_comp_ncard_eq_of_mem_compSpectrum hx
  rw [← hc]
  exact (Set.ncard_pos (Set.toFinite _)).mpr c.nonempty_supp

end Papers.arxiv_2311_16665
