module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "Singleton Coalition Graph Chains", arXiv:2304.07606,
   https://arxiv.org/abs/2304.07606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2304_07606.MinDegreeTwo
public import Papers.arxiv_2304_07606.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# SC-Chain Lifting Helpers and Minimum Degree Zero Chains

Shared singleton coalition chain lifting lemmas, small non-SP witness lemmas, and the
characterization of $G$-SC chains for SP-graphs with $\delta(G) = 0$ from Section 4.1 of
"Singleton Coalition Graph Chains" by Davood Bakhshesh, Michael A. Henning, and Dinabandhu Pradhan
(`arXiv:2304.07606v1`), proved in Lean under standard Lean axioms.

## Main declarations

- **Chain lifting helpers**: `hasMaxSCChain1_of_iso`, `hasMaxSCChain2_of_iso`,
  `hasMaxSCChain3_of_iso`, `hasMaxSCChain4_of_iso`, `hasInfiniteConstSCChain_of_fixed`,
  `hasInfiniteAltSCChain_of_period_two`.
- **Small concrete graph SP / SC helpers**: `isCoalition_singleton_of_forall'`,
  `not_isCoalition_singleton_of_witness'`, `not_isSingletonPartitionGraph_bot_sum_top_of_two_iso`,
  `not_isSingletonPartitionGraph_bot_sum_star`, `not_isSingletonPartitionGraph_join_bot_star`.
- **Minimum degree zero**: `scChain_minDegree_zero`.

## Source correspondence

Corresponds to Section 4.1, Theorem 8 of `arXiv:2304.07606v1`
(`Singleton_Coalition_15_April_2023.tex`, lines 622--660).

## Formalization Notes

`scChain_minDegree_zero` (Theorem 8, `Singleton_Coalition_15_April_2023.tex:627-640`) adds
`[Nonempty V]` to guard Mathlib's totalized `SimpleGraph.minDegree` on empty vertex types and
match the standing graph-theory convention $n \ge 1$.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Chain Lifting Helpers and Non-SP Witness Lemmas -/

section ChainHelpers

variable {V W : Type*}

/-- Lift a length-1 maximal SC-chain from an isomorphism `singletonCoalitionGraph G ≃g H₁` and a
proof that `H₁` is not an SP-graph. -/
lemma hasMaxSCChain1_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H₁ : SimpleGraph W}
    (hspG : IsSingletonPartitionGraph G) (e₁ : singletonCoalitionGraph G ≃g H₁)
    (hnsp : ¬ IsSingletonPartitionGraph H₁) : HasMaxSCChain1 G H₁ := by
  rw [hasMaxSCChain1_def, isMaxFiniteSCChain_def]
  refine ⟨⟨?_, fun hsp ↦ hnsp ((isSingletonPartitionGraph_iff_of_iso e₁).mp hsp)⟩, ⟨e₁⟩⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact hspG

/-- Lift a length-2 maximal SC-chain from step isomorphisms and non-SP termination at `H₂`. -/
lemma hasMaxSCChain2_of_iso [Fintype V] {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hspG : IsSingletonPartitionGraph G) (hsp1 : IsSingletonPartitionGraph H₁)
    (e₁ : singletonCoalitionGraph G ≃g H₁) (e₂ : singletonCoalitionGraph H₁ ≃g H₂)
    (hnsp2 : ¬ IsSingletonPartitionGraph H₂) : HasMaxSCChain2 G H₁ H₂ := by
  refine hasMaxSCChain2_of_step hspG ⟨e₁⟩ ?_
  exact hasMaxSCChain1_of_iso ((isSingletonPartitionGraph_iff_of_iso e₁).mpr hsp1)
    ((singletonCoalitionGraphIso e₁).trans e₂) hnsp2

/-- Lift a length-3 maximal SC-chain from step isomorphisms and non-SP termination at `H₃`. -/
lemma hasMaxSCChain3_of_iso [Fintype V] {W₁ W₂ W₃ : Type*} [Fintype W₁] [Fintype W₂]
    [Fintype W₃] {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {H₃ : SimpleGraph W₃} (hspG : IsSingletonPartitionGraph G)
    (hsp1 : IsSingletonPartitionGraph H₁) (hsp2 : IsSingletonPartitionGraph H₂)
    (e₁ : singletonCoalitionGraph G ≃g H₁) (e₂ : singletonCoalitionGraph H₁ ≃g H₂)
    (e₃ : singletonCoalitionGraph H₂ ≃g H₃) (hnsp3 : ¬ IsSingletonPartitionGraph H₃) :
    HasMaxSCChain3 G H₁ H₂ H₃ := by
  refine hasMaxSCChain3_of_step hspG ⟨e₁⟩ ?_
  exact hasMaxSCChain2_of_iso ((isSingletonPartitionGraph_iff_of_iso e₁).mpr hsp1) hsp2
    ((singletonCoalitionGraphIso e₁).trans e₂) e₃ hnsp3

/-- Lift a length-4 maximal SC-chain from step isomorphisms and non-SP termination at `H₄`. -/
lemma hasMaxSCChain4_of_iso [Fintype V] {W₁ W₂ W₃ W₄ : Type*} [Fintype W₁] [Fintype W₂]
    [Fintype W₃] [Fintype W₄] {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃} {H₄ : SimpleGraph W₄}
    (hspG : IsSingletonPartitionGraph G) (hsp1 : IsSingletonPartitionGraph H₁)
    (hsp2 : IsSingletonPartitionGraph H₂) (hsp3 : IsSingletonPartitionGraph H₃)
    (e₁ : singletonCoalitionGraph G ≃g H₁) (e₂ : singletonCoalitionGraph H₁ ≃g H₂)
    (e₃ : singletonCoalitionGraph H₂ ≃g H₃) (e₄ : singletonCoalitionGraph H₃ ≃g H₄)
    (hnsp4 : ¬ IsSingletonPartitionGraph H₄) : HasMaxSCChain4 G H₁ H₂ H₃ H₄ := by
  refine hasMaxSCChain4_of_step hspG ⟨e₁⟩ ?_
  exact hasMaxSCChain3_of_iso ((isSingletonPartitionGraph_iff_of_iso e₁).mpr hsp1) hsp2 hsp3
    ((singletonCoalitionGraphIso e₁).trans e₂) e₃ e₄ hnsp4

/-- Build an infinite constant SC-chain from a fixed-point SP-graph `H`. -/
lemma hasInfiniteConstSCChain_of_fixed [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hspG : IsSingletonPartitionGraph G) (hspH : IsSingletonPartitionGraph H)
    (e₁ : singletonCoalitionGraph G ≃g H) (efix : singletonCoalitionGraph H ≃g H) :
    HasInfiniteConstSCChain G H := by
  rw [hasInfiniteConstSCChain_def]
  have hiso : ∀ i : ℕ, 1 ≤ i → Nonempty (iterSingletonCoalitionGraph G i ≃g H) := by
    intro i hi
    induction i with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact ⟨e₁⟩
      | succ m =>
        obtain ⟨ek⟩ := ih (by omega)
        exact ⟨(singletonCoalitionGraphIso ek).trans efix⟩
  refine ⟨fun i ↦ ?_, hiso⟩
  cases i with
  | zero => exact hspG
  | succ k =>
    obtain ⟨ek⟩ := hiso (k + 1) (by omega)
    exact (isSingletonPartitionGraph_iff_of_iso ek).mpr hspH

/-- Build an infinite alternating SC-chain of period 2 between SP-graphs `H₀` and `H₁`. -/
lemma hasInfiniteAltSCChain_of_period_two [Fintype V] {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h0 : G ≃g H₀)
    (hsp0 : IsSingletonPartitionGraph H₀) (hsp1 : IsSingletonPartitionGraph H₁)
    (e01 : singletonCoalitionGraph H₀ ≃g H₁) (e10 : singletonCoalitionGraph H₁ ≃g H₀) :
    HasInfiniteAltSCChain G H₀ H₁ := by
  rw [hasInfiniteAltSCChain_def]
  have heven : ∀ k : ℕ, Nonempty (iterSingletonCoalitionGraph G (2 * k) ≃g H₀) ∧
      Nonempty (iterSingletonCoalitionGraph G (2 * k + 1) ≃g H₁) := by
    intro k
    induction k with
    | zero => exact ⟨⟨h0⟩, ⟨(singletonCoalitionGraphIso h0).trans e01⟩⟩
    | succ k ih =>
      obtain ⟨_, ⟨eodd⟩⟩ := ih
      have eeven : iterSingletonCoalitionGraph G (2 * (k + 1)) ≃g H₀ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iterSingletonCoalitionGraph_succ]
        exact (singletonCoalitionGraphIso eodd).trans e10
      exact ⟨⟨eeven⟩, ⟨(singletonCoalitionGraphIso eeven).trans e01⟩⟩
  refine ⟨fun i ↦ ?_, heven⟩
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k = 2 * k by omega]
    obtain ⟨⟨e⟩, _⟩ := heven k
    exact (isSingletonPartitionGraph_iff_of_iso e).mpr hsp0
  · subst hk
    obtain ⟨_, ⟨e⟩⟩ := heven k
    exact (isSingletonPartitionGraph_iff_of_iso e).mpr hsp1

/-- Characterize a singleton coalition `{a}, {b}` by domination of every vertex `v`. -/
lemma isCoalition_singleton_of_forall' {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (ha : ¬ G.IsUniversal a) (hb : ¬ G.IsUniversal b)
    (hcov : ∀ v : V, v = a ∨ G.Adj a v ∨ v = b ∨ G.Adj b v) :
    G.IsCoalition ({a} : Set V) ({b} : Set V) := by
  rw [isCoalition_iff]
  refine ⟨Set.disjoint_singleton.mpr hab, by simpa [isDominatingSet_singleton_iff_isUniversal]
    using ha, by simpa [isDominatingSet_singleton_iff_isUniversal] using hb, fun v hv ↦ ?_⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hv
  rcases hcov v with rfl | hadj | rfl | hadj <;>
    [exact (hv.1 rfl).elim; exact ⟨a, Or.inl rfl, hadj.symm⟩;
     exact (hv.2 rfl).elim; exact ⟨b, Or.inr rfl, hadj.symm⟩]

/-- Refute a singleton coalition `{a}, {b}` using an undominated witness vertex `w`. -/
lemma not_isCoalition_singleton_of_witness' {G : SimpleGraph V} {a b w : V}
    (hwa : w ≠ a) (hwb : w ≠ b) (hna : ¬ G.Adj a w) (hnb : ¬ G.Adj b w) :
    ¬ G.IsCoalition ({a} : Set V) ({b} : Set V) := fun hc ↦ by
  have hw_not : w ∉ ({a} ∪ {b} : Set V) := by
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or]; exact ⟨hwa, hwb⟩
  obtain ⟨v, hv, hadj⟩ := hc.isDominatingSet_union w hw_not
  rcases hv with rfl | rfl <;> [exact hna hadj.symm; exact hnb hadj.symm]

/-- Any graph on `≥ 3` vertices with at least two isolated vertices is not an SP-graph. -/
lemma not_isSingletonPartitionGraph_bot_sum_top_of_two_iso [Fintype V] {G : SimpleGraph V}
    (h3 : 3 ≤ Fintype.card V) (hmd : graphMinDegree G = 0)
    (h1 : ∃ a b : V, a ≠ b ∧ G.IsIsolated a ∧ G.IsIsolated b) :
    ¬ IsSingletonPartitionGraph G := by
  intro hsp
  obtain ⟨a, b, hab, ha, hb⟩ := h1
  have : Nonempty V := ⟨a⟩
  obtain ⟨e⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero G hmd).mp hsp
  have heq : ∀ v : V, G.IsIsolated v → e v = Sum.inl 0 := fun v hv ↦ by
    cases h : e v with
    | inl i => exact congrArg Sum.inl (Subsingleton.elim i 0)
    | inr i =>
      exfalso
      let j : Fin (Fintype.card V - 1) :=
        if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by
        dsimp [j]; split_ifs <;> simp [Fin.ext_iff] <;> omega
      have hadj : ((⊥ : SimpleGraph (Fin 1)) ⊕g
          (⊤ : SimpleGraph (Fin (Fintype.card V - 1)))).Adj (e v) (.inr j) := by
        rw [h]; simp [hij]
      exact hv (e.symm (.inr j)) (e.map_adj_iff.mp (by simpa using hadj))
  exact hab (e.injective ((heq a ha).trans (heq b hb).symm))

private lemma not_isSingletonPartitionGraph_starGraph {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsSingletonPartitionGraph (starGraph (⟨0, by omega⟩ : Fin n)) := by
  intro hsp
  let c₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have hnu : ¬ (starGraph c₀).IsUniversal v₁ := fun h ↦ by
    have hadj := h (show v₁ ≠ v₂ by simp [v₁, v₂, Fin.ext_iff])
    simp [starGraph_adj, c₀, v₁, v₂] at hadj
  rcases (isSingletonPartitionGraph_iff_forall (starGraph c₀)).mp hsp v₁ with h | ⟨u, hc⟩
  · exact hnu h
  · have hu0 : u ≠ c₀ := fun h0 ↦ by
      subst h0
      exact hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal _ _).mpr fun w hne ↦ by
        simp [starGraph_adj, hne])
    have hu1 : u ≠ v₁ := fun h1 ↦ Set.disjoint_singleton.mp hc.1 h1.symm
    let k : Fin n := if u = v₂ then ⟨3, by omega⟩ else v₂
    have hk0 : k ≠ c₀ := by dsimp [k]; split_ifs <;> simp [c₀, v₂, Fin.ext_iff]
    have hk1 : k ≠ v₁ := by dsimp [k]; split_ifs <;> simp [v₁, v₂, Fin.ext_iff]
    have hku : k ≠ u := by
      dsimp [k]; split_ifs with hu2
      · subst hu2; simp [v₂, Fin.ext_iff]
      · exact Ne.symm hu2
    have hn1 : ¬ (starGraph c₀).Adj v₁ k := by
      dsimp [k]; split_ifs <;> simp [starGraph_adj, v₁, v₂, c₀, Fin.ext_iff]
    have hn2 : ¬ (starGraph c₀).Adj u k := by
      simp [starGraph_adj, hu0, hk0]
    exact not_isCoalition_singleton_of_witness' hk1 hku hn1 hn2 hc

/-- `K_1 ∪ K_{1, n-2}` is not an SP-graph for `n ≥ 4`. -/
lemma not_isSingletonPartitionGraph_bot_sum_star {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsSingletonPartitionGraph
      ((⊥ : SimpleGraph (Fin 1)) ⊕g starGraph (⟨0, by omega⟩ : Fin (n - 1))) := by
  intro hsp
  let G := (⊥ : SimpleGraph (Fin 1)) ⊕g starGraph (⟨0, by omega⟩ : Fin (n - 1))
  have hmd : graphMinDegree G = 0 := by
    classical
    rw [graphMinDegree_eq, minDegree_eq_zero_iff]
    exact ⟨.inl 0, fun w hadj ↦ by cases w <;> simp [G] at hadj⟩
  obtain ⟨e⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero G hmd).mp hsp
  have hcard : Fintype.card (Fin 1 ⊕ Fin (n - 1)) - 1 = n - 1 := by simp
  let eCast : ((⊥ : SimpleGraph (Fin 1)) ⊕g
      (⊤ : SimpleGraph (Fin (Fintype.card (Fin 1 ⊕ Fin (n - 1)) - 1)))) ≃g
      ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 1)))) :=
    ⟨Equiv.sumCongr (Equiv.refl _) (finCongr hcard), by rintro (a | i) (b | j) <;> simp⟩
  let e' : G ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 1))) := e.trans eCast
  have hinl : e' (.inl 0) = .inl 0 := by
    cases h : e' (.inl 0) with
    | inl i => exact congrArg Sum.inl (Subsingleton.elim i 0)
    | inr i =>
      exfalso
      let j : Fin (n - 1) := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hij : i ≠ j := by dsimp [j]; split_ifs <;> simp [Fin.ext_iff] <;> omega
      have hadj : ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 1)))).Adj
          (e' (.inl 0)) (.inr j) := by rw [h]; simp [hij]
      have hG : G.Adj (.inl 0) (e'.symm (.inr j)) := e'.map_adj_iff.mp (by simpa using hadj)
      cases h' : e'.symm (.inr j) <;> simp [G, h'] at hG
  let v₁ : Fin 1 ⊕ Fin (n - 1) := .inr ⟨1, by omega⟩
  let v₂ : Fin 1 ⊕ Fin (n - 1) := .inr ⟨2, by omega⟩
  have hne : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
  have hnadj : ¬ G.Adj v₁ v₂ := by simp [G, v₁, v₂, starGraph_adj, Fin.ext_iff]
  have he1 : e' v₁ ≠ .inl 0 := fun h ↦ by
    have : v₁ = .inl 0 := e'.injective (h.trans hinl.symm); simp [v₁] at this
  have he2 : e' v₂ ≠ .inl 0 := fun h ↦ by
    have : v₂ = .inl 0 := e'.injective (h.trans hinl.symm); simp [v₂] at this
  cases hv1 : e' v₁ with
  | inl a => exact he1 (hv1.trans (congrArg Sum.inl (Subsingleton.elim a 0)))
  | inr i₁ =>
    cases hv2 : e' v₂ with
    | inl b => exact he2 (hv2.trans (congrArg Sum.inl (Subsingleton.elim b 0)))
    | inr i₂ =>
      have hi12 : i₁ ≠ i₂ := fun h ↦ hne (e'.injective (by rw [hv1, hv2, h]))
      have hadj : ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 1)))).Adj
          (e' v₁) (e' v₂) := by rw [hv1, hv2]; simp [hi12]
      exact hnadj (e'.map_adj_iff.mp hadj)

/-- `K_1 + K_{1, n-2}` is not an SP-graph for `n ≥ 5`. -/
lemma not_isSingletonPartitionGraph_join_bot_star {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsSingletonPartitionGraph
      ((⊥ : SimpleGraph (Fin 1)).join (starGraph (⟨0, by omega⟩ : Fin (n - 1)))) := by
  intro hsp
  let c₀ : Fin (n - 1) := ⟨0, by omega⟩
  let G := (⊥ : SimpleGraph (Fin 1)).join (starGraph c₀)
  let u : Fin 1 ⊕ Fin (n - 1) := .inr ⟨1, by omega⟩
  let w : Fin 1 ⊕ Fin (n - 1) := .inr ⟨2, by omega⟩
  have hnu : ¬ G.IsUniversal u := fun h ↦ by
    have hadj := h (show u ≠ w by simp [u, w, Fin.ext_iff])
    simp [G, c₀, u, w, starGraph_adj, Fin.ext_iff] at hadj
  rcases (isSingletonPartitionGraph_iff_forall G).mp hsp u with h | ⟨v, hc⟩
  · exact hnu h
  · rcases v with a | k
    · exact hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal G _).mpr fun z hne ↦ by
        rcases z with b | m
        · exact absurd (congrArg Sum.inl (Subsingleton.elim a b)) hne
        · exact join_adj_inl_inr _ _)
    · by_cases hk0 : k.1 = 0
      · exact hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal G _).mpr fun z hne ↦ by
          rcases z with b | m
          · exact join_adj_inr_inl _ _
          · simp only [G, join_adj_inr, starGraph_adj, ne_eq]
            refine ⟨fun heq ↦ hne (congrArg Sum.inr heq), ?_⟩
            left; exact Fin.ext hk0)
      · have hku : k ≠ ⟨1, by omega⟩ := fun h ↦ Set.disjoint_singleton.mp hc.1
          (congrArg Sum.inr h.symm)
        let r : Fin 1 ⊕ Fin (n - 1) := .inr (if k.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩)
        have hru : r ≠ u := by dsimp [r, u]; split_ifs <;> simp [Fin.ext_iff]
        have hrv : r ≠ .inr k := by
          dsimp [r]; split_ifs <;> simp [Fin.ext_iff] <;> omega
        have hn1 : ¬ G.Adj u r := by
          dsimp [G, c₀, r, u]; split_ifs <;> simp [starGraph_adj, Fin.ext_iff]
        have hn2 : ¬ G.Adj (.inr k) r := by
          dsimp [G, c₀, r]; split_ifs <;> simp [starGraph_adj, Fin.ext_iff, hk0]
        exact not_isCoalition_singleton_of_witness' hru hrv hn1 hn2 hc

/-- `C_4` is an SP-graph. -/
lemma isSingletonPartitionGraph_cycleGraph_four :
    IsSingletonPartitionGraph (cycleGraph 4) := by decide

/-- `K_4` is an SP-graph. -/
lemma isSingletonPartitionGraph_top_fin_four :
    IsSingletonPartitionGraph (⊤ : SimpleGraph (Fin 4)) := by decide

/-- `\overline{K}_4` is not an SP-graph. -/
lemma not_isSingletonPartitionGraph_bot_fin_four :
    ¬ IsSingletonPartitionGraph (⊥ : SimpleGraph (Fin 4)) := by decide

/-- `CG(C_4, Γ_1) ≃g K_4`. -/
lemma singletonCoalitionGraph_cycleGraph_four_iso :
    Nonempty (singletonCoalitionGraph (cycleGraph 4) ≃g (⊤ : SimpleGraph (Fin 4))) := by
  refine ⟨{
    toEquiv := Equiv.refl _
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩

/-- `CG(K_4, Γ_1) ≃g \overline{K}_4`. -/
lemma singletonCoalitionGraph_top_fin_four_iso :
    Nonempty (singletonCoalitionGraph (⊤ : SimpleGraph (Fin 4)) ≃g (⊥ : SimpleGraph (Fin 4))) := by
  refine ⟨{
    toEquiv := Equiv.refl _
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩

/-- `K_1 ∪ K_2` is an SP-graph. -/
lemma isSingletonPartitionGraph_bot_one_sum_top_two :
    IsSingletonPartitionGraph ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  isSingletonPartitionGraph_bot_sum_top 2

/-- `P_3` is an SP-graph. -/
lemma isSingletonPartitionGraph_pathGraph_three :
    IsSingletonPartitionGraph (pathGraph 3) := by decide

/-- `CG(K_1 ∪ K_2, Γ_1) ≃g P_3`. -/
lemma singletonCoalitionGraph_bot_one_sum_top_two_iso_pathGraph_three :
    Nonempty (singletonCoalitionGraph ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))
      ≃g pathGraph 3) := by
  let f : Fin 1 ⊕ Fin 2 ≃ Fin 3 :=
    { toFun := fun | .inl _ => 1 | .inr 0 => 0 | .inr 1 => 2
      invFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1
      left_inv := by rintro (a | i) <;> [rw [Subsingleton.elim a 0]; fin_cases i] <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨{
    toEquiv := f
    map_rel_iff' := fun {u v} ↦ by
      rcases u with a | i <;> rcases v with b | j
      · obtain rfl := Subsingleton.elim a 0; obtain rfl := Subsingleton.elim b 0; decide
      · obtain rfl := Subsingleton.elim a 0; fin_cases j <;> decide
      · obtain rfl := Subsingleton.elim b 0; fin_cases i <;> decide
      · fin_cases i <;> fin_cases j <;> decide }⟩

/-- `CG(P_3, Γ_1) ≃g K_1 ∪ K_2`. -/
lemma singletonCoalitionGraph_pathGraph_three_iso_bot_sum_top :
    Nonempty (singletonCoalitionGraph (pathGraph 3)
      ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  let f : Fin 3 ≃ Fin 1 ⊕ Fin 2 :=
    { toFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1
      invFun := fun | .inl _ => 1 | .inr 0 => 0 | .inr 1 => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (a | i) <;> [rw [Subsingleton.elim a 0]; fin_cases i] <;> rfl }
  refine ⟨{
    toEquiv := f
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩

/-- `K_1 ∪ K_2` and `P_3` are not isomorphic. -/
lemma isEmpty_bot_one_sum_top_two_iso_pathGraph_three :
    IsEmpty (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) ≃g pathGraph 3) :=
  ⟨fun e ↦ by
    have hmem : ∀ k : Fin 3, ∃ w : Fin 3, (pathGraph 3).Adj k w := fun k ↦ by
      fin_cases k
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    obtain ⟨w, hpw⟩ := hmem (e (.inl 0))
    have hG := e.symm.map_adj_iff.mpr hpw
    rw [e.symm_apply_apply] at hG
    cases h : e.symm w <;> simp [h] at hG⟩

/-- `\overline{K}_2` and `K_2` are not isomorphic. -/
lemma isEmpty_bot_fin_two_iso_top :
    IsEmpty ((⊥ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) :=
  ⟨fun e ↦ by
    have h : (⊤ : SimpleGraph (Fin 2)).Adj (e 0) (e 1) := e.injective.ne (by decide)
    exact absurd (e.map_adj_iff.mp h) (by simp)⟩

/-- `\overline{K}_2` is an SP-graph. -/
lemma isSingletonPartitionGraph_bot_fin_two :
    IsSingletonPartitionGraph (⊥ : SimpleGraph (Fin 2)) := by decide

/-- `K_2` is an SP-graph. -/
lemma isSingletonPartitionGraph_top_fin_two :
    IsSingletonPartitionGraph (⊤ : SimpleGraph (Fin 2)) := by decide

/-- `CG(\overline{K}_2, Γ_1) ≃g K_2`. -/
lemma singletonCoalitionGraph_bot_fin_two_iso :
    Nonempty (singletonCoalitionGraph (⊥ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) := by
  refine ⟨{
    toEquiv := Equiv.refl _
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩

/-- `CG(K_2, Γ_1) ≃g \overline{K}_2`. -/
lemma singletonCoalitionGraph_top_fin_two_iso :
    Nonempty (singletonCoalitionGraph (⊤ : SimpleGraph (Fin 2)) ≃g (⊥ : SimpleGraph (Fin 2))) := by
  refine ⟨{
    toEquiv := Equiv.refl _
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩

end ChainHelpers

/-! ### 2. Minimum Degree Zero -/

section MinDegreeZeroChains

variable {V : Type*}

private lemma iso_top_fin_one [Fintype V] (G : SimpleGraph V) (hcard : Fintype.card V = 1) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 1))) := by
  let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  have hab : a = b := e.injective (Subsingleton.elim (e a) (e b))
  subst hab; simp

private lemma iso_bot_fin_two_of_bot_sum_top_one {G : SimpleGraph V}
    (e : G ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 1))) :
    Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2))) := by
  let f : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := fun | .inl _ => 0 | .inr _ => 1
      invFun := fun i => if i = 0 then .inl 0 else .inr 0
      left_inv := by rintro (a | a) <;> simp [Subsingleton.elim a 0]
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  exact ⟨e.trans {
    toEquiv := f
    map_rel_iff' := fun {u v} ↦ by
      rcases u with a | a <;> rcases v with b | b <;>
        simp [Subsingleton.elim a 0, Subsingleton.elim b 0] }⟩

private lemma singletonCoalitionGraph_bot_sum_top_iso_star {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (singletonCoalitionGraph ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 1))))
      ≃g starGraph (⟨0, by omega⟩ : Fin n)) := by
  let c₀ : Fin n := ⟨0, by omega⟩
  let G := (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (n - 1)))
  have hnu : ∀ v : Fin 1 ⊕ Fin (n - 1), ¬ G.IsUniversal v := by
    intro v hv
    rcases v with a | i
    · have hne : (Sum.inl a : Fin 1 ⊕ Fin (n - 1)) ≠ .inr ⟨0, by omega⟩ := by simp
      have hadj := hv hne; simp [G] at hadj
    · have hne : (Sum.inr i : Fin 1 ⊕ Fin (n - 1)) ≠ .inl 0 := by simp
      have hadj := hv hne; simp [G] at hadj
  let f : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
    { toFun := fun | .inl _ => c₀ | .inr i => ⟨i.1 + 1, by omega⟩
      invFun := fun k => if hk : k.1 = 0 then .inl 0 else .inr ⟨k.1 - 1, by omega⟩
      left_inv := by
        rintro (a | i)
        · simp [c₀, Subsingleton.elim a 0]
        · simp
      right_inv := fun k ↦ by
        by_cases hk : k.1 = 0 <;> simp [hk, c₀, Fin.ext_iff]; omega }
  refine ⟨{ toEquiv := f, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  rw [singletonCoalitionGraph_adj_iff]
  rcases u with a | i <;> rcases v with b | j
  · obtain rfl := Subsingleton.elim a 0; obtain rfl := Subsingleton.elim b 0
    simp [f]
  · obtain rfl := Subsingleton.elim a 0
    have hcoal : G.IsCoalition ({.inl 0} : Set _) ({.inr j} : Set _) := by
      refine isCoalition_singleton_of_forall' (by simp) (hnu _) (hnu _) fun w ↦ ?_
      rcases w with c | k
      · exact Or.inl (congrArg Sum.inl (Subsingleton.elim c 0))
      · by_cases hkj : k = j
        · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inr hkj)))
        · exact Or.inr (Or.inr (Or.inr (by simp [G, Ne.symm hkj])))
    have hstar : (starGraph c₀).Adj (f (.inl 0)) (f (.inr j)) := by
      simp [f, c₀, starGraph_adj, Fin.ext_iff]
    exact ⟨fun _ ↦ hcoal, fun _ ↦ hstar⟩
  · obtain rfl := Subsingleton.elim b 0
    have hcoal : G.IsCoalition ({.inr i} : Set _) ({.inl 0} : Set _) := by
      refine isCoalition_singleton_of_forall' (by simp) (hnu _) (hnu _) fun w ↦ ?_
      rcases w with c | k
      · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inl (Subsingleton.elim c 0))))
      · by_cases hki : k = i
        · exact Or.inl (congrArg Sum.inr hki)
        · exact Or.inr (Or.inl (by simp [G, Ne.symm hki]))
    have hstar : (starGraph c₀).Adj (f (.inr i)) (f (.inl 0)) := by
      simp [f, c₀, starGraph_adj, Fin.ext_iff]
    exact ⟨fun _ ↦ hcoal, fun _ ↦ hstar⟩
  · have hncoal : ¬ G.IsCoalition ({.inr i} : Set _) ({.inr j} : Set _) :=
      not_isCoalition_singleton_of_witness' (w := .inl 0) (by simp) (by simp)
        (by simp [G]) (by simp [G])
    have hnstar : ¬ (starGraph c₀).Adj (f (.inr i)) (f (.inr j)) := by
      simp [f, c₀, starGraph_adj, Fin.ext_iff]
    exact ⟨fun h ↦ (hnstar h).elim, fun h ↦ (hncoal h).elim⟩

private lemma singletonCoalitionGraph_top_fin_one_iso :
    Nonempty (singletonCoalitionGraph (⊤ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 1))) := by
  refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  obtain rfl := Subsingleton.elim u 0; obtain rfl := Subsingleton.elim v 0; simp

private lemma isSingletonPartitionGraph_top_fin_one :
    IsSingletonPartitionGraph (⊤ : SimpleGraph (Fin 1)) := by decide

/-- **Theorem**: Characterization of the $G$-SC chain and its length
$L_{\mathrm{SCC}}(G)$ for SP-graphs $G$ of order $n$ with minimum degree $\delta(G) = 0$. -/
theorem scChain_minDegree_zero [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hsp : IsSingletonPartitionGraph G) (hmd : graphMinDegree G = 0) :
    (Fintype.card V = 1 →
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 1))) ∧ sccLength G = 0 ∧
        HasInfiniteConstSCChain G (⊤ : SimpleGraph (Fin 1))) ∧
    (Fintype.card V = 2 →
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2))) ∧ sccLength G = ⊤ ∧
        HasInfiniteAltSCChain G (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) ∧
    (∀ hgt : 3 < Fintype.card V,
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g
        (⊤ : SimpleGraph (Fin (Fintype.card V - 1)))) ∧
        sccLength G = 1 ∧
        HasMaxSCChain1 G (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) ∧
    (Fintype.card V = 3 →
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∧
        sccLength G = ⊤ ∧
        HasInfiniteAltSCChain G ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))
          (pathGraph 3)) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun hgt ↦ ?_, fun h3 ↦ ?_⟩
  · obtain ⟨e⟩ := iso_top_fin_one G h1
    obtain ⟨efix⟩ := singletonCoalitionGraph_top_fin_one_iso
    have hch := hasInfiniteConstSCChain_of_fixed hsp isSingletonPartitionGraph_top_fin_one
      ((singletonCoalitionGraphIso e).trans efix) efix
    exact ⟨⟨e⟩, hch.sccLength_eq_zero_of_iso ⟨e⟩, hch⟩
  · obtain ⟨e'⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero G hmd).mp hsp
    have eCast : ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 1)))) ≃g
        ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 1))) :=
      ⟨Equiv.sumCongr (Equiv.refl _) (finCongr (by omega)), by rintro (a | i) (b | j) <;> simp⟩
    obtain ⟨e⟩ := iso_bot_fin_two_of_bot_sum_top_one (e'.trans eCast)
    obtain ⟨e01⟩ := singletonCoalitionGraph_bot_fin_two_iso
    obtain ⟨e10⟩ := singletonCoalitionGraph_top_fin_two_iso
    have hch := hasInfiniteAltSCChain_of_period_two e isSingletonPartitionGraph_bot_fin_two
      isSingletonPartitionGraph_top_fin_two e01 e10
    exact ⟨⟨e⟩, hch.sccLength_eq_top isEmpty_bot_fin_two_iso_top, hch⟩
  · obtain ⟨e⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero G hmd).mp hsp
    obtain ⟨es⟩ := singletonCoalitionGraph_bot_sum_top_iso_star (by omega : 4 ≤ Fintype.card V)
    have hch := hasMaxSCChain1_of_iso hsp ((singletonCoalitionGraphIso e).trans es)
      (not_isSingletonPartitionGraph_starGraph (by omega))
    exact ⟨⟨e⟩, hch.sccLength_eq, hch⟩
  · obtain ⟨e'⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero G hmd).mp hsp
    have eCast : ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card V - 1)))) ≃g
        ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
      ⟨Equiv.sumCongr (Equiv.refl _) (finCongr (by omega)), by rintro (a | i) (b | j) <;> simp⟩
    let e := e'.trans eCast
    obtain ⟨e01⟩ := singletonCoalitionGraph_bot_one_sum_top_two_iso_pathGraph_three
    obtain ⟨e10⟩ := singletonCoalitionGraph_pathGraph_three_iso_bot_sum_top
    have hch := hasInfiniteAltSCChain_of_period_two e isSingletonPartitionGraph_bot_one_sum_top_two
      isSingletonPartitionGraph_pathGraph_three e01 e10
    exact ⟨⟨e⟩, hch.sccLength_eq_top isEmpty_bot_one_sum_top_two_iso_pathGraph_three, hch⟩

end MinDegreeZeroChains

end Papers.arxiv_2304_07606
