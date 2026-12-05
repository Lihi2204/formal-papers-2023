module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Sun, "Some Ramsey-type results",
   arXiv:2305.01909 (v1), https://arxiv.org/abs/2305.01909. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01909.ForbiddenFamilies

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Bounded Count of Vertices with Local Independence Number at Least Two in Connected Graphs

Characterizes the finite graph families $\mathcal{H}$ for which every finite connected
$\mathcal{H}$-free graph has a uniformly bounded number of vertices $v$ with local independence
number $\alpha(N(v)) \ge 2$, proving equivalence to
$\mathcal{H} \le \{K_n^*, P_n, K_{1,n}^*, K_{2,n}, E_2 + K_n, K_1 + nP_3, CK_n\}$ for some
positive integer $n$.

## Main declarations

- `bounded_connected_localIndep_ge_two_iff`: characterization of graph families $\mathcal{H}$
  with uniformly bounded $\#\{v \in V(G) : \alpha(N(v)) \ge 2\}$ across finite connected
  $\mathcal{H}$-free graphs.
- `top_fin_four_connectedLocalIndepTwo_witness`: concrete non-vacuity and separation witness on
  $K_4$ and $K_{1,3}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01909v1`):
- `main.tex:194-199, 297-359`:
  `bounded_connected_localIndep_ge_two_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01909

open SimpleGraph

/-! ### 1. Local Independence Bridge and Necessity ("Only If") -/

private lemma two_le_indepNum_neighborSet_iff {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} :
    2 ≤ (G.induce (G.neighborSet v)).indepNum ↔
      ∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ ¬ G.Adj u w := by
  have hle : 2 ≤ (G.induce (G.neighborSet v)).indepNum ↔
      ¬ (G.induce (G.neighborSet v)).indepNum ≤ 1 := by omega
  rw [hle, indepNum_induce_neighborSet_le_one_iff_isClique]
  constructor
  · intro hnot
    by_contra! hall
    exact hnot fun u hu w hw hne ↦ hall u w hu hw hne
  · rintro ⟨u, w, hu, hw, hne, hnadj⟩ hclq
    exact hnadj (hclq hu hw hne)

private lemma exists_mem_indContained_of_localIndep_witnesses.{u}
    {ℋ : FinGraphFamily} {c m : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G →
        {v : V | 2 ≤ (G.induce (G.neighborSet v)).indepNum}.ncard ≤ c)
    {W : Type} [Fintype W] {F : SimpleGraph W} (hConn : F.Connected) (hcm : c < m)
    (ι : Fin m → W) (hι : Function.Injective ι)
    (hwit : ∀ i : Fin m, ∃ u w : W, F.Adj (ι i) u ∧ F.Adj (ι i) w ∧ u ≠ w ∧ ¬ F.Adj u w) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F).2 := by
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let G₀ := uliftGraph.{u} F
  let e₀ : G₀ ≃g F := uliftGraphIso.{u} F
  have hConn₀ : G₀.Connected :=
    { preconnected := fun x y ↦ by
        obtain ⟨p⟩ := hConn.preconnected (e₀ x) (e₀ y)
        exact ⟨(p.map e₀.symm.toHom).copy (e₀.symm_apply_apply x) (e₀.symm_apply_apply y)⟩
      nonempty := let ⟨w₀⟩ := hConn.nonempty; ⟨e₀.symm w₀⟩ }
  have hle := hc G₀ hConn₀ ((isFamilyFree_congr e₀).mpr hfree)
  have hcard_eq :
      {w : W | 2 ≤ (F.induce (F.neighborSet w)).indepNum}.ncard =
        {v : ULift.{u} W | 2 ≤ (G₀.induce (G₀.neighborSet v)).indepNum}.ncard :=
    ncard_setOf_le_congr e₀.toEquiv (indepNum_induce_neighborSet_congr e₀) 2
  have hsub : Set.range ι ⊆ {w : W | 2 ≤ (F.induce (F.neighborSet w)).indepNum} := by
    rintro _ ⟨i, rfl⟩
    exact two_le_indepNum_neighborSet_iff.mpr (hwit i)
  have hm_le : m ≤ {w : W | 2 ≤ (F.induce (F.neighborSet w)).indepNum}.ncard := by
    have hrc : (Set.range ι).ncard = m := by
      rw [Set.ncard_range_of_injective hι, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hrc ▸ Set.ncard_le_ncard hsub
  omega

private lemma connected_completeBipartite_two {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).Connected := by
  let G := completeBipartiteGraph (Fin 2) (Fin n)
  have hreach : ∀ z : Fin 2 ⊕ Fin n, G.Reachable (Sum.inl 0) z := by
    rintro (a | j)
    · have h1 : G.Adj (Sum.inl 0) (Sum.inr ⟨0, hn⟩) := by simp [G]
      have h2 : G.Adj (Sum.inr ⟨0, hn⟩) (Sum.inl a) := by simp [G]
      exact h1.reachable.trans h2.reachable
    · exact Adj.reachable (by simp [G])
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl 0⟩ }

private lemma connected_join_bot_two_top {n : ℕ} (hn : 1 ≤ n) :
    ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))).Connected := by
  let G := (⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))
  have hreach : ∀ z : Fin 2 ⊕ Fin n, G.Reachable (Sum.inl 0) z := by
    rintro (a | j)
    · have h1 : G.Adj (Sum.inl 0) (Sum.inr (⟨0, hn⟩ : Fin n)) := join_adj_inl_inr _ _
      have h2 : G.Adj (Sum.inr (⟨0, hn⟩ : Fin n)) (Sum.inl a) := join_adj_inr_inl _ _
      exact h1.reachable.trans h2.reachable
    · exact Adj.reachable (join_adj_inl_inr 0 j)
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl 0⟩ }

private lemma connected_join_one_disjointPaths (n : ℕ) :
    ((⊤ : SimpleGraph (Fin 1)).join ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3)).Connected := by
  let G := (⊤ : SimpleGraph (Fin 1)).join ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3)
  have hreach : ∀ z : Fin 1 ⊕ (Fin n × Fin 3), G.Reachable (Sum.inl 0) z := by
    rintro (a | p)
    · rw [Subsingleton.elim a 0]
    · exact Adj.reachable (join_adj_inl_inr 0 p)
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl 0⟩ }

private lemma connected_prismClique {n : ℕ} (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))).Connected := by
  let G := (⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))
  let i₀ : Fin n := ⟨0, hn⟩
  have hreach : ∀ p : Fin n × Fin 2, G.Reachable (i₀, 0) p := by
    rintro ⟨i, b⟩
    have h1 : G.Reachable (i₀, 0) (i, 0) := by
      by_cases hi : i₀ = i
      · rw [← hi]
      · exact Adj.reachable (boxProd_adj.mpr (Or.inl ⟨hi, rfl⟩))
    have h2 : G.Reachable (i, 0) (i, b) := by
      by_cases hb : (0 : Fin 2) = b
      · rw [← hb]
      · exact Adj.reachable (boxProd_adj.mpr (Or.inr ⟨hb, rfl⟩))
    exact h1.trans h2
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨(i₀, 0)⟩ }

private lemma only_if_connectedLocalIndepTwo.{u} {ℋ : FinGraphFamily} {c : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G →
        {v : V | 2 ≤ (G.induce (G.neighborSet v)).indepNum}.ncard ≤ c) :
    ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (connectedLocalIndepTwoForbiddenFamily n) := by
  refine ⟨c + 3, by omega, ?_⟩
  rw [connectedLocalIndepTwoForbiddenFamily_def]
  repeat rw [familyLe_insert_right]
  rw [familyLe_singleton_right]
  let j_alt : Fin (c + 3) → Fin (c + 3) :=
    fun i ↦ if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne_alt : ∀ i : Fin (c + 3), i ≠ j_alt i := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp only [j_alt] at hv
    split_ifs at hv with hi0
    · rw [hi0] at hv; simp at hv
    · exact hi0 hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine exists_mem_indContained_of_localIndep_witnesses hc
      (connected_pendantCliqueGraph (by omega)) (by omega : c < c + 3) Sum.inl Sum.inl_injective
      fun i ↦ ?_
    have hij := hne_alt i
    exact ⟨Sum.inl (j_alt i), Sum.inr i, by simp [hij], by simp, by simp, by simp [hij.symm]⟩
  · refine exists_mem_indContained_of_localIndep_witnesses hc
      (connected_pathGraph.mpr (by omega)) (Nat.lt_succ_self c)
      (fun i : Fin (c + 1) ↦ (⟨i.val + 1, by omega⟩ : Fin (c + 3)))
      (fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)) fun i ↦ ?_
    refine ⟨⟨i.val, by omega⟩, ⟨i.val + 2, by omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [pathGraph_adj]; simp
    · rw [pathGraph_adj]; simp
    · intro h; have := congrArg Fin.val h; simp at this
    · rw [pathGraph_adj]; simp; omega
  · exact exists_mem_indContained_of_localIndep_witnesses hc
      (connected_pendantStarGraph (c + 3)) (by omega) (fun i ↦ Sum.inr (Sum.inl i))
      (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
      fun i ↦ ⟨Sum.inl (), Sum.inr (Sum.inr i), by simp, by simp, by simp, by simp⟩
  · exact exists_mem_indContained_of_localIndep_witnesses hc
      (connected_completeBipartite_two (by omega)) (by omega) Sum.inr Sum.inr_injective
      fun i ↦ ⟨Sum.inl 0, Sum.inl 1, by simp, by simp, by simp, by simp⟩
  · exact exists_mem_indContained_of_localIndep_witnesses hc
      (connected_join_bot_two_top (by omega)) (by omega) Sum.inr Sum.inr_injective
      fun i ↦ ⟨Sum.inl 0, Sum.inl 1, join_adj_inr_inl i 0, join_adj_inr_inl i 1,
        by simp, by simp [join_adj_inl]⟩
  · refine exists_mem_indContained_of_localIndep_witnesses hc
      (connected_join_one_disjointPaths (c + 3)) (by omega) (fun i ↦ Sum.inr (i, 1))
      (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1) fun i ↦ ?_
    refine ⟨Sum.inr (i, 0), Sum.inr (i, 2), ?_, ?_, by simp, ?_⟩
    · rw [join_adj_inr, boxProd_adj]; exact Or.inr ⟨by rw [pathGraph_adj]; simp, rfl⟩
    · rw [join_adj_inr, boxProd_adj]; exact Or.inr ⟨by rw [pathGraph_adj]; simp, rfl⟩
    · rw [join_adj_inr, boxProd_adj, pathGraph_adj]; simp
  · refine exists_mem_indContained_of_localIndep_witnesses hc
      (connected_prismClique (by omega)) (by omega) (fun i ↦ (i, 0))
      (fun _ _ h ↦ (Prod.mk.inj h).1) fun i ↦ ?_
    have hij := hne_alt i
    exact ⟨(j_alt i, 0), (i, 1), boxProd_adj.mpr (Or.inl ⟨hij, rfl⟩),
      boxProd_adj.mpr (Or.inr ⟨by simp, rfl⟩), by simp,
      by rw [boxProd_adj]; simp [hij.symm]⟩

/-! ### 2. Induced-Subgraph Builders for Forbidden Configurations -/

private lemma sumTwoFin_injective {V : Type*} {n : ℕ} {u₀ u₁ : V} {k : Fin n → V}
    (hu_ne : u₀ ≠ u₁) (hk_inj : Function.Injective k)
    (hu₀_ne : ∀ i, u₀ ≠ k i) (hu₁_ne : ∀ i, u₁ ≠ k i) :
    Function.Injective (Sum.elim (fun a : Fin 2 ↦ if a = 0 then u₀ else u₁) k) := by
  intro x y h
  rcases x with a | i <;> rcases y with b | j
  · fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa using h) hu_ne
    · exact absurd (by simpa using h.symm) hu_ne
    · rfl
  · fin_cases a
    · exact absurd (by simpa using h) (hu₀_ne j)
    · exact absurd (by simpa using h) (hu₁_ne j)
  · fin_cases b
    · exact absurd (by simpa using h.symm) (hu₀_ne i)
    · exact absurd (by simpa using h.symm) (hu₁_ne i)
  · exact congrArg Sum.inr (hk_inj h)

private lemma isIndContained_join_bot_two_top {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {u₀ u₁ : V} {k : Fin n → V} (hu_ne : u₀ ≠ u₁) (hu_nadj : ¬ G.Adj u₀ u₁)
    (hk_inj : Function.Injective k) (hu₀_ne : ∀ i, u₀ ≠ k i) (hu₁_ne : ∀ i, u₁ ≠ k i)
    (hu₀_adj : ∀ i, G.Adj u₀ (k i)) (hu₁_adj : ∀ i, G.Adj u₁ (k i))
    (hk_clq : ∀ i j, i ≠ j → G.Adj (k i) (k j)) :
    ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))) ⊴ G := by
  let φ : Fin 2 ⊕ Fin n → V := Sum.elim (fun a ↦ if a = 0 then u₀ else u₁) k
  refine ⟨{ toFun := φ, inj' := sumTwoFin_injective hu_ne hk_inj hu₀_ne hu₁_ne,
            map_rel_iff' := ?_ }⟩
  intro x y
  change G.Adj (φ x) (φ y) ↔ _
  rcases x with a | i <;> rcases y with b | j
  · fin_cases a <;> fin_cases b <;> simp [φ, join_adj_inl, hu_nadj, adj_comm]
  · fin_cases a <;> simp [φ, hu₀_adj j, hu₁_adj j]
  · fin_cases b <;> simp [φ, adj_comm, hu₀_adj i, hu₁_adj i]
  · simp only [φ, Sum.elim_inr, join_adj_inr, top_adj]
    exact ⟨fun hadj heq ↦ G.ne_of_adj hadj (congrArg k heq), hk_clq i j⟩

private lemma isIndContained_completeBipartite_two {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {u₀ u₁ : V} {k : Fin n → V} (hu_ne : u₀ ≠ u₁) (hu_nadj : ¬ G.Adj u₀ u₁)
    (hk_inj : Function.Injective k) (hu₀_ne : ∀ i, u₀ ≠ k i) (hu₁_ne : ∀ i, u₁ ≠ k i)
    (hu₀_adj : ∀ i, G.Adj u₀ (k i)) (hu₁_adj : ∀ i, G.Adj u₁ (k i))
    (hk_ind : ∀ i j, i ≠ j → ¬ G.Adj (k i) (k j)) :
    completeBipartiteGraph (Fin 2) (Fin n) ⊴ G := by
  let φ : Fin 2 ⊕ Fin n → V := Sum.elim (fun a ↦ if a = 0 then u₀ else u₁) k
  refine ⟨{ toFun := φ, inj' := sumTwoFin_injective hu_ne hk_inj hu₀_ne hu₁_ne,
            map_rel_iff' := ?_ }⟩
  intro x y
  change G.Adj (φ x) (φ y) ↔ _
  rcases x with a | i <;> rcases y with b | j
  · fin_cases a <;> fin_cases b <;> simp [φ, hu_nadj, adj_comm]
  · fin_cases a <;> simp [φ, hu₀_adj j, hu₁_adj j]
  · fin_cases b <;> simp [φ, adj_comm, hu₀_adj i, hu₁_adj i]
  · simp only [φ, Sum.elim_inr, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
      Bool.false_eq_true, false_and, and_false, or_self, iff_false]
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · exact hk_ind i j hij

private lemma isIndContained_pendantCliqueGraph {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {x y : Fin n → V} (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hxy_ne : ∀ i j, x i ≠ y j) (hx_clq : ∀ i j, i ≠ j → G.Adj (x i) (x j))
    (hy_ind : ∀ i j, i ≠ j → ¬ G.Adj (y i) (y j))
    (hxy_adj : ∀ i j, G.Adj (x i) (y j) ↔ i = j) :
    pendantCliqueGraph n ⊴ G := by
  let φ : Fin n ⊕ Fin n → V := Sum.elim x y
  have hφ_inj : Function.Injective φ := fun a b h ↦ by
    rcases a with i | i <;> rcases b with j | j
    · exact congrArg Sum.inl (hx_inj h)
    · exact absurd h (hxy_ne i j)
    · exact absurd h.symm (hxy_ne j i)
    · exact congrArg Sum.inr (hy_inj h)
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  intro a b
  change G.Adj (φ a) (φ b) ↔ _
  rcases a with i | i <;> rcases b with j | j
  · simp only [φ, Sum.elim_inl, pendantCliqueGraph_adj_inl_inl]
    exact ⟨fun hadj heq ↦ G.ne_of_adj hadj (congrArg x heq), hx_clq i j⟩
  · simp [φ, hxy_adj i j]
  · simp [φ, adj_comm, hxy_adj j i, eq_comm]
  · simp only [φ, Sum.elim_inr, pendantCliqueGraph_adj_inr_inr, iff_false]
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · exact hy_ind i j hij

private lemma isIndContained_prismClique {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {x y : Fin n → V} (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hxy_ne : ∀ i j, x i ≠ y j) (hx_clq : ∀ i j, i ≠ j → G.Adj (x i) (x j))
    (hy_clq : ∀ i j, i ≠ j → G.Adj (y i) (y j))
    (hxy_adj : ∀ i j, G.Adj (x i) (y j) ↔ i = j) :
    ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))) ⊴ G := by
  let φ : Fin n × Fin 2 → V := fun p ↦ if p.2 = 0 then x p.1 else y p.1
  have hφ_inj : Function.Injective φ := fun ⟨i, a⟩ ⟨j, b⟩ h ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [φ] at h
    · exact Prod.ext (hx_inj h) rfl
    · exact absurd (by simpa using h) (hxy_ne i j)
    · exact absurd (by simpa using h.symm) (hxy_ne j i)
    · exact Prod.ext (hy_inj (by simpa using h)) rfl
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  rintro ⟨i, a⟩ ⟨j, b⟩
  change G.Adj (φ (i, a)) (φ (j, b)) ↔ _
  fin_cases a <;> fin_cases b
  · simp only [φ, Fin.zero_eta, ↓reduceIte, boxProd_adj, top_adj, ne_eq, not_true_eq_false,
      false_and, or_false, and_true]
    exact ⟨fun hadj heq ↦ G.ne_of_adj hadj (congrArg x heq), hx_clq i j⟩
  · simp [φ, boxProd_adj, hxy_adj i j]
  · simp [φ, boxProd_adj, adj_comm, hxy_adj j i, eq_comm]
  · simp only [φ, Fin.mk_one, one_ne_zero, ↓reduceIte, boxProd_adj, top_adj, ne_eq,
      not_true_eq_false, false_and, or_false, and_true]
    exact ⟨fun hadj heq ↦ G.ne_of_adj hadj (congrArg y heq), hy_clq i j⟩

private lemma isIndContained_pendantStarGraph {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {s : V} {x y : Fin n → V} (hsx : ∀ i, G.Adj s (x i))
    (hsy_ne : ∀ i, s ≠ y i) (hsy_nadj : ∀ i, ¬ G.Adj s (y i))
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hxy_ne : ∀ i j, x i ≠ y j) (hx_ind : ∀ i j, i ≠ j → ¬ G.Adj (x i) (x j))
    (hy_ind : ∀ i j, i ≠ j → ¬ G.Adj (y i) (y j))
    (hxy_adj : ∀ i j, G.Adj (x i) (y j) ↔ i = j) :
    pendantStarGraph n ⊴ G := by
  let φ : Unit ⊕ Fin n ⊕ Fin n → V := Sum.elim (fun _ ↦ s) (Sum.elim x y)
  have hφ_inj : Function.Injective φ := fun a b h ↦ by
    rcases a with ⟨⟩ | (i | i) <;> rcases b with ⟨⟩ | (j | j)
    · rfl
    · exact absurd h (G.ne_of_adj (hsx j))
    · exact absurd h (hsy_ne j)
    · exact absurd h.symm (G.ne_of_adj (hsx i))
    · exact congrArg (Sum.inr ∘ Sum.inl) (hx_inj h)
    · exact absurd h (hxy_ne i j)
    · exact absurd h.symm (hsy_ne i)
    · exact absurd h.symm (hxy_ne j i)
    · exact congrArg (Sum.inr ∘ Sum.inr) (hy_inj h)
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  intro a b
  change G.Adj (φ a) (φ b) ↔ _
  rcases a with ⟨⟩ | (i | i) <;> rcases b with ⟨⟩ | (j | j)
  · simp [φ]
  · simp [φ, hsx j]
  · simp [φ, hsy_nadj j]
  · simp [φ, adj_comm, hsx i]
  · simp only [φ, Sum.elim_inr, Sum.elim_inl, pendantStarGraph_adj_inr_inl_inr_inl, iff_false]
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · exact hx_ind i j hij
  · simp [φ, hxy_adj i j]
  · simp [φ, adj_comm, hsy_nadj i]
  · simp [φ, adj_comm, hxy_adj j i, eq_comm]
  · simp only [φ, Sum.elim_inr, pendantStarGraph_adj_inr_inr_inr_inr, iff_false]
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · exact hy_ind i j hij

private lemma isIndContained_join_one_disjointPaths {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {s : V} {x y z : Fin n → V} (hx_inj : Function.Injective x)
    (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
    (hxyz_ne : ∀ i j, x i ≠ y j ∧ x i ≠ z j ∧ y i ≠ z j)
    (hs_adj : ∀ i, G.Adj s (x i) ∧ G.Adj s (y i) ∧ G.Adj s (z i))
    (hP₃ : ∀ i, G.Adj (x i) (y i) ∧ G.Adj (x i) (z i) ∧ ¬ G.Adj (y i) (z i))
    (hcross : ∀ i j, i ≠ j →
      ¬ G.Adj (x i) (x j) ∧ ¬ G.Adj (y i) (y j) ∧ ¬ G.Adj (z i) (z j) ∧
        ¬ G.Adj (x i) (y j) ∧ ¬ G.Adj (x i) (z j) ∧ ¬ G.Adj (y i) (z j)) :
    ((⊤ : SimpleGraph (Fin 1)).join ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3)) ⊴ G := by
  let ψ : Fin n × Fin 3 → V := fun p ↦
    if p.2 = 0 then y p.1 else if p.2 = 1 then x p.1 else z p.1
  let φ : Fin 1 ⊕ (Fin n × Fin 3) → V := Sum.elim (fun _ ↦ s) ψ
  have hψ_s : ∀ p, G.Adj s (ψ p) := fun ⟨i, t⟩ ↦ by
    fin_cases t <;> simp [ψ, (hs_adj i).1, (hs_adj i).2.1, (hs_adj i).2.2]
  have hψ_inj : Function.Injective ψ := fun ⟨i, a⟩ ⟨j, b⟩ h ↦ by
    fin_cases a <;> fin_cases b
    · exact Prod.ext (hy_inj (by simpa [ψ] using h)) rfl
    · exact absurd (by simpa [ψ] using h.symm) (hxyz_ne j i).1
    · exact absurd (by simpa [ψ] using h) (hxyz_ne i j).2.2
    · exact absurd (by simpa [ψ] using h) (hxyz_ne i j).1
    · exact Prod.ext (hx_inj (by simpa [ψ] using h)) rfl
    · exact absurd (by simpa [ψ] using h) (hxyz_ne i j).2.1
    · exact absurd (by simpa [ψ] using h.symm) (hxyz_ne j i).2.2
    · exact absurd (by simpa [ψ] using h.symm) (hxyz_ne j i).2.1
    · exact Prod.ext (hz_inj (by simpa [ψ] using h)) rfl
  have hφ_inj : Function.Injective φ := fun a b h ↦ by
    rcases a with u | p <;> rcases b with v | q
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact absurd h (G.ne_of_adj (hψ_s q))
    · exact absurd h.symm (G.ne_of_adj (hψ_s p))
    · exact congrArg Sum.inr (hψ_inj h)
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  intro a b
  change G.Adj (φ a) (φ b) ↔ _
  rcases a with u | ⟨i, t₁⟩ <;> rcases b with v | ⟨j, t₂⟩
  · rw [Subsingleton.elim u v]; simp [φ]
  · simp [φ, hψ_s (j, t₂)]
  · simp [φ, adj_comm, hψ_s (i, t₁)]
  · simp only [φ, Sum.elim_inr, join_adj_inr, boxProd_adj, bot_adj, false_and, false_or]
    by_cases hij : i = j
    · subst hij
      simp only [and_true]
      fin_cases t₁ <;> fin_cases t₂ <;>
        simp [ψ, pathGraph_adj, adj_comm, (hP₃ i).1, (hP₃ i).2.1, (hP₃ i).2.2]
    · simp only [hij, and_false, iff_false]
      have hc := hcross i j hij
      have hc' := hcross j i (Ne.symm hij)
      fin_cases t₁ <;> fin_cases t₂ <;>
        simp [ψ, adj_comm, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
          hc'.2.2.2.1, hc'.2.2.2.2.1, hc'.2.2.2.2.2]

/-! ### 3. Sufficiency ("If") Subcases for `2 ≤ n` -/

private lemma le_ramseyBound_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    n ≤ (n - 1) * (cliqueRamsey n n - 1) + 1 := by
  have hR : n ≤ cliqueRamsey n n :=
    (cliqueRamsey_two_left (by omega)).symm.trans_le (cliqueRamsey_mono hn (le_refl n))
  have hmul : 1 * (n - 1) ≤ (n - 1) * (cliqueRamsey n n - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma case1_clique {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (hfree : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily n) G)
    (embK : (⊤ : SimpleGraph (Fin ((n - 1) * (cliqueRamsey n n - 1) + 1))) ↪g G)
    (hS : ∀ i, 2 ≤ (G.induce (G.neighborSet (embK i))).indepNum) : False := by
  classical
  have hnM : n ≤ (n - 1) * (cliqueRamsey n n - 1) + 1 := le_ramseyBound_of_two_le hn
  let X : Finset V := Finset.univ.map embK.toEmbedding
  have hX_card : X.card = (n - 1) * (cliqueRamsey n n - 1) + 1 := by simp [X]
  have hX_clq : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → G.Adj x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hx₂
    exact embK.map_rel_iff.mpr fun h ↦ hne (congrArg embK h)
  have hfree_E₂K : G.IsInducedSubgraphFree
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))) :=
    hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def])
  by_cases hall : ∀ x ∈ X, ∃ y : V, y ∉ X ∧ G.Adj x y ∧ ∃ x' ∈ X, ¬ G.Adj y x'
  · choose fy hfy using fun x : X ↦ hall x.1 x.2
    let Y : Finset V := X.attach.image fy
    have hY_prop : ∀ y ∈ Y, y ∉ X ∧ ∃ x' ∈ X, ¬ G.Adj y x' := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(hfy x).1, (hfy x).2.2⟩
    by_cases hbig : ∃ y ∈ Y, n ≤ (X.filter fun x ↦ G.Adj x y).card
    · obtain ⟨y, hy, hcardK⟩ := hbig
      obtain ⟨hyX, x', hx'X, hnyx'⟩ := hY_prop y hy
      let Ky := X.filter fun x ↦ G.Adj x y
      let embN : Fin n ↪ V :=
        (Fin.castLEEmb (by simpa using hcardK)).trans
          ((Fintype.equivFin Ky).symm.toEmbedding.trans (Function.Embedding.subtype _))
      have hembN : ∀ i, embN i ∈ X ∧ G.Adj (embN i) y := fun i ↦
        Finset.mem_filter.mp ((Fintype.equivFin Ky).symm (Fin.castLEEmb _ i)).2
      exact hfree_E₂K (isIndContained_join_bot_two_top
        (fun h ↦ hyX (by rw [h]; exact hx'X)) hnyx' embN.injective
        (fun i h ↦ hyX (by rw [h]; exact (hembN i).1))
        (fun i h ↦ hnyx' (by rw [h]; exact (hembN i).2.symm))
        (fun i ↦ (hembN i).2.symm)
        (fun i ↦ hX_clq x' hx'X (embN i) (hembN i).1
          fun h ↦ hnyx' (by rw [h]; exact (hembN i).2.symm))
        (fun i j hij ↦ hX_clq _ (hembN i).1 _ (hembN j).1 (embN.injective.ne hij)))
    · push Not at hbig
      have hdisj : Disjoint X Y := Finset.disjoint_left.mpr fun z hzX hzY ↦ (hY_prop z hzY).1 hzX
      obtain ⟨xm, ym, hxm, _, hxm_inj, hym_inj, hxym_ne, hxym_adj⟩ :=
        exists_inducedMatching_between_disjoint_finsets hdisj
          (fun x hx ↦ ⟨fy ⟨x, hx⟩, Finset.mem_image_of_mem fy (Finset.mem_attach X ⟨x, hx⟩),
            (hfy ⟨x, hx⟩).2.1⟩)
          (fun y hy ↦ Nat.le_sub_one_of_lt (hbig y hy))
          (by rw [hX_card])
      rcases exists_clique_or_indep_of_cliqueRamsey G n n ⟨ym, hym_inj⟩ with ⟨f, hf⟩ | ⟨g, hg⟩
      · exact (hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
          (isIndContained_prismClique (x := fun i ↦ xm (f i)) (y := fun i ↦ ym (f i))
            (hxm_inj.comp f.injective) (hym_inj.comp f.injective)
            (fun i j ↦ hxym_ne (f i) (f j))
            (fun i j hij ↦ hX_clq _ (hxm (f i)) _ (hxm (f j))
              ((hxm_inj.comp f.injective).ne hij))
            hf fun i j ↦ by rw [hxym_adj, f.injective.eq_iff])
      · exact (hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
          (isIndContained_pendantCliqueGraph (x := fun i ↦ xm (g i)) (y := fun i ↦ ym (g i))
            (hxm_inj.comp g.injective) (hym_inj.comp g.injective)
            (fun i j ↦ hxym_ne (g i) (g j))
            (fun i j hij ↦ hX_clq _ (hxm (g i)) _ (hxm (g j))
              ((hxm_inj.comp g.injective).ne hij))
            hg fun i j ↦ by rw [hxym_adj, g.injective.eq_iff])
  · push Not at hall
    obtain ⟨x, hxX, hcomp⟩ := hall
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_map.mp hxX
    obtain ⟨u, w, hxu, hxw, huw_ne, huw_nadj⟩ := two_le_indepNum_neighborSet_iff.mp (hS i₀)
    have huX : u ∉ X := fun hu ↦ by
      by_cases hw : w ∈ X
      · exact huw_nadj (hX_clq u hu w hw huw_ne)
      · exact huw_nadj (hcomp w hw hxw u hu).symm
    have hwX : w ∉ X := fun hw ↦ huw_nadj (hcomp u huX hxu w hw)
    let k : Fin n → V := fun i ↦ embK (Fin.castLE hnM i)
    have hk_mem : ∀ i, k i ∈ X := fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ _)
    have hk_inj : Function.Injective k := embK.injective.comp (Fin.castLE_injective hnM)
    exact hfree_E₂K (isIndContained_join_bot_two_top huw_ne huw_nadj hk_inj
      (fun i h ↦ huX (by rw [h]; exact hk_mem i))
      (fun i h ↦ hwX (by rw [h]; exact hk_mem i))
      (fun i ↦ hcomp u huX hxu (k i) (hk_mem i))
      (fun i ↦ hcomp w hwX hxw (k i) (hk_mem i))
      (fun i j hij ↦ hX_clq _ (hk_mem i) _ (hk_mem j) (hk_inj.ne hij)))

private lemma subcase2_1_star_nonadj {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hfree : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily n) G)
    {s : V} {X₁ : Finset V} (hcard : (n - 1) * (cliqueRamsey n n - 1) + 1 ≤ X₁.card)
    (hs_adj : ∀ x ∈ X₁, G.Adj s x) (hX₁_ind : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₁, ¬ G.Adj x₁ x₂)
    (hwit : ∀ x ∈ X₁, ∃ y : V, y ≠ s ∧ G.Adj x y ∧ ¬ G.Adj s y) : False := by
  classical
  have hsX₁ : s ∉ X₁ := fun hs ↦ G.loopless.irrefl s (hs_adj s hs)
  choose fy hfy using fun x : X₁ ↦ hwit x.1 x.2
  let Y : Finset V := X₁.attach.image fy
  have hY_prop : ∀ y ∈ Y, y ∉ X₁ ∧ y ≠ s ∧ ¬ G.Adj s y := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨fun hyX₁ ↦ hX₁_ind x.1 x.2 (fy x) hyX₁ (hfy x).2.1, (hfy x).1, (hfy x).2.2⟩
  by_cases hbig : ∃ y ∈ Y, n ≤ (X₁.filter fun x ↦ G.Adj x y).card
  · obtain ⟨y, hy, hcardK⟩ := hbig
    obtain ⟨hyX₁, hys, hnsy⟩ := hY_prop y hy
    let Ky := X₁.filter fun x ↦ G.Adj x y
    let embN : Fin n ↪ V :=
      (Fin.castLEEmb (by simpa using hcardK)).trans
        ((Fintype.equivFin Ky).symm.toEmbedding.trans (Function.Embedding.subtype _))
    have hembN : ∀ i, embN i ∈ X₁ ∧ G.Adj (embN i) y := fun i ↦
      Finset.mem_filter.mp ((Fintype.equivFin Ky).symm (Fin.castLEEmb _ i)).2
    exact (hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
      (isIndContained_completeBipartite_two hys.symm hnsy embN.injective
        (fun i h ↦ hsX₁ (by rw [h]; exact (hembN i).1))
        (fun i h ↦ hyX₁ (by rw [h]; exact (hembN i).1))
        (fun i ↦ hs_adj _ (hembN i).1) (fun i ↦ (hembN i).2.symm)
        (fun i j _ ↦ hX₁_ind _ (hembN i).1 _ (hembN j).1))
  · push Not at hbig
    have hdisj : Disjoint X₁ Y := Finset.disjoint_left.mpr fun z hzX₁ hzY ↦ (hY_prop z hzY).1 hzX₁
    obtain ⟨xm, ym, hxm, hym, hxm_inj, hym_inj, hxym_ne, hxym_adj⟩ :=
      exists_inducedMatching_between_disjoint_finsets hdisj
        (fun x hx ↦ ⟨fy ⟨x, hx⟩, Finset.mem_image_of_mem fy (Finset.mem_attach X₁ ⟨x, hx⟩),
          (hfy ⟨x, hx⟩).2.1⟩)
        (fun y hy ↦ Nat.le_sub_one_of_lt (hbig y hy)) hcard
    rcases exists_clique_or_indep_of_cliqueRamsey G n n ⟨ym, hym_inj⟩ with ⟨f, hf⟩ | ⟨g, hg⟩
    · exact (hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
        (isIndContained_pendantCliqueGraph (x := fun i ↦ ym (f i)) (y := fun i ↦ xm (f i))
          (hym_inj.comp f.injective) (hxm_inj.comp f.injective)
          (fun i j ↦ (hxym_ne (f j) (f i)).symm) hf
          (fun i j _ ↦ hX₁_ind _ (hxm (f i)) _ (hxm (f j))) fun i j ↦
          ⟨fun h ↦ ((hxym_adj (f j) (f i)).mp h.symm |> f.injective).symm,
           fun h ↦ h ▸ ((hxym_adj (f i) (f i)).mpr rfl).symm⟩)
    · exact (hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
        (isIndContained_pendantStarGraph (x := fun i ↦ xm (g i)) (y := fun i ↦ ym (g i))
          (fun i ↦ hs_adj _ (hxm (g i)))
          (fun i ↦ (hY_prop _ (hym (g i))).2.1.symm)
          (fun i ↦ (hY_prop _ (hym (g i))).2.2)
          (hxm_inj.comp g.injective) (hym_inj.comp g.injective)
          (fun i j ↦ hxym_ne (g i) (g j))
          (fun i j _ ↦ hX₁_ind _ (hxm (g i)) _ (hxm (g j)))
          hg fun i j ↦ by rw [hxym_adj, g.injective.eq_iff])

private lemma subcase2_2_clique_branch {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (hfree : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily n) G)
    {x w : Fin (n + 2) → V} (hx_inj : Function.Injective x) (hw_inj : Function.Injective w)
    (hxw_ne : ∀ a b, x a ≠ w b) (hxw_diag : ∀ a, G.Adj (x a) (w a))
    (hx_ind : ∀ a b, a ≠ b → ¬ G.Adj (x a) (x b))
    (hw_clq : ∀ a b, a < b → G.Adj (w a) (w b))
    {bxw bwx : Bool}
    (hxw : ∀ a b, a < b → (G.Adj (x a) (w b) ↔ bxw = true))
    (hwx : ∀ a b, a < b → (G.Adj (w a) (x b) ↔ bwx = true)) : False := by
  have hw_clq_ne : ∀ a b, a ≠ b → G.Adj (w a) (w b) := fun a b hab ↦ by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hw_clq a b hlt
    · exact (hw_clq b a hgt).symm
  have hfree_E₂K : G.IsInducedSubgraphFree
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))) :=
    hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def])
  let c0 : Fin n → Fin (n + 2) := Fin.castLE (by omega)
  have hc0_inj : Function.Injective c0 := Fin.castLE_injective _
  cases hbxw : bxw
  · cases hbwx : bwx
    · refine (hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
        (isIndContained_pendantCliqueGraph (x := fun i ↦ w (c0 i)) (y := fun i ↦ x (c0 i))
          (hw_inj.comp hc0_inj) (hx_inj.comp hc0_inj)
          (fun i j ↦ (hxw_ne _ _).symm)
          (fun i j hij ↦ hw_clq_ne _ _ (hc0_inj.ne hij))
          (fun i j hij ↦ hx_ind _ _ (hc0_inj.ne hij)) fun i j ↦ ?_)
      by_cases hij : i = j
      · subst hij; exact ⟨fun _ ↦ rfl, fun _ ↦ (hxw_diag (c0 i)).symm⟩
      · refine ⟨fun hadj ↦ False.elim ?_, fun h ↦ absurd h hij⟩
        rcases lt_or_gt_of_ne (hc0_inj.ne hij) with hlt | hgt
        · exact Bool.noConfusion (((hwx _ _ hlt).mp hadj).symm.trans hbwx)
        · exact Bool.noConfusion (((hxw _ _ hgt).mp hadj.symm).symm.trans hbxw)
    · let a₀ : Fin (n + 2) := ⟨n, by omega⟩
      let a₁ : Fin (n + 2) := ⟨n + 1, by omega⟩
      have ha₀₁ : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; simp [a₀, a₁] at this
      exact hfree_E₂K (isIndContained_join_bot_two_top (u₀ := x a₀) (u₁ := x a₁)
        (k := fun i ↦ w (c0 i)) (hx_inj.ne ha₀₁) (hx_ind a₀ a₁ ha₀₁) (hw_inj.comp hc0_inj)
        (fun i ↦ hxw_ne _ _) (fun i ↦ hxw_ne _ _)
        (fun i ↦ ((hwx (c0 i) a₀ (by simp [Fin.lt_def, c0, a₀])).mpr hbwx).symm)
        (fun i ↦ ((hwx (c0 i) a₁ (by simp [Fin.lt_def, c0, a₁])).mpr hbwx).symm)
        (fun i j hij ↦ hw_clq_ne _ _ (hc0_inj.ne hij)))
  · let a₀ : Fin (n + 2) := ⟨0, by omega⟩
    let a₁ : Fin (n + 2) := ⟨1, by omega⟩
    have ha₀₁ : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; simp [a₀, a₁] at this
    let c2 : Fin n → Fin (n + 2) := fun i ↦ ⟨i.val + 2, by omega⟩
    have hc2_inj : Function.Injective c2 :=
      fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; simp [c2] at this; omega)
    exact hfree_E₂K (isIndContained_join_bot_two_top (u₀ := x a₀) (u₁ := x a₁)
      (k := w ∘ c2) (hx_inj.ne ha₀₁) (hx_ind a₀ a₁ ha₀₁) (hw_inj.comp hc2_inj)
      (fun i ↦ hxw_ne _ _) (fun i ↦ hxw_ne _ _)
      (fun i ↦ (hxw a₀ (c2 i) (by simp [Fin.lt_def, a₀, c2])).mpr hbxw)
      (fun i ↦ (hxw a₁ (c2 i) (by simp [Fin.lt_def, a₁, c2])).mpr hbxw)
      (fun i j hij ↦ hw_clq_ne _ _ (hc2_inj.ne hij)))

private lemma subcase2_2_biclique_branch {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hfree : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily n) G)
    {p q : Fin (n + 2) → V} (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hpq_ne : ∀ a b, p a ≠ q b)
    (hp_ind : ∀ a b, a ≠ b → ¬ G.Adj (p a) (p b))
    (hq_ind : ∀ a b, a ≠ b → ¬ G.Adj (q a) (q b))
    (hpq_upper : ∀ a b, a < b → G.Adj (p a) (q b)) : False := by
  let a₀ : Fin (n + 2) := ⟨0, by omega⟩
  let a₁ : Fin (n + 2) := ⟨1, by omega⟩
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; simp [a₀, a₁] at this
  let c2 : Fin n → Fin (n + 2) := fun i ↦ ⟨i.val + 2, by omega⟩
  have hc2_inj : Function.Injective c2 :=
    fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; simp [c2] at this; omega)
  exact (hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
    (isIndContained_completeBipartite_two (u₀ := p a₀) (u₁ := p a₁) (k := q ∘ c2)
      (hp_inj.ne ha₀₁) (hp_ind a₀ a₁ ha₀₁) (hq_inj.comp hc2_inj)
      (fun i ↦ hpq_ne _ _) (fun i ↦ hpq_ne _ _)
      (fun i ↦ hpq_upper a₀ (c2 i) (by simp [Fin.lt_def, a₀, c2]))
      (fun i ↦ hpq_upper a₁ (c2 i) (by simp [Fin.lt_def, a₁, c2]))
      (fun i j hij ↦ hq_ind _ _ (hc2_inj.ne hij)))

private lemma greedy_distinct_diamonds {V : Type*} [DecidableEq V] {X₂ : Finset V}
    {y z : V → V} {M k : ℕ} (hcard : (2 * M + 1) * k ≤ X₂.card)
    (hmult : ∀ v : V, (X₂.filter fun x ↦ y x = v ∨ z x = v).card < M) :
    ∃ idx : Fin k → V,
      (∀ i, idx i ∈ X₂) ∧ Function.Injective idx ∧
        ∀ i j : Fin k, i ≠ j →
          y (idx i) ≠ y (idx j) ∧ z (idx i) ≠ z (idx j) ∧ y (idx i) ≠ z (idx j) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨idx, hmem, hinj, hdisj⟩ := ih (le_trans (Nat.mul_le_mul_left _ (Nat.le_succ k)) hcard)
    let uF : Finset (Fin k) := Finset.univ
    let usedX : Finset V := uF.image idx
    let usedYZ : Finset V := uF.image (fun i ↦ y (idx i)) ∪ uF.image (fun i ↦ z (idx i))
    let bad : Finset V :=
      usedX ∪ usedYZ.biUnion fun v ↦ X₂.filter fun x ↦ y x = v ∨ z x = v
    have husedX : usedX.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_fin k)
    have husedYZ : usedYZ.card ≤ 2 * k := by
      have hyc : (uF.image fun i ↦ y (idx i)).card ≤ k :=
        Finset.card_image_le.trans_eq (Finset.card_fin k)
      have hzc : (uF.image fun i ↦ z (idx i)).card ≤ k :=
        Finset.card_image_le.trans_eq (Finset.card_fin k)
      exact (Finset.card_union_le _ _).trans (by omega)
    have hbad : bad.card < X₂.card := by
      have hbi : (usedYZ.biUnion fun v ↦ X₂.filter fun x ↦ y x = v ∨ z x = v).card ≤
          usedYZ.card * M := by
        calc
          (usedYZ.biUnion fun v ↦ X₂.filter fun x ↦ y x = v ∨ z x = v).card ≤
              ∑ v ∈ usedYZ, (X₂.filter fun x ↦ y x = v ∨ z x = v).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ usedYZ, M := Finset.sum_le_sum fun v _ ↦ le_of_lt (hmult v)
          _ = usedYZ.card * M := by simp
      have h1 : bad.card ≤ usedX.card + usedYZ.card * M :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi _)
      have h2 : usedX.card + usedYZ.card * M ≤ k + (2 * k) * M :=
        Nat.add_le_add husedX (Nat.mul_le_mul_right M husedYZ)
      have h3 : k + (2 * k) * M < (2 * M + 1) * (k + 1) := by ring_nf; omega
      exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le h3 hcard)
    have hne_sdiff : (X₂ \ bad).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact absurd (Finset.card_le_card hempty) (not_le_of_gt hbad)
    obtain ⟨w, hw⟩ := hne_sdiff
    obtain ⟨hwX₂, hw_nbad⟩ := Finset.mem_sdiff.mp hw
    have hw_not_idx : ∀ i : Fin k, w ≠ idx i := fun i heq ↦
      hw_nbad (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩))
    have hw_not_yz : ∀ i : Fin k,
        y w ≠ y (idx i) ∧ z w ≠ y (idx i) ∧ y w ≠ z (idx i) ∧ z w ≠ z (idx i) := by
      intro i
      have hny : ¬ (y w = y (idx i) ∨ z w = y (idx i)) := fun hor ↦
        hw_nbad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨y (idx i), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
           Finset.mem_filter.mpr ⟨hwX₂, hor⟩⟩))
      have hnz : ¬ (y w = z (idx i) ∨ z w = z (idx i)) := fun hor ↦
        hw_nbad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z (idx i), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
           Finset.mem_filter.mpr ⟨hwX₂, hor⟩⟩))
      exact ⟨(not_or.mp hny).1, (not_or.mp hny).2, (not_or.mp hnz).1, (not_or.mp hnz).2⟩
    refine ⟨Fin.cons w idx, Fin.cases hwX₂ hmem, ?_, ?_⟩
    · intro a b
      refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
      · intro _; rfl
      · intro h; exact absurd (by simpa using h) (hw_not_idx j)
      · intro h; exact absurd (by simpa using h.symm) (hw_not_idx i)
      · intro h; exact congrArg Fin.succ (hinj (by simpa using h))
    · intro a b
      refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
      · intro hab; exact absurd rfl hab
      · intro _; exact ⟨(hw_not_yz j).1, (hw_not_yz j).2.2.2, (hw_not_yz j).2.2.1⟩
      · intro _; exact ⟨(hw_not_yz i).1.symm, (hw_not_yz i).2.2.2.symm, (hw_not_yz i).2.1.symm⟩
      · intro hab; exact hdisj i j fun h ↦ hab (congrArg Fin.succ h)

private abbrev Color8 : Type :=
  Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

private lemma subcase2_2_monochromatic {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (hfree : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily n) G)
    {s : V} {x y z : Fin (n + 2) → V} (hx_inj : Function.Injective x)
    (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
    (hxyz_ne : ∀ a b, x a ≠ y b ∧ x a ≠ z b ∧ y a ≠ z b)
    (hs_adj : ∀ a, G.Adj s (x a) ∧ G.Adj s (y a) ∧ G.Adj s (z a))
    (hP₃ : ∀ a, G.Adj (x a) (y a) ∧ G.Adj (x a) (z a) ∧ ¬ G.Adj (y a) (z a))
    (hx_ind : ∀ a b, a ≠ b → ¬ G.Adj (x a) (x b))
    {bxy bxz byx bzx byy bzz byz bzy : Bool}
    (hbit : ∀ ⦃a b : Fin (n + 2)⦄, a < b →
      (G.Adj (x a) (y b) ↔ bxy = true) ∧ (G.Adj (x a) (z b) ↔ bxz = true) ∧
      (G.Adj (y a) (x b) ↔ byx = true) ∧ (G.Adj (z a) (x b) ↔ bzx = true) ∧
      (G.Adj (y a) (y b) ↔ byy = true) ∧ (G.Adj (z a) (z b) ↔ bzz = true) ∧
      (G.Adj (y a) (z b) ↔ byz = true) ∧ (G.Adj (z a) (y b) ↔ bzy = true)) : False := by
  cases hbyy : byy
  · cases hbzz : bzz
    · have hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b) := fun a b hab ↦ by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · simp [(hbit hlt).2.2.2.2.1, hbyy]
        · rw [adj_comm]; simp [(hbit hgt).2.2.2.2.1, hbyy]
      have hz_ind : ∀ a b, a ≠ b → ¬ G.Adj (z a) (z b) := fun a b hab ↦ by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · simp [(hbit hlt).2.2.2.2.2.1, hbzz]
        · rw [adj_comm]; simp [(hbit hgt).2.2.2.2.2.1, hbzz]
      cases hbxy : bxy
      · cases hbyx : byx
        · cases hbxz : bxz
          · cases hbzx : bzx
            · cases hbyz : byz
              · cases hbzy : bzy
                · let c : Fin n → Fin (n + 2) := Fin.castLE (by omega)
                  have hc_inj : Function.Injective c := Fin.castLE_injective _
                  refine (hfree.free_of_mem_pack
                    (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
                    (isIndContained_join_one_disjointPaths
                      (hx_inj.comp hc_inj) (hy_inj.comp hc_inj) (hz_inj.comp hc_inj)
                      (fun i j ↦ hxyz_ne (c i) (c j))
                      (fun i ↦ hs_adj (c i)) (fun i ↦ hP₃ (c i)) fun i j hij ↦ ?_)
                  have hne_c : c i ≠ c j := hc_inj.ne hij
                  refine ⟨hx_ind _ _ hne_c, hy_ind _ _ hne_c, hz_ind _ _ hne_c, ?_, ?_, ?_⟩
                  · rcases lt_or_gt_of_ne hne_c with hlt | hgt
                    · simp [(hbit hlt).1, hbxy]
                    · rw [adj_comm]; simp [(hbit hgt).2.2.1, hbyx]
                  · rcases lt_or_gt_of_ne hne_c with hlt | hgt
                    · simp [(hbit hlt).2.1, hbxz]
                    · rw [adj_comm]; simp [(hbit hgt).2.2.2.1, hbzx]
                  · rcases lt_or_gt_of_ne hne_c with hlt | hgt
                    · simp [(hbit hlt).2.2.2.2.2.2.1, hbyz]
                    · rw [adj_comm]; simp [(hbit hgt).2.2.2.2.2.2.2, hbzy]
                · exact subcase2_2_biclique_branch hfree hz_inj hy_inj
                    (fun a b ↦ (hxyz_ne b a).2.2.symm) hz_ind hy_ind
                    fun a b hab ↦ (hbit hab).2.2.2.2.2.2.2.mpr hbzy
              · exact subcase2_2_biclique_branch hfree hy_inj hz_inj
                  (fun a b ↦ (hxyz_ne a b).2.2) hy_ind hz_ind
                  fun a b hab ↦ (hbit hab).2.2.2.2.2.2.1.mpr hbyz
            · exact subcase2_2_biclique_branch hfree hz_inj hx_inj
                (fun a b ↦ (hxyz_ne b a).2.1.symm) hz_ind hx_ind
                fun a b hab ↦ (hbit hab).2.2.2.1.mpr hbzx
          · exact subcase2_2_biclique_branch hfree hx_inj hz_inj
              (fun a b ↦ (hxyz_ne a b).2.1) hx_ind hz_ind
              fun a b hab ↦ (hbit hab).2.1.mpr hbxz
        · exact subcase2_2_biclique_branch hfree hy_inj hx_inj
            (fun a b ↦ (hxyz_ne b a).1.symm) hy_ind hx_ind
            fun a b hab ↦ (hbit hab).2.2.1.mpr hbyx
      · exact subcase2_2_biclique_branch hfree hx_inj hy_inj
          (fun a b ↦ (hxyz_ne a b).1) hx_ind hy_ind
          fun a b hab ↦ (hbit hab).1.mpr hbxy
    · exact subcase2_2_clique_branch hn hfree hx_inj hz_inj
        (fun a b ↦ (hxyz_ne a b).2.1) (fun a ↦ (hP₃ a).2.1) hx_ind
        (fun a b hab ↦ (hbit hab).2.2.2.2.2.1.mpr hbzz)
        (fun a b hab ↦ (hbit hab).2.1) (fun a b hab ↦ (hbit hab).2.2.2.1)
  · exact subcase2_2_clique_branch hn hfree hx_inj hy_inj
      (fun a b ↦ (hxyz_ne a b).1) (fun a ↦ (hP₃ a).1) hx_ind
      (fun a b hab ↦ (hbit hab).2.2.2.2.1.mpr hbyy)
      (fun a b hab ↦ (hbit hab).1) (fun a b hab ↦ (hbit hab).2.2.1)

private lemma subcase2_2_diamonds {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 2 ≤ n) (hfree : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily n) G)
    {s : V} {X₂ : Finset V}
    (hcard : (2 * ((n - 1) * (cliqueRamsey n n - 1) + 1) + 1) *
      multicolorCliqueRamsey (fun _ : Color8 ↦ n + 2) ≤ X₂.card)
    (hs_adj : ∀ x ∈ X₂, G.Adj s x) (hX₂_ind : ∀ x₁ ∈ X₂, ∀ x₂ ∈ X₂, ¬ G.Adj x₁ x₂)
    (hdiam : ∀ x ∈ X₂, ∃ y z : V,
      y ≠ z ∧ ¬ G.Adj y z ∧ G.Adj s y ∧ G.Adj s z ∧ G.Adj x y ∧ G.Adj x z) : False := by
  classical
  let M₂ := (n - 1) * (cliqueRamsey n n - 1) + 1
  let N₃ := multicolorCliqueRamsey (fun _ : Color8 ↦ n + 2)
  have hex : ∀ x : V, ∃ y z : V, x ∈ X₂ →
      y ≠ z ∧ ¬ G.Adj y z ∧ G.Adj s y ∧ G.Adj s z ∧ G.Adj x y ∧ G.Adj x z := fun x ↦ by
    by_cases hx : x ∈ X₂
    · obtain ⟨y, z, h⟩ := hdiam x hx
      exact ⟨y, z, fun _ ↦ h⟩
    · exact ⟨x, x, fun h ↦ absurd h hx⟩
  choose fy fz hmem_diam using hex
  by_cases hrep : ∃ s' : V, M₂ ≤ (X₂.filter fun x ↦ fy x = s' ∨ fz x = s').card
  · obtain ⟨s', hs'⟩ := hrep
    refine subcase2_1_star_nonadj hfree (s := s') hs'
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ ↦
        hX₂_ind x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1)
      fun x hx ↦ ?_
    · obtain ⟨hx₂, rfl | rfl⟩ := Finset.mem_filter.mp hx
      · exact (hmem_diam x hx₂).2.2.2.2.1.symm
      · exact (hmem_diam x hx₂).2.2.2.2.2.symm
    · obtain ⟨hx₂, heq⟩ := Finset.mem_filter.mp hx
      have hd := hmem_diam x hx₂
      rcases heq with rfl | rfl
      · exact ⟨fz x, hd.1.symm, hd.2.2.2.2.2, hd.2.1⟩
      · exact ⟨fy x, hd.1, hd.2.2.2.2.1, fun hadj ↦ hd.2.1 hadj.symm⟩
  · push Not at hrep
    obtain ⟨idx, hidx_mem, hidx_inj, hidx_disj⟩ := greedy_distinct_diamonds hcard hrep
    let col : ∀ i j : Fin N₃, i < j → Color8 := fun i j _ ↦
      (decide (G.Adj (idx i) (fy (idx j))), decide (G.Adj (idx i) (fz (idx j))),
       decide (G.Adj (fy (idx i)) (idx j)), decide (G.Adj (fz (idx i)) (idx j)),
       decide (G.Adj (fy (idx i)) (fy (idx j))), decide (G.Adj (fz (idx i)) (fz (idx j))),
       decide (G.Adj (fy (idx i)) (fz (idx j))), decide (G.Adj (fz (idx i)) (fy (idx j))))
    obtain ⟨⟨bxy, bxz, byx, bzx, byy, bzz, byz, bzy⟩, e, hmono⟩ :=
      exists_orderEmb_monochromatic_of_multicolorCliqueRamsey (n + 2) col
    let x : Fin (n + 2) → V := fun a ↦ idx (e a)
    let y : Fin (n + 2) → V := fun a ↦ fy (idx (e a))
    let z : Fin (n + 2) → V := fun a ↦ fz (idx (e a))
    have hx_mem : ∀ a, x a ∈ X₂ := fun a ↦ hidx_mem (e a)
    have hxyz_ne : ∀ a b, x a ≠ y b ∧ x a ≠ z b ∧ y a ≠ z b := fun a b ↦ by
      refine ⟨fun h ↦ hX₂_ind (x b) (hx_mem b) (x a) (hx_mem a)
          (by rw [h]; exact (hmem_diam _ (hx_mem b)).2.2.2.2.1),
        fun h ↦ hX₂_ind (x b) (hx_mem b) (x a) (hx_mem a)
          (by rw [h]; exact (hmem_diam _ (hx_mem b)).2.2.2.2.2), ?_⟩
      by_cases hab : a = b
      · subst hab; exact (hmem_diam _ (hx_mem a)).1
      · exact (hidx_disj (e a) (e b) (e.injective.ne hab)).2.2
    refine subcase2_2_monochromatic hn hfree (x := x) (y := y) (z := z)
      (hidx_inj.comp e.injective)
      (fun a b h ↦ by by_contra hab; exact (hidx_disj (e a) (e b) (e.injective.ne hab)).1 h)
      (fun a b h ↦ by by_contra hab; exact (hidx_disj (e a) (e b) (e.injective.ne hab)).2.1 h)
      hxyz_ne
      (fun a ↦ ⟨hs_adj _ (hx_mem a), (hmem_diam _ (hx_mem a)).2.2.1,
        (hmem_diam _ (hx_mem a)).2.2.2.1⟩)
      (fun a ↦ ⟨(hmem_diam _ (hx_mem a)).2.2.2.2.1, (hmem_diam _ (hx_mem a)).2.2.2.2.2,
        (hmem_diam _ (hx_mem a)).2.1⟩)
      (fun a b _ ↦ hX₂_ind (x a) (hx_mem a) (x b) (hx_mem b))
      (bxy := bxy) (bxz := bxz) (byx := byx) (bzx := bzx)
      (byy := byy) (bzz := bzz) (byz := byz) (bzy := bzy) fun a b hab ↦ ?_
    have hm := hmono hab
    dsimp only [col] at hm
    injection hm with h1 hm2; injection hm2 with h2 hm3; injection hm3 with h3 hm4
    injection hm4 with h4 hm5; injection hm5 with h5 hm6; injection hm6 with h6 hm7
    injection hm7 with h7 h8
    exact ⟨by rw [← h1, decide_eq_true_iff], by rw [← h2, decide_eq_true_iff],
           by rw [← h3, decide_eq_true_iff], by rw [← h4, decide_eq_true_iff],
           by rw [← h5, decide_eq_true_iff], by rw [← h6, decide_eq_true_iff],
           by rw [← h7, decide_eq_true_iff], by rw [← h8, decide_eq_true_iff]⟩

private lemma if_connectedLocalIndepTwo.{u} {ℋ : FinGraphFamily} {n : ℕ} (hn1 : 1 ≤ n)
    (hle : FamilyLe ℋ (connectedLocalIndepTwoForbiddenFamily n)) :
    ∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G →
        {v : V | 2 ≤ (G.induce (G.neighborSet v)).indepNum}.ncard ≤ c := by
  by_cases hn2 : 2 ≤ n
  · let M₂ := (n - 1) * (cliqueRamsey n n - 1) + 1
    let N₃ := multicolorCliqueRamsey (fun _ : Color8 ↦ n + 2)
    let N₂ := (2 * M₂ + 1) * N₃ + M₂
    let N₁ := 2 * N₂ - 1
    have hnM₂ : n ≤ M₂ := le_ramseyBound_of_two_le hn2
    have hM₂N₂ : M₂ ≤ N₂ := Nat.le_add_left M₂ _
    have hM₂N₁ : M₂ ≤ N₁ := by omega
    obtain ⟨N₀, _, hDiestel⟩ := diestel_connected_ramsey.{u} (by omega : 1 ≤ N₁)
    refine ⟨N₀, fun {V} _ G hConn hfreeℋ ↦ ?_⟩
    classical
    have hfree : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily n) G :=
      hle.isFamilyFree hfreeℋ
    let S : Set V := {v : V | 2 ≤ (G.induce (G.neighborSet v)).indepNum}
    change S.ncard ≤ N₀
    by_contra hgt
    push Not at hgt
    have hS_ne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hConnS : (G.induce S).Connected :=
      hConn.induce_of_forall_indepNum_neighborSet_le_one hS_ne fun v hv ↦ by
        simp only [S, Set.mem_ofPred_eq, not_le] at hv; omega
    have hcardS : N₀ ≤ Fintype.card S := by
      have heq : S.ncard = Fintype.card S := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      omega
    rcases hDiestel (G.induce S) hConnS hcardS with hP | hK | hStar
    · obtain ⟨embP⟩ := (isIndContained_pathGraph_mono (by omega : n ≤ N₁)).trans hP
      exact (hfree.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def]))
        ⟨(Embedding.induce S).comp embP⟩
    · obtain ⟨embK⟩ := (top_fin_mono hM₂N₁).trans hK
      exact case1_clique hn2 hfree ((Embedding.induce S).comp embK) fun i ↦ (embK i).2
    · obtain ⟨embS⟩ := hStar
      let s : V := (embS (Sum.inl 0)).1
      let leafEmb : Fin N₁ ↪ V :=
        { toFun := fun i ↦ (embS (Sum.inr i)).1
          inj' := fun i j h ↦ Sum.inr.inj (embS.injective (Subtype.ext h)) }
      let X : Finset V := Finset.univ.map leafEmb
      have hX_card : X.card = N₁ := by simp [X]
      have hX_S : ∀ x ∈ X, 2 ≤ (G.induce (G.neighborSet x)).indepNum := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact (embS (Sum.inr i)).2
      have hs_adj : ∀ x ∈ X, G.Adj s x := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact embS.map_rel_iff.mpr (by simp)
      have hX_ind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ G.Adj x₁ x₂ := by
        intro x₁ hx₁ x₂ hx₂ hadj
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hx₂
        have := embS.map_rel_iff.mp hadj
        simp at this
      let P : V → Prop := fun x ↦ ∃ y : V, y ≠ s ∧ G.Adj x y ∧ ¬ G.Adj s y
      let X₁ := X.filter P
      let X₂ := X.filter fun x ↦ ¬ P x
      have hsum : X₁.card + X₂.card = N₁ :=
        (X.card_filter_add_card_filter_not P).trans hX_card
      by_cases hX₁_big : N₂ ≤ X₁.card
      · exact subcase2_1_star_nonadj hfree (le_trans hM₂N₂ hX₁_big)
          (fun x hx ↦ hs_adj x (Finset.mem_filter.mp hx).1)
          (fun x₁ hx₁ x₂ hx₂ ↦
            hX_ind x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1)
          fun x hx ↦ (Finset.mem_filter.mp hx).2
      · have hX₂_big : (2 * M₂ + 1) * N₃ ≤ X₂.card := by omega
        refine subcase2_2_diamonds hn2 hfree hX₂_big
          (fun x hx ↦ hs_adj x (Finset.mem_filter.mp hx).1)
          (fun x₁ hx₁ x₂ hx₂ ↦
            hX_ind x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1)
          fun x hx ↦ ?_
        obtain ⟨hxX, hnotP⟩ := Finset.mem_filter.mp hx
        obtain ⟨u, w, hxu, hxw, huw_ne, huw_nadj⟩ :=
          two_le_indepNum_neighborSet_iff.mp (hX_S x hxX)
        have hus : u ≠ s := fun h ↦ by subst h; exact hnotP ⟨w, huw_ne.symm, hxw, huw_nadj⟩
        have hws : w ≠ s := fun h ↦ by
          subst h; exact hnotP ⟨u, huw_ne, hxu, fun hsu ↦ huw_nadj hsu.symm⟩
        have hsu : G.Adj s u := by by_contra hns; exact hnotP ⟨u, hus, hxu, hns⟩
        have hsw : G.Adj s w := by by_contra hns; exact hnotP ⟨w, hws, hxw, hns⟩
        exact ⟨u, w, huw_ne, huw_nadj, hsu, hsw, hxu, hxw⟩
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    refine ⟨0, fun {V} _ G hConn hfreeℋ ↦ ?_⟩
    obtain ⟨v₀⟩ := hConn.nonempty
    have hfree1 : IsFamilyFree (connectedLocalIndepTwoForbiddenFamily 1) G :=
      hle.isFamilyFree hfreeℋ
    have hfreeP1 : G.IsInducedSubgraphFree (pathGraph 1) :=
      hfree1.free_of_mem_pack (by simp [connectedLocalIndepTwoForbiddenFamily_def])
    exact False.elim (hfreeP1 ⟨{
      toFun := fun _ ↦ v₀
      inj' := fun a b _ ↦ Subsingleton.elim a b
      map_rel_iff' := by simp }⟩)

/-! ### 4. Main Characterization and Intended-Domain Non-Vacuity Witness -/

/-- A family $\mathcal{H}$ of finite graphs admits a uniform bound $c$ on
$\#\{v \in V(G) : \alpha(N(v)) \ge 2\}$ across all finite connected $\mathcal{H}$-free graphs $G$
if and only if
$\mathcal{H} \le \{K_n^*, P_n, K_{1,n}^*, K_{2,n}, E_2 + K_n, K_1 + nP_3, CK_n\}$ for some
positive integer $n$. -/
theorem bounded_connected_localIndep_ge_two_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree ℋ G →
        {v : V | 2 ≤ (G.induce (G.neighborSet v)).indepNum}.ncard ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (connectedLocalIndepTwoForbiddenFamily n) :=
  ⟨fun ⟨_, hc⟩ ↦ only_if_connectedLocalIndepTwo hc,
   fun ⟨_, hn, hle⟩ ↦ if_connectedLocalIndepTwo hn hle⟩

private lemma isInducedSubgraphFree_top_of_exists_nonadj {W : Type*} {H : SimpleGraph W}
    {u w : W} (hne : u ≠ w) (hnadj : ¬ H.Adj u w) (m : ℕ) :
    (⊤ : SimpleGraph (Fin m)).IsInducedSubgraphFree H := by
  rintro ⟨f⟩
  exact hnadj (f.map_rel_iff.mp (f.injective.ne hne))

/-- Concrete non-vacuity and separation witness: $K_4$ is connected and
`connectedLocalIndepTwoForbiddenFamily 3`-free (while not `connectedDegTwoForbiddenFamily 3`-free)
with `0` vertices satisfying $\alpha(N(v)) \ge 2$ and `4` vertices satisfying $\deg(v) \ge 2$,
whereas $K_{1,3}$ has `1` vertex satisfying $\alpha(N(v)) \ge 2$. -/
theorem top_fin_four_connectedLocalIndepTwo_witness :
    let K₄ : SimpleGraph (Fin 4) := ⊤
    let S₃ : SimpleGraph (Fin 4) := starGraph 0
    K₄.Connected ∧
      IsFamilyFree (connectedLocalIndepTwoForbiddenFamily 3) K₄ ∧
      ¬ IsFamilyFree (connectedDegTwoForbiddenFamily 3) K₄ ∧
      {v : Fin 4 | 2 ≤ (K₄.induce (K₄.neighborSet v)).indepNum}.ncard = 0 ∧
      {v : Fin 4 | 2 ≤ K₄.degree v}.ncard = 4 ∧
      {v : Fin 4 | 2 ≤ (S₃.induce (S₃.neighborSet v)).indepNum}.ncard = 1 := by
  dsimp only
  refine ⟨connected_top, ?_, ?_, ?_, ?_, ?_⟩
  · rw [connectedLocalIndepTwoForbiddenFamily_def]
    repeat rw [isFamilyFree_insert]
    rw [isFamilyFree_singleton]
    simp only [isInducedSubgraphFree_packFinGraph]
    exact ⟨isInducedSubgraphFree_top_of_exists_nonadj (u := Sum.inr 0) (w := Sum.inr 1)
        (by decide) (by simp) 4,
      isInducedSubgraphFree_top_of_exists_nonadj (u := 0) (w := 2)
        (by decide) (by rw [pathGraph_adj]; decide) 4,
      isInducedSubgraphFree_top_of_exists_nonadj (u := Sum.inr (Sum.inl 0))
        (w := Sum.inr (Sum.inl 1)) (by decide) (by simp) 4,
      isInducedSubgraphFree_top_of_exists_nonadj (u := Sum.inl 0) (w := Sum.inl 1)
        (by decide) (by simp) 4,
      isInducedSubgraphFree_top_of_exists_nonadj (u := Sum.inl 0) (w := Sum.inl 1)
        (by decide) (by simp [join_adj_inl]) 4,
      isInducedSubgraphFree_top_of_exists_nonadj (u := Sum.inr (0, 0)) (w := Sum.inr (0, 2))
        (by decide) (by rw [join_adj_inr, boxProd_adj, pathGraph_adj]; simp) 4,
      isInducedSubgraphFree_top_of_exists_nonadj (u := (0, 0)) (w := (1, 1))
        (by decide) (by rw [boxProd_adj]; decide) 4⟩
  · intro hfree
    have hK₃ : (⊤ : SimpleGraph (Fin 4)).IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)) :=
      hfree.free_of_mem_pack (by simp [connectedDegTwoForbiddenFamily_def])
    exact hK₃ (top_fin_mono (by decide))
  · have hempty : {v : Fin 4 |
        2 ≤ ((⊤ : SimpleGraph (Fin 4)).induce
          ((⊤ : SimpleGraph (Fin 4)).neighborSet v)).indepNum} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [two_le_indepNum_neighborSet_iff]
      rintro ⟨u, w, _, _, hne, hnadj⟩
      exact hnadj hne
    rw [hempty, Set.ncard_empty]
  · have huniv : {v : Fin 4 | 2 ≤ (⊤ : SimpleGraph (Fin 4)).degree v} = Set.univ := by
      ext v
      simp
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hsing : {v : Fin 4 |
        2 ≤ ((starGraph (0 : Fin 4)).induce
          ((starGraph (0 : Fin 4)).neighborSet v)).indepNum} = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, two_le_indepNum_neighborSet_iff]
      by_cases hv : v = 0
      · subst hv
        simp only [iff_true]
        exact ⟨1, 2, by simp [starGraph_adj], by simp [starGraph_adj],
          by decide, by simp [starGraph_adj]⟩
      · simp only [hv, iff_false]
        rintro ⟨u, w, hu, hw, hne, _⟩
        exact hne (((starGraph_adj.mp hu).2.resolve_left hv).trans
          ((starGraph_adj.mp hw).2.resolve_left hv).symm)
    rw [hsing, Set.ncard_singleton]

end Papers.arxiv_2305_01909
