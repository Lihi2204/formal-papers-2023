module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaser Alizadeh, Sandi Klavžar, Zohre
   Molaee, "Generalized stepwise transmission irregular graphs", arXiv:2306.05699,
   https://arxiv.org/abs/2306.05699. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05699.Basic

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Circular-Chain Families of Generalized Stepwise Transmission Irregular Graphs

This module defines the two circular-chain graph families from Section 4 of `arXiv:2306.05699`
and proves that both are $k$-STI graphs under their standing parameter hypotheses, using
standard Lean axioms:

* `Papers.arxiv_2306_05699.gammaGraph`: the circular $K_{2,p}$-chain family $\Gamma_{p,q}$ on
  $2q(p + 1)$ vertices (`Fin (2 * q) ⊕ (Fin (2 * q) × Fin p)`).
* `Papers.arxiv_2306_05699.isKSTI_gammaGraph`: for $p, q \ge 2$, $\Gamma_{p,q}$ is a
  $(2p - 2)$-STI graph.
* `Papers.arxiv_2306_05699.hpqGraph`: the alternating circular $K_{2,p}$ / $K_{2,2}$-chain
  family $H_{p,q}$ on $q(p + 4)$ vertices
  (`Fin (2 * q) ⊕ (Fin q × Fin p) ⊕ (Fin q × Fin 2)`).
* `Papers.arxiv_2306_05699.isKSTI_hpqGraph`: for $p \ge 2$ and odd $q \ge 3$, $H_{p,q}$ is a
  $p$-STI graph.

## Source correspondence

* Section 4, Figure 3, Proposition 4.2:
  `gammaGraph`, `gammaGraph_adj`, `isKSTI_gammaGraph`.
* Section 4, Figure 4, Proposition 4.3:
  `hpqGraph`, `hpqGraph_adj`, `isKSTI_hpqGraph`.
* Note on the proof of Proposition 4.3 in `arXiv:2306.05699`: for $f_1 = v_1 w_{2q,1}$, the
  paper computes $n_{v_1}(f_1) = 1 + q + 2\frac{q-1}{2} + p\frac{q+1}{2}$ and writes $2q - 1$
  instead of $2q$ for $1 + q + 2\frac{q-1}{2}$; the correct sum $2q + p\frac{q+1}{2}$ yields
  $I(f_1) = p$, confirming the proposition statement unconditionally.

## Formalization Notes

None for Propositions 4.2 and 4.3 (the typo in the intermediate sum for $n_{v_1}(f_1)$ does
not affect the stated theorem).
-/

public section

namespace Papers.arxiv_2306_05699

open SimpleGraph Finset

section CircularChainHelpers

private abbrev ChainVertex (q : ℕ) (c : Fin (2 * q) → ℕ) : Type :=
  Fin (2 * q) ⊕ Σ b : Fin (2 * q), Fin (c b)

private def circularChainGraph (q : ℕ) (c : Fin (2 * q) → ℕ) :
    SimpleGraph (ChainVertex q c) where
  Adj u v := match u, v with
    | .inl i, .inr ⟨b, _⟩ => b = i ∨ (b.val + 1) % (2 * q) = i.val
    | .inr ⟨b, _⟩, .inl i => b = i ∨ (b.val + 1) % (2 * q) = i.val
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | ⟨_, _⟩ <;> exact h⟩

private lemma circularChainGraph_adj {q : ℕ} {c : Fin (2 * q) → ℕ} {u v : ChainVertex q c} :
    (circularChainGraph q c).Adj u v ↔ match u, v with
      | .inl i, .inr ⟨b, _⟩ => b = i ∨ (b.val + 1) % (2 * q) = i.val
      | .inr ⟨b, _⟩, .inl i => b = i ∨ (b.val + 1) % (2 * q) = i.val
      | _, _ => False := Iff.rfl

private lemma fin_val_add_one {m : ℕ} [NeZero m] (hm : 1 < m) (x : Fin m) :
    (x + 1).val = (x.val + 1) % m := by
  rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt hm]

private lemma circularChainGraph_adj_fin_iff {q : ℕ} {c : Fin (2 * q) → ℕ} (hq : 2 ≤ q)
    [NeZero (2 * q)] (i b : Fin (2 * q)) (j : Fin (c b)) :
    (circularChainGraph q c).Adj (.inl i) (.inr ⟨b, j⟩) ↔ b = i ∨ b + 1 = i := by
  rw [circularChainGraph_adj]
  simp only [Fin.ext_iff, fin_val_add_one (by omega : 1 < 2 * q)]

private def chainToCycle {q : ℕ} {c : Fin (2 * q) → ℕ} (x : ChainVertex q c) : Fin (4 * q) :=
  match x with
  | .inl i => ⟨2 * i.val, by omega⟩
  | .inr ⟨b, _⟩ => ⟨2 * b.val + 1, by omega⟩

private lemma chainToCycle_inl_ne_inr {q : ℕ} {c : Fin (2 * q) → ℕ}
    (i b : Fin (2 * q)) (j : Fin (c b)) :
    chainToCycle (.inl i : ChainVertex q c) ≠ chainToCycle (.inr ⟨b, j⟩) := by
  intro h; have hv := congrArg Fin.val h; dsimp [chainToCycle] at hv; omega

private lemma chainToCycle_inl_inj {q : ℕ} {c : Fin (2 * q) → ℕ} {i₁ i₂ : Fin (2 * q)}
    (h : chainToCycle (.inl i₁ : ChainVertex q c) = chainToCycle (.inl i₂ : ChainVertex q c)) :
    i₁ = i₂ := Fin.ext (by have hv := congrArg Fin.val h; dsimp [chainToCycle] at hv; omega)

private lemma chainToCycle_inr_inj {q : ℕ} {c : Fin (2 * q) → ℕ} {b₁ b₂ : Fin (2 * q)}
    {j₁ : Fin (c b₁)} {j₂ : Fin (c b₂)}
    (h : chainToCycle (.inr ⟨b₁, j₁⟩ : ChainVertex q c) = chainToCycle (.inr ⟨b₂, j₂⟩)) :
    b₁ = b₂ := Fin.ext (by have hv := congrArg Fin.val h; dsimp [chainToCycle] at hv; omega)

private def chainToCycleHom (q : ℕ) (c : Fin (2 * q) → ℕ) (hq : 2 ≤ q) :
    circularChainGraph q c →g cycleGraph (4 * q) where
  toFun := chainToCycle
  map_rel' := by
    have : NeZero (4 * q) := ⟨by omega⟩
    have step : ∀ (i b : Fin (2 * q)), b = i ∨ (b.val + 1) % (2 * q) = i.val →
        (cycleGraph (4 * q)).Adj ⟨2 * i.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩ := by
      intro i b h; rcases h with rfl | hb
      · have hadd : (⟨2 * b.val, by omega⟩ + 1 : Fin (4 * q)) = ⟨2 * b.val + 1, by omega⟩ :=
          Fin.ext (by rw [fin_val_add_one (by omega)]; dsimp; rw [Nat.mod_eq_of_lt (by omega)])
        rw [← hadd]; exact TauCeti.cycleGraph_adj_add_one (by omega) ⟨2 * b.val, by omega⟩
      · have hadd : (⟨2 * b.val + 1, by omega⟩ + 1 : Fin (4 * q)) = ⟨2 * i.val, by omega⟩ := by
          ext; rw [fin_val_add_one (by omega)]; dsimp
          rw [← hb, ← Nat.mul_mod_mul_left 2 (b.val + 1) (2 * q)]; ring_nf
        rw [← hadd]
        exact (TauCeti.cycleGraph_adj_add_one (by omega) ⟨2 * b.val + 1, by omega⟩).symm
    rintro (i | ⟨b, j⟩) (i' | ⟨b', j'⟩) hadj
    · exact hadj.elim
    · exact step i b' hadj
    · exact (step i' b hadj).symm
    · exact hadj.elim

private def cycleToChain {q : ℕ} {c : Fin (2 * q) → ℕ} (hc : ∀ b, 0 < c b) (k : Fin (4 * q)) :
    ChainVertex q c :=
  if k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩ else .inr ⟨⟨k.val / 2, by omega⟩, ⟨0, hc _⟩⟩

private lemma chainToCycle_cycleToChain {q : ℕ} {c : Fin (2 * q) → ℕ} (hc : ∀ b, 0 < c b)
    (k : Fin (4 * q)) : chainToCycle (cycleToChain hc k) = k := by
  dsimp [cycleToChain]; split_ifs <;> ext <;> dsimp [chainToCycle] <;> omega

private lemma adj_cycleToChain_add_one {q : ℕ} {c : Fin (2 * q) → ℕ} (hq : 2 ≤ q)
    [NeZero (4 * q)] (hc : ∀ b, 0 < c b) (k : Fin (4 * q)) :
    (circularChainGraph q c).Adj (cycleToChain hc k) (cycleToChain hc (k + 1)) := by
  have hk_add := fin_val_add_one (by omega : 1 < 4 * q) k
  by_cases hlt : k.val + 1 < 4 * q
  · have hk1 : (k + 1).val = k.val + 1 := by rw [hk_add, Nat.mod_eq_of_lt hlt]
    simp only [cycleToChain, hk1]; split_ifs
    · omega
    · rw [circularChainGraph_adj]; left; ext; dsimp; omega
    · rw [circularChainGraph_adj]; right; dsimp
      rw [Nat.mod_eq_of_lt (by omega : k.val / 2 + 1 < 2 * q)]; omega
    · omega
  · have hk1 : (k + 1).val = 0 := by rw [hk_add, show k.val + 1 = 4 * q by omega, Nat.mod_self]
    have hkodd : k.val % 2 ≠ 0 := by omega
    have hz : (0 : ℕ) % 2 = 0 := rfl
    simp only [cycleToChain, hk1, hkodd, ↓reduceIte, hz, circularChainGraph_adj]
    right; dsimp; rw [show k.val / 2 + 1 = 2 * q by omega, Nat.mod_self]

private def cycleToChainHom {q : ℕ} (c : Fin (2 * q) → ℕ) (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) :
    cycleGraph (4 * q) →g circularChainGraph q c where
  toFun := cycleToChain hc
  map_rel' {u v} huv := by
    have : NeZero (4 * q) := ⟨by omega⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
    · exact adj_cycleToChain_add_one hq hc u
    · exact (adj_cycleToChain_add_one hq hc v).symm

private lemma adj_cycleToChain_chainToCycle_iff {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hc : ∀ b, 0 < c b) (z w : ChainVertex q c) :
    (circularChainGraph q c).Adj (cycleToChain hc (chainToCycle z)) w ↔
      (circularChainGraph q c).Adj z w := by
  rcases z with i | ⟨b, j⟩
  · rw [show cycleToChain hc (chainToCycle (.inl i : ChainVertex q c)) = .inl i by
      dsimp [chainToCycle, cycleToChain]
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceIte]; congr 1; ext; dsimp; omega]
  · rw [show cycleToChain hc (chainToCycle (.inr ⟨b, j⟩ : ChainVertex q c)) =
        .inr ⟨b, ⟨0, hc b⟩⟩ by
      dsimp [chainToCycle, cycleToChain]
      simp only [show (2 * b.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      congr 1; refine Sigma.ext (Fin.ext (by dsimp; omega)) ?_
      exact (Fin.heq_ext_iff (by congr 1; exact Fin.ext (by dsimp; omega))).mpr (by dsimp)]
    rcases w with i' | ⟨b', j'⟩ <;> simp [circularChainGraph_adj]

private lemma lift_cycleWalk {q : ℕ} {c : Fin (2 * q) → ℕ} (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) :
    ∀ {a b : Fin (4 * q)} (w : (cycleGraph (4 * q)).Walk a b), 0 < w.length →
      ∀ {u v : ChainVertex q c}, chainToCycle u = a → chainToCycle v = b →
        ∃ w' : (circularChainGraph q c).Walk u v, w'.length = w.length
  | _, _, .nil, hlen, _, _, _, _ => by simp at hlen
  | _, _, @Walk.cons _ _ _ m _ hadj wrest, _, u, v, hu, hv => by
    cases wrest with
    | nil =>
      subst hu; subst hv
      have hadj' : (circularChainGraph q c).Adj (cycleToChain hc (chainToCycle u))
          (cycleToChain hc (chainToCycle v)) := (cycleToChainHom c hq hc).map_rel hadj
      rw [adj_cycleToChain_chainToCycle_iff, (circularChainGraph q c).adj_comm,
        adj_cycleToChain_chainToCycle_iff, (circularChainGraph q c).adj_comm] at hadj'
      exact ⟨Walk.cons hadj' .nil, rfl⟩
    | cons hadj2 wrest2 =>
      subst hu
      have humG : (circularChainGraph q c).Adj u (cycleToChain hc m) := by
        rw [← adj_cycleToChain_chainToCycle_iff hc]; exact (cycleToChainHom c hq hc).map_rel hadj
      obtain ⟨w', hw'⟩ := lift_cycleWalk hq hc (Walk.cons hadj2 wrest2) (by simp)
        (chainToCycle_cycleToChain hc m) hv
      exact ⟨Walk.cons humG w', by simp [hw']⟩

private lemma walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hne : a ≠ b) : 0 < w.length := by
  cases w with | nil => exact (hne rfl).elim | cons _ _ => simp

private lemma circularChainGraph_nontrivial {q : ℕ} {c : Fin (2 * q) → ℕ} (hq : 2 ≤ q) :
    Nontrivial (ChainVertex q c) := ⟨⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, by simp⟩⟩

private lemma circularChainGraph_isBipartite (q : ℕ) (c : Fin (2 * q) → ℕ) :
    (circularChainGraph q c).IsBipartite := by
  refine ⟨⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), ?_⟩⟩
  rintro (i | ⟨b, j⟩) (i' | ⟨b', j'⟩) hadj heq <;> first | exact hadj | simp at heq

private lemma circularChainGraph_connected {q : ℕ} {c : Fin (2 * q) → ℕ} (hq : 2 ≤ q)
    (hc : ∀ b, 0 < c b) : (circularChainGraph q c).Connected := by
  have : Nonempty (ChainVertex q c) := ⟨.inl ⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases hφ : chainToCycle u = chainToCycle v
  · by_cases huv : u = v
    · subst huv; exact Reachable.rfl
    · rcases u with i | ⟨b, j⟩ <;> rcases v with i' | ⟨b', j'⟩
      · rcases chainToCycle_inl_inj hφ with rfl; exact (huv rfl).elim
      · exact (chainToCycle_inl_ne_inr i b' j' hφ).elim
      · exact (chainToCycle_inl_ne_inr i' b j hφ.symm).elim
      · rcases chainToCycle_inr_inj hφ with rfl
        have h1 : (circularChainGraph q c).Adj (.inr ⟨b, j⟩) (.inl b) := Or.inl rfl
        have h2 : (circularChainGraph q c).Adj (.inl b) (.inr ⟨b, j'⟩) := Or.inl rfl
        exact h1.reachable.trans h2.reachable
  · obtain ⟨w⟩ := connected_cycleGraph (by omega : 1 ≤ 4 * q) (chainToCycle u) (chainToCycle v)
    obtain ⟨w', _⟩ := lift_cycleWalk hq hc w (walk_length_pos_of_ne w hφ) rfl rfl
    exact ⟨w'⟩

private lemma circularChainGraph_dist_eq_cycleDist {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) {u v : ChainVertex q c}
    (hne : chainToCycle u ≠ chainToCycle v) :
    (circularChainGraph q c).dist u v = cycleDist (4 * q) (chainToCycle u) (chainToCycle v) := by
  have hle : cycleDist (4 * q) (chainToCycle u) (chainToCycle v) ≤
      (circularChainGraph q c).dist u v := by
    obtain ⟨w, hw⟩ := (circularChainGraph_connected hq hc).exists_walk_length_eq_dist u v
    rw [← dist_cycleGraph]
    exact (SimpleGraph.dist_le (w.map (chainToCycleHom q c hq))).trans_eq
      (by rw [Walk.length_map, hw])
  have hge : (circularChainGraph q c).dist u v ≤
      cycleDist (4 * q) (chainToCycle u) (chainToCycle v) := by
    obtain ⟨wC, hwC⟩ := (connected_cycleGraph (by omega : 1 ≤ 4 * q)).exists_walk_length_eq_dist
      (chainToCycle u) (chainToCycle v)
    obtain ⟨wG, hwG⟩ := lift_cycleWalk hq hc wC (walk_length_pos_of_ne wC hne) rfl rfl
    rw [← dist_cycleGraph, ← hwC, ← hwG]; exact SimpleGraph.dist_le wG
  exact le_antisymm hge hle

private lemma circularChainGraph_dist_same_block {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) {b : Fin (2 * q)} {j k : Fin (c b)} (hjk : j ≠ k) :
    (circularChainGraph q c).dist (.inr ⟨b, j⟩) (.inr ⟨b, k⟩) = 2 := by
  have hconn := circularChainGraph_connected hq hc
  have h1 : (circularChainGraph q c).Adj (.inr ⟨b, j⟩) (.inl b) := Or.inl rfl
  have h2 : (circularChainGraph q c).Adj (.inl b) (.inr ⟨b, k⟩) := Or.inl rfl
  have hle : (circularChainGraph q c).dist (.inr ⟨b, j⟩) (.inr ⟨b, k⟩) ≤ 2 :=
    SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
  have hne0 : (circularChainGraph q c).dist (.inr ⟨b, j⟩) (.inr ⟨b, k⟩) ≠ 0 := fun h0 ↦
    hjk (by have heq := (hconn _ _).dist_eq_zero_iff.mp h0; injection heq with hs
            exact eq_of_heq (Sigma.ext_iff.mp hs).2)
  have hne1 : (circularChainGraph q c).dist (.inr ⟨b, j⟩) (.inr ⟨b, k⟩) ≠ 1 := fun h1d ↦
    edist_eq_one_iff_adj.mp (by rw [← (hconn _ _).coe_dist_eq_edist, h1d]; rfl)
  omega

private lemma cycleDist_lt_add_one_iff {q : ℕ} (hq : 2 ≤ q) [NeZero (4 * q)]
    (a k : Fin (4 * q)) :
    cycleDist (4 * q) k a < cycleDist (4 * q) k (a + 1) ↔ (a - k).val < 2 * q := by
  rw [cycleDist_def, cycleDist_def, show k - a = -(a - k) by abel,
    show a + 1 - k = (a - k) + 1 by abel, show k - (a + 1) = -((a - k) + 1) by abel]
  set x : Fin (4 * q) := a - k
  have hadd : (x + 1).val = if x.val + 1 < 4 * q then x.val + 1 else 0 := by
    rw [fin_val_add_one (by omega : 1 < 4 * q)]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · simp [show x.val + 1 = 4 * q by omega]
  simp only [Fin.val_neg, Fin.ext_iff, Fin.val_zero, hadd]
  by_cases hlt : x.val + 1 < 4 * q
  · have hne0 : x.val + 1 ≠ 0 := by omega
    simp only [hlt, hne0, ↓reduceIte]
    by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
  · have hx0 : x.val ≠ 0 := by omega
    simp only [hlt, hx0, ↓reduceIte]; omega

private lemma cycleDist_add_one_lt_iff_ge {q : ℕ} (hq : 2 ≤ q) [NeZero (4 * q)]
    (a k : Fin (4 * q)) :
    cycleDist (4 * q) k (a + 1) < cycleDist (4 * q) k a ↔ 2 * q ≤ (a - k).val := by
  have hconn := connected_cycleGraph (by omega : 1 ≤ 4 * q)
  have hbip : (cycleGraph (4 * q)).IsBipartite := by
    rw [show 4 * q = 2 * (2 * q) by ring]; exact isBipartite_cycleGraph_even (2 * q)
  have hneq : cycleDist (4 * q) k a ≠ cycleDist (4 * q) k (a + 1) := fun heq ↦
    (hconn.equidistantSet_eq_empty_of_isBipartite_of_adj hbip
      (TauCeti.cycleGraph_adj_add_one (by omega) a)).subset
      (by rw [hconn.mem_equidistantSet_iff, dist_cycleGraph, dist_cycleGraph]; exact heq)
  rw [show cycleDist (4 * q) k (a + 1) < cycleDist (4 * q) k a ↔
      ¬ cycleDist (4 * q) k a < cycleDist (4 * q) k (a + 1) by omega,
    cycleDist_lt_add_one_iff hq, not_lt]

private lemma sub_fin_two_mul_val {q : ℕ} (u v : Fin (2 * q)) {s t : ℕ}
    (hs : 2 * u.val + s < 4 * q) (ht : 2 * v.val + t < 4 * q)
    (hs0 : s ≤ 1) (ht0 : t ≤ 1) (hne : u = v → t ≤ s) :
    ((⟨2 * u.val + s, hs⟩ - ⟨2 * v.val + t, ht⟩ : Fin (4 * q)).val) =
      2 * (u - v).val + s - t := by
  rcases le_or_gt v u with hle | hgt
  · have hle4 : (⟨2 * v.val + t, ht⟩ : Fin (4 * q)) ≤ ⟨2 * u.val + s, hs⟩ := by
      rw [Fin.le_def]; dsimp; have : v.val ≤ u.val := hle
      rcases eq_or_lt_of_le this with h | _
      · have := hne (Fin.ext h.symm); omega
      · omega
    rw [Fin.sub_val_of_le hle4, Fin.sub_val_of_le hle]; dsimp; omega
  · have hlt4 : (⟨2 * u.val + s, hs⟩ : Fin (4 * q)) < ⟨2 * v.val + t, ht⟩ := by
      rw [Fin.lt_def]; dsimp; have : u.val < v.val := hgt; omega
    rw [Fin.coe_sub_iff_lt.mpr hlt4, Fin.coe_sub_iff_lt.mpr hgt]; dsimp; omega

private lemma circularChainGraph_dist_adj_inl_inr {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) {i b : Fin (2 * q)} {j : Fin (c b)}
    (hadj : (circularChainGraph q c).Adj (.inl i) (.inr ⟨b, j⟩)) :
    (circularChainGraph q c).dist (.inl i) (.inr ⟨b, j⟩) = 1 :=
  Nat.cast_injective (by
    rw [((circularChainGraph_connected hq hc) _ _).coe_dist_eq_edist,
      edist_eq_one_iff_adj.mpr hadj] :
      ((circularChainGraph q c).dist (.inl i) (.inr ⟨b, j⟩) : ℕ∞) = 1)

private lemma mem_closerSet_inl_same_block {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) {i b : Fin (2 * q)} {j j' : Fin (c b)}
    (hadj : (circularChainGraph q c).Adj (.inl i) (.inr ⟨b, j'⟩)) :
    (.inr ⟨b, j'⟩ : ChainVertex q c) ∈
        (circularChainGraph q c).closerSet (.inl i) (.inr ⟨b, j⟩) ↔ j'.val ≠ j.val := by
  have hconn := circularChainGraph_connected hq hc; rw [hconn.mem_closerSet_iff]
  have hd1 : (circularChainGraph q c).dist (.inr ⟨b, j'⟩) (.inl i) = 1 := by
    rw [SimpleGraph.dist_comm, circularChainGraph_dist_adj_inl_inr hq hc hadj]
  by_cases hjj : j' = j
  · subst hjj; rw [hd1, hconn.dist_eq_zero_iff.mpr rfl]; simp
  · rw [hd1, circularChainGraph_dist_same_block hq hc hjj]
    simp [show j'.val ≠ j.val from fun h ↦ hjj (Fin.ext h)]

private lemma mem_closerSet_inl_inr_of_ne {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) {u b : Fin (2 * q)} {j : Fin (c b)} {x : ChainVertex q c}
    (hxu : chainToCycle x ≠ chainToCycle (.inl u : ChainVertex q c))
    (hxv : chainToCycle x ≠ chainToCycle (.inr ⟨b, j⟩ : ChainVertex q c)) :
    x ∈ (circularChainGraph q c).closerSet (.inl u) (.inr ⟨b, j⟩) ↔
      cycleDist (4 * q) (chainToCycle x) (chainToCycle (.inl u : ChainVertex q c)) <
        cycleDist (4 * q) (chainToCycle x) (chainToCycle (.inr ⟨b, j⟩ : ChainVertex q c)) := by
  rw [(circularChainGraph_connected hq hc).mem_closerSet_iff,
    circularChainGraph_dist_eq_cycleDist hq hc hxu, circularChainGraph_dist_eq_cycleDist hq hc hxv]

private lemma mem_closerSet_inl_self_iff {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) (b : Fin (2 * q)) (j : Fin (c b)) (x : ChainVertex q c) :
    x ∈ (circularChainGraph q c).closerSet (.inl b) (.inr ⟨b, j⟩) ↔
      match x with
      | .inl i => (b - i).val < q
      | .inr ⟨b', j'⟩ => (b' = b ∧ j'.val ≠ j.val) ∨ (b' ≠ b ∧ (b - b').val ≤ q) := by
  have : NeZero (4 * q) := ⟨by omega⟩; have hconn := circularChainGraph_connected hq hc
  have hφ : chainToCycle (.inr ⟨b, j⟩ : ChainVertex q c) =
      chainToCycle (.inl b : ChainVertex q c) + 1 := by
    ext; dsimp [chainToCycle]
    rw [fin_val_add_one (by omega : 1 < 4 * q), Nat.mod_eq_of_lt (by omega : 2 * b.val + 1 < 4 * q)]
  rcases x with i | ⟨b', j'⟩
  · by_cases hi : i = b
    · subst hi; have hadj : (circularChainGraph q c).Adj (.inl i) (.inr ⟨i, j⟩) := Or.inl rfl
      rw [hconn.mem_closerSet_iff, hconn.dist_eq_zero_iff.mpr rfl,
        circularChainGraph_dist_adj_inl_inr hq hc hadj]
      simp only [Fin.sub_val_of_le le_rfl, Nat.sub_self]; omega
    · rw [mem_closerSet_inl_inr_of_ne hq hc (fun h ↦ hi (chainToCycle_inl_inj h))
        (chainToCycle_inl_ne_inr i b j), hφ, cycleDist_lt_add_one_iff hq]
      dsimp [chainToCycle]
      have hval := sub_fin_two_mul_val (s := 0) (t := 0) b i (by omega) (by omega)
        (by omega) (by omega) (fun _ ↦ le_rfl)
      simp only [Nat.add_zero, Nat.sub_zero] at hval; rw [hval]; omega
  · by_cases hbb : b' = b
    · subst hbb; have hadj : (circularChainGraph q c).Adj (.inl b') (.inr ⟨b', j'⟩) := Or.inl rfl
      simpa using mem_closerSet_inl_same_block hq hc hadj
    · rw [mem_closerSet_inl_inr_of_ne hq hc (fun h ↦ chainToCycle_inl_ne_inr b b' j' h.symm)
        (fun h ↦ hbb (chainToCycle_inr_inj h)), hφ, cycleDist_lt_add_one_iff hq]
      dsimp [chainToCycle]
      have hval := sub_fin_two_mul_val (s := 0) (t := 1) b b' (by omega) (by omega)
        (by omega) (by omega) (fun h ↦ (hbb h.symm).elim)
      simp only [Nat.add_zero] at hval; have : NeZero (2 * q) := ⟨by omega⟩
      have hpos : 1 ≤ (b - b').val :=
        Nat.pos_of_ne_zero fun h0 ↦ hbb (sub_eq_zero.mp (Fin.ext h0)).symm
      simp only [hbb, false_and, not_false_eq_true, true_and, false_or]; rw [hval]; omega

private lemma mem_closerSet_inl_succ_iff {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) [NeZero (2 * q)] (hc : ∀ b, 0 < c b) (b : Fin (2 * q)) (j : Fin (c b))
    (x : ChainVertex q c) :
    x ∈ (circularChainGraph q c).closerSet (.inl (b + 1)) (.inr ⟨b, j⟩) ↔
      match x with
      | .inl i => q ≤ (b - i).val
      | .inr ⟨b', j'⟩ => (b' = b ∧ j'.val ≠ j.val) ∨ (b' ≠ b ∧ (b' - b).val ≤ q) := by
  have : NeZero (4 * q) := ⟨by omega⟩; have hconn := circularChainGraph_connected hq hc
  have hφ : chainToCycle (.inl (b + 1) : ChainVertex q c) =
      chainToCycle (.inr ⟨b, j⟩ : ChainVertex q c) + 1 := by
    ext; dsimp [chainToCycle]; rw [fin_val_add_one (by omega : 1 < 2 * q),
      fin_val_add_one (by omega : 1 < 4 * q),
      ← Nat.mul_mod_mul_left 2 (b.val + 1) (2 * q)]; ring_nf
  rcases x with i | ⟨b', j'⟩
  · by_cases hi : i = b + 1
    · subst hi
      have hadj := (circularChainGraph_adj_fin_iff hq (b + 1) b j (c := c)).mpr (Or.inr rfl)
      rw [hconn.mem_closerSet_iff, hconn.dist_eq_zero_iff.mpr rfl,
        circularChainGraph_dist_adj_inl_inr hq hc hadj]
      have hb1 : (b - (b + 1)).val = 2 * q - 1 := by
        rw [show b - (b + 1) = -1 by abel, Fin.val_neg]
        have h1 : (1 : Fin (2 * q)) ≠ 0 :=
          Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * q)])
        simp [h1, Nat.mod_eq_of_lt (by omega : 1 < 2 * q)]
      dsimp; rw [hb1]; omega
    · rw [mem_closerSet_inl_inr_of_ne hq hc (fun h ↦ hi (chainToCycle_inl_inj h))
        (chainToCycle_inl_ne_inr i b j), hφ, cycleDist_add_one_lt_iff_ge hq]
      dsimp [chainToCycle]
      have hval := sub_fin_two_mul_val (s := 1) (t := 0) b i (by omega) (by omega)
        (by omega) (by omega) (fun _ ↦ by omega)
      simp only [Nat.add_zero, Nat.sub_zero] at hval; rw [hval]; omega
  · by_cases hbb : b' = b
    · subst hbb
      have hadj := (circularChainGraph_adj_fin_iff hq (b' + 1) b' j' (c := c)).mpr (Or.inr rfl)
      simpa using mem_closerSet_inl_same_block hq hc hadj
    · rw [mem_closerSet_inl_inr_of_ne hq hc (fun h ↦ chainToCycle_inl_ne_inr (b + 1) b' j' h.symm)
        (fun h ↦ hbb (chainToCycle_inr_inj h)), hφ, cycleDist_add_one_lt_iff_ge hq]
      dsimp [chainToCycle]
      rw [sub_fin_two_mul_val b b' (by omega : 2 * b.val + 1 < 4 * q)
        (by omega : 2 * b'.val + 1 < 4 * q) (by omega) (by omega) (fun _ ↦ le_rfl)]
      have hsum : (b - b').val + (b' - b).val = 2 * q := by
        rw [show b - b' = -(b' - b) by abel, Fin.val_neg]; simp [sub_ne_zero.mpr hbb]
      simp only [hbb, false_and, not_false_eq_true, true_and, false_or]; omega

private lemma sum_block_window {q : ℕ} [NeZero (2 * q)] (c : Fin (2 * q) → ℕ)
    (b : Fin (2 * q)) (j : Fin (c b)) (e : Fin (2 * q) ≃ Fin (2 * q)) (he0 : e b = 0) :
    (∑ b' : Fin (2 * q), ∑ j' : Fin (c b'),
      if (b' = b ∧ j'.val ≠ j.val) ∨ (b' ≠ b ∧ (e b').val ≤ q) then 1 else 0) =
      (c b - 1) + ∑ m : Fin q, c (e.symm ⟨m.val + 1, by omega⟩) := by
  have hinner : ∀ b' : Fin (2 * q), (∑ j' : Fin (c b'),
      if (b' = b ∧ j'.val ≠ j.val) ∨ (b' ≠ b ∧ (e b').val ≤ q) then 1 else 0) =
      if b' = b then c b - 1 else if (e b').val ≤ q then c b' else 0 := fun b' ↦ by
    by_cases hbb : b' = b
    · subst hbb; simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, ↓reduceIte]
      rw [← Finset.card_filter, show (Finset.univ.filter fun j' : Fin (c b') ↦
          ¬ j'.val = j.val) = Finset.univ.erase j from by ext j'; simp [Fin.ext_iff, ne_comm],
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    · simp only [hbb, ne_eq, not_false_eq_true, true_and, false_and, false_or, ↓reduceIte]
      split_ifs <;> simp
  simp_rw [hinner]
  rw [Fintype.sum_equiv e _
    (fun t ↦ if t = 0 then c b - 1 else if t.val ≤ q then c (e.symm t) else 0)
    (fun b' ↦ by simp [← he0, e.apply_eq_iff_eq, e.symm_apply_apply]),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * q)))]
  simp only [↓reduceIte]; congr 1
  have hrest : (Finset.univ.erase (0 : Fin (2 * q))).sum
      (fun t ↦ if t = 0 then c b - 1 else if t.val ≤ q then c (e.symm t) else 0) =
      ((Finset.univ.erase (0 : Fin (2 * q))).filter (fun t ↦ t.val ≤ q)).sum
        (fun t ↦ c (e.symm t)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ ht ↦ by simp [(Finset.mem_erase.mp ht).1]
  rw [hrest]; symm
  refine Finset.sum_bij (fun (m : Fin q) _ ↦ (⟨m.val + 1, by omega⟩ : Fin (2 * q)))
    (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩, by dsimp; omega⟩)
    (fun m₁ _ m₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨ht0, hle⟩
      have hpos : 0 < t.val := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp ht0).1 (Fin.ext h0)
      exact ⟨⟨t.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

private def finSubEquiv {n : ℕ} [NeZero n] (b : Fin n) : Fin n ≃ Fin n :=
  ⟨fun t ↦ b - t, fun t ↦ b - t, fun t ↦ sub_sub_cancel b t, fun t ↦ sub_sub_cancel b t⟩

private lemma ncard_closerSet_inl_common {q : ℕ} {c : Fin (2 * q) → ℕ} [NeZero (2 * q)]
    (u b : Fin (2 * q)) (j : Fin (c b)) (P : Fin (2 * q) → Prop) (f : Fin (2 * q) ≃ Fin (2 * q))
    (subEq : {t : Fin (2 * q) // P t} ≃ Fin q) (e : Fin (2 * q) ≃ Fin (2 * q)) (he0 : e b = 0)
    (hmem : ∀ x : ChainVertex q c, x ∈ (circularChainGraph q c).closerSet (.inl u) (.inr ⟨b, j⟩) ↔
      match x with
      | .inl i => P (f i)
      | .inr ⟨b', j'⟩ => (b' = b ∧ j'.val ≠ j.val) ∨ (b' ≠ b ∧ (e b').val ≤ q)) :
    ((circularChainGraph q c).closerSet (.inl u) (.inr ⟨b, j⟩)).ncard =
      q + (c b - 1) + ∑ m : Fin q, c (e.symm ⟨m.val + 1, by omega⟩) := by
  classical
  have hset : (circularChainGraph q c).closerSet (.inl u) (.inr ⟨b, j⟩) =
      ((Finset.univ.filter fun x ↦
        x ∈ (circularChainGraph q c).closerSet (.inl u) (.inr ⟨b, j⟩) : Finset _) : Set _) := by
    ext; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp_rw [hmem]
  have hhalf : (∑ i : Fin (2 * q), if P (f i) then 1 else 0) = q := by
    rw [Fintype.sum_equiv f _ (fun t ↦ if P t then 1 else 0) (fun _ ↦ rfl), ← Finset.card_filter,
      ← Fintype.card_subtype, Fintype.card_congr subEq, Fintype.card_fin]
  rw [hhalf, sum_block_window c b j e he0, add_assoc]

private lemma ncard_closerSet_inl_self {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) (b : Fin (2 * q)) (j : Fin (c b)) :
    ((circularChainGraph q c).closerSet (.inl b) (.inr ⟨b, j⟩)).ncard =
      q + (c b - 1) + ∑ m : Fin q, c (b - ⟨m.val + 1, by omega⟩) := by
  have : NeZero (2 * q) := ⟨by omega⟩
  exact ncard_closerSet_inl_common b b j (fun t ↦ t.val < q) (finSubEquiv b)
    ⟨fun t ↦ ⟨t.1.val, t.2⟩, fun k ↦ ⟨⟨k.val, by omega⟩, k.isLt⟩,
      fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
    (finSubEquiv b) (sub_self b) (mem_closerSet_inl_self_iff hq hc b j)

private lemma ncard_closerSet_inl_succ {q : ℕ} {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) [NeZero (2 * q)] (hc : ∀ b, 0 < c b) (b : Fin (2 * q)) (j : Fin (c b)) :
    ((circularChainGraph q c).closerSet (.inl (b + 1)) (.inr ⟨b, j⟩)).ncard =
      q + (c b - 1) + ∑ m : Fin q, c (b + ⟨m.val + 1, by omega⟩) :=
  ncard_closerSet_inl_common (b + 1) b j (fun t ↦ q ≤ t.val) (finSubEquiv b)
    ⟨fun t ↦ ⟨t.1.val - q, by omega⟩, fun k ↦ ⟨⟨k.val + q, by omega⟩, by dsimp; omega⟩,
      fun _ ↦ by ext; dsimp; omega, fun _ ↦ by ext; dsimp; omega⟩
    ⟨fun b' ↦ b' - b, fun t ↦ b + t, fun b' ↦ add_sub_cancel b b', fun t ↦ add_sub_cancel_left b t⟩
    (sub_self b) (mem_closerSet_inl_succ_iff hq hc b j)

private lemma circularChainGraph_isKSTI {q K : ℕ} (N : ℕ) {c : Fin (2 * q) → ℕ}
    (hq : 2 ≤ q) (hc : ∀ b, 0 < c b) (hk : 1 ≤ K)
    (h2N : Fintype.card (ChainVertex q c) + K = 2 * N)
    (hleft : ∀ (i b : Fin (2 * q)) (j : Fin (c b)),
      (circularChainGraph q c).Adj (.inl i) (.inr ⟨b, j⟩) →
        ((circularChainGraph q c).closerSet (.inl i) (.inr ⟨b, j⟩)).ncard = N) :
    IsKSTI (circularChainGraph q c) K := by
  have hconn := circularChainGraph_connected hq hc
  have hbip := circularChainGraph_isBipartite q c
  refine (isKSTI_def _ _).mpr ⟨hconn, circularChainGraph_nontrivial hq, hk, ?_⟩
  have hstep : ∀ (i : Fin (2 * q)) (v : Σ b : Fin (2 * q), Fin (c b)),
      (circularChainGraph q c).Adj (.inl i) (.inr v) →
        transmissionImbalance (circularChainGraph q c) (.inl i) (.inr v) = K := by
    rintro i ⟨b, j⟩ hadj; rw [entringer_transmissionImbalance hconn hbip hadj]
    have hsum := Connected.ncard_closerSet_add_ncard_closerSet_eq_of_isBipartite_of_adj
      hconn hbip hadj
    have hnl := hleft i b j hadj
    rw [Nat.dist]; omega
  rintro (i | ⟨b, j⟩) (i' | ⟨b', j'⟩) hadj
  · exact hadj.elim
  · exact hstep i ⟨b', j'⟩ hadj
  · rw [transmissionImbalance_comm]; exact hstep i' ⟨b, j⟩ hadj.symm
  · exact hadj.elim

end CircularChainHelpers

/-! ### Circular $K_{2,p}$-Chain Family $\Gamma_{p,q}$ -/

section GammaFamily

/-- The circular $K_{2,p}$-chain graph $\Gamma_{p,q}$ on
`Fin (2 * q) ⊕ (Fin (2 * q) × Fin p)`, formed by attaching $2q$ copies of $K_{2,p}$ in a
cycle (`inl i` corresponds to $v_{i+1}$ and `inr (b, j)` corresponds to $w_{b+1, j+1}$). -/
def gammaGraph (p q : ℕ) : SimpleGraph (Fin (2 * q) ⊕ (Fin (2 * q) × Fin p)) where
  Adj u v := match u, v with
    | .inl i, .inr (b, _) => b = i ∨ (b.val + 1) % (2 * q) = i.val
    | .inr (b, _), .inl i => b = i ∨ (b.val + 1) % (2 * q) = i.val
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | ⟨_, _⟩ <;> exact h⟩

/-- Adjacency characterization of `gammaGraph`. -/
@[simp, grind =] theorem gammaGraph_adj {p q : ℕ}
    {u v : Fin (2 * q) ⊕ (Fin (2 * q) × Fin p)} :
    (gammaGraph p q).Adj u v ↔ match u, v with
      | .inl i, .inr (b, _) => b = i ∨ (b.val + 1) % (2 * q) = i.val
      | .inr (b, _), .inl i => b = i ∨ (b.val + 1) % (2 * q) = i.val
      | _, _ => False := Iff.rfl

/-- Decidable adjacency for `gammaGraph`. -/
instance instDecidableRelGammaGraphAdj (p q : ℕ) : DecidableRel (gammaGraph p q).Adj
  | .inl _, .inl _ => decidable_of_iff False (by simp)
  | .inl i, .inr (b, _) => decidable_of_iff (b = i ∨ (b.val + 1) % (2 * q) = i.val) (by simp)
  | .inr (b, _), .inl i => decidable_of_iff (b = i ∨ (b.val + 1) % (2 * q) = i.val) (by simp)
  | .inr _, .inr _ => decidable_of_iff False (by simp)

private def gammaChainIso (p q : ℕ) : gammaGraph p q ≃g circularChainGraph q (fun _ ↦ p) where
  toFun | .inl i => .inl i | .inr (b, j) => .inr ⟨b, j⟩
  invFun | .inl i => .inl i | .inr ⟨b, j⟩ => .inr (b, j)
  left_inv := by rintro (i | ⟨b, j⟩) <;> rfl
  right_inv := by rintro (i | ⟨b, j⟩) <;> rfl
  map_rel_iff' := by
    rintro (i | ⟨b, j⟩) (i' | ⟨b', j'⟩) <;> simp [gammaGraph_adj, circularChainGraph_adj]

/-- For `2 ≤ p` and `2 ≤ q`, `gammaGraph p q` is a `(2 * p - 2)`-STI graph. -/
theorem isKSTI_gammaGraph {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    IsKSTI (gammaGraph p q) (2 * p - 2) := by
  refine (Iso.isKSTI_iff (gammaChainIso p q) (2 * p - 2)).mpr ?_
  have : NeZero (2 * q) := ⟨by omega⟩
  have hc : ∀ b : Fin (2 * q), 0 < (fun _ : Fin (2 * q) ↦ p) b := fun _ ↦ by dsimp; omega
  have hcard : Fintype.card (ChainVertex q (fun _ ↦ p)) = 2 * q + 2 * q * p := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp [Fintype.card_fin, Finset.sum_const, smul_eq_mul]
  refine circularChainGraph_isKSTI (q + (p - 1) + q * p) hq hc (by omega) ?_ ?_
  · rw [hcard]; have hqp : 2 * q * p = q * p + q * p := by ring
    omega
  · intro i b j hadj; rw [circularChainGraph_adj_fin_iff hq] at hadj; rcases hadj with rfl | rfl
    · rw [ncard_closerSet_inl_self hq hc]; simp [Finset.sum_const, smul_eq_mul]
    · rw [ncard_closerSet_inl_succ hq hc]; simp [Finset.sum_const, smul_eq_mul]

end GammaFamily

/-! ### Alternating Circular $K_{2,p}$ / $K_{2,2}$-Chain Family $H_{p,q}$ -/

section HpqFamily

/-- The alternating circular chain graph $H_{p,q}$ on
`Fin (2 * q) ⊕ (Fin q × Fin p) ⊕ (Fin q × Fin 2)`, alternating $K_{2,p}$ and $K_{2,2}$ blocks
around a $2q$-vertex backbone (`inl i` corresponds to $v_{i+1}$, `inr (inl (r, j))` to
$w_{2r+1, j+1}$, and `inr (inr (r, j))` to $w_{2r+2, j+1}$). -/
def hpqGraph (p q : ℕ) : SimpleGraph (Fin (2 * q) ⊕ (Fin q × Fin p) ⊕ (Fin q × Fin 2)) where
  Adj u v := match u, v with
    | .inl i, .inr (.inl (r, _)) => i.val = 2 * r.val ∨ i.val = 2 * r.val + 1
    | .inr (.inl (r, _)), .inl i => i.val = 2 * r.val ∨ i.val = 2 * r.val + 1
    | .inl i, .inr (.inr (r, _)) => i.val = 2 * r.val + 1 ∨ i.val = (2 * r.val + 2) % (2 * q)
    | .inr (.inr (r, _)), .inl i => i.val = 2 * r.val + 1 ∨ i.val = (2 * r.val + 2) % (2 * q)
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> rcases v with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> exact h⟩

/-- Adjacency characterization of `hpqGraph`. -/
@[simp, grind =] theorem hpqGraph_adj {p q : ℕ}
    {u v : Fin (2 * q) ⊕ (Fin q × Fin p) ⊕ (Fin q × Fin 2)} :
    (hpqGraph p q).Adj u v ↔ match u, v with
      | .inl i, .inr (.inl (r, _)) => i.val = 2 * r.val ∨ i.val = 2 * r.val + 1
      | .inr (.inl (r, _)), .inl i => i.val = 2 * r.val ∨ i.val = 2 * r.val + 1
      | .inl i, .inr (.inr (r, _)) => i.val = 2 * r.val + 1 ∨ i.val = (2 * r.val + 2) % (2 * q)
      | .inr (.inr (r, _)), .inl i => i.val = 2 * r.val + 1 ∨ i.val = (2 * r.val + 2) % (2 * q)
      | _, _ => False := Iff.rfl

/-- Decidable adjacency for `hpqGraph`. -/
instance instDecidableRelHpqGraphAdj (p q : ℕ) : DecidableRel (hpqGraph p q).Adj
  | .inl _, .inl _ => decidable_of_iff False (by simp)
  | .inl i, .inr (.inl (r, _)) =>
      decidable_of_iff (i.val = 2 * r.val ∨ i.val = 2 * r.val + 1) (by simp)
  | .inr (.inl (r, _)), .inl i =>
      decidable_of_iff (i.val = 2 * r.val ∨ i.val = 2 * r.val + 1) (by simp)
  | .inl i, .inr (.inr (r, _)) =>
      decidable_of_iff (i.val = 2 * r.val + 1 ∨ i.val = (2 * r.val + 2) % (2 * q)) (by simp)
  | .inr (.inr (r, _)), .inl i =>
      decidable_of_iff (i.val = 2 * r.val + 1 ∨ i.val = (2 * r.val + 2) % (2 * q)) (by simp)
  | .inr _, .inr _ => decidable_of_iff False (by simp)

private def hpqCap (p q : ℕ) (b : Fin (2 * q)) : ℕ := if b.val % 2 = 0 then p else 2

private def hpqChainIso (p q : ℕ) : hpqGraph p q ≃g circularChainGraph q (hpqCap p q) where
  toFun
    | .inl i => .inl i
    | .inr (.inl (r, j)) => .inr ⟨⟨2 * r.val, by omega⟩, ⟨j.val, by simp [hpqCap]⟩⟩
    | .inr (.inr (r, j)) => .inr ⟨⟨2 * r.val + 1, by omega⟩,
        ⟨j.val, by simpa [hpqCap, show (2 * r.val + 1) % 2 ≠ 0 by omega] using j.isLt⟩⟩
  invFun
    | .inl i => .inl i
    | .inr ⟨b, j⟩ =>
        if h : b.val % 2 = 0 then
          .inr (.inl (⟨b.val / 2, by omega⟩, ⟨j.val, by simpa [hpqCap, h] using j.isLt⟩))
        else .inr (.inr (⟨b.val / 2, by omega⟩, ⟨j.val, by simpa [hpqCap, h] using j.isLt⟩))
  left_inv := by
    rintro (i | (⟨r, j⟩ | ⟨r, j⟩))
    · rfl
    · dsimp; simp only [show (2 * r.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 2; exact Prod.ext (Fin.ext (by simp)) rfl
    · dsimp; simp only [show (2 * r.val + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
      congr 2; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  right_inv := by
    rintro (i | ⟨b, j⟩)
    · rfl
    · dsimp; split_ifs with h <;>
      · dsimp; congr 1; exact Sigma.ext (Fin.ext (by dsimp; omega))
          ((Fin.heq_ext_iff (by simp [hpqCap, h])).mpr (by dsimp))
  map_rel_iff' := by
    have hstepEven : ∀ (i : Fin (2 * q)) (r : Fin q),
        ((⟨2 * r.val, by omega⟩ : Fin (2 * q)) = i ∨
          ((⟨2 * r.val, by omega⟩ : Fin (2 * q)).val + 1) % (2 * q) = i.val) ↔
          i.val = 2 * r.val ∨ i.val = 2 * r.val + 1 := fun i r ↦ by
      rw [Fin.ext_iff]; dsimp; rw [Nat.mod_eq_of_lt (by omega : 2 * r.val + 1 < 2 * q)]; omega
    have hstepOdd : ∀ (i : Fin (2 * q)) (r : Fin q),
        ((⟨2 * r.val + 1, by omega⟩ : Fin (2 * q)) = i ∨
          ((⟨2 * r.val + 1, by omega⟩ : Fin (2 * q)).val + 1) % (2 * q) = i.val) ↔
          i.val = 2 * r.val + 1 ∨ i.val = (2 * r.val + 2) % (2 * q) := fun i r ↦ by
      rw [Fin.ext_iff]; dsimp; rw [add_assoc]; omega
    rintro (i | (⟨r, j⟩ | ⟨r, j⟩)) (i' | (⟨r', j'⟩ | ⟨r', j'⟩)) <;>
      simp [hpqGraph_adj, circularChainGraph_adj, hstepEven, hstepOdd]

private def pairMulTwoEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun := fun (r, s) ↦ ⟨2 * r.val + s.val, by omega⟩
  invFun := fun b ↦ (⟨b.val / 2, by omega⟩, ⟨b.val % 2, by omega⟩)
  left_inv := fun (_, _) ↦ by ext <;> dsimp <;> omega
  right_inv := fun _ ↦ by ext; dsimp; omega

private lemma sum_hpqCap_even (p q : ℕ) : ∑ b : Fin (2 * q), hpqCap p q b = q * (p + 2) := by
  let e := pairMulTwoEquiv q
  rw [← Fintype.sum_equiv e (fun rs ↦ hpqCap p q (e rs)) (fun b ↦ hpqCap p q b) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hpair : ∀ r : Fin q, (∑ s : Fin 2, hpqCap p q (e (r, s))) = p + 2 := fun r ↦ by
    rw [Fin.sum_univ_two]; dsimp [hpqCap, e, pairMulTwoEquiv]; split_ifs <;> omega
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma sum_hpqCap_window (p k : ℕ) (b : Fin (2 * (2 * k + 1)))
    (dir : Fin (2 * (2 * k + 1)) → Fin (2 * (2 * k + 1)))
    (hparity : ∀ m : Fin (2 * k + 1),
      (dir ⟨m.val + 1, by omega⟩).val % 2 = (b.val + m.val + 1) % 2) :
    (∑ m : Fin (2 * k + 1), hpqCap p (2 * k + 1) (dir ⟨m.val + 1, by omega⟩)) =
      (if b.val % 2 = 0 then 2 else p) + k * (p + 2) := by
  simp_rw [show ∀ m : Fin (2 * k + 1), hpqCap p (2 * k + 1) (dir ⟨m.val + 1, by omega⟩) =
      if (b.val + m.val + 1) % 2 = 0 then p else 2 from fun m ↦ by simp [hpqCap, hparity m]]
  rw [Fin.sum_univ_succ]
  have hfirst : (if (b.val + (0 : Fin (2 * k + 1)).val + 1) % 2 = 0 then p else 2) =
      if b.val % 2 = 0 then 2 else p := by simp only [Fin.val_zero, add_zero]; split_ifs <;> omega
  rw [hfirst]; congr 1; let e := pairMulTwoEquiv k
  rw [← Fintype.sum_equiv e (fun js ↦ if (b.val + (e js).succ.val + 1) % 2 = 0 then p else 2)
    (fun m ↦ if (b.val + m.succ.val + 1) % 2 = 0 then p else 2) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hpair : ∀ j : Fin k, (∑ s : Fin 2,
      if (b.val + (e (j, s)).succ.val + 1) % 2 = 0 then p else 2) = p + 2 := fun j ↦ by
    rw [Fin.sum_univ_two, show (e (j, 0)).succ.val = 2 * j.val + 1 from rfl,
      show (e (j, 1)).succ.val = 2 * j.val + 2 from rfl]
    split_ifs <;> omega
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- For `2 ≤ p`, `3 ≤ q`, and `Odd q`, `hpqGraph p q` is a `p`-STI graph. -/
theorem isKSTI_hpqGraph {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) (hq_odd : Odd q) :
    IsKSTI (hpqGraph p q) p := by
  refine (Iso.isKSTI_iff (hpqChainIso p q) p).mpr ?_
  obtain ⟨k, rfl⟩ := hq_odd; have : NeZero (2 * (2 * k + 1)) := ⟨by omega⟩
  have hq2 : 2 ≤ 2 * k + 1 := by omega
  have hc : ∀ b, 0 < hpqCap p (2 * k + 1) b := fun b ↦ by dsimp [hpqCap]; split_ifs <;> omega
  have hcard : Fintype.card (ChainVertex (2 * k + 1) (hpqCap p (2 * k + 1))) =
      (2 * k + 1) * (p + 4) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]; rw [sum_hpqCap_even]; ring
  have hparSub : ∀ (b : Fin (2 * (2 * k + 1))) (m : Fin (2 * k + 1)),
      (b - (⟨m.val + 1, by omega⟩ : Fin (2 * (2 * k + 1)))).val % 2 = (b.val + m.val + 1) % 2 :=
    fun b m ↦ by
      rcases le_or_gt (⟨m.val + 1, by omega⟩ : Fin (2 * (2 * k + 1))) b with hle | hlt
      · rw [Fin.sub_val_of_le hle]; dsimp; have : m.val + 1 ≤ b.val := hle; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp; have : b.val < m.val + 1 := hlt; omega
  have hparAdd : ∀ (b : Fin (2 * (2 * k + 1))) (m : Fin (2 * k + 1)),
      (b + (⟨m.val + 1, by omega⟩ : Fin (2 * (2 * k + 1)))).val % 2 = (b.val + m.val + 1) % 2 :=
    fun b m ↦ by
      rw [Fin.val_add]; dsimp; rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 * k + 1))]; omega
  refine circularChainGraph_isKSTI (k * p + p + 4 * k + 2) hq2 hc (by omega)
    (by rw [hcard]; ring) ?_
  intro i b j hadj; rw [circularChainGraph_adj_fin_iff hq2] at hadj
  rcases hadj with rfl | rfl
  · rw [ncard_closerSet_inl_self hq2 hc, sum_hpqCap_window p k b (fun x ↦ b - x) (hparSub b)]
    by_cases hb : b.val % 2 = 0 <;> simp [hpqCap, hb] <;> ring_nf; omega
  · rw [ncard_closerSet_inl_succ hq2 hc, sum_hpqCap_window p k b (fun x ↦ b + x) (hparAdd b)]
    by_cases hb : b.val % 2 = 0 <;> simp [hpqCap, hb] <;> ring_nf; omega

end HpqFamily

end Papers.arxiv_2306_05699
