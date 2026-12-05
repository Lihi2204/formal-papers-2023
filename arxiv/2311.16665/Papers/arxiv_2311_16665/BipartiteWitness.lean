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

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Connected Cyclic Diamond Lower-Bound Family (`arXiv:2311.16665`, Figure `\ref{fig:bipartiet}`)

This module formalizes the connected, cyclic infinite family `(G_m, H_m)` from Figure
`\ref{fig:bipartiet}` (`main.tex`, lines 692–698,
`Plaatjes/Bipartietspotten.pdf`), parameterized by `m : ℕ` (`m ≥ 2` even, on `n = 4 * m + 3`
vertices):

* `Papers.arxiv_2311_16665.DiamondVert`: vertex type `(Fin m × Fin 4) ⊕ Fin 3` of cardinality
  `4 * m + 3`.
* `Papers.arxiv_2311_16665.diamondBipartite`: the bipartite graph `G` with `m` diamonds linked in
  a chain plus a 3-vertex degree-2 fork `(hub, leaf0, leaf1)` attached to the right end.
* `Papers.arxiv_2311_16665.diamondNonBipartite`: the non-bipartite graph `H` (when `m ≥ 2` is
  even) with `m` diamonds linked in a cycle via a 3-vertex bridge `(mid, redL, redR)`.
* `Papers.arxiv_2311_16665.diamondBipartite_connected`,
  `Papers.arxiv_2311_16665.diamondNonBipartite_connected`: both graphs are connected (`1 ≤ m`).
* `Papers.arxiv_2311_16665.not_isAcyclic_diamondBipartite`,
  `Papers.arxiv_2311_16665.not_isAcyclic_diamondNonBipartite`: both graphs contain cycles
  (`1 ≤ m`).
* `Papers.arxiv_2311_16665.isBipartite_diamondBipartite`,
  `Papers.arxiv_2311_16665.not_isBipartite_diamondNonBipartite`: `G` is bipartite for all `m`,
  while `H` is non-bipartite for all even `m ≥ 2`.
* `Papers.arxiv_2311_16665.hasCommonCards_diamondBipartite_diamondNonBipartite`: `G` and `H`
  share `2 * m + 2 = (n + 1) / 2` common cards for all `1 ≤ m`.
* `Papers.arxiv_2311_16665.not_isBipartite_isRecognizableFromCards_half_add_one`: for every
  `r ≥ 1`, bipartiteness on `8 * r + 3` vertices is not recognizable from `4 * r + 2` cards.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-- Vertex type for the `m`-diamond graphs in Figure `\ref{fig:bipartiet}` (`4 * m + 3` vertices):
`Sum.inl (j, p)` denotes the `p`-th vertex of diamond `j` (`0` = left spine, `1, 2` = wings,
`3` = right spine), and `Sum.inr k` denotes the 3 extra bridge/fork vertices. -/
abbrev DiamondVert (m : ℕ) : Type := (Fin m × Fin 4) ⊕ Fin 3

theorem card_diamondVert (m : ℕ) : Fintype.card (DiamondVert m) = 4 * m + 3 := by
  simp only [DiamondVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private def diamondChainAdj {m : ℕ} (u v : DiamondVert m) : Prop :=
  match u, v with
  | .inl (j₁, p₁), .inl (j₂, p₂) =>
    (j₁ = j₂ ∧ (((p₁ = 0 ∨ p₁ = 3) ∧ (p₂ = 1 ∨ p₂ = 2)) ∨
                ((p₂ = 0 ∨ p₂ = 3) ∧ (p₁ = 1 ∨ p₁ = 2)))) ∨
    (j₂.1 = j₁.1 + 1 ∧ p₁ = 3 ∧ p₂ = 0) ∨
    (j₁.1 = j₂.1 + 1 ∧ p₂ = 3 ∧ p₁ = 0)
  | _, _ => False

private lemma diamondChainAdj_symm {m : ℕ} {u v : DiamondVert m}
    (h : diamondChainAdj u v) : diamondChainAdj v u := by
  rcases u with ⟨j₁, p₁⟩ | k₁ <;> rcases v with ⟨j₂, p₂⟩ | k₂
  · simp only [diamondChainAdj] at h ⊢
    rcases h with ⟨rfl, h1 | h2⟩ | h | h
    · exact Or.inl ⟨rfl, Or.inr h1⟩
    · exact Or.inl ⟨rfl, Or.inl h2⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · exact h
  · exact h
  · exact h

private lemma diamondChainAdj_irrefl {m : ℕ} (u : DiamondVert m) : ¬ diamondChainAdj u u := by
  rcases u with ⟨j, p⟩ | k
  · fin_cases p <;> simp [diamondChainAdj]
  · simp [diamondChainAdj]

private def diamondBipAdj (m : ℕ) (u v : DiamondVert m) : Prop :=
  diamondChainAdj u v ∨
  (∃ j : Fin m, j.1 + 1 = m ∧
    ((u = .inl (j, 3) ∧ v = .inr 0) ∨ (v = .inl (j, 3) ∧ u = .inr 0))) ∨
  ((u = .inr 0 ∧ (v = .inr 1 ∨ v = .inr 2)) ∨ (v = .inr 0 ∧ (u = .inr 1 ∨ u = .inr 2)))

private def diamondNonBipAdj (m : ℕ) (u v : DiamondVert m) : Prop :=
  diamondChainAdj u v ∨
  (∃ j : Fin m, j.1 = 0 ∧
    ((u = .inl (j, 0) ∧ v = .inr 1) ∨ (v = .inl (j, 0) ∧ u = .inr 1))) ∨
  (∃ j : Fin m, j.1 + 1 = m ∧
    ((u = .inl (j, 3) ∧ v = .inr 2) ∨ (v = .inl (j, 3) ∧ u = .inr 2))) ∨
  ((u = .inr 0 ∧ (v = .inr 1 ∨ v = .inr 2)) ∨ (v = .inr 0 ∧ (u = .inr 1 ∨ u = .inr 2)))

/-- The bipartite `m`-diamond graph `G` from Figure `\ref{fig:bipartiet}` (`4 * m + 3` vertices):
`m` chained diamonds with a 3-vertex fork `(hub, leaf0, leaf1)` at the right end. -/
def diamondBipartite (m : ℕ) : SimpleGraph (DiamondVert m) where
  Adj := diamondBipAdj m
  symm := ⟨fun u v h ↦ by
    rcases h with h | ⟨j, hj, h1 | h2⟩ | (h1 | h2)
    · exact Or.inl (diamondChainAdj_symm h)
    · exact Or.inr (Or.inl ⟨j, hj, Or.inr h1⟩)
    · exact Or.inr (Or.inl ⟨j, hj, Or.inl h2⟩)
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inl h2))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨j, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact diamondChainAdj_irrefl u h
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · rw [h1] at h2; simp at h2
    · rw [h1] at h2; simp at h2
    · rw [h1] at h2; simp at h2
    · rw [h1] at h2; simp at h2⟩

/-- The non-bipartite `m`-diamond ring graph `H` from Figure `\ref{fig:bipartiet}` (`4 * m + 3`
vertices): `m` chained diamonds closed into a ring by `(redL, mid, redR)`. -/
def diamondNonBipartite (m : ℕ) : SimpleGraph (DiamondVert m) where
  Adj := diamondNonBipAdj m
  symm := ⟨fun u v h ↦ by
    rcases h with h | ⟨j, hj, h1 | h2⟩ | ⟨j, hj, h1 | h2⟩ | (h1 | h2)
    · exact Or.inl (diamondChainAdj_symm h)
    · exact Or.inr (Or.inl ⟨j, hj, Or.inr h1⟩)
    · exact Or.inr (Or.inl ⟨j, hj, Or.inl h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inl h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨j, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact diamondChainAdj_irrefl u h
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · rw [h1] at h2; simp at h2
    · rw [h1] at h2; simp at h2
    · rw [h1] at h2; simp at h2
    · rw [h1] at h2; simp at h2⟩

private lemma diamondBipAdj_inl_inl {m : ℕ} (j₁ j₂ : Fin m) (p₁ p₂ : Fin 4) :
    diamondBipAdj m (.inl (j₁, p₁)) (.inl (j₂, p₂)) ↔
      diamondChainAdj (.inl (j₁, p₁)) (.inl (j₂, p₂)) := by
  simp [diamondBipAdj]

private lemma diamondBipAdj_inl_inr {m : ℕ} (j : Fin m) (p : Fin 4) (k : Fin 3) :
    diamondBipAdj m (.inl (j, p)) (.inr k) ↔ j.1 + 1 = m ∧ p = 3 ∧ k = 0 := by
  simp only [diamondBipAdj, diamondChainAdj, false_or]
  constructor
  · rintro (⟨j', hj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hc, _⟩ | ⟨_, hc | hc⟩)
    · rcases Sum.inl.inj h1 with ⟨rfl, rfl⟩
      exact ⟨hj', rfl, Sum.inr.inj h2⟩
    · exact absurd h1 Sum.inr_ne_inl
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd hc Sum.inl_ne_inr
  · rintro ⟨hj, rfl, rfl⟩
    exact Or.inl ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩

private lemma diamondBipAdj_inr_inl {m : ℕ} (k : Fin 3) (j : Fin m) (p : Fin 4) :
    diamondBipAdj m (.inr k) (.inl (j, p)) ↔ j.1 + 1 = m ∧ p = 3 ∧ k = 0 := by
  simp only [diamondBipAdj, diamondChainAdj, false_or]
  constructor
  · rintro (⟨j', hj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, hc | hc⟩ | ⟨hc, _⟩)
    · exact absurd h1 Sum.inr_ne_inl
    · rcases Sum.inl.inj h1 with ⟨rfl, rfl⟩
      exact ⟨hj', rfl, Sum.inr.inj h2⟩
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd hc Sum.inl_ne_inr
  · rintro ⟨hj, rfl, rfl⟩
    exact Or.inl ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩

private lemma diamondBipAdj_inr_inr {m : ℕ} (k₁ k₂ : Fin 3) :
    diamondBipAdj m (.inr k₁) (.inr k₂) ↔
      (k₁ = 0 ∧ (k₂ = 1 ∨ k₂ = 2)) ∨ (k₂ = 0 ∧ (k₁ = 1 ∨ k₁ = 2)) := by
  simp [diamondBipAdj, diamondChainAdj]

private lemma diamondNonBipAdj_inl_inl {m : ℕ} (j₁ j₂ : Fin m) (p₁ p₂ : Fin 4) :
    diamondNonBipAdj m (.inl (j₁, p₁)) (.inl (j₂, p₂)) ↔
      diamondChainAdj (.inl (j₁, p₁)) (.inl (j₂, p₂)) := by
  simp [diamondNonBipAdj]

private lemma diamondNonBipAdj_inl_inr {m : ℕ} (j : Fin m) (p : Fin 4) (k : Fin 3) :
    diamondNonBipAdj m (.inl (j, p)) (.inr k) ↔
      (j.1 = 0 ∧ p = 0 ∧ k = 1) ∨ (j.1 + 1 = m ∧ p = 3 ∧ k = 2) := by
  simp only [diamondNonBipAdj, diamondChainAdj, false_or]
  constructor
  · rintro (⟨j', hj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j', hj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨hc, _⟩ | ⟨_, hc | hc⟩)
    · rcases Sum.inl.inj h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨hj', rfl, Sum.inr.inj h2⟩
    · exact absurd h1 Sum.inr_ne_inl
    · rcases Sum.inl.inj h1 with ⟨rfl, rfl⟩; exact Or.inr ⟨hj', rfl, Sum.inr.inj h2⟩
    · exact absurd h1 Sum.inr_ne_inl
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd hc Sum.inl_ne_inr
  · rintro (⟨hj, rfl, rfl⟩ | ⟨hj, rfl, rfl⟩)
    · exact Or.inl ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩)

private lemma diamondNonBipAdj_inr_inl {m : ℕ} (k : Fin 3) (j : Fin m) (p : Fin 4) :
    diamondNonBipAdj m (.inr k) (.inl (j, p)) ↔
      (j.1 = 0 ∧ p = 0 ∧ k = 1) ∨ (j.1 + 1 = m ∧ p = 3 ∧ k = 2) := by
  simp only [diamondNonBipAdj, diamondChainAdj, false_or]
  constructor
  · rintro (⟨j', hj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j', hj', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨_, hc | hc⟩ | ⟨hc, _⟩)
    · exact absurd h1 Sum.inr_ne_inl
    · rcases Sum.inl.inj h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨hj', rfl, Sum.inr.inj h2⟩
    · exact absurd h1 Sum.inr_ne_inl
    · rcases Sum.inl.inj h1 with ⟨rfl, rfl⟩; exact Or.inr ⟨hj', rfl, Sum.inr.inj h2⟩
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd hc Sum.inl_ne_inr
  · rintro (⟨hj, rfl, rfl⟩ | ⟨hj, rfl, rfl⟩)
    · exact Or.inl ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩)

private lemma diamondNonBipAdj_inr_inr {m : ℕ} (k₁ k₂ : Fin 3) :
    diamondNonBipAdj m (.inr k₁) (.inr k₂) ↔
      (k₁ = 0 ∧ (k₂ = 1 ∨ k₂ = 2)) ∨ (k₂ = 0 ∧ (k₁ = 1 ∨ k₁ = 2)) := by
  simp [diamondNonBipAdj, diamondChainAdj]

private lemma chain_reachable {m : ℕ} (X : SimpleGraph (DiamondVert m))
    (hchain : ∀ u v, diamondChainAdj u v → X.Adj u v) (hm : 1 ≤ m) :
    ∀ k (hk : k < m) (p : Fin 4),
      X.Reachable (Sum.inl (⟨0, hm⟩, 0)) (Sum.inl (⟨k, hk⟩, p)) := by
  intro k
  induction k with
  | zero =>
    intro hk p
    have h01 : X.Adj (Sum.inl (⟨0, hm⟩, 0)) (Sum.inl (⟨0, hk⟩, 1)) :=
      hchain _ _ (Or.inl ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩)
    have h13 : X.Adj (Sum.inl (⟨0, hk⟩, 1)) (Sum.inl (⟨0, hk⟩, 3)) :=
      hchain _ _ (Or.inl ⟨rfl, Or.inr ⟨Or.inr rfl, Or.inl rfl⟩⟩)
    have h02 : X.Adj (Sum.inl (⟨0, hm⟩, 0)) (Sum.inl (⟨0, hk⟩, 2)) :=
      hchain _ _ (Or.inl ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩)
    fin_cases p
    · exact Reachable.rfl
    · exact h01.reachable
    · exact h02.reachable
    · exact h01.reachable.trans h13.reachable
  | succ k ih =>
    intro hk p
    have hk0 : k < m := Nat.lt_of_succ_lt hk
    have h_to_r : X.Reachable (Sum.inl (⟨0, hm⟩, 0)) (Sum.inl (⟨k, hk0⟩, 3)) := ih hk0 3
    have h_step : X.Adj (Sum.inl (⟨k, hk0⟩, 3)) (Sum.inl (⟨k + 1, hk⟩, 0)) :=
      hchain _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have h_l : X.Reachable (Sum.inl (⟨0, hm⟩, 0)) (Sum.inl (⟨k + 1, hk⟩, 0)) :=
      h_to_r.trans h_step.reachable
    have h01 : X.Adj (Sum.inl (⟨k + 1, hk⟩, 0)) (Sum.inl (⟨k + 1, hk⟩, 1)) :=
      hchain _ _ (Or.inl ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩)
    have h13 : X.Adj (Sum.inl (⟨k + 1, hk⟩, 1)) (Sum.inl (⟨k + 1, hk⟩, 3)) :=
      hchain _ _ (Or.inl ⟨rfl, Or.inr ⟨Or.inr rfl, Or.inl rfl⟩⟩)
    have h02 : X.Adj (Sum.inl (⟨k + 1, hk⟩, 0)) (Sum.inl (⟨k + 1, hk⟩, 2)) :=
      hchain _ _ (Or.inl ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩)
    fin_cases p
    · exact h_l
    · exact h_l.trans h01.reachable
    · exact h_l.trans h02.reachable
    · exact h_l.trans (h01.reachable.trans h13.reachable)

/-- For all `1 ≤ m`, `diamondBipartite m` is connected. -/
theorem diamondBipartite_connected {m : ℕ} (hm : 1 ≤ m) :
    (diamondBipartite m).Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨.inr 0⟩⟩
  suffices h0 : ∀ w : DiamondVert m,
      (diamondBipartite m).Reachable (Sum.inl (⟨0, hm⟩, 0)) w from (h0 u).symm.trans (h0 v)
  intro w
  rcases w with ⟨⟨k, hk⟩, p⟩ | q
  · exact chain_reachable (diamondBipartite m) (fun _ _ h ↦ Or.inl h) hm k hk p
  · have h_end := chain_reachable (diamondBipartite m) (fun _ _ h ↦ Or.inl h) hm (m - 1)
      (Nat.sub_lt hm zero_lt_one) 3
    have h_hub : (diamondBipartite m).Adj (Sum.inl (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, 3))
        (.inr 0) :=
      Or.inr (Or.inl ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)
    have h_01 : (diamondBipartite m).Adj (.inr 0) (.inr 1) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have h_02 : (diamondBipartite m).Adj (.inr 0) (.inr 2) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    fin_cases q
    · exact h_end.trans h_hub.reachable
    · exact h_end.trans (h_hub.reachable.trans h_01.reachable)
    · exact h_end.trans (h_hub.reachable.trans h_02.reachable)

/-- For all `1 ≤ m`, `diamondNonBipartite m` is connected. -/
theorem diamondNonBipartite_connected {m : ℕ} (hm : 1 ≤ m) :
    (diamondNonBipartite m).Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨.inr 0⟩⟩
  suffices h0 : ∀ w : DiamondVert m,
      (diamondNonBipartite m).Reachable (Sum.inl (⟨0, hm⟩, 0)) w from (h0 u).symm.trans (h0 v)
  intro w
  rcases w with ⟨⟨k, hk⟩, p⟩ | q
  · exact chain_reachable (diamondNonBipartite m) (fun _ _ h ↦ Or.inl h) hm k hk p
  · have h_redL : (diamondNonBipartite m).Adj (Sum.inl (⟨0, hm⟩, 0)) (.inr 1) :=
      Or.inr (Or.inl ⟨⟨0, hm⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    have h_mid : (diamondNonBipartite m).Adj (.inr 1) (.inr 0) :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
    have h_redR : (diamondNonBipartite m).Adj (.inr 0) (.inr 2) :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
    fin_cases q
    · exact h_redL.reachable.trans h_mid.reachable
    · exact h_redL.reachable
    · exact h_redL.reachable.trans (h_mid.reachable.trans h_redR.reachable)

private lemma not_isAcyclic_of_chain {m : ℕ} (X : SimpleGraph (DiamondVert m))
    (hchain : ∀ u v, diamondChainAdj u v → X.Adj u v) (hm : 1 ≤ m) :
    ¬ X.IsAcyclic := by
  intro hacyc
  let a : DiamondVert m := .inl (⟨0, hm⟩, 0)
  let b : DiamondVert m := .inl (⟨0, hm⟩, 1)
  let c : DiamondVert m := .inl (⟨0, hm⟩, 3)
  let d : DiamondVert m := .inl (⟨0, hm⟩, 2)
  have hab : X.Adj a b := hchain _ _ (Or.inl ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩)
  have hbc : X.Adj b c := hchain _ _ (Or.inl ⟨rfl, Or.inr ⟨Or.inr rfl, Or.inl rfl⟩⟩)
  have hcd : X.Adj c d := hchain _ _ (Or.inl ⟨rfl, Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩)
  have hda : X.Adj d a := hchain _ _ (Or.inl ⟨rfl, Or.inr ⟨Or.inl rfl, Or.inr rfl⟩⟩)
  let cyc : X.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hcyc : cyc.IsCycle :=
    Walk.IsCycle.mk
      (Walk.IsCircuit.mk
        (Walk.IsTrail.mk (by simp [cyc, a, b, c, d]))
        (by simp [cyc]))
      (by simp [cyc, a, b, c, d])
  exact hacyc cyc hcyc

/-- For all `1 ≤ m`, `diamondBipartite m` contains a cycle (hence is not acyclic). -/
theorem not_isAcyclic_diamondBipartite {m : ℕ} (hm : 1 ≤ m) :
    ¬ (diamondBipartite m).IsAcyclic :=
  not_isAcyclic_of_chain (diamondBipartite m) (fun _ _ h ↦ Or.inl h) hm

/-- For all `1 ≤ m`, `diamondNonBipartite m` contains a cycle (hence is not acyclic). -/
theorem not_isAcyclic_diamondNonBipartite {m : ℕ} (hm : 1 ≤ m) :
    ¬ (diamondNonBipartite m).IsAcyclic :=
  not_isAcyclic_of_chain (diamondNonBipartite m) (fun _ _ h ↦ Or.inl h) hm

/-- For every `m`, `diamondBipartite m` is bipartite. -/
theorem isBipartite_diamondBipartite (m : ℕ) : (diamondBipartite m).IsBipartite := by
  let col : DiamondVert m → Fin 2 := fun u ↦ match u with
    | .inl (j, p) =>
      if p = 0 ∨ p = 3 then ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩
      else ⟨(j.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩
    | .inr k =>
      if k = 0 then ⟨m % 2, Nat.mod_lt _ (by omega)⟩
      else ⟨(m + 1) % 2, Nat.mod_lt _ (by omega)⟩
  refine ⟨SimpleGraph.Coloring.mk col fun {u v} huv heq ↦ ?_⟩
  have hval : (col u).1 = (col v).1 := congrArg Fin.val heq
  rcases huv with h | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
  · rcases u with ⟨j₁, p₁⟩ | k₁ <;> rcases v with ⟨j₂, p₂⟩ | k₂
    · simp only [diamondChainAdj] at h
      rcases h with ⟨rfl, h1 | h2⟩ | ⟨hj, rfl, rfl⟩ | ⟨hj, rfl, rfl⟩
      · fin_cases p₁ <;> fin_cases p₂ <;> simp [col] at hval h1 <;> omega
      · fin_cases p₁ <;> fin_cases p₂ <;> simp [col] at hval h2 <;> omega
      · simp [col] at hval; omega
      · simp [col] at hval; omega
    · exact h
    · exact h
    · exact h
  · simp [col] at hval; omega
  · simp [col] at hval; omega
  · simp [col] at hval; omega
  · simp [col] at hval; omega
  · simp [col] at hval; omega
  · simp [col] at hval; omega

/-- For every even `m ≥ 2`, `diamondNonBipartite m` is not bipartite. -/
theorem not_isBipartite_diamondNonBipartite {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    ¬ (diamondNonBipartite m).IsBipartite := by
  rintro ⟨c⟩
  have fin2_ne_trans : ∀ {a b x : Fin 2}, a ≠ x → b ≠ x → a = b := by
    intro a b x h1 h2; fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
  have hspine_eq : ∀ j : Fin m, c (.inl (j, 0)) = c (.inl (j, 3)) := fun j ↦ by
    have h01 : (diamondNonBipartite m).Adj (.inl (j, 0)) (.inl (j, 1)) :=
      Or.inl (Or.inl ⟨rfl, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩)
    have h31 : (diamondNonBipartite m).Adj (.inl (j, 3)) (.inl (j, 1)) :=
      Or.inl (Or.inl ⟨rfl, Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩)
    exact fin2_ne_trans (c.valid h01) (c.valid h31)
  have hm0 : 0 < m := by omega
  have hparity : ∀ k (hk : k < m),
      (c (.inl (⟨k, hk⟩, 0))).1 = ((c (.inl (⟨0, hm0⟩, 0))).1 + k) % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Nat.add_zero]
      exact (Nat.mod_eq_of_lt (c (.inl (⟨0, hm0⟩, 0))).2).symm
    | succ k ih =>
      intro hk
      have hk0 : k < m := Nat.lt_of_succ_lt hk
      have ihk := ih hk0
      have hadj : (diamondNonBipartite m).Adj (.inl (⟨k, hk0⟩, 3)) (.inl (⟨k + 1, hk⟩, 0)) :=
        Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have hne : c (.inl (⟨k, hk0⟩, 0)) ≠ c (.inl (⟨k + 1, hk⟩, 0)) := by
        rw [hspine_eq ⟨k, hk0⟩]; exact c.valid hadj
      have hne_val : (c (.inl (⟨k, hk0⟩, 0))).1 ≠ (c (.inl (⟨k + 1, hk⟩, 0))).1 :=
        Fin.val_injective.ne hne
      have h1 := (c (.inl (⟨k, hk0⟩, 0))).2
      have h2 := (c (.inl (⟨k + 1, hk⟩, 0))).2
      omega
  have hm1 : m - 1 < m := Nat.sub_lt hm0 zero_lt_one
  have hlast_ne_first : c (.inl (⟨m - 1, hm1⟩, 3)) ≠ c (.inl (⟨0, hm0⟩, 0)) := by
    rw [← hspine_eq ⟨m - 1, hm1⟩]
    intro heq
    have hval := congrArg Fin.val heq
    rw [hparity (m - 1) hm1] at hval
    obtain ⟨r, hr⟩ := heven
    have hlt := (c (.inl (⟨0, hm0⟩, 0))).2
    omega
  have hredL : c (.inl (⟨0, hm0⟩, 0)) ≠ c (.inr 1) :=
    c.valid (Or.inr (Or.inl ⟨⟨0, hm0⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩))
  have hred_eq : c (.inr 1) = c (.inr 2) :=
    fin2_ne_trans
      (c.valid (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))))
      (c.valid (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))))
  have hredR : c (.inl (⟨m - 1, hm1⟩, 3)) ≠ c (.inr 2) :=
    c.valid (Or.inr (Or.inr (Or.inl ⟨⟨m - 1, hm1⟩, by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩)))
  exact hlast_ne_first (fin2_ne_trans (hred_eq ▸ hredR) hredL)

private lemma iso_deleteVertex_of_iso {U W : Type*} {X : SimpleGraph U} {Y : SimpleGraph W}
    (e : X ≃g Y) {u : U} {w : W} (huw : e u = w) :
    Nonempty (X.deleteVertex u ≃g Y.deleteVertex w) := by
  refine ⟨⟨⟨fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective (h.trans huw.symm))⟩,
    fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (by simpa [← huw] using congrArg e h)⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
    fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩, ?_⟩⟩
  intro x₁ x₂
  exact e.map_rel_iff

private def swapLeafFun (m : ℕ) (u : DiamondVert m) : DiamondVert m :=
  match u with
  | .inr 1 => .inr 2
  | .inr 2 => .inr 1
  | _ => u

private def swapLeafIso (m : ℕ) : diamondBipartite m ≃g diamondBipartite m where
  toFun := swapLeafFun m
  invFun := swapLeafFun m
  left_inv u := by
    rcases u with ⟨j, p⟩ | k
    · rfl
    · fin_cases k <;> rfl
  right_inv u := by
    rcases u with ⟨j, p⟩ | k
    · rfl
    · fin_cases k <;> rfl
  map_rel_iff' {u v} := by
    change diamondBipAdj m (swapLeafFun m u) (swapLeafFun m v) ↔ diamondBipAdj m u v
    rcases u with ⟨j₁, p₁⟩ | k₁ <;> rcases v with ⟨j₂, p₂⟩ | k₂
    · rfl
    · fin_cases k₂
      · rfl
      · simp [swapLeafFun, diamondBipAdj_inl_inr]
      · simp [swapLeafFun, diamondBipAdj_inl_inr]
    · fin_cases k₁
      · rfl
      · simp [swapLeafFun, diamondBipAdj_inr_inl]
      · simp [swapLeafFun, diamondBipAdj_inr_inl]
    · fin_cases k₁ <;> fin_cases k₂ <;> simp [swapLeafFun, diamondBipAdj_inr_inr]

private def flipWingsFun (m : ℕ) (u : DiamondVert m) : DiamondVert m :=
  match u with
  | .inl (j, 1) => .inl (j, 2)
  | .inl (j, 2) => .inl (j, 1)
  | _ => u

private def flipWingsIso (m : ℕ) : diamondBipartite m ≃g diamondBipartite m where
  toFun := flipWingsFun m
  invFun := flipWingsFun m
  left_inv u := by
    rcases u with ⟨j, p⟩ | k
    · fin_cases p <;> rfl
    · rfl
  right_inv u := by
    rcases u with ⟨j, p⟩ | k
    · fin_cases p <;> rfl
    · rfl
  map_rel_iff' {u v} := by
    change diamondBipAdj m (flipWingsFun m u) (flipWingsFun m v) ↔ diamondBipAdj m u v
    rcases u with ⟨j₁, p₁⟩ | k₁ <;> rcases v with ⟨j₂, p₂⟩ | k₂
    · fin_cases p₁ <;> fin_cases p₂ <;>
        simp [flipWingsFun, diamondBipAdj_inl_inl, diamondChainAdj]
    · fin_cases p₁ <;> fin_cases k₂ <;> simp [flipWingsFun, diamondBipAdj_inl_inr]
    · fin_cases k₁ <;> fin_cases p₂ <;> simp [flipWingsFun, diamondBipAdj_inr_inl]
    · fin_cases k₁ <;> fin_cases k₂ <;> simp [flipWingsFun, diamondBipAdj_inr_inr]

private def swap03 (p : Fin 4) : Fin 4 :=
  match p with
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | 3 => 0

private lemma swap03_swap03 (p : Fin 4) : swap03 (swap03 p) = p := by
  fin_cases p <;> rfl

private lemma swap03_eq_zero {p : Fin 4} : swap03 p = 0 ↔ p = 3 := by fin_cases p <;> decide
private lemma swap03_eq_three {p : Fin 4} : swap03 p = 3 ↔ p = 0 := by fin_cases p <;> decide
private lemma swap03_eq_one {p : Fin 4} : swap03 p = 1 ↔ p = 1 := by fin_cases p <;> decide
private lemma swap03_eq_two {p : Fin 4} : swap03 p = 2 ↔ p = 2 := by fin_cases p <;> decide

private def reflectFun (m : ℕ) (u : DiamondVert m) : DiamondVert m :=
  match u with
  | .inl (j, p) => .inl (⟨m - 1 - j.1, by have := j.2; omega⟩, swap03 p)
  | .inr 0 => .inr 0
  | .inr 1 => .inr 2
  | .inr 2 => .inr 1

private lemma reflectFun_invol (m : ℕ) (u : DiamondVert m) :
    reflectFun m (reflectFun m u) = u := by
  rcases u with ⟨j, p⟩ | k
  · have hj := j.2
    simp only [reflectFun, swap03_swap03, Sum.inl.injEq, Prod.mk.injEq, and_true]
    exact Fin.ext (by dsimp; omega)
  · fin_cases k <;> rfl

private lemma diamondChainAdj_swap03 {m : ℕ} (j₁ j₂ j₁' j₂' : Fin m)
    (hrev : j₁' = j₂' ↔ j₁ = j₂)
    (hstep₁ : j₂'.1 = j₁'.1 + 1 ↔ j₁.1 = j₂.1 + 1)
    (hstep₂ : j₁'.1 = j₂'.1 + 1 ↔ j₂.1 = j₁.1 + 1) (p₁ p₂ : Fin 4) :
    diamondChainAdj (.inl (j₁', swap03 p₁)) (.inl (j₂', swap03 p₂)) ↔
      diamondChainAdj (.inl (j₁, p₁)) (.inl (j₂, p₂)) := by
  simp only [diamondChainAdj, swap03_eq_zero, swap03_eq_three, swap03_eq_one, swap03_eq_two,
    hrev, hstep₁, hstep₂]
  constructor
  · rintro (⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl ⟨h1.symm, h2⟩⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨h1.symm, h2⟩⟩
    · exact Or.inr (Or.inr ⟨h1, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨h1, rfl, rfl⟩)
  · rintro (⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl ⟨h1.symm, h2⟩⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨h1.symm, h2⟩⟩
    · exact Or.inr (Or.inr ⟨h1, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨h1, rfl, rfl⟩)

private def reflectIso (m : ℕ) : diamondNonBipartite m ≃g diamondNonBipartite m where
  toFun := reflectFun m
  invFun := reflectFun m
  left_inv := reflectFun_invol m
  right_inv := reflectFun_invol m
  map_rel_iff' {u v} := by
    change diamondNonBipAdj m (reflectFun m u) (reflectFun m v) ↔ diamondNonBipAdj m u v
    rcases u with ⟨j₁, p₁⟩ | k₁ <;> rcases v with ⟨j₂, p₂⟩ | k₂
    · have hj₁ := j₁.2; have hj₂ := j₂.2
      simp only [reflectFun, diamondNonBipAdj_inl_inl]
      refine diamondChainAdj_swap03 j₁ j₂ ⟨m - 1 - j₁.1, by omega⟩ ⟨m - 1 - j₂.1, by omega⟩
        ?_ ?_ ?_ p₁ p₂ <;> simp only [Fin.ext_iff] <;> omega
    · have hj₁ := j₁.2
      fin_cases k₂ <;> simp [reflectFun, diamondNonBipAdj_inl_inr, swap03_eq_zero,
        swap03_eq_three] <;> omega
    · have hj₂ := j₂.2
      fin_cases k₁ <;> simp [reflectFun, diamondNonBipAdj_inr_inl, swap03_eq_zero,
        swap03_eq_three] <;> omega
    · fin_cases k₁ <;> fin_cases k₂ <;> simp [reflectFun, diamondNonBipAdj_inr_inr]

private def leaf0RedLFun (m : ℕ) (u : DiamondVert m) : DiamondVert m :=
  match u with
  | .inr 0 => .inr 2
  | .inr 2 => .inr 0
  | _ => u

private lemma iso_leaf0_redL (m : ℕ) :
    Nonempty ((diamondBipartite m).deleteVertex (.inr 1) ≃g
      (diamondNonBipartite m).deleteVertex (.inr 1)) := by
  let e : DiamondVert m ≃ DiamondVert m :=
    ⟨leaf0RedLFun m, leaf0RedLFun m,
      fun u ↦ by
        rcases u with ⟨j, p⟩ | k
        · rfl
        · fin_cases k <;> rfl,
      fun u ↦ by
        rcases u with ⟨j, p⟩ | k
        · rfl
        · fin_cases k <;> rfl⟩
  have hmap : ∀ u : DiamondVert m, u ≠ .inr 1 ↔ e u ≠ .inr 1 := fun u ↦ by
    rcases u with ⟨j, p⟩ | k
    · simp [e, leaf0RedLFun]
    · fin_cases k <;> simp [e, leaf0RedLFun]
  refine ⟨⟨Equiv.subtypeEquiv e hmap, ?_⟩⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  change diamondNonBipAdj m (e u) (e v) ↔ diamondBipAdj m u v
  rw [Iff.comm]
  rcases u with ⟨j₁, p₁⟩ | k₁ <;> rcases v with ⟨j₂, p₂⟩ | k₂
  · simp [e, leaf0RedLFun, diamondBipAdj_inl_inl, diamondNonBipAdj_inl_inl]
  · fin_cases k₂
    · simp [e, leaf0RedLFun, diamondBipAdj_inl_inr, diamondNonBipAdj_inl_inr]
    · exact absurd rfl hv
    · simp [e, leaf0RedLFun, diamondBipAdj_inl_inr, diamondNonBipAdj_inl_inr]
  · fin_cases k₁
    · simp [e, leaf0RedLFun, diamondBipAdj_inr_inl, diamondNonBipAdj_inr_inl]
    · exact absurd rfl hu
    · simp [e, leaf0RedLFun, diamondBipAdj_inr_inl, diamondNonBipAdj_inr_inl]
  · fin_cases k₁ <;> fin_cases k₂ <;>
      simp [e, leaf0RedLFun, diamondBipAdj_inr_inr, diamondNonBipAdj_inr_inr] at hu hv ⊢

private def tauFun {m : ℕ} (j₀ : Fin m) (u : DiamondVert m) : DiamondVert m :=
  match u with
  | .inl (j, p) =>
    if h1 : j.1 < j₀.1 then
      .inl (⟨j₀.1 - 1 - j.1, by omega⟩, swap03 p)
    else if h2 : j.1 = j₀.1 then
      match p with
      | 0 => .inr 1
      | 1 => .inl (j₀, 0)
      | 2 => .inr 0
      | 3 => .inr 2
    else
      .inl (⟨m + j₀.1 - j.1, by have := j.2; have := j₀.2; omega⟩, swap03 p)
  | .inr 0 => .inl (j₀, 3)
  | .inr 1 => .inl (j₀, 1)
  | .inr 2 => .inl (j₀, 2)

private def tauInv {m : ℕ} (j₀ : Fin m) (v : DiamondVert m) : DiamondVert m :=
  match v with
  | .inl (j, p) =>
    if h1 : j.1 < j₀.1 then
      .inl (⟨j₀.1 - 1 - j.1, by omega⟩, swap03 p)
    else if h2 : j.1 = j₀.1 then
      match p with
      | 0 => .inl (j₀, 1)
      | 1 => .inr 1
      | 2 => .inr 2
      | 3 => .inr 0
    else
      .inl (⟨m + j₀.1 - j.1, by have := j.2; have := j₀.2; omega⟩, swap03 p)
  | .inr 0 => .inl (j₀, 2)
  | .inr 1 => .inl (j₀, 0)
  | .inr 2 => .inl (j₀, 3)

private lemma tauInv_tauFun {m : ℕ} (j₀ : Fin m) (u : DiamondVert m) :
    tauInv j₀ (tauFun j₀ u) = u := by
  rcases u with ⟨j, p⟩ | k
  · have hj := j.2; have hj₀ := j₀.2
    dsimp only [tauFun]
    split_ifs with h1 h2
    · dsimp only [tauInv]
      rw [dite_eq_left (by omega)]
      simp only [swap03_swap03]
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    · have hj_eq : j = j₀ := Fin.ext h2; subst hj_eq
      fin_cases p <;> simp [tauInv]
    · dsimp only [tauInv]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [swap03_swap03]
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  · fin_cases k <;> simp [tauFun, tauInv]

private lemma tauFun_tauInv {m : ℕ} (j₀ : Fin m) (v : DiamondVert m) :
    tauFun j₀ (tauInv j₀ v) = v := by
  rcases v with ⟨j, p⟩ | k
  · have hj := j.2; have hj₀ := j₀.2
    dsimp only [tauInv]
    split_ifs with h1 h2
    · dsimp only [tauFun]
      rw [dite_eq_left (by omega)]
      simp only [swap03_swap03]
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    · have hj_eq : j = j₀ := Fin.ext h2; subst hj_eq
      fin_cases p <;> simp [tauFun]
    · dsimp only [tauFun]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [swap03_swap03]
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  · fin_cases k <;> simp [tauInv, tauFun]

private lemma tauFun_lt_eq {m : ℕ} {j₀ j : Fin m} (hj : j.1 < j₀.1) (p : Fin 4) :
    tauFun j₀ (.inl (j, p)) = .inl (⟨j₀.1 - 1 - j.1, by omega⟩, swap03 p) :=
  dite_eq_left hj

private lemma tauFun_eq_eq {m : ℕ} (j₀ : Fin m) (p : Fin 4) :
    tauFun j₀ (.inl (j₀, p)) =
      match p with | 0 => .inr 1 | 1 => .inl (j₀, 0) | 2 => .inr 0 | 3 => .inr 2 := by
  simp only [tauFun, lt_irrefl, ↓reduceDIte]

private lemma tauFun_gt_eq {m : ℕ} {j₀ j : Fin m} (hj : j₀.1 < j.1) (p : Fin 4) :
    tauFun j₀ (.inl (j, p)) =
      .inl (⟨m + j₀.1 - j.1, by have := j.2; have := j₀.2; omega⟩, swap03 p) := by
  simp only [tauFun]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma tauFun_inr_zero {m : ℕ} (j₀ : Fin m) : tauFun j₀ (.inr 0) = .inl (j₀, 3) := rfl
private lemma tauFun_inr_one {m : ℕ} (j₀ : Fin m) : tauFun j₀ (.inr 1) = .inl (j₀, 1) := rfl
private lemma tauFun_inr_two {m : ℕ} (j₀ : Fin m) : tauFun j₀ (.inr 2) = .inl (j₀, 2) := rfl

private lemma iso_wing0_leftSpine {m : ℕ} (j₀ : Fin m) :
    Nonempty ((diamondBipartite m).deleteVertex (.inl (j₀, 1)) ≃g
      (diamondNonBipartite m).deleteVertex (.inl (j₀, 0))) := by
  let e : DiamondVert m ≃ DiamondVert m :=
    ⟨tauFun j₀, tauInv j₀, tauInv_tauFun j₀, tauFun_tauInv j₀⟩
  have hmap : ∀ u : DiamondVert m, u ≠ .inl (j₀, 1) ↔ tauFun j₀ u ≠ .inl (j₀, 0) := fun u ↦ by
    have h0 : tauFun j₀ (.inl (j₀, 1)) = .inl (j₀, 0) := by simp [tauFun_eq_eq]
    exact ⟨fun h heq ↦ h (e.injective (heq.trans h0.symm)), fun h heq ↦ h (heq ▸ h0)⟩
  refine ⟨⟨Equiv.subtypeEquiv e hmap, ?_⟩⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  change diamondNonBipAdj m (tauFun j₀ u) (tauFun j₀ v) ↔ diamondBipAdj m u v
  rw [Iff.comm]
  have hj₀ := j₀.2
  have hne_succ : ¬ j₀.1 = j₀.1 + 1 := by omega
  rcases u with ⟨j₁, p₁⟩ | k₁ <;> rcases v with ⟨j₂, p₂⟩ | k₂
  · have hj₁ := j₁.2; have hj₂ := j₂.2
    rcases lt_trichotomy j₁.1 j₀.1 with hj₁_lt | hj₁_eq | hj₁_gt <;>
      rcases lt_trichotomy j₂.1 j₀.1 with hj₂_lt | hj₂_eq | hj₂_gt
    · rw [tauFun_lt_eq hj₁_lt, tauFun_lt_eq hj₂_lt, diamondBipAdj_inl_inl,
        diamondNonBipAdj_inl_inl]
      refine (diamondChainAdj_swap03 j₁ j₂ ⟨j₀.1 - 1 - j₁.1, by omega⟩
        ⟨j₀.1 - 1 - j₂.1, by omega⟩ ?_ ?_ ?_ p₁ p₂).symm <;>
        simp only [Fin.ext_iff] <;> omega
    · have hj₂ : j₂ = j₀ := Fin.ext hj₂_eq; subst hj₂
      have hp₂_ne : p₂ ≠ 1 := fun h ↦ hv (congrArg Sum.inl (Prod.ext rfl h))
      rw [tauFun_lt_eq hj₁_lt]
      fin_cases p₂
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inl_inr, diamondChainAdj,
          swap03_eq_zero]
        omega
      · exact absurd rfl hp₂_ne
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inl_inr,
          diamondChainAdj]; omega
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inl_inr,
          diamondChainAdj]; omega
    · rw [tauFun_lt_eq hj₁_lt, tauFun_gt_eq hj₂_gt, diamondBipAdj_inl_inl,
        diamondNonBipAdj_inl_inl]
      simp only [diamondChainAdj, Fin.ext_iff]
      constructor <;> rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · have hj₁ : j₁ = j₀ := Fin.ext hj₁_eq; subst hj₁
      have hp₁_ne : p₁ ≠ 1 := fun h ↦ hu (congrArg Sum.inl (Prod.ext rfl h))
      rw [tauFun_lt_eq hj₂_lt]
      fin_cases p₁
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inr_inl, diamondChainAdj,
          swap03_eq_zero]
        omega
      · exact absurd rfl hp₁_ne
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inr_inl,
          diamondChainAdj]; omega
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inr_inl,
          diamondChainAdj]; omega
    · have hj₁ : j₁ = j₀ := Fin.ext hj₁_eq; have hj₂ : j₂ = j₀ := Fin.ext hj₂_eq
      subst hj₁; subst hj₂
      have hp₁_ne : p₁ ≠ 1 := fun h ↦ hu (congrArg Sum.inl (Prod.ext rfl h))
      have hp₂_ne : p₂ ≠ 1 := fun h ↦ hv (congrArg Sum.inl (Prod.ext rfl h))
      fin_cases p₁ <;> fin_cases p₂ <;> simp only [tauFun_eq_eq, diamondBipAdj_inl_inl,
        diamondNonBipAdj_inr_inr, diamondChainAdj, eq_false hne_succ, false_and, or_false] <;>
        first | exact absurd rfl hp₁_ne | exact absurd rfl hp₂_ne | decide
    · have hj₁ : j₁ = j₀ := Fin.ext hj₁_eq; subst hj₁
      have hp₁_ne : p₁ ≠ 1 := fun h ↦ hu (congrArg Sum.inl (Prod.ext rfl h))
      rw [tauFun_gt_eq hj₂_gt]
      fin_cases p₁
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inr_inl,
          diamondChainAdj]; omega
      · exact absurd rfl hp₁_ne
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inr_inl,
          diamondChainAdj]; omega
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inr_inl, diamondChainAdj,
          swap03_eq_three]
        omega
    · rw [tauFun_gt_eq hj₁_gt, tauFun_lt_eq hj₂_lt, diamondBipAdj_inl_inl,
        diamondNonBipAdj_inl_inl]
      simp only [diamondChainAdj, Fin.ext_iff]
      constructor <;> rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · have hj₂ : j₂ = j₀ := Fin.ext hj₂_eq; subst hj₂
      have hp₂_ne : p₂ ≠ 1 := fun h ↦ hv (congrArg Sum.inl (Prod.ext rfl h))
      rw [tauFun_gt_eq hj₁_gt]
      fin_cases p₂
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inl_inr,
          diamondChainAdj]; omega
      · exact absurd rfl hp₂_ne
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inl_inr,
          diamondChainAdj]; omega
      · simp [tauFun_eq_eq, diamondBipAdj_inl_inl, diamondNonBipAdj_inl_inr, diamondChainAdj,
          swap03_eq_three]
        omega
    · rw [tauFun_gt_eq hj₁_gt, tauFun_gt_eq hj₂_gt, diamondBipAdj_inl_inl,
        diamondNonBipAdj_inl_inl]
      refine (diamondChainAdj_swap03 j₁ j₂ ⟨m + j₀.1 - j₁.1, by omega⟩
        ⟨m + j₀.1 - j₂.1, by omega⟩ ?_ ?_ ?_ p₁ p₂).symm <;>
        simp only [Fin.ext_iff] <;> omega
  · have hj₁ := j₁.2
    rcases lt_trichotomy j₁.1 j₀.1 with hj₁_lt | hj₁_eq | hj₁_gt
    · rw [tauFun_lt_eq hj₁_lt]
      have hnm : j₁.1 + 1 ≠ m := by omega
      have hneq : (⟨j₀.1 - 1 - j₁.1, by omega⟩ : Fin m) ≠ j₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hns : (⟨j₀.1 - 1 - j₁.1, by omega⟩ : Fin m).1 ≠ j₀.1 + 1 := by dsimp; omega
      fin_cases k₂
      · simp [tauFun_inr_zero, diamondBipAdj_inl_inr, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hnm, eq_false hneq, eq_false hns]
      · simp [tauFun_inr_one, diamondBipAdj_inl_inr, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hneq]
      · simp [tauFun_inr_two, diamondBipAdj_inl_inr, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hneq]
    · have hj₁ : j₁ = j₀ := Fin.ext hj₁_eq; subst hj₁
      have hp₁_ne : p₁ ≠ 1 := fun h ↦ hu (congrArg Sum.inl (Prod.ext rfl h))
      rw [tauFun_eq_eq]
      fin_cases k₂
      · fin_cases p₁
        · simp [tauFun_inr_zero, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
        · exact absurd rfl hp₁_ne
        · simp [tauFun_inr_zero, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
        · simp [tauFun_inr_zero, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
      · fin_cases p₁
        · simp [tauFun_inr_one, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
        · exact absurd rfl hp₁_ne
        · simp [tauFun_inr_one, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
        · simp [tauFun_inr_one, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
      · fin_cases p₁
        · simp [tauFun_inr_two, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
        · exact absurd rfl hp₁_ne
        · simp [tauFun_inr_two, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
        · simp [tauFun_inr_two, diamondBipAdj_inl_inr, diamondNonBipAdj_inr_inl]
    · rw [tauFun_gt_eq hj₁_gt]
      have hneq : (⟨m + j₀.1 - j₁.1, by omega⟩ : Fin m) ≠ j₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      fin_cases k₂
      · simp only [Fin.zero_eta, Fin.isValue, diamondBipAdj_inl_inr, and_true, tauFun_inr_zero,
          diamondNonBipAdj_inl_inl, diamondChainAdj, eq_false hneq, swap03_eq_zero, Fin.reduceEq,
          or_self, and_false, or_true, true_and, false_or, false_and, and_congr_left_iff]
        exact fun _ ↦ ⟨fun h1 ↦ by omega, fun h1 ↦ by omega⟩
      · simp [tauFun_inr_one, diamondBipAdj_inl_inr, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hneq]
      · simp [tauFun_inr_two, diamondBipAdj_inl_inr, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hneq]
  · have hj₂ := j₂.2
    rcases lt_trichotomy j₂.1 j₀.1 with hj₂_lt | hj₂_eq | hj₂_gt
    · rw [tauFun_lt_eq hj₂_lt]
      have hnm : j₂.1 + 1 ≠ m := by omega
      have hneq : j₀ ≠ (⟨j₀.1 - 1 - j₂.1, by omega⟩ : Fin m) := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hns : (⟨j₀.1 - 1 - j₂.1, by omega⟩ : Fin m).1 ≠ j₀.1 + 1 := by dsimp; omega
      fin_cases k₁
      · simp [tauFun_inr_zero, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hnm, eq_false hneq, eq_false hns]
      · simp [tauFun_inr_one, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hneq]
      · simp [tauFun_inr_two, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hneq]
    · have hj₂ : j₂ = j₀ := Fin.ext hj₂_eq; subst hj₂
      have hp₂_ne : p₂ ≠ 1 := fun h ↦ hv (congrArg Sum.inl (Prod.ext rfl h))
      rw [tauFun_eq_eq]
      fin_cases k₁
      · fin_cases p₂
        · simp [tauFun_inr_zero, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
        · exact absurd rfl hp₂_ne
        · simp [tauFun_inr_zero, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
        · simp [tauFun_inr_zero, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
      · fin_cases p₂
        · simp [tauFun_inr_one, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
        · exact absurd rfl hp₂_ne
        · simp [tauFun_inr_one, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
        · simp [tauFun_inr_one, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
      · fin_cases p₂
        · simp [tauFun_inr_two, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
        · exact absurd rfl hp₂_ne
        · simp [tauFun_inr_two, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
        · simp [tauFun_inr_two, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inr]
    · rw [tauFun_gt_eq hj₂_gt]
      have hneq : j₀ ≠ (⟨m + j₀.1 - j₂.1, by omega⟩ : Fin m) := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      fin_cases k₁
      · simp only [Fin.zero_eta, Fin.isValue, diamondBipAdj_inr_inl, and_true, tauFun_inr_zero,
          diamondNonBipAdj_inl_inl, diamondChainAdj, eq_false hneq, Fin.reduceEq, or_true, true_and,
          swap03_eq_zero, or_self, and_false, or_false, false_and, false_or, and_congr_left_iff]
        exact fun _ ↦ ⟨fun h1 ↦ by omega, fun h1 ↦ by omega⟩
      · simp [tauFun_inr_one, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hneq]
      · simp [tauFun_inr_two, diamondBipAdj_inr_inl, diamondNonBipAdj_inl_inl, diamondChainAdj,
          eq_false hneq]
  · fin_cases k₁ <;> fin_cases k₂ <;>
      simp [tauFun_inr_zero, tauFun_inr_one, tauFun_inr_two,
        diamondBipAdj_inr_inr, diamondNonBipAdj_inl_inl, diamondChainAdj]

/-- For every `1 ≤ m`, `diamondBipartite m` and `diamondNonBipartite m` share `2 * m + 2`
common cards (`(n + 1) / 2` where `n = 4 * m + 3`). -/
theorem hasCommonCards_diamondBipartite_diamondNonBipartite {m : ℕ} (_hm : 1 ≤ m) :
    (diamondBipartite m).HasCommonCards (diamondNonBipartite m) (2 * m + 2) := by
  let idxToS : Fin 2 ⊕ Fin m ⊕ Fin m → DiamondVert m
    | .inl 0 => .inr 1
    | .inl 1 => .inr 2
    | .inr (.inl j) => .inl (j, 1)
    | .inr (.inr j) => .inl (j, 2)
  let idxToT : Fin 2 ⊕ Fin m ⊕ Fin m → DiamondVert m
    | .inl 0 => .inr 1
    | .inl 1 => .inr 2
    | .inr (.inl j) => .inl (j, 0)
    | .inr (.inr j) => .inl (⟨m - 1 - j.1, by have := j.2; omega⟩, 3)
  have hS_inj : Function.Injective idxToS := by
    intro a b hab
    rcases a with k₁ | (j₁ | j₁) <;> rcases b with k₂ | (j₂ | j₂)
    · fin_cases k₁ <;> fin_cases k₂ <;> simp_all [idxToS]
    · fin_cases k₁ <;> simp [idxToS] at hab
    · fin_cases k₁ <;> simp [idxToS] at hab
    · fin_cases k₂ <;> simp [idxToS] at hab
    · simp only [idxToS, Sum.inl.injEq, Prod.mk.injEq, and_true] at hab; rw [hab]
    · simp [idxToS] at hab
    · fin_cases k₂ <;> simp [idxToS] at hab
    · simp [idxToS] at hab
    · simp only [idxToS, Sum.inl.injEq, Prod.mk.injEq, and_true] at hab; rw [hab]
  have hT_inj : Function.Injective idxToT := by
    intro a b hab
    rcases a with k₁ | (j₁ | j₁) <;> rcases b with k₂ | (j₂ | j₂)
    · fin_cases k₁ <;> fin_cases k₂ <;> simp_all [idxToT]
    · fin_cases k₁ <;> simp [idxToT] at hab
    · fin_cases k₁ <;> simp [idxToT] at hab
    · fin_cases k₂ <;> simp [idxToT] at hab
    · simp only [idxToT, Sum.inl.injEq, Prod.mk.injEq, and_true] at hab; rw [hab]
    · simp [idxToT] at hab
    · fin_cases k₂ <;> simp [idxToT] at hab
    · simp [idxToT] at hab
    · simp only [idxToT, Sum.inl.injEq, Prod.mk.injEq, and_true, Fin.ext_iff] at hab
      congr 2; exact Fin.ext (by have := j₁.2; have := j₂.2; omega)
  let S : Finset (DiamondVert m) := Finset.univ.image idxToS
  let T : Finset (DiamondVert m) := Finset.univ.image idxToT
  let eS : (Fin 2 ⊕ Fin m ⊕ Fin m) ≃ S :=
    ⟨fun x ↦ ⟨idxToS x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
     fun ⟨_, hv⟩ ↦ Classical.choose (Finset.mem_image.mp hv),
     fun x ↦ hS_inj (Classical.choose_spec (Finset.mem_image.mp
       (Finset.mem_image_of_mem idxToS (Finset.mem_univ x)))).2,
     fun ⟨_, hv⟩ ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp hv)).2⟩
  let eT : (Fin 2 ⊕ Fin m ⊕ Fin m) ≃ T :=
    ⟨fun x ↦ ⟨idxToT x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
     fun ⟨_, hv⟩ ↦ Classical.choose (Finset.mem_image.mp hv),
     fun x ↦ hT_inj (Classical.choose_spec (Finset.mem_image.mp
       (Finset.mem_image_of_mem idxToT (Finset.mem_univ x)))).2,
     fun ⟨_, hv⟩ ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp hv)).2⟩
  have hS_card : S.card = 2 * m + 2 := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [hasCommonCards_iff]
  refine ⟨S, T, eS.symm.trans eT, hS_card, fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
  have hx_eq : (eS.symm.trans eT) ⟨idxToS x, hv⟩ = ⟨idxToT x, Finset.mem_image_of_mem _
      (Finset.mem_univ _)⟩ := by
    have h1 : eS x = ⟨idxToS x, hv⟩ := Subtype.ext rfl
    have h2 : eT x = ⟨idxToT x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := Subtype.ext rfl
    simp [Equiv.trans_apply, ← h1, ← h2]
  rw [hx_eq]
  rcases x with k | (j | j)
  · fin_cases k
    · exact iso_leaf0_redL m
    · obtain ⟨e0⟩ := iso_leaf0_redL m
      obtain ⟨eG⟩ := iso_deleteVertex_of_iso (swapLeafIso m)
        (rfl : (swapLeafIso m) (.inr 2) = .inr 1)
      obtain ⟨eH⟩ := iso_deleteVertex_of_iso (reflectIso m)
        (rfl : (reflectIso m) (.inr 2) = .inr 1)
      exact ⟨(eG.trans e0).trans eH.symm⟩
  · exact iso_wing0_leftSpine j
  · obtain ⟨ej⟩ := iso_wing0_leftSpine j
    obtain ⟨eG⟩ := iso_deleteVertex_of_iso (flipWingsIso m)
      (rfl : (flipWingsIso m) (.inl (j, 2)) = .inl (j, 1))
    obtain ⟨eH⟩ := iso_deleteVertex_of_iso (reflectIso m)
      (by
        have hj := j.2
        simp [reflectIso, reflectFun, swap03, Fin.ext_iff]; omega :
        (reflectIso m) (.inl (⟨m - 1 - j.1, by have := j.2; omega⟩, 3)) = .inl (j, 0))
    exact ⟨(eG.trans ej).trans eH.symm⟩

/-- For every `r ≥ 1`, the connected cyclic diamond pair `(diamondBipartite (2 * r),
diamondNonBipartite (2 * r))` on `n = 8 * r + 3` vertices shows that bipartiteness is not
recognizable from `(n + 1) / 2 = 4 * r + 2` cards. -/
theorem not_isBipartite_isRecognizableFromCards_half_add_one (r : ℕ) (hr : 1 ≤ r) :
    ¬ IsRecognizableFromCards.{0}
      (fun {V : Type} [Fintype V] (G : SimpleGraph V) ↦ G.IsBipartite)
      (8 * r + 3) (4 * r + 2) := by
  rw [isRecognizableFromCards_def]
  intro hrec
  have hm : 2 ≤ 2 * r := by omega
  have heven : Even (2 * r) := ⟨r, by omega⟩
  have hcard : Fintype.card (DiamondVert (2 * r)) = 8 * r + 3 := by
    rw [card_diamondVert]; ring
  have hcommon : (diamondBipartite (2 * r)).HasCommonCards (diamondNonBipartite (2 * r))
      (4 * r + 2) := by
    simpa [show 2 * (2 * r) + 2 = 4 * r + 2 by omega] using
      hasCommonCards_diamondBipartite_diamondNonBipartite (by omega : 1 ≤ 2 * r)
  have hiff := hrec hcard hcard (diamondBipartite (2 * r)) (diamondNonBipartite (2 * r)) hcommon
  exact not_isBipartite_diamondNonBipartite hm heven
    (hiff.mp (isBipartite_diamondBipartite (2 * r)))

end Papers.arxiv_2311_16665
