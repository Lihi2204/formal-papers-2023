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
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Cartesian Products of Generalized Stepwise Transmission Irregular Graphs

This module proves the Cartesian product transmission identity (Equation (1)) and Theorem 3.1 of
`arXiv:2306.05699`: for finite graphs `G` and `H` of equal order `n` and `k ≥ 1`, the Cartesian
product `G □ H` is an `(n * k)`-STI graph if and only if both `G` and `H` are `k`-STI graphs.

## Main declarations

* `Papers.arxiv_2306_05699.dist_boxProd`: shortest-path distance additivity in `G □ H` for
  connected factors.
* `Papers.arxiv_2306_05699.transmission_boxProd`: Equation (1),
  $\mathrm{Tr}_{G \square H}((x, u)) = \mathrm{Tr}_G(x)\,n(H) + \mathrm{Tr}_H(u)\,n(G)$.
* `Papers.arxiv_2306_05699.isKSTI_boxProd_iff`: Theorem 3.1.

## Source correspondence

* Section 3 (`arXiv:2306.05699`): Equation (1) and Theorem 3.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_05699

open SimpleGraph Finset

section CartesianProduct

variable {V W : Type*}

/-- Shortest-path distance additivity on the Cartesian product `G □ H` of connected graphs. -/
theorem dist_boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (p q : V × W) :
    (G □ H).dist p q = G.dist p.1 q.1 + H.dist p.2 q.2 := by
  have hreach : (G □ H).Reachable p q := (hG.boxProd hH) p q
  have hcast : ((G □ H).dist p q : ℕ∞) = ((G.dist p.1 q.1 + H.dist p.2 q.2 : ℕ) : ℕ∞) := by
    rw [hreach.coe_dist_eq_edist, edist_boxProd, Nat.cast_add,
      (hG p.1 q.1).coe_dist_eq_edist, (hH p.2 q.2).coe_dist_eq_edist]
  exact Nat.cast_injective hcast

/-- Vertex transmission formula on the Cartesian product `G □ H` of finite connected simple graphs:
$\mathrm{Tr}_{G \square H}((x, u)) = \mathrm{Tr}_G(x)\,n(H) + \mathrm{Tr}_H(u)\,n(G)$. -/
theorem transmission_boxProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (x : V) (u : W) :
    (G □ H).transmission (x, u) =
      G.transmission x * Fintype.card W + H.transmission u * Fintype.card V := by
  rw [transmission_def, Fintype.sum_prod_type]
  simp only [dist_boxProd hG hH (x, u), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Finset.sum_mul, transmission_def, mul_comm (Fintype.card W),
    mul_comm (Fintype.card V)]

/-- Let `G` and `H` be finite simple graphs with `Fintype.card V = n`, `Fintype.card W = n`, and
`1 ≤ k`. Then `G □ H` is an `(n * k)`-STI graph if and only if `G` and `H` are `k`-STI graphs. -/
theorem isKSTI_boxProd_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n) (hk : 1 ≤ k) :
    IsKSTI (G □ H) (n * k) ↔ IsKSTI G k ∧ IsKSTI H k := by
  constructor
  · intro hGH
    obtain ⟨hGconn, hHconn⟩ := connected_boxProd.mp hGH.connected
    have hVnt : Nontrivial V := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have hcardV : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hnot
      have hcardW : Fintype.card W ≤ 1 := by omega
      have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcardW
      have hsubVW : Subsingleton (V × W) := inferInstance
      exact @not_subsingleton (V × W) hGH.nontrivial hsubVW
    have hWnt : Nontrivial W := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have hcardW : Fintype.card W ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hnot
      have hcardV : Fintype.card V ≤ 1 := by omega
      have hsubV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcardV
      have hsubVW : Subsingleton (V × W) := inferInstance
      exact @not_subsingleton (V × W) hGH.nontrivial hsubVW
    have hn_pos : 0 < n := by
      rw [← hV]
      exact Fintype.card_pos_iff.mpr hGconn.nonempty
    refine ⟨⟨hGconn, hVnt, hk, fun x y hxy ↦ ?_⟩, ⟨hHconn, hWnt, hk, fun u v huv ↦ ?_⟩⟩
    · obtain ⟨u₀⟩ := hHconn.nonempty
      have hadj : (G □ H).Adj (x, u₀) (y, u₀) := boxProd_adj_left.mpr hxy
      have himb := hGH.imbalance_eq hadj
      rw [transmissionImbalance_def, transmission_boxProd hGconn hHconn,
        transmission_boxProd hGconn hHconn, hV, hW] at himb
      have hdist : Nat.dist (G.transmission x * n + H.transmission u₀ * n)
          (G.transmission y * n + H.transmission u₀ * n) =
          n * Nat.dist (G.transmission x) (G.transmission y) := by
        rw [Nat.dist_add_add_right, mul_comm _ n, mul_comm _ n, Nat.dist_mul_left]
      rw [hdist] at himb
      exact Nat.mul_left_cancel hn_pos himb
    · obtain ⟨x₀⟩ := hGconn.nonempty
      have hadj : (G □ H).Adj (x₀, u) (x₀, v) := boxProd_adj_right.mpr huv
      have himb := hGH.imbalance_eq hadj
      rw [transmissionImbalance_def, transmission_boxProd hGconn hHconn,
        transmission_boxProd hGconn hHconn, hV, hW] at himb
      have hdist : Nat.dist (G.transmission x₀ * n + H.transmission u * n)
          (G.transmission x₀ * n + H.transmission v * n) =
          n * Nat.dist (H.transmission u) (H.transmission v) := by
        rw [Nat.dist_add_add_left, mul_comm _ n, mul_comm _ n, Nat.dist_mul_left]
      rw [hdist] at himb
      exact Nat.mul_left_cancel hn_pos himb
  · rintro ⟨hG, hH⟩
    have hn_pos : 0 < n := by
      rw [← hV]
      exact Fintype.card_pos_iff.mpr hG.connected.nonempty
    have hVWnt : Nontrivial (V × W) := by
      obtain ⟨x, y, hxy⟩ := @exists_pair_ne V hG.nontrivial
      obtain ⟨u⟩ := hH.connected.nonempty
      exact ⟨⟨(x, u), (y, u), fun h ↦ hxy (congrArg Prod.fst h)⟩⟩
    refine ⟨hG.connected.boxProd hH.connected, hVWnt, Nat.mul_pos hn_pos hk, ?_⟩
    rintro ⟨x, u⟩ ⟨y, v⟩ hadj
    rw [transmissionImbalance_def, transmission_boxProd hG.connected hH.connected,
      transmission_boxProd hG.connected hH.connected, hV, hW]
    rcases boxProd_adj.mp hadj with ⟨hxy, rfl⟩ | ⟨huv, rfl⟩
    · have himb := hG.imbalance_eq hxy
      rw [transmissionImbalance_def] at himb
      have hdist : Nat.dist (G.transmission x * n + H.transmission u * n)
          (G.transmission y * n + H.transmission u * n) =
          n * Nat.dist (G.transmission x) (G.transmission y) := by
        rw [Nat.dist_add_add_right, mul_comm _ n, mul_comm _ n, Nat.dist_mul_left]
      rw [hdist, himb]
    · have himb := hH.imbalance_eq huv
      rw [transmissionImbalance_def] at himb
      have hdist : Nat.dist (G.transmission x * n + H.transmission u * n)
          (G.transmission x * n + H.transmission v * n) =
          n * Nat.dist (H.transmission u) (H.transmission v) := by
        rw [Nat.dist_add_add_left, mul_comm _ n, mul_comm _ n, Nat.dist_mul_left]
      rw [hdist, himb]

end CartesianProduct

end Papers.arxiv_2306_05699
