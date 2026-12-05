module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John S. Caughman, Ari J. Herman, Taiyo S.
   Terada, "The girth, odd girth, distance function, and diameter of generalized Johnson
   graphs", arXiv:2304.02864, https://arxiv.org/abs/2304.02864, DOI:
   https://doi.org/10.1016/j.disc.2017.08.022. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2304_02864.Girth
public import Papers.arxiv_2304_02864.OddGraphGirth

import Papers.arxiv_2304_02864.Diameter

/-!
# Odd Girth of Generalized Johnson Graphs

This module completes the odd-girth analysis of generalized Johnson graphs
`SimpleGraph.generalizedJohnsonGraph V k i` under the standing parameter assumptions `i < k`,
`2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, letting
`Δ = Fintype.card V - 2 * k + 2 * i`:

1. **Girth-`4` parameter bounds**: whenever `(generalizedJohnsonGraph V k i).girth = 4`, the
   parameter `Δ` satisfies `1 < Δ` and `Δ < k - i`.
2. **Balanced-overlap distances at girth `4`**: letting `r = (k - i) ⌈/⌉ Δ`, when `r` is odd any
   vertices `A, B` with `(A.1 ∩ B.1).card ∈ {(k + i - Δ) / 2, (k + i - Δ) ⌈/⌉ 2}` lie at distance
   `r`, and when `r` is even any vertices `A, B` with `(A.1 ∩ B.1).card ∈ {(k + i) / 2,
   (k + i) ⌈/⌉ 2}` lie at distance `r`.
3. **General odd-girth lower bound**: across all standing parameters (generalizing the girth-`4`
   hypothesis), `((2 * ((k - i) ⌈/⌉ Δ) + 1 : ℕ) : ℕ∞) ≤ (generalizedJohnsonGraph V k i).eoddGirth`.
4. **Girth-`4` odd girth**: whenever `(generalizedJohnsonGraph V k i).girth = 4`,
   `generalizedJohnsonGraph V k i` is nonbipartite with `eoddGirth` and `oddGirth` equal to
   `2 * ((k - i) ⌈/⌉ Δ) + 1`.
5. **General odd-girth theorem**: under the standing parameters `i < k`,
   `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`,
   `generalizedJohnsonGraph V k i` is nonbipartite and has extended odd girth and natural-number
   odd girth equal to `2 * ((k - i) ⌈/⌉ Δ) + 1`.

## Main declarations

- `Papers.arxiv_2304_02864.one_lt_gjParamDelta_and_lt_sub_of_girth_eq_four`
- `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_girth_eq_four_odd`
- `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph_of_girth_eq_four_odd`
- `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_girth_eq_four_even`
- `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph_of_girth_eq_four_even`
- `Papers.arxiv_2304_02864.eoddGirth_generalizedJohnsonGraph_ge`
- `Papers.arxiv_2304_02864.not_isBipartite_generalizedJohnsonGraph_of_girth_eq_four`
- `Papers.arxiv_2304_02864.eoddGirth_generalizedJohnsonGraph_of_girth_eq_four`
- `Papers.arxiv_2304_02864.oddGirth_generalizedJohnsonGraph_of_girth_eq_four`
- `Papers.arxiv_2304_02864.not_isBipartite_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.eoddGirth_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.oddGirth_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.witness_generalizedJohnsonGraph_8_3_0`
- `Papers.arxiv_2304_02864.witness_generalizedJohnsonGraph_8_4_1`
- `Papers.arxiv_2304_02864.witness_generalizedJohnsonGraph_12_6_1`
- `Papers.arxiv_2304_02864.witness_generalizedJohnsonGraph_7_3_0`

## Source correspondence

Corresponds to `arXiv:2304.02864` (*The girth, odd girth, distance function, and diameter of
generalized Johnson graphs* by J. S. Caughman, A. J. Herman, and T. S. Terada),
`main.tex` (lines 509–731):
- Equation `\label{DeltaBd}` (lines 514–517):
  `Papers.arxiv_2304_02864.one_lt_gjParamDelta_and_lt_sub_of_girth_eq_four`.
- Lemma `\label{g4-lem}` (lines 520–632):
  `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_girth_eq_four_odd`,
  `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph_of_girth_eq_four_odd`,
  `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_girth_eq_four_even`,
  `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph_of_girth_eq_four_even`.
- Lemma `\label{fancy-LB}` (lines 640–659):
  `Papers.arxiv_2304_02864.eoddGirth_generalizedJohnsonGraph_ge` (proved unconditionally under
  the standing parameters without requiring `girth = 4`).
- Lemma `\label{fancy}` (lines 661–674):
  `Papers.arxiv_2304_02864.not_isBipartite_generalizedJohnsonGraph_of_girth_eq_four`,
  `Papers.arxiv_2304_02864.eoddGirth_generalizedJohnsonGraph_of_girth_eq_four`,
  `Papers.arxiv_2304_02864.oddGirth_generalizedJohnsonGraph_of_girth_eq_four`.
- Theorem `\label{wow-thm}` (lines 713–730):
  `Papers.arxiv_2304_02864.not_isBipartite_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.eoddGirth_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.oddGirth_generalizedJohnsonGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02864

open SimpleGraph Finset

section Helpers

private lemma card_sdiff_eq_sub_inter {V : Type*} [DecidableEq V] (A B : Finset V) :
    (A \ B).card = A.card - (A ∩ B).card := by
  have h := Finset.card_sdiff_add_card_inter A B
  omega

private lemma mul_lt_and_le_mul_of_ceilDiv_eq {m d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (h : m ⌈/⌉ d = r) : (r - 1) * d < m ∧ m ≤ r * d := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hm : m ≤ (r - 1) * d := not_lt.mp hle
    rw [Nat.mul_comm, ← ceilDiv_le_iff_le_mul hd] at hm
    omega
  · have hm : m ⌈/⌉ d ≤ r := le_of_eq h
    rw [ceilDiv_le_iff_le_mul hd, Nat.mul_comm] at hm
    exact hm

private lemma ceilDiv_eq_of_lt_le_mul {m d q : ℕ} (hd : 0 < d) (hlo : q * d < m)
    (hhi : m ≤ (q + 1) * d) : m ⌈/⌉ d = q + 1 := by
  refine le_antisymm ?_ ?_
  · rw [ceilDiv_le_iff_le_mul hd, Nat.mul_comm]
    exact hhi
  · by_contra hlt
    have hle : m ⌈/⌉ d ≤ q := by omega
    rw [ceilDiv_le_iff_le_mul hd, Nat.mul_comm] at hle
    omega

private lemma walk_split_at {α : Type*} {G : SimpleGraph α} :
    ∀ (m : ℕ) {x y : α} (w : G.Walk x y), m ≤ w.length →
      ∃ z : α, ∃ w₁ : G.Walk x z, ∃ w₂ : G.Walk z y,
        w₁.length = m ∧ w₂.length = w.length - m
  | 0, x, _, w, _ => ⟨x, .nil, w, rfl, by simp⟩
  | m + 1, _, _, .nil, hm => by simp at hm
  | m + 1, _, _, .cons h w', hm => by
    have hm' : m ≤ w'.length := by
      simp only [Walk.length_cons] at hm
      omega
    obtain ⟨z, w₁, w₂, h₁, h₂⟩ := walk_split_at m w' hm'
    refine ⟨z, .cons h w₁, w₂, ?_, ?_⟩ <;> simp only [Walk.length_cons] at h₁ h₂ ⊢ <;> omega

private lemma odd_closed_walk_split {α : Type*} {G : SimpleGraph α} {u : α}
    (w : G.Walk u u) {r : ℕ} (hlen : w.length = 2 * r + 1) :
    ∃ A B C : α, G.Adj A B ∧
      (∃ w₁ : G.Walk A C, w₁.length = r) ∧ (∃ w₂ : G.Walk B C, w₂.length = r) := by
  match w with
  | .nil => simp at hlen
  | .cons hAB w_tail =>
    have htail_len : w_tail.length = 2 * r := by
      simp only [Walk.length_cons] at hlen
      omega
    obtain ⟨C, q₁, q₂, hq₁, hq₂⟩ := walk_split_at r w_tail (by omega)
    exact ⟨u, _, C, hAB, ⟨q₂.reverse, by simp [hq₂, htail_len]; omega⟩, ⟨q₁, hq₁⟩⟩

private lemma two_le_ceilDiv_sub_of_girth_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {k i : ℕ} (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4) :
    2 ≤ (k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) := by
  have hfour := (girth_generalizedJohnsonGraph_eq_four_iff hik h2k hne).mp hg4
  have hΔ : 0 < Fintype.card V - 2 * k + 2 * i := gjParamDelta_pos h2k hne
  by_contra hlt
  have hle : (k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) ≤ 1 := by omega
  rw [ceilDiv_le_iff_le_mul hΔ, mul_one] at hle
  omega

end Helpers

/-! ### 1. Girth-`4` Parameter Bounds and Balanced-Overlap Distances -/

section GirthFourDistance

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

/-- Under the standing parameters, if `(generalizedJohnsonGraph V k i).girth = 4`, then
`1 < Δ` and `Δ < k - i`, where `Δ = Fintype.card V - 2 * k + 2 * i`. -/
theorem one_lt_gjParamDelta_and_lt_sub_of_girth_eq_four (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4) :
    1 < Fintype.card V - 2 * k + 2 * i ∧ Fintype.card V - 2 * k + 2 * i < k - i := by
  have hfour := (girth_generalizedJohnsonGraph_eq_four_iff hik h2k hne).mp hg4
  have hgt1 := (gjParamDelta_gt_one_iff h2k hne).mpr hfour.2
  exact ⟨hgt1, by omega⟩

private lemma balanced_odd_bounds {k i Δ d x : ℕ} (hΔ : 2 ≤ Δ) (hd : 1 ≤ d)
    (hlo : 2 * (d * Δ) < k - i) (hhi : k - i ≤ 2 * (d * Δ) + Δ)
    (hx : x = (k + i - Δ) / 2 ∨ x = (k + i - Δ) ⌈/⌉ 2) :
    i < x ∧ x < k ∧ (x - i) ⌈/⌉ Δ = d ∧ d + 1 ≤ (k - x) ⌈/⌉ Δ := by
  have hΔlt : Δ < k - i := by
    have h1 : Δ ≤ d * Δ := Nat.le_mul_of_pos_left Δ hd
    omega
  have hx2 : k + i - Δ - 1 ≤ 2 * x ∧ 2 * x ≤ k + i - Δ + 1 := by
    rcases hx with rfl | rfl
    · omega
    · rw [Nat.ceilDiv_eq_add_pred_div]
      omega
  have hdΔ : (d - 1) * Δ + Δ = d * Δ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp [Nat.add_mul]
  have hix : i < x := by omega
  have hxi_lo : (d - 1) * Δ < x - i := by omega
  have hxi_hi : x - i ≤ d * Δ := by omega
  have hkx_lo : d * Δ < k - x := by omega
  have hxk : x < k := by
    have hpos : 1 ≤ d * Δ := Nat.mul_pos hd (by omega)
    omega
  refine ⟨hix, hxk, (ceilDiv_eq_of_lt_le_mul (by omega) hxi_lo
    (by rwa [Nat.sub_add_cancel hd])).trans (Nat.sub_add_cancel hd), ?_⟩
  by_contra hlt
  have hle : (k - x) ⌈/⌉ Δ ≤ d := by omega
  rw [ceilDiv_le_iff_le_mul (by omega), Nat.mul_comm] at hle
  omega

/-- Under the standing parameters and `(generalizedJohnsonGraph V k i).girth = 4`, if
`r = (k - i) ⌈/⌉ Δ` is odd and `(A.1 ∩ B.1).card ∈ {(k + i - Δ) / 2, (k + i - Δ) ⌈/⌉ 2}`, then
`(generalizedJohnsonGraph V k i).edist A B = (r : ℕ∞)`. -/
theorem edist_generalizedJohnsonGraph_of_girth_eq_four_odd (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4)
    (hodd : Odd ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
    {A B : {s : Finset V // s.card = k}}
    (hx : (A.1 ∩ B.1).card = (k + i - (Fintype.card V - 2 * k + 2 * i)) / 2 ∨
      (A.1 ∩ B.1).card = (k + i - (Fintype.card V - 2 * k + 2 * i)) ⌈/⌉ 2) :
    (generalizedJohnsonGraph V k i).edist A B =
      (((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) : ℕ) : ℕ∞) := by
  set Δ := Fintype.card V - 2 * k + 2 * i
  obtain ⟨hΔ1, _⟩ := one_lt_gjParamDelta_and_lt_sub_of_girth_eq_four hik h2k hne hg4
  have hr2 : 2 ≤ (k - i) ⌈/⌉ Δ := two_le_ceilDiv_sub_of_girth_eq_four hik h2k hne hg4
  obtain ⟨d, hd_eq⟩ := hodd
  change (k - i) ⌈/⌉ Δ = 2 * d + 1 at hd_eq
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hlo, hhi⟩ := mul_lt_and_le_mul_of_ceilDiv_eq (by omega : 0 < Δ) (by omega) hd_eq
  rw [show 2 * d + 1 - 1 = 2 * d by omega, Nat.mul_assoc] at hlo
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hhi
  obtain ⟨hix, _, hxi, hkx⟩ := balanced_odd_bounds (by omega : 2 ≤ Δ) hd1 hlo hhi hx
  rw [edist_generalizedJohnsonGraph_of_lt_inter hik h2k hne hix, hd_eq]
  congr 1
  change min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ Δ)) (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ Δ) + 1) =
    2 * d + 1
  rw [hxi]
  exact min_eq_right (by omega)

/-- Natural-number distance version of
`Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_girth_eq_four_odd`. -/
theorem dist_generalizedJohnsonGraph_of_girth_eq_four_odd (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4)
    (hodd : Odd ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
    {A B : {s : Finset V // s.card = k}}
    (hx : (A.1 ∩ B.1).card = (k + i - (Fintype.card V - 2 * k + 2 * i)) / 2 ∨
      (A.1 ∩ B.1).card = (k + i - (Fintype.card V - 2 * k + 2 * i)) ⌈/⌉ 2) :
    (generalizedJohnsonGraph V k i).dist A B =
      (k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) := by
  rw [dist, edist_generalizedJohnsonGraph_of_girth_eq_four_odd hik h2k hne hg4 hodd hx,
    ENat.toNat_natCast]

private lemma balanced_even_bounds {k i Δ d x : ℕ} (hΔ : 2 ≤ Δ) (hd : 1 ≤ d)
    (hlo : 2 * ((d - 1) * Δ) + Δ < k - i) (hhi : k - i ≤ 2 * (d * Δ))
    (hx : x = (k + i) / 2 ∨ x = (k + i) ⌈/⌉ 2) :
    i < x ∧ x < k ∧ (k - x) ⌈/⌉ Δ = d ∧ d ≤ (x - i) ⌈/⌉ Δ := by
  have hx2 : k + i - 1 ≤ 2 * x ∧ 2 * x ≤ k + i + 1 := by
    rcases hx with rfl | rfl
    · omega
    · rw [Nat.ceilDiv_eq_add_pred_div]
      omega
  have hdΔ : (d - 1) * Δ + Δ = d * Δ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp [Nat.add_mul]
  have hksub3 : 3 ≤ k - i := by omega
  have hix : i < x := by omega
  have hkx_lo : (d - 1) * Δ < k - x := by omega
  have hkx_hi : k - x ≤ d * Δ := by omega
  have hxk : x < k := by omega
  have hxi_lo : (d - 1) * Δ < x - i := by omega
  refine ⟨hix, hxk, (ceilDiv_eq_of_lt_le_mul (by omega) hkx_lo
    (by rwa [Nat.sub_add_cancel hd])).trans (Nat.sub_add_cancel hd), ?_⟩
  by_contra hlt
  have hle : (x - i) ⌈/⌉ Δ ≤ d - 1 := by omega
  rw [ceilDiv_le_iff_le_mul (by omega), Nat.mul_comm] at hle
  omega

/-- Under the standing parameters and `(generalizedJohnsonGraph V k i).girth = 4`, if
`r = (k - i) ⌈/⌉ Δ` is even and `(A.1 ∩ B.1).card ∈ {(k + i) / 2, (k + i) ⌈/⌉ 2}`, then
`(generalizedJohnsonGraph V k i).edist A B = (r : ℕ∞)`. -/
theorem edist_generalizedJohnsonGraph_of_girth_eq_four_even (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4)
    (heven : Even ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
    {A B : {s : Finset V // s.card = k}}
    (hx : (A.1 ∩ B.1).card = (k + i) / 2 ∨ (A.1 ∩ B.1).card = (k + i) ⌈/⌉ 2) :
    (generalizedJohnsonGraph V k i).edist A B =
      (((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) : ℕ) : ℕ∞) := by
  set Δ := Fintype.card V - 2 * k + 2 * i
  obtain ⟨hΔ1, _⟩ := one_lt_gjParamDelta_and_lt_sub_of_girth_eq_four hik h2k hne hg4
  have hr2 : 2 ≤ (k - i) ⌈/⌉ Δ := two_le_ceilDiv_sub_of_girth_eq_four hik h2k hne hg4
  obtain ⟨d, hd_eq⟩ := heven
  change (k - i) ⌈/⌉ Δ = d + d at hd_eq
  have hd_eq' : (k - i) ⌈/⌉ Δ = 2 * d := by omega
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hlo, hhi⟩ := mul_lt_and_le_mul_of_ceilDiv_eq (by omega : 0 < Δ) (by omega) hd_eq'
  have h2d1 : 2 * d - 1 = 2 * (d - 1) + 1 := by omega
  rw [h2d1, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hlo
  rw [Nat.mul_assoc] at hhi
  obtain ⟨hix, _, hkx, hxi⟩ := balanced_even_bounds (by omega : 2 ≤ Δ) hd1 hlo hhi hx
  rw [edist_generalizedJohnsonGraph_of_lt_inter hik h2k hne hix, hd_eq']
  congr 1
  change min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ Δ)) (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ Δ) + 1) =
    2 * d
  rw [hkx]
  exact min_eq_left (by omega)

/-- Natural-number distance version of
`Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_girth_eq_four_even`. -/
theorem dist_generalizedJohnsonGraph_of_girth_eq_four_even (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4)
    (heven : Even ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
    {A B : {s : Finset V // s.card = k}}
    (hx : (A.1 ∩ B.1).card = (k + i) / 2 ∨ (A.1 ∩ B.1).card = (k + i) ⌈/⌉ 2) :
    (generalizedJohnsonGraph V k i).dist A B =
      (k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) := by
  rw [dist, edist_generalizedJohnsonGraph_of_girth_eq_four_even hik h2k hne hg4 heven hx,
    ENat.toNat_natCast]

end GirthFourDistance

/-! ### 2. Odd-Girth Lower Bound and Girth-`4` Odd Girth -/

section GirthFourOddGirth

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the extended
odd girth of `generalizedJohnsonGraph V k i` is at least `2 * ((k - i) ⌈/⌉ Δ) + 1`, where
`Δ = Fintype.card V - 2 * k + 2 * i`. -/
theorem eoddGirth_generalizedJohnsonGraph_ge (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    ((2 * ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1 : ℕ) : ℕ∞) ≤
      (generalizedJohnsonGraph V k i).eoddGirth := by
  rw [le_eoddGirth]
  intro u w _ hodd
  obtain ⟨r, hr⟩ := hodd
  obtain ⟨A, B, C, hAB, ⟨w₁, hlen₁⟩, ⟨w₂, hlen₂⟩⟩ := odd_closed_walk_split w hr
  set Δ := Fintype.card V - 2 * k + 2 * i
  have hΔ : 0 < Δ := gjParamDelta_pos h2k hne
  have hABi : (A.1 ∩ B.1).card = i :=
    (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i) A B).mp hAB
  have hceil_le : (k - i) ⌈/⌉ Δ ≤ r := by
    rw [ceilDiv_le_iff_le_mul hΔ, Nat.mul_comm]
    rcases Nat.even_or_odd r with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hle₁ :=
        ceilDiv_le_of_walk_length_eq_two_mul hik h2k hne w₁ (by omega : w₁.length = 2 * d)
      have hle₂ :=
        ceilDiv_le_of_walk_length_eq_two_mul hik h2k hne w₂ (by omega : w₂.length = 2 * d)
      rw [ceilDiv_le_iff_le_mul hΔ, Nat.mul_comm] at hle₁ hle₂
      have hu := Finset.card_union_add_card_inter (A.1 ∩ C.1) (B.1 ∩ C.1)
      have hunion : ((A.1 ∩ C.1) ∪ (B.1 ∩ C.1)).card ≤ C.1.card :=
        Finset.card_le_card
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hinter_sub : (A.1 ∩ C.1) ∩ (B.1 ∩ C.1) ⊆ A.1 ∩ B.1 := by
        intro z hz
        simp only [Finset.mem_inter] at hz ⊢
        exact ⟨hz.1.1, hz.2.1⟩
      have hinter_le : ((A.1 ∩ C.1) ∩ (B.1 ∩ C.1)).card ≤ i :=
        (Finset.card_le_card hinter_sub).trans_eq hABi
      have hACk : (A.1 ∩ C.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have hBCk : (B.1 ∩ C.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq B.2
      rw [C.2] at hunion
      have hrΔ : 2 * (d * Δ) = r * Δ := by
        rw [hd, Nat.add_mul, Nat.two_mul]
      omega
    · have hle₁ :=
        card_inter_le_of_odd_walk hik h2k hne w₁ (by omega : w₁.length = 2 * d + 1)
      have hle₂ :=
        card_inter_le_of_odd_walk hik h2k hne w₂ (by omega : w₂.length = 2 * d + 1)
      change (A.1 ∩ C.1).card ≤ d * Δ + i at hle₁
      change (B.1 ∩ C.1).card ≤ d * Δ + i at hle₂
      have hsub : C.1 ⊆ (A.1 ∩ C.1) ∪ (B.1 ∩ C.1) ∪ (A.1 ∪ B.1)ᶜ := by
        intro z hzC
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        by_cases hzA : z ∈ A.1
        · exact Or.inl (Or.inl ⟨hzA, hzC⟩)
        · by_cases hzB : z ∈ B.1
          · exact Or.inl (Or.inr ⟨hzB, hzC⟩)
          · exact Or.inr (fun h ↦ h.elim hzA hzB)
      have hC_le : C.1.card ≤ (A.1 ∩ C.1).card + (B.1 ∩ C.1).card + (A.1 ∪ B.1)ᶜ.card :=
        (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hvenn := card_union_add_card_compl A.1 B.1
      rw [A.2, B.2, hABi] at hvenn
      rw [C.2] at hC_le
      have hrΔ : 2 * (d * Δ) + Δ = r * Δ := by
        rw [hd, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
  exact Nat.cast_le.mpr (by omega)

private lemma exists_odd_walk_of_girth_eq_four (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4) :
    ∃ (A : {s : Finset V // s.card = k}) (w : (generalizedJohnsonGraph V k i).Walk A A),
      w.length = 2 * ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1 := by
  set Δ := Fintype.card V - 2 * k + 2 * i
  obtain ⟨hΔ1, hΔlt⟩ := one_lt_gjParamDelta_and_lt_sub_of_girth_eq_four hik h2k hne hg4
  have hfour := (girth_generalizedJohnsonGraph_eq_four_iff hik h2k hne).mp hg4
  obtain ⟨A⟩ := gjVertices_nonempty (V := V) h2k
  obtain ⟨B, hABi⟩ := exists_finset_card_inter_eq hik.le (by omega) A
  have hAB : (generalizedJohnsonGraph V k i).Adj A B :=
    (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i) A B).mpr hABi
  have hAsdiff : (A.1 \ B.1).card = k - i := by
    rw [card_sdiff_eq_sub_inter, A.2, hABi]
  have hBsdiff : (B.1 \ A.1).card = k - i := by
    rw [card_sdiff_eq_sub_inter, B.2, Finset.inter_comm, hABi]
  have hcompl : (A.1 ∪ B.1)ᶜ.card = Δ - i := by
    have hvenn := card_union_add_card_compl A.1 B.1
    rw [A.2, B.2, hABi] at hvenn
    omega
  rcases Nat.even_or_odd ((k - i) ⌈/⌉ Δ) with heven | hodd
  · set x₀ := (k + i) / 2
    set y₀ := (k + i) ⌈/⌉ 2
    have hceil_eq : y₀ = (k + i + 1) / 2 := Nat.ceilDiv_eq_add_pred_div (k + i) 2
    have hx_le : i ≤ x₀ := by omega
    have hy_le : i ≤ y₀ := by omega
    have hp_le : x₀ - i ≤ (A.1 \ B.1).card := by
      rw [hAsdiff]
      omega
    have hq_le : y₀ - i ≤ (B.1 \ A.1).card := by
      rw [hBsdiff]
      omega
    obtain ⟨C, hCcard, hAC, hBC, _⟩ :=
      exists_finset_card_inter_triple A.1 B.1 hp_le hq_le hABi.symm.le (Nat.zero_le _)
    have hCcard_k : C.card = k := by omega
    let C' : {s : Finset V // s.card = k} := ⟨C, hCcard_k⟩
    have hAC_val : (A.1 ∩ C'.1).card = x₀ := by
      change (A.1 ∩ C).card = x₀
      omega
    have hBC_val : (B.1 ∩ C'.1).card = y₀ := by
      change (B.1 ∩ C).card = y₀
      omega
    have hedAC := edist_generalizedJohnsonGraph_of_girth_eq_four_even hik h2k hne hg4 heven
      (Or.inl hAC_val)
    have hedBC := edist_generalizedJohnsonGraph_of_girth_eq_four_even hik h2k hne hg4 heven
      (Or.inr hBC_val)
    have hedCB : (generalizedJohnsonGraph V k i).edist C' B =
        (((k - i) ⌈/⌉ Δ : ℕ) : ℕ∞) := by
      rwa [edist_comm]
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hedAC
    obtain ⟨q, hq⟩ := exists_walk_of_edist_eq_coe hedCB
    change p.length = (k - i) ⌈/⌉ Δ at hp
    refine ⟨A, p.append (q.append (.cons hAB.symm .nil)), ?_⟩
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
    omega
  · set x₀ := (k + i - Δ) / 2
    set y₀ := (k + i - Δ) ⌈/⌉ 2
    have hceil_eq : y₀ = (k + i - Δ + 1) / 2 := Nat.ceilDiv_eq_add_pred_div (k + i - Δ) 2
    have hkiΔ_le : k + i - Δ ≤ k - i := by omega
    have hp_le : x₀ ≤ (A.1 \ B.1).card := by
      rw [hAsdiff]
      omega
    have hq_le : y₀ ≤ (B.1 \ A.1).card := by
      rw [hBsdiff]
      omega
    obtain ⟨C, hCcard, hAC, hBC, _⟩ :=
      exists_finset_card_inter_triple A.1 B.1 hp_le hq_le (Nat.zero_le _) (le_of_eq rfl)
    have hCcard_k : C.card = k := by omega
    let C' : {s : Finset V // s.card = k} := ⟨C, hCcard_k⟩
    have hAC_val : (A.1 ∩ C'.1).card = x₀ := by change (A.1 ∩ C).card = x₀; omega
    have hBC_val : (B.1 ∩ C'.1).card = y₀ := by change (B.1 ∩ C).card = y₀; omega
    have hedAC := edist_generalizedJohnsonGraph_of_girth_eq_four_odd hik h2k hne hg4 hodd
      (Or.inl hAC_val)
    have hedBC := edist_generalizedJohnsonGraph_of_girth_eq_four_odd hik h2k hne hg4 hodd
      (Or.inr hBC_val)
    have hedCB : (generalizedJohnsonGraph V k i).edist C' B =
        (((k - i) ⌈/⌉ Δ : ℕ) : ℕ∞) := by
      rwa [edist_comm]
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hedAC
    obtain ⟨q, hq⟩ := exists_walk_of_edist_eq_coe hedCB
    change p.length = (k - i) ⌈/⌉ Δ at hp
    refine ⟨A, p.append (q.append (.cons hAB.symm .nil)), ?_⟩
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
    omega

/-- Under the standing parameters and `(generalizedJohnsonGraph V k i).girth = 4`,
`generalizedJohnsonGraph V k i` is not bipartite. -/
theorem not_isBipartite_generalizedJohnsonGraph_of_girth_eq_four (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4) :
    ¬ (generalizedJohnsonGraph V k i).IsBipartite := by
  obtain ⟨A, w, hlen⟩ := exists_odd_walk_of_girth_eq_four hik h2k hne hg4
  intro hbip
  exact (Nat.not_even_iff_odd.mpr ⟨_, hlen⟩) (isBipartite_iff_forall_walk_even.mp hbip A w)

/-- Under the standing parameters and `(generalizedJohnsonGraph V k i).girth = 4`, the extended
odd girth of `generalizedJohnsonGraph V k i` equals `2 * ((k - i) ⌈/⌉ Δ) + 1`, where
`Δ = Fintype.card V - 2 * k + 2 * i`. -/
theorem eoddGirth_generalizedJohnsonGraph_of_girth_eq_four (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4) :
    (generalizedJohnsonGraph V k i).eoddGirth =
      ((2 * ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (eoddGirth_generalizedJohnsonGraph_ge hik h2k hne)
  obtain ⟨_, w, hlen⟩ := exists_odd_walk_of_girth_eq_four hik h2k hne hg4
  have hle := w.eoddGirth_le_length_of_odd ⟨_, hlen⟩
  rwa [hlen] at hle

/-- Under the standing parameters and `(generalizedJohnsonGraph V k i).girth = 4`, the
natural-number odd girth of `generalizedJohnsonGraph V k i` equals `2 * ((k - i) ⌈/⌉ Δ) + 1`,
where `Δ = Fintype.card V - 2 * k + 2 * i`. -/
theorem oddGirth_generalizedJohnsonGraph_of_girth_eq_four (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hg4 : (generalizedJohnsonGraph V k i).girth = 4) :
    (generalizedJohnsonGraph V k i).oddGirth =
      2 * ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1 := by
  rw [oddGirth_def, eoddGirth_generalizedJohnsonGraph_of_girth_eq_four hik h2k hne hg4,
    ENat.toNat_natCast]

end GirthFourOddGirth

/-! ### 3. General Odd-Girth Theorem -/

section GeneralOddGirth

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the extended
odd girth of `generalizedJohnsonGraph V k i` equals `2 * ((k - i) ⌈/⌉ Δ) + 1`, where
`Δ = Fintype.card V - 2 * k + 2 * i`. -/
theorem eoddGirth_generalizedJohnsonGraph (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).eoddGirth =
      ((2 * ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1 : ℕ) : ℕ∞) := by
  set Δ := Fintype.card V - 2 * k + 2 * i
  have hΔ : 0 < Δ := gjParamDelta_pos h2k hne
  by_cases h3 : 3 * (k - i) ≤ Fintype.card V
  · have heg3 := (egirth_generalizedJohnsonGraph_eq_three_iff hik h2k hne).mpr h3
    obtain ⟨_, w, hw, hlen⟩ :=
      exists_egirth_eq_length.mpr (not_isAcyclic_generalizedJohnsonGraph hik h2k hne)
    have hw3 : w.length = 3 := ENat.natCast_inj.mp (hlen.symm.trans heg3)
    have hle : (generalizedJohnsonGraph V k i).eoddGirth ≤ 3 := by
      have h := hw.eoddGirth_le_length (hw3 ▸ by decide : Odd w.length)
      rwa [hw3] at h
    have he3 : (generalizedJohnsonGraph V k i).eoddGirth = 3 := le_antisymm hle three_le_eoddGirth
    have hceil1 : (k - i) ⌈/⌉ Δ = 1 :=
      ceilDiv_eq_of_lt_le_mul hΔ (by simp; omega) (by rw [zero_add, one_mul]; omega)
    rw [he3, hceil1]
    rfl
  · by_cases hodd : ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)
    · have hg4 := (girth_generalizedJohnsonGraph_eq_four_iff hik h2k hne).mpr ⟨by omega, hodd⟩
      exact eoddGirth_generalizedJohnsonGraph_of_girth_eq_four hik h2k hne hg4
    · push Not at hodd
      obtain ⟨hcard, hi0⟩ := hodd
      subst hi0
      have hΔ1 : Δ = 1 := by omega
      rw [hΔ1, Nat.sub_zero, ceilDiv_one]
      have hk2 : 2 ≤ k := by omega
      rcases eq_or_lt_of_le hk2 with rfl | hkgt
      · obtain ⟨_, heg5, _⟩ := egirth_petersen_eq_five (V := V) hcard
        obtain ⟨_, w, hw, hlen⟩ :=
          exists_egirth_eq_length.mpr (not_isAcyclic_generalizedJohnsonGraph hik h2k hne)
        have hw5 : w.length = 5 := ENat.natCast_inj.mp (hlen.symm.trans heg5)
        have hle : (generalizedJohnsonGraph V 2 0).eoddGirth ≤ 5 := by
          have h := hw.eoddGirth_le_length (hw5 ▸ by decide : Odd w.length)
          rwa [hw5] at h
        have hge : (5 : ℕ∞) ≤ (generalizedJohnsonGraph V 2 0).eoddGirth :=
          heg5 ▸ egirth_le_eoddGirth
        exact le_antisymm hle hge
      · exact eoddGirth_oddGraph hkgt hcard

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`,
`generalizedJohnsonGraph V k i` is not bipartite. -/
theorem not_isBipartite_generalizedJohnsonGraph (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    ¬ (generalizedJohnsonGraph V k i).IsBipartite := by
  rw [← eoddGirth_ne_top, eoddGirth_generalizedJohnsonGraph hik h2k hne]
  exact ENat.natCast_ne_top _

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
natural-number odd girth of `generalizedJohnsonGraph V k i` equals `2 * ((k - i) ⌈/⌉ Δ) + 1`,
where `Δ = Fintype.card V - 2 * k + 2 * i`. -/
theorem oddGirth_generalizedJohnsonGraph (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).oddGirth =
      2 * ((k - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1 := by
  rw [oddGirth_def, eoddGirth_generalizedJohnsonGraph hik h2k hne, ENat.toNat_natCast]

end GeneralOddGirth

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuity witness in the girth-`4` regime with even `(k - i) ⌈/⌉ Δ = 2`:
`generalizedJohnsonGraph (Fin 8) 3 0` is connected, nonbipartite, and has girth `4`, odd girth `5`,
and diameter `2`. -/
theorem witness_generalizedJohnsonGraph_8_3_0 :
    (generalizedJohnsonGraph (Fin 8) 3 0).Connected ∧
      ¬ (generalizedJohnsonGraph (Fin 8) 3 0).IsBipartite ∧
      (generalizedJohnsonGraph (Fin 8) 3 0).girth = 4 ∧
      (generalizedJohnsonGraph (Fin 8) 3 0).oddGirth = 5 ∧
      (generalizedJohnsonGraph (Fin 8) 3 0).diam = 2 := by
  have hik : (0 : ℕ) < 3 := by decide
  have h2k : 2 * 3 ≤ Fintype.card (Fin 8) := by simp
  have hne : ¬ (Fintype.card (Fin 8) = 2 * 3 ∧ (0 : ℕ) = 0) := by simp
  refine ⟨connected_generalizedJohnsonGraph hik h2k hne,
    not_isBipartite_generalizedJohnsonGraph hik h2k hne, ?_, ?_, ?_⟩
  · rw [girth_generalizedJohnsonGraph hik h2k hne]
    simp
  · rw [oddGirth_generalizedJohnsonGraph hik h2k hne]
    decide
  · rw [diam_generalizedJohnsonGraph hik h2k hne]
    decide

/-- Concrete non-vacuity witness in the girth-`4` regime with positive overlap `i = 1` and even
`(k - i) ⌈/⌉ Δ = 2`: `generalizedJohnsonGraph (Fin 8) 4 1` is connected, nonbipartite, and has
girth `4`, odd girth `5`, and diameter `3`. -/
theorem witness_generalizedJohnsonGraph_8_4_1 :
    (generalizedJohnsonGraph (Fin 8) 4 1).Connected ∧
      ¬ (generalizedJohnsonGraph (Fin 8) 4 1).IsBipartite ∧
      (generalizedJohnsonGraph (Fin 8) 4 1).girth = 4 ∧
      (generalizedJohnsonGraph (Fin 8) 4 1).oddGirth = 5 ∧
      (generalizedJohnsonGraph (Fin 8) 4 1).diam = 3 := by
  have hik : (1 : ℕ) < 4 := by decide
  have h2k : 2 * 4 ≤ Fintype.card (Fin 8) := by simp
  have hne : ¬ (Fintype.card (Fin 8) = 2 * 4 ∧ (1 : ℕ) = 0) := by simp
  refine ⟨connected_generalizedJohnsonGraph hik h2k hne,
    not_isBipartite_generalizedJohnsonGraph hik h2k hne, ?_, ?_, ?_⟩
  · rw [girth_generalizedJohnsonGraph hik h2k hne]
    simp
  · rw [oddGirth_generalizedJohnsonGraph hik h2k hne]
    decide
  · rw [diam_generalizedJohnsonGraph hik h2k hne]
    decide

/-- Concrete non-vacuity witness in the girth-`4` regime with odd `(k - i) ⌈/⌉ Δ = 3`:
`generalizedJohnsonGraph (Fin 12) 6 1` is connected, nonbipartite, and has girth `4`, odd girth
`7`, and diameter `3`. -/
theorem witness_generalizedJohnsonGraph_12_6_1 :
    (generalizedJohnsonGraph (Fin 12) 6 1).Connected ∧
      ¬ (generalizedJohnsonGraph (Fin 12) 6 1).IsBipartite ∧
      (generalizedJohnsonGraph (Fin 12) 6 1).girth = 4 ∧
      (generalizedJohnsonGraph (Fin 12) 6 1).oddGirth = 7 ∧
      (generalizedJohnsonGraph (Fin 12) 6 1).diam = 3 := by
  have hik : (1 : ℕ) < 6 := by decide
  have h2k : 2 * 6 ≤ Fintype.card (Fin 12) := by simp
  have hne : ¬ (Fintype.card (Fin 12) = 2 * 6 ∧ (1 : ℕ) = 0) := by simp
  refine ⟨connected_generalizedJohnsonGraph hik h2k hne,
    not_isBipartite_generalizedJohnsonGraph hik h2k hne, ?_, ?_, ?_⟩
  · rw [girth_generalizedJohnsonGraph hik h2k hne]
    simp
  · rw [oddGirth_generalizedJohnsonGraph hik h2k hne]
    decide
  · rw [diam_generalizedJohnsonGraph hik h2k hne]
    decide

/-- Concrete non-vacuity witness in the odd-graph regime: `generalizedJohnsonGraph (Fin 7) 3 0`
is connected, nonbipartite, and has girth `6`, odd girth `7`, and diameter `3`. -/
theorem witness_generalizedJohnsonGraph_7_3_0 :
    (generalizedJohnsonGraph (Fin 7) 3 0).Connected ∧
      ¬ (generalizedJohnsonGraph (Fin 7) 3 0).IsBipartite ∧
      (generalizedJohnsonGraph (Fin 7) 3 0).girth = 6 ∧
      (generalizedJohnsonGraph (Fin 7) 3 0).oddGirth = 7 ∧
      (generalizedJohnsonGraph (Fin 7) 3 0).diam = 3 := by
  have hik : (0 : ℕ) < 3 := by decide
  have h2k : 2 * 3 ≤ Fintype.card (Fin 7) := by simp
  have hne : ¬ (Fintype.card (Fin 7) = 2 * 3 ∧ (0 : ℕ) = 0) := by simp
  refine ⟨connected_generalizedJohnsonGraph hik h2k hne,
    not_isBipartite_generalizedJohnsonGraph hik h2k hne, ?_, ?_, ?_⟩
  · rw [girth_generalizedJohnsonGraph hik h2k hne]
    simp
  · rw [oddGirth_generalizedJohnsonGraph hik h2k hne]
    decide
  · rw [diam_generalizedJohnsonGraph hik h2k hne]
    decide

end NonVacuityWitnesses

end Papers.arxiv_2304_02864
