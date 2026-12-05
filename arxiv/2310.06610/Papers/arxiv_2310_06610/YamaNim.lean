module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Kimura, Takahiro Yamashita, "On
   variations of Yama Nim and Triangular Nim", arXiv:2310.06610,
   https://arxiv.org/abs/2310.06610v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06610.Preliminaries

/-!
# Yama Nim: Normal-Play Grundy Numbers and Misère-Play Winning Positions

This module formalizes the Yama Nim portion of Section 2 (`Grundy numbers for Yama Nim and
Triangular Nim`) of *On variations of Yama Nim and Triangular Nim* (`arXiv:2310.06610`), proved
entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06610.yamaNim`: the Yama Nim game digraph on `ℕ × ℕ`, with
  `yamaNim_swapIso`, `yamaNim_wellFounded_flip`, and `yamaNim_isOutLocallyFinite`.
- `Papers.arxiv_2310_06610.yamaGrundy`: closed-form Grundy value formula for Yama Nim.
- `Papers.arxiv_2310_06610.thm_yama1`: exact agreement of `yamaNim.grundy` with `yamaGrundy`,
  proved via `prop_grundy` from the paper's partition `S_i`.
- `Papers.arxiv_2310_06610.cor_yama2_isSink`: sink characterization `x ≤ 1 ∧ y ≤ 1`.
- `Papers.arxiv_2310_06610.not_cor_yama2_literal`: disproof at `(0, 2)` of the literal statement
  that having a Grundy-`0` option guarantees having a Grundy-`1` option.
- `Papers.arxiv_2310_06610.cor_yama2_step_repaired`: repaired existence of a Grundy-`1` option
  from every non-sink position of Grundy value `0`.
- `Papers.arxiv_2310_06610.cor_yama2_finalPhase`,
  `Papers.arxiv_2310_06610.cor_yama2_isMisereAdmissible`,
  `Papers.arxiv_2310_06610.cor_yama2_universallyMisereAdmissible`, and
  `Papers.arxiv_2310_06610.cor_yama2_miserePPosition`: Yamasaki final-phase classification,
  universal misère admissibility, and characterization of misère P-positions (`min x y = 0` and
  `2 ≤ max x y`).

## Source correspondence

- `main.tex` Section 2 (`Yama Nim`, lines 165–184):
  - Definition (Yama Nim, lines 167–168): `yamaNim`.
  - Theorem `\label{yama1}` (lines 170–179): `yamaGrundy`, `thm_yama1`.
  - Corollary `\label{yama2}` (lines 181–184): `cor_yama2_isSink`, `not_cor_yama2_literal`,
    `cor_yama2_step_repaired`, `cor_yama2_finalPhase`, `cor_yama2_isMisereAdmissible`,
    `cor_yama2_universallyMisereAdmissible`, `cor_yama2_miserePPosition`.

## Formalization Notes

- Corollary (`\label{yama2}`, `main.tex:181`): the literal text writes "When `(x, y)` has some
  option with its Grundy number `0`, then there is an option `(x', y')` with the Grundy number
  `1`". At `(0, 2)`, the unique option is `(1, 0)` (which has Grundy number `0`), and there is no
  option with Grundy number `1` (`not_cor_yama2_literal`). The proof in `main.tex:183` assumes
  `g(x, y) = 0` with non-empty options (`¬ yamaNim.IsSink`), under which the claim holds
  (`cor_yama2_step_repaired`).
-/

public section

namespace Papers.arxiv_2310_06610

section YamaNimDigraph

/-- The game digraph of **Yama Nim** on `ℕ × ℕ`: from `(x, y)`, a player removes `i ≥ 2` tokens
from one heap and returns `1` token to the other heap, reaching `(x - i, y + 1)` when `2 ≤ i ≤ x`
or `(x + 1, y - i)` when `2 ≤ i ≤ y`. -/
def yamaNim : Digraph (ℕ × ℕ) where
  Adj p q :=
    (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ q = (p.1 - i, p.2 + 1)) ∨
      (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ q = (p.1 + 1, p.2 - i))

/-- Definitional unfolding of `yamaNim`. -/
lemma yamaNim_def :
    yamaNim =
      ⟨fun p q ↦
        (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ q = (p.1 - i, p.2 + 1)) ∨
          (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ q = (p.1 + 1, p.2 - i))⟩ := by
  rfl

/-- Adjacency characterization for `yamaNim`. -/
@[simp]
theorem yamaNim_adj_iff {p q : ℕ × ℕ} :
    yamaNim.Adj p q ↔
      (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ q = (p.1 - i, p.2 + 1)) ∨
        (∃ i : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ q = (p.1 + 1, p.2 - i)) := by
  rfl

private lemma yamaNim_adj_swap {p q : ℕ × ℕ} (h : yamaNim.Adj p q) :
    yamaNim.Adj p.swap q.swap := by
  rcases yamaNim_adj_iff.mp h with ⟨i, hi2, hip, rfl⟩ | ⟨i, hi2, hip, rfl⟩
  · exact yamaNim_adj_iff.mpr (.inr ⟨i, hi2, hip, rfl⟩)
  · exact yamaNim_adj_iff.mpr (.inl ⟨i, hi2, hip, rfl⟩)

/-- Coordinate transposition `(x, y) ↦ (y, x)` as an automorphism of `yamaNim`. -/
def yamaNim_swapIso : yamaNim.Iso yamaNim where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' := ⟨yamaNim_adj_swap, yamaNim_adj_swap⟩

/-- Evaluation of `yamaNim_swapIso` on a pair `p`. -/
@[simp]
theorem yamaNim_swapIso_apply (p : ℕ × ℕ) : yamaNim_swapIso p = p.swap := by
  rfl

/-- Evaluation of `yamaNim_swapIso.symm` on a pair `p`. -/
@[simp]
theorem yamaNim_swapIso_symm_apply (p : ℕ × ℕ) : yamaNim_swapIso.symm p = p.swap := by
  rfl

/-- Every move in `yamaNim` strictly decreases the total token count `p.1 + p.2`. -/
theorem add_lt_add_of_yamaNim_adj {p q : ℕ × ℕ} (h : yamaNim.Adj p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases yamaNim_adj_iff.mp h with ⟨i, hi2, hip, rfl⟩ | ⟨i, hi2, hip, rfl⟩ <;> omega

/-- The reverse move relation of `yamaNim` is well-founded. -/
theorem yamaNim_wellFounded_flip : WellFounded (flip yamaNim.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) add_lt_add_of_yamaNim_adj

/-- `yamaNim` is out-locally finite: every position has finitely many legal options. -/
theorem yamaNim_isOutLocallyFinite : yamaNim.IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]
  intro p
  refine ((Set.finite_le_nat (p.1 + 1)).prod (Set.finite_le_nat (p.2 + 1))).subset fun q hq ↦ ?_
  change q.1 ≤ p.1 + 1 ∧ q.2 ≤ p.2 + 1
  rcases yamaNim_adj_iff.mp (Digraph.mem_outNeighborSet_iff.mp hq) with
    ⟨i, _, hip, rfl⟩ | ⟨i, _, hip, rfl⟩ <;> omega

/-- Closed-form Grundy value formula for Yama Nim: `0` when `|x - y| ≤ 1`, and `min x y + 1`
otherwise. -/
def yamaGrundy (p : ℕ × ℕ) : ℕ :=
  if p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1 then 0 else min p.1 p.2 + 1

/-- Definitional unfolding of `yamaGrundy`. -/
lemma yamaGrundy_def :
    yamaGrundy = fun p : ℕ × ℕ ↦
      if p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1 then 0 else min p.1 p.2 + 1 := by
  rfl

/-- Pointwise evaluation of `yamaGrundy`. -/
theorem yamaGrundy_apply (p : ℕ × ℕ) :
    yamaGrundy p = if p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1 then 0 else min p.1 p.2 + 1 := by
  rfl

/-- `yamaGrundy` is symmetric under swapping the two heaps. -/
@[simp]
theorem yamaGrundy_swap (p : ℕ × ℕ) : yamaGrundy p.swap = yamaGrundy p := by
  simp only [yamaGrundy_apply, Prod.fst_swap, Prod.snd_swap, and_comm, min_comm]

/-- `yamaGrundy p = 0` holds if and only if the two heap sizes differ by at most `1`. -/
@[simp]
theorem yamaGrundy_eq_zero_iff {p : ℕ × ℕ} :
    yamaGrundy p = 0 ↔ p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1 := by
  rw [yamaGrundy_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact ⟨False.elim, fun hh ↦ absurd hh h⟩

/-- `yamaGrundy p = 1` holds if and only if the smaller heap is empty and the larger has size at
least `2`. -/
@[simp]
theorem yamaGrundy_eq_one_iff {p : ℕ × ℕ} :
    yamaGrundy p = 1 ↔ min p.1 p.2 = 0 ∧ 2 ≤ max p.1 p.2 := by
  rw [yamaGrundy_apply]
  rcases le_total p.1 p.2 with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    split_ifs with h
    · exact ⟨False.elim, fun h1 ↦ by omega⟩
    · exact ⟨fun h0 ↦ by omega, fun h1 ↦ by omega⟩
  · rw [min_eq_right hle, max_eq_left hle]
    split_ifs with h
    · exact ⟨False.elim, fun h1 ↦ by omega⟩
    · exact ⟨fun h0 ↦ by omega, fun h1 ↦ by omega⟩

/-- Diagonal positions `(x, x)` have `yamaGrundy (x, x) = 0`. -/
theorem yamaGrundy_diag (x : ℕ) : yamaGrundy (x, x) = 0 :=
  yamaGrundy_eq_zero_iff.mpr (by omega)

/-- When `|x - y| ≤ 1`, `yamaGrundy (x, y) = 0`. -/
@[simp]
theorem yamaGrundy_of_le {p : ℕ × ℕ} (h1 : p.1 ≤ p.2 + 1) (h2 : p.2 ≤ p.1 + 1) :
    yamaGrundy p = 0 :=
  yamaGrundy_eq_zero_iff.mpr ⟨h1, h2⟩

/-- When `x + 1 < y`, `yamaGrundy (x, y) = x + 1`. -/
@[simp]
theorem yamaGrundy_of_add_one_lt_right {p : ℕ × ℕ} (h : p.1 + 1 < p.2) :
    yamaGrundy p = p.1 + 1 := by
  rw [yamaGrundy_apply, ite_eq_right_iff.mpr (fun h' ↦ by omega), min_eq_left (by omega)]

/-- When `y + 1 < x`, `yamaGrundy (x, y) = y + 1`. -/
@[simp]
theorem yamaGrundy_of_add_one_lt_left {p : ℕ × ℕ} (h : p.2 + 1 < p.1) :
    yamaGrundy p = p.2 + 1 := by
  rw [yamaGrundy_apply, ite_eq_right_iff.mpr (fun h' ↦ by omega), min_eq_right (by omega)]

end YamaNimDigraph

section YamaGrundy

/-- The normal-play Grundy value of any position `p : ℕ × ℕ` in `yamaNim` is `yamaGrundy p`: `0`
when `|p.1 - p.2| ≤ 1`, and `min p.1 p.2 + 1` otherwise. Proved via `prop_grundy` on the
partition `S_0 = {(x, y) | |x - y| ≤ 1}` and `S_i = {(x, y) ∉ S_0 | min x y + 1 = i}` (`i > 0`). -/
@[simp]
theorem thm_yama1 (p : ℕ × ℕ) :
    yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite p = yamaGrundy p := by
  let S0 : Set (ℕ × ℕ) := {q | q.1 ≤ q.2 + 1 ∧ q.2 ≤ q.1 + 1}
  let S : ℕ → Set (ℕ × ℕ)
    | 0 => S0
    | n + 1 => {q | q ∉ S0 ∧ min q.1 q.2 + 1 = n + 1}
  have hpart : ∀ q : ℕ × ℕ, ∃! i : ℕ, q ∈ S i := by
    intro q
    by_cases hq : q ∈ S0
    · refine ⟨0, hq, fun j hj ↦ ?_⟩
      rcases j with _ | k
      · rfl
      · exact (hj.1 hq).elim
    · refine ⟨min q.1 q.2 + 1, ⟨hq, rfl⟩, fun j hj ↦ ?_⟩
      rcases j with _ | k
      · exact (hq hj).elim
      · exact hj.2.symm
  have hstab : ∀ i : ℕ, ∀ u ∈ S i, ∀ v : ℕ × ℕ, yamaNim.Adj u v → v ∉ S i := by
    intro i u hu v huv hv
    rcases i with _ | n
    · change u.1 ≤ u.2 + 1 ∧ u.2 ≤ u.1 + 1 at hu
      rcases yamaNim_adj_iff.mp huv with ⟨k, hk2, hku, rfl⟩ | ⟨k, hk2, hku, rfl⟩ <;>
        exact absurd hv (by change ¬ (_ ≤ _ + 1 ∧ _ ≤ _ + 1); omega)
    · have hswap_step : ∀ a : ℕ × ℕ, a.1 < a.2 →
          a ∉ S0 → min a.1 a.2 + 1 = n + 1 →
          ∀ b : ℕ × ℕ, yamaNim.Adj a b → b ∉ S0 → min b.1 b.2 + 1 = n + 1 → False := by
        intro a halt ha0 hai b hab hb0 hbi
        change ¬ (a.1 ≤ a.2 + 1 ∧ a.2 ≤ a.1 + 1) at ha0
        change ¬ (b.1 ≤ b.2 + 1 ∧ b.2 ≤ b.1 + 1) at hb0
        rcases yamaNim_adj_iff.mp hab with ⟨k, hk2, hka, rfl⟩ | ⟨k, hk2, hka, rfl⟩
        · dsimp only at hbi
          omega
        · have hb2 : a.2 - k = a.1 := by dsimp only at hbi; omega
          exact hb0 ⟨by dsimp only; omega, by dsimp only; omega⟩
      rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
      · exact hswap_step u hlt hu.1 hu.2 v huv hv.1 hv.2
      · exact hu.1 ⟨by omega, by omega⟩
      · refine hswap_step u.swap (by simpa using hgt) ?_ ?_ v.swap
          (yamaNim_adj_swap huv) ?_ ?_
        · intro h
          exact hu.1 ⟨h.2, h.1⟩
        · simpa [min_comm] using hu.2
        · intro h
          exact hv.1 ⟨h.2, h.1⟩
        · simpa [min_comm] using hv.2
  have hdom : ∀ i : ℕ, ∀ u ∈ S i, ∀ j : ℕ, j < i → ∃ v : ℕ × ℕ, yamaNim.Adj u v ∧ v ∈ S j := by
    intro i u hu j hj
    rcases i with _ | n
    · exact (Nat.not_lt_zero j hj).elim
    · have hdom_lt : ∀ a : ℕ × ℕ, a.1 < a.2 →
          a ∉ S0 → min a.1 a.2 + 1 = n + 1 →
          ∃ b : ℕ × ℕ, yamaNim.Adj a b ∧ b ∈ S j := by
        intro a halt ha0 hai
        change ¬ (a.1 ≤ a.2 + 1 ∧ a.2 ≤ a.1 + 1) at ha0
        have ha_gap : a.1 + 2 ≤ a.2 := by omega
        have hn_eq : n = a.1 := by omega
        rcases j with _ | m
        · refine ⟨(a.1 + 1, a.1), yamaNim_adj_iff.mpr (.inr ⟨a.2 - a.1, by omega, by omega, ?_⟩),
            ⟨by omega, by omega⟩⟩
          exact Prod.ext rfl (by omega)
        · refine ⟨(a.1 + 1, m), yamaNim_adj_iff.mpr (.inr ⟨a.2 - m, by omega, by omega, ?_⟩),
            ?_⟩
          · exact Prod.ext rfl (by omega)
          · refine ⟨?_, ?_⟩
            · change ¬ (a.1 + 1 ≤ m + 1 ∧ m ≤ a.1 + 1 + 1)
              omega
            · dsimp only
              omega
      rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
      · exact hdom_lt u hlt hu.1 hu.2
      · exact (hu.1 ⟨by omega, by omega⟩).elim
      · obtain ⟨w, huw, hwS⟩ := hdom_lt u.swap (by simpa using hgt)
          (fun h ↦ hu.1 ⟨h.2, h.1⟩) (by simpa [min_comm] using hu.2)
        refine ⟨w.swap, ?_, ?_⟩
        · simpa [Prod.swap_swap] using yamaNim_adj_swap huw
        · rcases j with _ | m
          · exact ⟨hwS.2, hwS.1⟩
          · exact ⟨fun h ↦ hwS.1 ⟨h.2, h.1⟩, by simpa [min_comm] using hwS.2⟩
  refine (prop_grundy (hwf := yamaNim_wellFounded_flip) (hfin := yamaNim_isOutLocallyFinite)
    S hpart hstab hdom (yamaGrundy p) p).mp ?_
  by_cases hp : p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1
  · rw [yamaGrundy_of_le hp.1 hp.2]
    exact hp
  · rw [yamaGrundy_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
    exact ⟨hp, rfl⟩

end YamaGrundy

section YamaMisere

/-- In `yamaNim`, a position `(x, y)` is a terminal sink if and only if `x ≤ 1` and `y ≤ 1`. -/
@[simp]
theorem cor_yama2_isSink {p : ℕ × ℕ} :
    yamaNim.IsSink p ↔ p.1 ≤ 1 ∧ p.2 ≤ 1 := by
  rw [Digraph.isSink_iff]
  constructor
  · intro hs
    constructor
    · by_contra hgt
      exact hs (p.1 - 2, p.2 + 1) (yamaNim_adj_iff.mpr (.inl ⟨2, le_rfl, by omega, rfl⟩))
    · by_contra hgt
      exact hs (p.1 + 1, p.2 - 2) (yamaNim_adj_iff.mpr (.inr ⟨2, le_rfl, by omega, rfl⟩))
  · rintro ⟨hp1, hp2⟩ q hq
    rcases yamaNim_adj_iff.mp hq with ⟨i, hi2, hip, _⟩ | ⟨i, hi2, hip, _⟩ <;> omega

/-- The unique legal move from `(0, 2)` in `yamaNim` is `(1, 0)`. -/
theorem yamaNim_adj_zero_two_iff {q : ℕ × ℕ} :
    yamaNim.Adj (0, 2) q ↔ q = (1, 0) := by
  rw [yamaNim_adj_iff]
  constructor
  · rintro (⟨i, hi2, hi0, _⟩ | ⟨i, hi2, hi2', rfl⟩)
    · omega
    · have hi : i = 2 := by omega
      subst hi
      rfl
  · rintro rfl
    exact .inr ⟨2, le_rfl, le_rfl, rfl⟩

/-- Erratum counterexample: the literal claim that every position in `yamaNim` admitting a
Grundy-`0` option also admits a Grundy-`1` option is false at `(0, 2)`, whose sole option is
`(1, 0)` (with Grundy value `0`). -/
theorem not_cor_yama2_literal :
    ¬ (∀ p : ℕ × ℕ,
      (∃ q : ℕ × ℕ, yamaNim.Adj p q ∧
        yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite q = 0) →
      ∃ r : ℕ × ℕ, yamaNim.Adj p r ∧
        yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite r = 1) := by
  intro h
  have hex : ∃ q : ℕ × ℕ, yamaNim.Adj (0, 2) q ∧
      yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite q = 0 := by
    refine ⟨(1, 0), yamaNim_adj_zero_two_iff.mpr rfl, ?_⟩
    simp
  obtain ⟨r, hr, hgr⟩ := h (0, 2) hex
  rw [yamaNim_adj_zero_two_iff] at hr
  subst hr
  simp at hgr

/-- Repaired step lemma for Yama Nim: every non-sink position of Grundy value `0` admits an option
of Grundy value `1` (namely `(x + 1, 0)` when `x ≤ y`, and `(0, y + 1)` when `y < x`). -/
theorem cor_yama2_step_repaired {p : ℕ × ℕ} (hns : ¬ yamaNim.IsSink p)
    (hg : yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite p = 0) :
    ∃ q : ℕ × ℕ, yamaNim.Adj p q ∧
      yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite q = 1 := by
  rw [thm_yama1, yamaGrundy_eq_zero_iff] at hg
  rw [cor_yama2_isSink] at hns
  rcases le_or_gt p.1 p.2 with hxy | hyx
  · refine ⟨(p.1 + 1, 0), yamaNim_adj_iff.mpr (.inr ⟨p.2, by omega, le_rfl, ?_⟩), ?_⟩
    · exact Prod.ext rfl (by omega)
    · simp only [thm_yama1, yamaGrundy_eq_one_iff]
      omega
  · refine ⟨(0, p.2 + 1), yamaNim_adj_iff.mpr (.inl ⟨p.1, by omega, le_rfl, ?_⟩), ?_⟩
    · exact Prod.ext (by omega) rfl
    · simp only [thm_yama1, yamaGrundy_eq_one_iff]
      omega

/-- Every position in `yamaNim` of Grundy value at most `1` lies in the Yamasaki final phase. -/
theorem cor_yama2_finalPhase {p : ℕ × ℕ}
    (hp : yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite p ≤ 1) :
    yamaNim.IsFinalPhase yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite p :=
  (remark_misere2_repaired fun _ hns hg ↦ cor_yama2_step_repaired hns hg).1 p hp

/-- A position in `yamaNim` lies in the Yamasaki final phase if and only if its Grundy value is at
most `1`. -/
@[simp]
theorem cor_yama2_isFinalPhase_iff {p : ℕ × ℕ} :
    yamaNim.IsFinalPhase yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite p ↔
      yamaGrundy p ≤ 1 := by
  refine ⟨fun hf ↦ ?_, fun hp ↦ cor_yama2_finalPhase (by simpa [thm_yama1] using hp)⟩
  have hle := Digraph.grundy_le_one_of_isFinalPhase hf
  rwa [thm_yama1] at hle

/-- `yamaNim` is misère-admissible in the sense of Yamasaki. -/
theorem cor_yama2_isMisereAdmissible :
    yamaNim.IsMisereAdmissible yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite := by
  rw [Digraph.isMisereAdmissible_iff]
  intro p hp
  obtain ⟨q, hpq, hgq⟩ := yamaNim.exists_adj_grundy_eq (s := p) (b := 1) hp
  exact .inr ⟨q, hpq, hgq, cor_yama2_finalPhase (by omega)⟩

/-- `yamaNim` is universally misère-admissible in the sense of Yamasaki. -/
theorem cor_yama2_universallyMisereAdmissible :
    yamaNim.IsUniversallyMisereAdmissible yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite :=
  (remark_misere2_repaired fun _ hns hg ↦ cor_yama2_step_repaired hns hg).2
    cor_yama2_isMisereAdmissible

/-- Misère P-positions of `yamaNim` are precisely the positions `(x, y)` with `min x y = 0` and
`max x y ≥ 2` (equivalently, positions of Grundy value `1`). -/
@[simp]
theorem cor_yama2_miserePPosition {p : ℕ × ℕ} :
    yamaNim.IsMiserePPosition yamaNim_wellFounded_flip p ↔
      min p.1 p.2 = 0 ∧ 2 ≤ max p.1 p.2 := by
  rw [prop_misereP.{0, 0, 0}.1 cor_yama2_isMisereAdmissible p]
  constructor
  · rintro (⟨hg0, hnf⟩ | ⟨hg1, _⟩)
    · exact (hnf (cor_yama2_finalPhase (by omega))).elim
    · rw [thm_yama1] at hg1
      exact yamaGrundy_eq_one_iff.mp hg1
  · intro hp
    refine .inr ⟨?_, ?_⟩
    · rw [thm_yama1]
      exact yamaGrundy_eq_one_iff.mpr hp
    · refine cor_yama2_finalPhase ?_
      rw [thm_yama1, yamaGrundy_eq_one_iff.mpr hp]

/-- Misère N-positions of `yamaNim` are precisely the positions `(x, y)` not satisfying
`min x y = 0 ∧ 2 ≤ max x y`. -/
theorem cor_yama2_misereNPosition {p : ℕ × ℕ} :
    yamaNim.IsMisereNPosition yamaNim_wellFounded_flip p ↔
      ¬ (min p.1 p.2 = 0 ∧ 2 ≤ max p.1 p.2) := by
  rw [Digraph.isMisereNPosition_iff_not_isMiserePPosition, cor_yama2_miserePPosition]

/-- Concrete sanity checks for `yamaNim` Grundy values, sinks, options from `(0, 2)`, and misère
P/N-positions. -/
theorem yamaNim_concrete_examples :
    yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite (0, 0) = 0 ∧
      yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite (1, 1) = 0 ∧
      yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite (0, 2) = 1 ∧
      yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite (2, 0) = 1 ∧
      yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite (1, 3) = 2 ∧
      yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite (3, 1) = 2 ∧
      yamaNim.IsSink (0, 0) ∧
      yamaNim.IsSink (1, 1) ∧
      ¬ yamaNim.IsSink (0, 2) ∧
      yamaNim.Adj (0, 2) (1, 0) ∧
      yamaNim.grundy yamaNim_wellFounded_flip yamaNim_isOutLocallyFinite (1, 0) = 0 ∧
      yamaNim.IsMiserePPosition yamaNim_wellFounded_flip (0, 2) ∧
      yamaNim.IsMiserePPosition yamaNim_wellFounded_flip (2, 0) ∧
      yamaNim.IsMisereNPosition yamaNim_wellFounded_flip (0, 0) ∧
      yamaNim.IsMisereNPosition yamaNim_wellFounded_flip (1, 1) ∧
      yamaNim.IsMisereNPosition yamaNim_wellFounded_flip (1, 3) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    yamaNim_adj_zero_two_iff.mpr rfl, by simp, by simp, by simp,
    by simp [cor_yama2_misereNPosition], by simp [cor_yama2_misereNPosition],
    by simp [cor_yama2_misereNPosition]⟩

end YamaMisere

end Papers.arxiv_2310_06610
