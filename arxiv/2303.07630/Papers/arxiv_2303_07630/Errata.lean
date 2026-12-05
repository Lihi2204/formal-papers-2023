module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, "Non-isomorphic graphs with common degree sequences", arXiv:2303.07630,
   https://arxiv.org/abs/2303.07630v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07630.MainResults

/-!
# Source Statement Discrepancies and Counterexamples

This module formalizes counterexamples explaining two statement discrepancies in
`main.tex` (`arXiv:2303.07630`):

1. Corollary `\label{main2}` (`main.tex:250-253`) omits the hypothesis `Even n` that appears in
   the Abstract (`main.tex:67-73`) and is forced by the proof from `K₂` (`main.tex:247-249`).
2. The closing summary (`main.tex:255-256`) states that if a degree sequence is realized by
   `k ≥ 1` non-isomorphic graphs of order `n`, then there exist infinitely many sequences
   realized by `k` non-isomorphic graphs *"of order $n$ each"*, whereas only finitely many
   graphical sequences of a fixed order `n` exist (the constructed sequences `S₀^{(i)}` have
   strictly growing orders `n + 2i`).

## Main declarations

* `Papers.arxiv_2303_07630.odd_no_half_degree`
* `Papers.arxiv_2303_07630.no_fin_one_degree_one`
* `Papers.arxiv_2303_07630.not_realizesDegSeq_imoDegreeSeq_of_odd`
* `Papers.arxiv_2303_07630.not_isGraphical_odd_three_ceil`
* `Papers.arxiv_2303_07630.finite_graphical_sequences_of_fixed_order`

## Source correspondence

`main.tex` (`arXiv:2303.07630`):
* Corollary `\label{main2}` (`main.tex:250-253`, cf. Abstract `main.tex:67-73` and Observation
  `main.tex:247-249`): requires `Even n` as formalized in `MainResults.lean` (`main2`).
* Closing summary (`main.tex:255-257`): fixed-order finiteness obstruction
  (`finite_graphical_sequences_of_fixed_order`); the corrected growing-order infinitude statement
  is formalized in `MainResults.lean` (`infinitelyMany_realizesCount`).
-/

public section

namespace Papers.arxiv_2303_07630

open SimpleGraph

/-- When `n` is odd, no simple graph vertex can have integer degree equal to `n / 2` (i.e.
`2 * G.degree v = n`), showing that the literal repeated middle term `n/2, n/2` in `\label{main2}`
is not an integer degree unless `Even n`. -/
theorem odd_no_half_degree {n : ℕ} (hn : Odd n) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : 2 * G.degree v ≠ n := by
  rcases hn with ⟨m, rfl⟩
  omega

/-- No simple graph of order `1` has a vertex of degree `1`, ruling out `n = 1` for any sequence
starting with degree `1`. -/
theorem no_fin_one_degree_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj] (v : Fin 1) :
    G.degree v ≠ 1 := by
  have hlt : G.degree v < Fintype.card (Fin 1) := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at hlt
  omega

/-- Under integer floor division `n / 2`, no simple graph of odd order `n` realizes
`imoDegreeSeq n`, because `(imoDegreeSeq n).length = 2 * (n / 2) ≠ n`. -/
theorem not_realizesDegSeq_imoDegreeSeq_of_odd {n : ℕ} (hn : Odd n) (G : SimpleGraph (Fin n)) :
    ¬ RealizesDegSeq G (imoDegreeSeq n) := by
  intro hG
  have hcard : Fintype.card (Fin n) = (imoDegreeSeq n).length := hG.card_eq
  rw [Fintype.card_fin, imoDegreeSeq_def, List.length_append, List.length_map,
    List.length_map, List.length_range] at hcard
  rcases hn with ⟨m, rfl⟩
  omega

/-- For `n = 3`, rounding the repeated middle term up to `⌈3 / 2⌉ = 2` yields `[1, 2, 2]`, which is
not graphical because its degree sum `5` is odd. -/
theorem not_isGraphical_odd_three_ceil :
    ¬ SimpleGraph.IsGraphical (fun i : Fin 3 ↦ ([1, 2, 2] : List ℕ)[i]) := by
  intro h
  have heven := h.even_sum
  have hsum : (∑ i : Fin 3, ([1, 2, 2] : List ℕ)[i]) = 5 := by decide
  rw [hsum] at heven
  rcases heven with ⟨k, hk⟩
  omega

/-- For any fixed order `n`, the set of graphical sequences of length `n` is finite (every entry
lies in `Fin n`). In particular, the closing summary (`main.tex:255-256`) cannot produce
infinitely many graphical sequences *"of order `n` each"*; the sequences `iterDegSeq s₀ i` instead
have strictly growing orders `n + 2i` (`infinitelyMany_realizesCount`). -/
theorem finite_graphical_sequences_of_fixed_order (n : ℕ) :
    Set.Finite
      {s : List ℕ | s.length = n ∧ SimpleGraph.IsGraphical (fun i : Fin s.length ↦ s[i])} := by
  let S : Set (List ℕ) :=
    {s : List ℕ | s.length = n ∧ SimpleGraph.IsGraphical (fun i : Fin s.length ↦ s[i])}
  let f : S → (Fin n → Fin n) := fun ⟨s, hs_len, hs_g⟩ i ↦
    ⟨s[i.1]'(by omega), by
      let j : Fin s.length := ⟨i.1, by omega⟩
      have hlt : s[j] < Fintype.card (Fin s.length) := hs_g.lt_card j
      rw [Fintype.card_fin] at hlt
      exact hs_len ▸ hlt⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨s₁, hlen₁, hg₁⟩ ⟨s₂, hlen₂, hg₂⟩ hEq
    apply Subtype.ext
    apply List.ext_getElem (hlen₁.trans hlen₂.symm)
    intro i hi₁ hi₂
    have hi : i < n := by omega
    have hval := congrArg (fun g : Fin n → Fin n ↦ (g ⟨i, hi⟩).1) hEq
    exact hval
  have : Finite S := Finite.of_injective f hf_inj
  exact Set.toFinite S

end Papers.arxiv_2303_07630
