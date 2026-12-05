module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Li, Curtis Bright, Vijay Ganesh, "A
   SAT Solver and Computer Algebra Attack on the Minimum Kochen-Specker Problem",
   arXiv:2306.13319 (v1), https://arxiv.org/abs/2306.13319, DOI:
   https://doi.org/10.24963/ijcai.2024/210. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Propositional.DRAT
public import Papers.arxiv_2306_13319.Defs
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Finset.Card

/-!
# SAT CNF Encoding of the Base Minimum Kochen–Specker Constraints

Formalizes Section 4.1–4.4 (`arxiv-new.tex:386-430`) of `arXiv:2306.13319v1`, encoding the four
base Kochen–Specker candidate constraints of Arends–Ouaknine–Wampler (2011) on
`BooleanFunction.Literal (totalKSVars n)` using `PropositionalLogic.SatisfiesCNF`:

1. `triangleDefClauses`: `4 * n.choose 3` Tseitin clauses enforcing
   `t_{ijk} ↔ e_{ij} ∧ e_{ik} ∧ e_{jk}`.
2. `squarefreeClauses`: `3 * n.choose 4` clauses forbidding all `4`-cycles (`IsSquarefree`).
3. `minDegThreeClauses`: `n * (n - 1).choose 2` clauses enforcing minimum degree `3` (`3 ≤ n`).
4. `triangleContainmentClauses`: `n` clauses enforcing that every vertex belongs to a triangle.
5. `nonColorableClauses` (`2 ^ n` clauses), `boundedNonColorableClauses` (`|V₁| < bound`
   relaxation), and `halfNonColorBound n = (n + 1) / 2` (`⌈n / 2⌉` cutoff).

## Main declarations

- `satisfiesCNF_flatMap`, `satisfiesCNF_map`
- `triangleDefClauses`, `triangleDefClauses_length`, `satisfiesCNF_triangleDefClauses_iff`,
  `triVar_eq_true_iff_adj_of_satisfies_triangleDefClauses`
- `squarefreeClauses`, `squarefreeClauses_length`, `satisfiesCNF_squarefreeClauses_iff`
- `minDegThreeClauses`, `minDegThreeClauses_length`, `satisfiesCNF_minDegThreeClauses_iff`
- `triangleContainmentClauses`, `triangleContainmentClauses_length`,
  `satisfiesCNF_triangleContainmentClauses_iff`
- `nonColorableClauses`, `nonColorableClauses_length`, `satisfiesCNF_nonColorableClauses_iff`,
  `boundedNonColorableClauses`, `boundedNonColorableClauses_length_le`, `halfNonColorBound`,
  `satisfiesCNF_boundedNonColorableClauses_of_not_is010Colorable`

## Source correspondence

- `arxiv-new.tex:386-395`: `triangleDefClauses`, `triangleDefClauses_length`,
  `satisfiesCNF_triangleDefClauses_iff`.
- `arxiv-new.tex:397-399`: `squarefreeClauses`, `squarefreeClauses_length`,
  `satisfiesCNF_squarefreeClauses_iff`.
- `arxiv-new.tex:401-406`: `minDegThreeClauses`, `minDegThreeClauses_length`,
  `satisfiesCNF_minDegThreeClauses_iff`.
- `arxiv-new.tex:408-416`: `triangleContainmentClauses`, `triangleContainmentClauses_length`,
  `satisfiesCNF_triangleContainmentClauses_iff`.
- `arxiv-new.tex:418-428`: `nonColorableClauses`, `nonColorableClauses_length`,
  `satisfiesCNF_nonColorableClauses_iff`, `boundedNonColorableClauses`, `halfNonColorBound`,
  `satisfiesCNF_boundedNonColorableClauses_of_not_is010Colorable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13319

open SimpleGraph BooleanFunction PropositionalLogic

private lemma length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ a ∈ L, (f a).length = c) :
    (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
    rw [hc a List.mem_cons_self, ih (fun x hx ↦ hc x (List.mem_cons_of_mem a hx))]
    omega

/-! ### 1. CNF List Satisfaction Helpers -/

section CNFList

/-- Satisfaction of a `List.flatMap` CNF formula reduces to satisfaction of each component. -/
theorem satisfiesCNF_flatMap {N : ℕ} {α : Type*} (L : List α)
    (f : α → List (Finset (Literal N))) (τ : Fin N → Bool) :
    SatisfiesCNF (L.flatMap f) τ ↔ ∀ a ∈ L, SatisfiesCNF (f a) τ := by
  simp only [satisfiesCNF_iff, List.mem_flatMap]
  exact ⟨fun h a ha C hC ↦ h C ⟨a, ha, hC⟩, fun h C ⟨a, ha, hC⟩ ↦ h a ha C hC⟩

/-- Satisfaction of a `List.map` CNF formula reduces to evaluating each mapped clause. -/
theorem satisfiesCNF_map {N : ℕ} {α : Type*} (L : List α)
    (f : α → Finset (Literal N)) (τ : Fin N → Bool) :
    SatisfiesCNF (L.map f) τ ↔ ∀ a ∈ L, evalClause (f a) τ = true := by
  simp only [satisfiesCNF_iff, List.mem_map]
  exact ⟨fun h a ha ↦ h (f a) ⟨a, ha, rfl⟩, fun h C ⟨a, ha, hC⟩ ↦ hC ▸ h a ha⟩

end CNFList

/-! ### 2. Triangle Tseitin Clauses -/

section TriangleTseitin

/-- The four Tseitin clauses defining `t_{ijk} ↔ (e_{ij} ∧ e_{ik} ∧ e_{jk})` for an unordered
triple `t : TriTriple n` ordered via `Finset.orderEmbOfFin`. -/
noncomputable def triangleDefClausesForTriple {n : ℕ} (t : TriTriple n) :
    List (Finset (Literal (totalKSVars n))) :=
  let hp := Finset.mem_powersetCard.mp t.2
  let e := t.1.orderEmbOfFin hp.2
  have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hik : e 0 ≠ e 2 := e.injective.ne (by decide)
  have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
  [ {triLit hij hik hjk false, edgeLit hij true},
    {triLit hij hik hjk false, edgeLit hik true},
    {triLit hij hik hjk false, edgeLit hjk true},
    {edgeLit hij false, edgeLit hik false, edgeLit hjk false, triLit hij hik hjk true} ]

/-- The `4 * n.choose 3` Tseitin clauses defining all triangle variables `t_{ijk}` in terms of
edge variables `e_{ij}`. -/
noncomputable def triangleDefClauses (n : ℕ) : List (Finset (Literal (totalKSVars n))) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).attach.toList.flatMap triangleDefClausesForTriple

/-- Definitional expansion of `triangleDefClauses`. -/
theorem triangleDefClauses_def (n : ℕ) :
    triangleDefClauses n =
      ((Finset.univ : Finset (Fin n)).powersetCard 3).attach.toList.flatMap
        triangleDefClausesForTriple := by
  rfl

/-- `triangleDefClauses n` contains exactly `4 * n.choose 3` clauses. -/
theorem triangleDefClauses_length (n : ℕ) :
    (triangleDefClauses n).length = 4 * n.choose 3 := by
  rw [triangleDefClauses_def, length_flatMap_const _ _ 4 (fun _ _ ↦ rfl)]
  rw [Finset.length_toList, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, mul_comm]

private lemma finset_card_three_eq {n : ℕ} {s : Finset (Fin n)} (hs : s.card = 3) :
    s = {s.orderEmbOfFin hs 0, s.orderEmbOfFin hs 1, s.orderEmbOfFin hs 2} := by
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s hs]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private lemma and3_edgeVar_eq_true_iff {n : ℕ} (τ : Fin (totalKSVars n) → Bool)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (τ (edgeVar hab) && τ (edgeVar hac) && τ (edgeVar hbc)) = true ↔
      ∀ u ∈ ({a, b, c} : Finset (Fin n)), ∀ v ∈ ({a, b, c} : Finset (Fin n)),
        ∀ huv : u ≠ v, τ (edgeVar huv) = true := by
  constructor
  · intro h u hu v hv huv
    simp only [Bool.and_eq_true] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huv
      | exact h.1.1
      | exact (edgeVar_comm hab).symm ▸ h.1.1
      | exact h.1.2
      | exact (edgeVar_comm hac).symm ▸ h.1.2
      | exact h.2
      | exact (edgeVar_comm hbc).symm ▸ h.2
  · intro h
    simp only [Bool.and_eq_true]
    exact ⟨⟨h a (by simp) b (by simp) hab, h a (by simp) c (by simp) hac⟩,
      h b (by simp) c (by simp) hbc⟩

private lemma satisfiesCNF_triangleDefClausesForTriple_iff {n : ℕ}
    (τ : Fin (totalKSVars n) → Bool) (t : TriTriple n) :
    SatisfiesCNF (triangleDefClausesForTriple t) τ ↔
      let hp := Finset.mem_powersetCard.mp t.2
      let e := t.1.orderEmbOfFin hp.2
      have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
      have hik : e 0 ≠ e 2 := e.injective.ne (by decide)
      have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
      τ (triVar hij hik hjk) =
        (τ (edgeVar hij) && τ (edgeVar hik) && τ (edgeVar hjk)) := by
  dsimp only [triangleDefClausesForTriple]
  set hp := Finset.mem_powersetCard.mp t.2
  set e := t.1.orderEmbOfFin hp.2
  have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hik : e 0 ≠ e 2 := e.injective.ne (by decide)
  have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
  simp only [satisfiesCNF_cons, satisfiesCNF_nil, and_true, evalClause_eq_true_iff,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, triLit_eval,
    edgeLit_eval]
  cases τ (triVar hij hik hjk) <;> cases τ (edgeVar hij) <;>
    cases τ (edgeVar hik) <;> cases τ (edgeVar hjk) <;> decide

/-- `SatisfiesCNF (triangleDefClauses n) τ` holds iff every triangle variable `triVar` equals the
conjunction of its three edge variables. -/
theorem satisfiesCNF_triangleDefClauses_iff {n : ℕ} (τ : Fin (totalKSVars n) → Bool) :
    SatisfiesCNF (triangleDefClauses n) τ ↔
      ∀ {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
        τ (triVar hij hik hjk) =
          (τ (edgeVar hij) && τ (edgeVar hik) && τ (edgeVar hjk)) := by
  rw [triangleDefClauses_def, satisfiesCNF_flatMap]
  constructor
  · intro h i j k hij hik hjk
    let t : TriTriple n := mkTriTriple hij hik hjk
    have ht := (satisfiesCNF_triangleDefClausesForTriple_iff τ t).mp
      (h t (Finset.mem_toList.mpr (Finset.mem_attach _ t)))
    dsimp only at ht
    set hp := Finset.mem_powersetCard.mp t.2
    set e := t.1.orderEmbOfFin hp.2
    have he01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    have he02 : e 0 ≠ e 2 := e.injective.ne (by decide)
    have he12 : e 1 ≠ e 2 := e.injective.ne (by decide)
    have hset : ({e 0, e 1, e 2} : Finset (Fin n)) = {i, j, k} := by
      rw [← mkTriTriple_coe hij hik hjk]
      exact (finset_card_three_eq hp.2).symm
    have htv : triVar hij hik hjk = triVar he01 he02 he12 :=
      triVar_congr hij hik hjk he01 he02 he12 hset.symm
    have hbool : (τ (edgeVar he01) && τ (edgeVar he02) && τ (edgeVar he12)) =
        (τ (edgeVar hij) && τ (edgeVar hik) && τ (edgeVar hjk)) := by
      rw [Bool.eq_iff_iff, and3_edgeVar_eq_true_iff, and3_edgeVar_eq_true_iff, hset]
    rw [htv, ht, hbool]
  · intro h t _
    rw [satisfiesCNF_triangleDefClausesForTriple_iff]
    exact h _ _ _

/-- Under `SatisfiesCNF (triangleDefClauses n) τ`, a triangle variable is `true` iff the three
vertices form a triangle in `graphOfAssignment τ`. -/
theorem triVar_eq_true_iff_adj_of_satisfies_triangleDefClauses {n : ℕ}
    {τ : Fin (totalKSVars n) → Bool} (htri : SatisfiesCNF (triangleDefClauses n) τ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    τ (triVar hij hik hjk) = true ↔
      (graphOfAssignment τ).Adj i j ∧ (graphOfAssignment τ).Adj i k ∧
        (graphOfAssignment τ).Adj j k := by
  rw [(satisfiesCNF_triangleDefClauses_iff τ).mp htri hij hik hjk]
  simp only [Bool.and_eq_true, graphOfAssignment_adj _ hij, graphOfAssignment_adj _ hik,
    graphOfAssignment_adj _ hjk, and_assoc]

/-- Every canonical assignment `assignmentOfGraph G aux` satisfies `triangleDefClauses n`. -/
theorem satisfiesCNF_triangleDefClauses_assignmentOfGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (aux : LexAuxPair n → Bool) :
    SatisfiesCNF (triangleDefClauses n) (assignmentOfGraph G aux) := by
  classical
  rw [satisfiesCNF_triangleDefClauses_iff]
  intro i j k hij hik hjk
  rw [assignmentOfGraph_triVar, assignmentOfGraph_edgeVar, assignmentOfGraph_edgeVar,
    assignmentOfGraph_edgeVar]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

end TriangleTseitin

/-! ### 3. Squarefree Constraint -/

section SquarefreeConstraint

/-- The three `4`-clauses forbidding all three `4`-cycles on a `4`-element vertex subset. -/
noncomputable def squarefreeClausesForQuad {n : ℕ}
    (S : ↥((Finset.univ : Finset (Fin n)).powersetCard 4)) :
    List (Finset (Literal (totalKSVars n))) :=
  let hp := Finset.mem_powersetCard.mp S.2
  let e := S.1.orderEmbOfFin hp.2
  let i := e 0
  let j := e 1
  let k := e 2
  let l := e 3
  have hij : i ≠ j := e.injective.ne (by decide)
  have hjk : j ≠ k := e.injective.ne (by decide)
  have hkl : k ≠ l := e.injective.ne (by decide)
  have hli : l ≠ i := e.injective.ne (by decide)
  have hjl : j ≠ l := e.injective.ne (by decide)
  have hlk : l ≠ k := hkl.symm
  have hki : k ≠ i := e.injective.ne (by decide)
  have hil : i ≠ l := hli.symm
  have hlj : l ≠ j := hjl.symm
  [ {edgeLit hij false, edgeLit hjk false, edgeLit hkl false, edgeLit hli false},
    {edgeLit hij false, edgeLit hjl false, edgeLit hlk false, edgeLit hki false},
    {edgeLit hil false, edgeLit hlj false, edgeLit hjk false, edgeLit hki false} ]

/-- The `3 * n.choose 4` clauses forbidding all `4`-cycles in `graphOfAssignment τ`. -/
noncomputable def squarefreeClauses (n : ℕ) : List (Finset (Literal (totalKSVars n))) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 4).attach.toList.flatMap squarefreeClausesForQuad

/-- Definitional expansion of `squarefreeClauses`. -/
theorem squarefreeClauses_def (n : ℕ) :
    squarefreeClauses n =
      ((Finset.univ : Finset (Fin n)).powersetCard 4).attach.toList.flatMap
        squarefreeClausesForQuad := by
  rfl

/-- `squarefreeClauses n` contains exactly `3 * n.choose 4` clauses. -/
theorem squarefreeClauses_length (n : ℕ) :
    (squarefreeClauses n).length = 3 * n.choose 4 := by
  rw [squarefreeClauses_def, length_flatMap_const _ _ 3 (fun _ _ ↦ rfl)]
  rw [Finset.length_toList, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, mul_comm]

private lemma finset_card_four_eq {n : ℕ} {s : Finset (Fin n)} (hs : s.card = 4) :
    s = {s.orderEmbOfFin hs 0, s.orderEmbOfFin hs 1,
      s.orderEmbOfFin hs 2, s.orderEmbOfFin hs 3} := by
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s hs]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma cycle4_from_opposite {V : Type*} {G : SimpleGraph V}
    {i j k l x n₁ n₂ : V} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hx : x = j ∨ x = k ∨ x = l)
    (hn₁ : n₁ = j ∨ n₁ = k ∨ n₁ = l) (hn₂ : n₂ = j ∨ n₂ = k ∨ n₂ = l)
    (hn₁x : n₁ ≠ x) (hn₂x : n₂ ≠ x) (hn₁₂ : n₁ ≠ n₂)
    (hi1 : G.Adj i n₁) (hi2 : G.Adj i n₂) (hx1 : G.Adj x n₁) (hx2 : G.Adj x n₂) :
    (G.Adj i j ∧ G.Adj j k ∧ G.Adj k l ∧ G.Adj l i) ∨
      (G.Adj i j ∧ G.Adj j l ∧ G.Adj l k ∧ G.Adj k i) ∨
      (G.Adj i l ∧ G.Adj l j ∧ G.Adj j k ∧ G.Adj k i) := by
  rcases hx with rfl | rfl | rfl
  · rcases hn₁ with rfl | rfl | rfl
    · exact absurd rfl hn₁x
    · rcases hn₂ with rfl | rfl | rfl
      · exact absurd rfl hn₂x
      · exact absurd rfl hn₁₂
      · exact Or.inr (Or.inr ⟨hi2, hx2.symm, hx1, hi1.symm⟩)
    · rcases hn₂ with rfl | rfl | rfl
      · exact absurd rfl hn₂x
      · exact Or.inr (Or.inr ⟨hi1, hx1.symm, hx2, hi2.symm⟩)
      · exact absurd rfl hn₁₂
  · rcases hn₁ with rfl | rfl | rfl
    · rcases hn₂ with rfl | rfl | rfl
      · exact absurd rfl hn₁₂
      · exact absurd rfl hn₂x
      · exact Or.inl ⟨hi1, hx1.symm, hx2, hi2.symm⟩
    · exact absurd rfl hn₁x
    · rcases hn₂ with rfl | rfl | rfl
      · exact Or.inl ⟨hi2, hx2.symm, hx1, hi1.symm⟩
      · exact absurd rfl hn₂x
      · exact absurd rfl hn₁₂
  · rcases hn₁ with rfl | rfl | rfl
    · rcases hn₂ with rfl | rfl | rfl
      · exact absurd rfl hn₁₂
      · exact Or.inr (Or.inl ⟨hi1, hx1.symm, hx2, hi2.symm⟩)
      · exact absurd rfl hn₂x
    · rcases hn₂ with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨hi2, hx2.symm, hx1, hi1.symm⟩)
      · exact absurd rfl hn₁₂
      · exact absurd rfl hn₂x
    · exact absurd rfl hn₁x

private lemma satisfiesCNF_squarefreeClausesForQuad_iff {n : ℕ}
    (τ : Fin (totalKSVars n) → Bool)
    (S : ↥((Finset.univ : Finset (Fin n)).powersetCard 4)) :
    SatisfiesCNF (squarefreeClausesForQuad S) τ ↔
      let hp := Finset.mem_powersetCard.mp S.2
      let e := S.1.orderEmbOfFin hp.2
      let G := graphOfAssignment τ
      ¬ (G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 2) ∧
          G.Adj (e 2) (e 3) ∧ G.Adj (e 3) (e 0)) ∧
        ¬ (G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 3) ∧
          G.Adj (e 3) (e 2) ∧ G.Adj (e 2) (e 0)) ∧
        ¬ (G.Adj (e 0) (e 3) ∧ G.Adj (e 3) (e 1) ∧
          G.Adj (e 1) (e 2) ∧ G.Adj (e 2) (e 0)) := by
  dsimp only [squarefreeClausesForQuad]
  let hp := Finset.mem_powersetCard.mp S.2
  let e := S.1.orderEmbOfFin hp.2
  have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
  have hkl : e 2 ≠ e 3 := e.injective.ne (by decide)
  have hli : e 3 ≠ e 0 := e.injective.ne (by decide)
  have hjl : e 1 ≠ e 3 := e.injective.ne (by decide)
  have hki : e 2 ≠ e 0 := e.injective.ne (by decide)
  have hlk : e 3 ≠ e 2 := hkl.symm
  have hil : e 0 ≠ e 3 := hli.symm
  have hlj : e 3 ≠ e 1 := hjl.symm
  simp only [satisfiesCNF_cons, satisfiesCNF_nil, and_true, evalClause_eq_true_iff,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, edgeLit_eval]
  rw [graphOfAssignment_adj _ hij, graphOfAssignment_adj _ hjk, graphOfAssignment_adj _ hkl,
    graphOfAssignment_adj _ hli, graphOfAssignment_adj _ hjl, graphOfAssignment_adj _ hlk,
    graphOfAssignment_adj _ hki, graphOfAssignment_adj _ hil, graphOfAssignment_adj _ hlj,
    edgeVar_comm hlk, edgeVar_comm hil, edgeVar_comm hlj]
  cases τ (edgeVar hij) <;> cases τ (edgeVar hjk) <;> cases τ (edgeVar hkl) <;>
    cases τ (edgeVar hli) <;> cases τ (edgeVar hjl) <;> cases τ (edgeVar hki) <;> decide

/-- `SatisfiesCNF (squarefreeClauses n) τ` holds iff `graphOfAssignment τ` is squarefree. -/
theorem satisfiesCNF_squarefreeClauses_iff {n : ℕ} (τ : Fin (totalKSVars n) → Bool) :
    SatisfiesCNF (squarefreeClauses n) τ ↔ IsSquarefree (graphOfAssignment τ) := by
  rw [squarefreeClauses_def, satisfiesCNF_flatMap, isSquarefree_iff]
  constructor
  · intro h a b c d hac hbd hab hbc hcd hda
    have hab_ne : a ≠ b := hab.ne
    have hbc_ne : b ≠ c := hbc.ne
    have hcd_ne : c ≠ d := hcd.ne
    have hda_ne : d ≠ a := hda.ne
    let Sset : Finset (Fin n) := {a, b, c, d}
    have hcard : Sset.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac, hda_ne.symm]),
        Finset.card_insert_of_notMem (by simp [hbc_ne, hbd]), Finset.card_pair hcd_ne]
    let S : ↥((Finset.univ : Finset (Fin n)).powersetCard 4) :=
      ⟨Sset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
    have hS := (satisfiesCNF_squarefreeClausesForQuad_iff τ S).mp
      (h S (Finset.mem_toList.mpr (Finset.mem_attach _ S)))
    dsimp only at hS
    set hp := Finset.mem_powersetCard.mp S.2
    set e := S.1.orderEmbOfFin hp.2
    have hset : Sset = {e 0, e 1, e 2, e 3} := finset_card_four_eq hp.2
    have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
    have hik : e 0 ≠ e 2 := e.injective.ne (by decide)
    have hil : e 0 ≠ e 3 := e.injective.ne (by decide)
    have hjk : e 1 ≠ e 2 := e.injective.ne (by decide)
    have hjl : e 1 ≠ e 3 := e.injective.ne (by decide)
    have hkl : e 2 ≠ e 3 := e.injective.ne (by decide)
    have he0 : e 0 = a ∨ e 0 = b ∨ e 0 = c ∨ e 0 = d := by
      have hm : e 0 ∈ Sset := hset ▸ by simp
      simpa [Sset] using hm
    have hmem : ∀ z ∈ Sset, z = e 0 ∨ z = e 1 ∨ z = e 2 ∨ z = e 3 := by
      intro z hz
      rw [hset] at hz
      simpa using hz
    have hcycle : (∀ {x n₁ n₂}, x ∈ Sset → n₁ ∈ Sset → n₂ ∈ Sset →
        x ≠ e 0 → n₁ ≠ e 0 → n₂ ≠ e 0 → n₁ ≠ x → n₂ ≠ x → n₁ ≠ n₂ →
        (graphOfAssignment τ).Adj (e 0) n₁ → (graphOfAssignment τ).Adj (e 0) n₂ →
        (graphOfAssignment τ).Adj x n₁ → (graphOfAssignment τ).Adj x n₂ → False) := by
      intro x n₁ n₂ hx hn₁ hn₂ hxe hn₁e hn₂e hn₁x hn₂x hn₁₂ hi1 hi2 hx1 hx2
      have hcases := cycle4_from_opposite hij hik hil hjk hjl hkl
        (by rcases hmem x hx with rfl | h' <;> [exact absurd rfl hxe; exact h'])
        (by rcases hmem n₁ hn₁ with rfl | h' <;> [exact absurd rfl hn₁e; exact h'])
        (by rcases hmem n₂ hn₂ with rfl | h' <;> [exact absurd rfl hn₂e; exact h'])
        hn₁x hn₂x hn₁₂ hi1 hi2 hx1 hx2
      rcases hcases with h1 | h2 | h3
      exacts [hS.1 h1, hS.2.1 h2, hS.2.2 h3]
    rcases he0 with h0 | h0 | h0 | h0
    · exact hcycle (x := c) (n₁ := b) (n₂ := d) (by simp [Sset]) (by simp [Sset])
        (by simp [Sset]) (h0 ▸ hac.symm) (h0 ▸ hab_ne.symm) (h0 ▸ hda_ne) hbc_ne hcd_ne.symm
        hbd (h0 ▸ hab) (h0 ▸ hda.symm) hbc.symm hcd
    · exact hcycle (x := d) (n₁ := a) (n₂ := c) (by simp [Sset]) (by simp [Sset])
        (by simp [Sset]) (h0 ▸ hbd.symm) (h0 ▸ hab_ne) (h0 ▸ hbc_ne.symm) hda_ne.symm hcd_ne
        hac (h0 ▸ hab.symm) (h0 ▸ hbc) hda hcd.symm
    · exact hcycle (x := a) (n₁ := b) (n₂ := d) (by simp [Sset]) (by simp [Sset])
        (by simp [Sset]) (h0 ▸ hac) (h0 ▸ hbc_ne) (h0 ▸ hcd_ne.symm) hab_ne.symm hda_ne
        hbd (h0 ▸ hbc.symm) (h0 ▸ hcd) hab hda.symm
    · exact hcycle (x := b) (n₁ := a) (n₂ := c) (by simp [Sset]) (by simp [Sset])
        (by simp [Sset]) (h0 ▸ hbd) (h0 ▸ hda_ne.symm) (h0 ▸ hcd_ne) hab_ne hbc_ne.symm
        hac (h0 ▸ hda) (h0 ▸ hcd.symm) hab.symm hbc
  · intro hsq S _
    rw [satisfiesCNF_squarefreeClausesForQuad_iff]
    set hp := Finset.mem_powersetCard.mp S.2
    set e := S.1.orderEmbOfFin hp.2
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h01, h12, h23, h30⟩
      exact hsq (e 0) (e 1) (e 2) (e 3) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) h01 h12 h23 h30
    · rintro ⟨h01, h13, h32, h20⟩
      exact hsq (e 0) (e 1) (e 3) (e 2) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) h01 h13 h32 h20
    · rintro ⟨h03, h31, h12, h20⟩
      exact hsq (e 0) (e 3) (e 1) (e 2) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) h03 h31 h12 h20

/-- Every squarefree graph satisfies `squarefreeClauses n` under `assignmentOfGraph G aux`. -/
theorem satisfiesCNF_squarefreeClauses_assignmentOfGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsSquarefree G) (aux : LexAuxPair n → Bool) :
    SatisfiesCNF (squarefreeClauses n) (assignmentOfGraph G aux) := by
  rw [satisfiesCNF_squarefreeClauses_iff, graphOfAssignment_assignmentOfGraph]
  exact hG

end SquarefreeConstraint

/-! ### 4. Minimum Degree 3 Constraint -/

section MinDegThreeConstraint

/-- The positive edge-disjunction clause `⋁_{j ∈ S} e_{ij}` for a vertex `i : Fin n` and a
subset `S ⊆ Finset.univ.erase i` of cardinality `n - 3`. -/
noncomputable def minDegThreeClause {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    Finset (Literal (totalKSVars n)) :=
  S.biUnion fun j ↦ if h : i ≠ j then {edgeLit h true} else ∅

/-- Definitional expansion of `minDegThreeClause`. -/
theorem minDegThreeClause_def {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    minDegThreeClause i S = S.biUnion fun j ↦ if h : i ≠ j then {edgeLit h true} else ∅ := by
  rfl

/-- The `n * (n - 1).choose 2` clauses enforcing minimum degree `3` when `3 ≤ n`. -/
noncomputable def minDegThreeClauses (n : ℕ) : List (Finset (Literal (totalKSVars n))) :=
  (List.finRange n).flatMap fun i ↦
    ((Finset.univ.erase i).powersetCard (n - 3)).toList.map (minDegThreeClause i)

/-- Definitional expansion of `minDegThreeClauses`. -/
theorem minDegThreeClauses_def (n : ℕ) :
    minDegThreeClauses n =
      (List.finRange n).flatMap fun i ↦
        ((Finset.univ.erase i).powersetCard (n - 3)).toList.map (minDegThreeClause i) := by
  rfl

/-- For `3 ≤ n`, `minDegThreeClauses n` has exact length `n * (n - 1).choose 2`. -/
theorem minDegThreeClauses_length {n : ℕ} (hn : 3 ≤ n) :
    (minDegThreeClauses n).length = n * (n - 1).choose 2 := by
  rw [minDegThreeClauses_def]
  rw [length_flatMap_const _ _ ((n - 1).choose 2) fun i _ ↦ ?_]
  · rw [List.length_finRange]
  · rw [List.length_map, Finset.length_toList, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hsym : n - 3 = (n - 1) - 2 := by omega
    rw [hsym, Nat.choose_symm (by omega : 2 ≤ n - 1)]

private lemma evalClause_minDegThreeClause_eq_true_iff {n : ℕ} {i : Fin n}
    {S : Finset (Fin n)} (hSi : i ∉ S) (τ : Fin (totalKSVars n) → Bool) :
    evalClause (minDegThreeClause i S) τ = true ↔
      ∃ j ∈ S, (graphOfAssignment τ).Adj i j := by
  simp only [minDegThreeClause, evalClause_eq_true_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨l, ⟨j, hjS, hmem⟩, hl⟩
    have hij : i ≠ j := fun h ↦ hSi (h ▸ hjS)
    split_ifs at hmem
    rw [Finset.mem_singleton] at hmem
    subst hmem
    refine ⟨j, hjS, (graphOfAssignment_adj τ hij).mpr ?_⟩
    simpa only [edgeLit_eval, beq_true] using hl
  · rintro ⟨j, hjS, hij_adj⟩
    have hij : i ≠ j := hij_adj.ne
    refine ⟨edgeLit hij true, ⟨j, hjS, by simp [hij]⟩, ?_⟩
    simpa only [edgeLit_eval, beq_true] using (graphOfAssignment_adj τ hij).mp hij_adj

/-- For `3 ≤ n`, `SatisfiesCNF (minDegThreeClauses n) τ` holds iff every vertex of
`graphOfAssignment τ` has degree at least `3`. -/
theorem satisfiesCNF_minDegThreeClauses_iff {n : ℕ} (hn : 3 ≤ n)
    (τ : Fin (totalKSVars n) → Bool) :
    SatisfiesCNF (minDegThreeClauses n) τ ↔
      ∀ [DecidableRel (graphOfAssignment τ).Adj] (v : Fin n),
        3 ≤ (graphOfAssignment τ).degree v := by
  classical
  rw [minDegThreeClauses_def, satisfiesCNF_flatMap]
  simp only [List.mem_finRange, true_implies, satisfiesCNF_map, Finset.mem_toList,
    Finset.mem_powersetCard]
  let G := graphOfAssignment τ
  constructor
  · intro h inst v
    obtain rfl := Subsingleton.elim inst (Classical.decRel _)
    by_contra hlt
    have hdeg_le : G.degree v ≤ 2 := by
      have hdv : ¬ 3 ≤ G.degree v := by
        convert hlt
      omega
    let M : Finset (Fin n) := Finset.univ.erase v \ G.neighborFinset v
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
    have hM_card : n - 3 ≤ M.card := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin, G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq hM_card
    have hSsub : S ⊆ Finset.univ.erase v := hSM.trans Finset.sdiff_subset
    have hvS : v ∉ S := fun hv ↦ (Finset.mem_erase.mp (hSsub hv)).1 rfl
    have hcl := h v S ⟨hSsub, hScard⟩
    rw [evalClause_minDegThreeClause_eq_true_iff hvS τ] at hcl
    obtain ⟨j, hjS, hvj⟩ := hcl
    have hjN : j ∈ G.neighborFinset v := (G.mem_neighborFinset v j).mpr hvj
    exact (Finset.mem_sdiff.mp (hSM hjS)).2 hjN
  · intro hdeg v S ⟨hSsub, hScard⟩
    have hvS : v ∉ S := fun hv ↦ (Finset.mem_erase.mp (hSsub hv)).1 rfl
    rw [evalClause_minDegThreeClause_eq_true_iff hvS τ]
    by_contra hnone
    push Not at hnone
    have hdisj : Disjoint S (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro j hjS hjN
      exact hnone j hjS ((G.mem_neighborFinset v j).mp hjN)
    have hunion : S ∪ G.neighborFinset v ⊆ Finset.univ.erase v := by
      refine Finset.union_subset hSsub fun w hw ↦ Finset.mem_erase.mpr
        ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hScard, G.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    have hdv : 3 ≤ G.degree v := by convert hdeg v
    omega

/-- Every graph with minimum degree at least `3` (`3 ≤ n`) satisfies `minDegThreeClauses n` under
`assignmentOfGraph G aux`. -/
theorem satisfiesCNF_minDegThreeClauses_assignmentOfGraph {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} (hdeg : ∀ [DecidableRel G.Adj] (v : Fin n), 3 ≤ G.degree v)
    (aux : LexAuxPair n → Bool) :
    SatisfiesCNF (minDegThreeClauses n) (assignmentOfGraph G aux) := by
  rw [satisfiesCNF_minDegThreeClauses_iff hn, graphOfAssignment_assignmentOfGraph]
  exact hdeg

end MinDegThreeConstraint

/-! ### 5. Triangle Containment Constraint -/

section TriangleContainment

/-- The disjunction of all `triLit` variables containing vertex `i : Fin n`. -/
noncomputable def triangleContainmentClause {n : ℕ} (i : Fin n) :
    Finset (Literal (totalKSVars n)) :=
  ((Finset.univ.erase i).powersetCard 2).attach.image
    fun (p : {s : Finset (Fin n) // s ∈ (Finset.univ.erase i).powersetCard 2}) ↦
      let hp := Finset.mem_powersetCard.mp p.2
      let e : Fin 2 ↪o Fin n := p.1.orderEmbOfFin hp.2
      have hij : i ≠ e 0 :=
        (Finset.mem_erase.mp (hp.1 (Finset.orderEmbOfFin_mem _ hp.2 0))).1.symm
      have hik : i ≠ e 1 :=
        (Finset.mem_erase.mp (hp.1 (Finset.orderEmbOfFin_mem _ hp.2 1))).1.symm
      have hjk : e 0 ≠ e 1 := e.injective.ne (by decide)
      triLit hij hik hjk true

/-- The `n` clauses enforcing that every vertex belongs to at least one triangle. -/
noncomputable def triangleContainmentClauses (n : ℕ) :
    List (Finset (Literal (totalKSVars n))) :=
  (List.finRange n).map triangleContainmentClause

/-- Definitional expansion of `triangleContainmentClauses`. -/
theorem triangleContainmentClauses_def (n : ℕ) :
    triangleContainmentClauses n = (List.finRange n).map triangleContainmentClause := by
  rfl

/-- `triangleContainmentClauses n` has length `n`. -/
theorem triangleContainmentClauses_length (n : ℕ) :
    (triangleContainmentClauses n).length = n := by
  rw [triangleContainmentClauses_def, List.length_map, List.length_finRange]

/-- Assuming `SatisfiesCNF (triangleDefClauses n) τ`,
`SatisfiesCNF (triangleContainmentClauses n) τ` holds iff every vertex of `graphOfAssignment τ`
lies in a triangle. -/
theorem satisfiesCNF_triangleContainmentClauses_iff {n : ℕ} {τ : Fin (totalKSVars n) → Bool}
    (htri : SatisfiesCNF (triangleDefClauses n) τ) :
    SatisfiesCNF (triangleContainmentClauses n) τ ↔
      ∀ v : Fin n, ∃ a b : Fin n,
        (graphOfAssignment τ).Adj v a ∧ (graphOfAssignment τ).Adj v b ∧
          (graphOfAssignment τ).Adj a b := by
  rw [triangleContainmentClauses_def, satisfiesCNF_map]
  simp only [List.mem_finRange, true_implies]
  constructor
  · intro h v
    obtain ⟨l, hlmem, hleval⟩ := evalClause_eq_true_iff.mp (h v)
    rw [triangleContainmentClause, Finset.mem_image] at hlmem
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := hlmem
    set hp' := Finset.mem_powersetCard.mp hp
    let e : Fin 2 ↪o Fin n := p.orderEmbOfFin hp'.2
    have hv0 : v ≠ e 0 :=
      (Finset.mem_erase.mp (hp'.1 (Finset.orderEmbOfFin_mem _ hp'.2 0))).1.symm
    have hv1 : v ≠ e 1 :=
      (Finset.mem_erase.mp (hp'.1 (Finset.orderEmbOfFin_mem _ hp'.2 1))).1.symm
    have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    have htv : τ (triVar hv0 hv1 h01) = true := by
      simpa only [triLit_eval, beq_true] using hleval
    exact ⟨e 0, e 1,
      (triVar_eq_true_iff_adj_of_satisfies_triangleDefClauses htri hv0 hv1 h01).mp htv⟩
  · intro h v
    obtain ⟨a, b, hva, hvb, hab⟩ := h v
    have hpair : ({a, b} : Finset (Fin n)) ∈ (Finset.univ.erase v).powersetCard 2 := by
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab.ne⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hva.ne.symm, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hvb.ne.symm, Finset.mem_univ _⟩
    have hp' := Finset.mem_powersetCard.mp hpair
    let e : Fin 2 ↪o Fin n := ({a, b} : Finset (Fin n)).orderEmbOfFin hp'.2
    have hv0 : v ≠ e 0 :=
      (Finset.mem_erase.mp (hp'.1 (Finset.orderEmbOfFin_mem _ hp'.2 0))).1.symm
    have hv1 : v ≠ e 1 :=
      (Finset.mem_erase.mp (hp'.1 (Finset.orderEmbOfFin_mem _ hp'.2 1))).1.symm
    have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    have he0 : e 0 = a ∨ e 0 = b := by
      have hm := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hp'.2 0
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have he1 : e 1 = a ∨ e 1 = b := by
      have hm := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hp'.2 1
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hadj : (graphOfAssignment τ).Adj v (e 0) ∧ (graphOfAssignment τ).Adj v (e 1) ∧
        (graphOfAssignment τ).Adj (e 0) (e 1) := by
      rcases he0 with ha0 | hb0 <;> rcases he1 with ha1 | hb1
      · exact absurd (ha0.trans ha1.symm) h01
      · exact ha0 ▸ hb1 ▸ ⟨hva, hvb, hab⟩
      · exact hb0 ▸ ha1 ▸ ⟨hvb, hva, hab.symm⟩
      · exact absurd (hb0.trans hb1.symm) h01
    rw [evalClause_eq_true_iff]
    refine ⟨triLit hv0 hv1 h01 true, ?_, ?_⟩
    · rw [triangleContainmentClause, Finset.mem_image]
      exact ⟨⟨{a, b}, hpair⟩, Finset.mem_attach _ _, rfl⟩
    · simpa only [triLit_eval, beq_true] using
        (triVar_eq_true_iff_adj_of_satisfies_triangleDefClauses htri hv0 hv1 h01).mpr hadj

/-- Every graph whose vertices all lie in triangles satisfies `triangleContainmentClauses n` under
`assignmentOfGraph G aux`. -/
theorem satisfiesCNF_triangleContainmentClauses_assignmentOfGraph {n : ℕ}
    {G : SimpleGraph (Fin n)}
    (htri : ∀ v : Fin n, ∃ a b : Fin n, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    (aux : LexAuxPair n → Bool) :
    SatisfiesCNF (triangleContainmentClauses n) (assignmentOfGraph G aux) := by
  rw [satisfiesCNF_triangleContainmentClauses_iff
      (satisfiesCNF_triangleDefClauses_assignmentOfGraph G aux),
    graphOfAssignment_assignmentOfGraph]
  exact htri

end TriangleContainment

/-! ### 6. Non-010-Colorability Constraint and Half-Bound Relaxation -/

section NonColorableConstraint

/-- Clause forbidding the `{0, 1}`-coloring with `1`-set `V₁` and `0`-set `V₀ := univ \ V₁`
from being a `010`-coloring. -/
noncomputable def nonColorableClause {n : ℕ} (V₁ : Finset (Fin n)) :
    Finset (Literal (totalKSVars n)) :=
  let V₀ := Finset.univ \ V₁
  ((V₁.powersetCard 2).attach.image
    fun (p : {s : Finset (Fin n) // s ∈ V₁.powersetCard 2}) ↦
      let hp := Finset.mem_powersetCard.mp p.2
      let e : Fin 2 ↪o Fin n := p.1.orderEmbOfFin hp.2
      have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      edgeLit h01 true) ∪
  ((V₀.powersetCard 3).attach.image
    fun (t : {s : Finset (Fin n) // s ∈ V₀.powersetCard 3}) ↦
      let ht := Finset.mem_powersetCard.mp t.2
      let e : Fin 3 ↪o Fin n := t.1.orderEmbOfFin ht.2
      have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
      have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
      triLit h01 h02 h12 true)

/-- The `2 ^ n` clauses blocking all `{0, 1}`-colorings from being `010`-colorings. -/
noncomputable def nonColorableClauses (n : ℕ) : List (Finset (Literal (totalKSVars n))) :=
  (Finset.univ : Finset (Fin n)).powerset.toList.map nonColorableClause

/-- Definitional expansion of `nonColorableClauses`. -/
theorem nonColorableClauses_def (n : ℕ) :
    nonColorableClauses n =
      (Finset.univ : Finset (Fin n)).powerset.toList.map nonColorableClause := by
  rfl

/-- `nonColorableClauses n` has exact length `2 ^ n`. -/
theorem nonColorableClauses_length (n : ℕ) :
    (nonColorableClauses n).length = 2 ^ n := by
  rw [nonColorableClauses_def, List.length_map, Finset.length_toList, Finset.card_powerset,
    Finset.card_univ, Fintype.card_fin]

/-- Upper ceiling half-bound `⌈n / 2⌉ = (n + 1) / 2` used in the relaxed non-colorability
encoding (Section 4.4). -/
def halfNonColorBound (n : ℕ) : ℕ := (n + 1) / 2

/-- Definitional expansion of `halfNonColorBound`. -/
theorem halfNonColorBound_def (n : ℕ) : halfNonColorBound n = (n + 1) / 2 := by rfl

/-- Characterization of `k < halfNonColorBound n` in terms of `2 * k < n`. -/
theorem lt_halfNonColorBound_iff (k n : ℕ) : k < halfNonColorBound n ↔ 2 * k < n := by
  rw [halfNonColorBound_def]
  omega

/-- Relaxed non-`010`-colorability clauses keeping only subsets `V₁` with `V₁.card < bound`
(in particular `bound = halfNonColorBound n = (n + 1) / 2` drops all colorings with
`|V₁| ≥ ⌈n / 2⌉`). -/
noncomputable def boundedNonColorableClauses (n bound : ℕ) :
    List (Finset (Literal (totalKSVars n))) :=
  ((Finset.univ : Finset (Fin n)).powerset.filter fun V₁ ↦ V₁.card < bound).toList.map
    nonColorableClause

/-- Definitional expansion of `boundedNonColorableClauses`. -/
theorem boundedNonColorableClauses_def (n bound : ℕ) :
    boundedNonColorableClauses n bound =
      ((Finset.univ : Finset (Fin n)).powerset.filter fun V₁ ↦ V₁.card < bound).toList.map
        nonColorableClause := by
  rfl

/-- Every clause of `boundedNonColorableClauses n bound` belongs to `nonColorableClauses n`. -/
theorem mem_nonColorableClauses_of_mem_bounded {n bound : ℕ}
    {C : Finset (Literal (totalKSVars n))} (hC : C ∈ boundedNonColorableClauses n bound) :
    C ∈ nonColorableClauses n := by
  rw [boundedNonColorableClauses_def, List.mem_map] at hC
  obtain ⟨V₁, hV₁, rfl⟩ := hC
  rw [Finset.mem_toList, Finset.mem_filter] at hV₁
  exact List.mem_map.mpr ⟨V₁, Finset.mem_toList.mpr hV₁.1, rfl⟩

/-- `boundedNonColorableClauses n bound` contains at most `2 ^ n` clauses. -/
theorem boundedNonColorableClauses_length_le (n bound : ℕ) :
    (boundedNonColorableClauses n bound).length ≤ 2 ^ n := by
  rw [boundedNonColorableClauses_def, List.length_map, Finset.length_toList]
  calc ((Finset.univ : Finset (Fin n)).powerset.filter fun V₁ ↦ V₁.card < bound).card
      ≤ (Finset.univ : Finset (Fin n)).powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ n := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

private lemma evalClause_nonColorableClause_iff {n : ℕ} {τ : Fin (totalKSVars n) → Bool}
    (htri : SatisfiesCNF (triangleDefClauses n) τ) (V₁ : Finset (Fin n)) :
    evalClause (nonColorableClause V₁) τ = true ↔
      ¬ (graphOfAssignment τ).Is010Coloring (fun v ↦ decide (v ∈ V₁)) := by
  classical
  let G := graphOfAssignment τ
  let c : Fin n → Bool := fun v ↦ decide (v ∈ V₁)
  let V₀ := Finset.univ \ V₁
  rw [nonColorableClause, evalClause_union, Bool.or_eq_true, SimpleGraph.Is010Coloring,
    PaperLib.SimpleGraph.is010Coloring_iff]
  constructor
  · rintro (hl | hl)
    · obtain ⟨l, hlmem, hleval⟩ := evalClause_eq_true_iff.mp hl
      rw [Finset.mem_image] at hlmem
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := hlmem
      set hp' := Finset.mem_powersetCard.mp hp
      set e := p.orderEmbOfFin hp'.2
      have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      have hadj : G.Adj (e 0) (e 1) :=
        (graphOfAssignment_adj τ h01).mpr (by simpa only [edgeLit_eval, beq_true] using hleval)
      have hm0 : c (e 0) = true :=
        decide_eq_true (hp'.1 (Finset.orderEmbOfFin_mem p hp'.2 0))
      have hm1 : c (e 1) = true :=
        decide_eq_true (hp'.1 (Finset.orderEmbOfFin_mem p hp'.2 1))
      intro hc
      exact hc.1 (e 0) (e 1) hadj ⟨hm0, hm1⟩
    · obtain ⟨l, hlmem, hleval⟩ := evalClause_eq_true_iff.mp hl
      rw [Finset.mem_image] at hlmem
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := hlmem
      set ht' := Finset.mem_powersetCard.mp ht
      set e := t.orderEmbOfFin ht'.2
      have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
      have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
      have htv : τ (triVar h01 h02 h12) = true := by
        simpa only [triLit_eval, beq_true] using hleval
      obtain ⟨h01_adj, h02_adj, h12_adj⟩ :=
        (triVar_eq_true_iff_adj_of_satisfies_triangleDefClauses htri h01 h02 h12).mp htv
      have hm0 : c (e 0) = false := by
        simpa [c] using (Finset.mem_sdiff.mp (ht'.1 (Finset.orderEmbOfFin_mem t ht'.2 0))).2
      have hm1 : c (e 1) = false := by
        simpa [c] using (Finset.mem_sdiff.mp (ht'.1 (Finset.orderEmbOfFin_mem t ht'.2 1))).2
      have hm2 : c (e 2) = false := by
        simpa [c] using (Finset.mem_sdiff.mp (ht'.1 (Finset.orderEmbOfFin_mem t ht'.2 2))).2
      intro hc
      exact hc.2 (e 0) (e 1) (e 2) h01_adj h02_adj h12_adj ⟨hm0, hm1, hm2⟩
  · intro hnot
    by_cases h1 : ∃ u v : Fin n, G.Adj u v ∧ c u = true ∧ c v = true
    · left
      obtain ⟨u, v, huv, hu, hv⟩ := h1
      have hu1 : u ∈ V₁ := by simpa [c] using hu
      have hv1 : v ∈ V₁ := by simpa [c] using hv
      have hp : ({u, v} : Finset (Fin n)) ∈ V₁.powersetCard 2 := by
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair huv.ne⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      set hp' := Finset.mem_powersetCard.mp hp
      let e : Fin 2 ↪o Fin n := ({u, v} : Finset (Fin n)).orderEmbOfFin hp'.2
      have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      have he0 : e 0 = u ∨ e 0 = v := by
        have hm := Finset.orderEmbOfFin_mem ({u, v} : Finset (Fin n)) hp'.2 0
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have he1 : e 1 = u ∨ e 1 = v := by
        have hm := Finset.orderEmbOfFin_mem ({u, v} : Finset (Fin n)) hp'.2 1
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hadj : G.Adj (e 0) (e 1) := by
        rcases he0 with ha0 | hb0 <;> rcases he1 with ha1 | hb1
        · exact absurd (ha0.trans ha1.symm) h01
        · exact ha0 ▸ hb1 ▸ huv
        · exact hb0 ▸ ha1 ▸ huv.symm
        · exact absurd (hb0.trans hb1.symm) h01
      rw [evalClause_eq_true_iff]
      refine ⟨edgeLit h01 true, Finset.mem_image.mpr ⟨⟨{u, v}, hp⟩, Finset.mem_attach _ _, rfl⟩,
        ?_⟩
      simpa only [edgeLit_eval, beq_true] using (graphOfAssignment_adj τ h01).mp hadj
    · right
      have h2 : ∃ u v w : Fin n, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
          c u = false ∧ c v = false ∧ c w = false := by
        by_contra h2'
        apply hnot
        exact ⟨fun u v huv ⟨hu, hv⟩ ↦ h1 ⟨u, v, huv, hu, hv⟩,
          fun u v w huv huw hvw ⟨hu, hv, hw⟩ ↦ h2' ⟨u, v, w, huv, huw, hvw, hu, hv, hw⟩⟩
      obtain ⟨u, v, w, huv, huw, hvw, hu, hv, hw⟩ := h2
      have hu0 : u ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [c] using hu⟩
      have hv0 : v ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [c] using hv⟩
      have hw0 : w ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [c] using hw⟩
      have ht : ({u, v, w} : Finset (Fin n)) ∈ V₀.powersetCard 3 := by
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]), Finset.card_pair hvw.ne]
      set ht' := Finset.mem_powersetCard.mp ht
      let e : Fin 3 ↪o Fin n := ({u, v, w} : Finset (Fin n)).orderEmbOfFin ht'.2
      have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
      have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
      have hmem : ∀ r : Fin 3, e r = u ∨ e r = v ∨ e r = w := fun r ↦ by
        have hm := Finset.orderEmbOfFin_mem ({u, v, w} : Finset (Fin n)) ht'.2 r
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hadj_all : ∀ a b : Fin 3, a ≠ b → G.Adj (e a) (e b) := fun a b hab ↦ by
        have hne : e a ≠ e b := e.injective.ne hab
        rcases hmem a with ha | ha | ha <;> rcases hmem b with hb | hb | hb <;>
          rw [ha, hb] at hne ⊢
        all_goals first
          | exact absurd rfl hne
          | exact huv
          | exact huv.symm
          | exact huw
          | exact huw.symm
          | exact hvw
          | exact hvw.symm
      rw [evalClause_eq_true_iff]
      refine ⟨triLit h01 h02 h12 true,
        Finset.mem_image.mpr ⟨⟨{u, v, w}, ht⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      simpa only [triLit_eval, beq_true] using
        (triVar_eq_true_iff_adj_of_satisfies_triangleDefClauses htri h01 h02 h12).mpr
          ⟨hadj_all 0 1 (by decide), hadj_all 0 2 (by decide), hadj_all 1 2 (by decide)⟩

/-- Assuming `SatisfiesCNF (triangleDefClauses n) τ`, `SatisfiesCNF (nonColorableClauses n) τ`
holds iff `graphOfAssignment τ` is not `010`-colorable. -/
theorem satisfiesCNF_nonColorableClauses_iff {n : ℕ} {τ : Fin (totalKSVars n) → Bool}
    (htri : SatisfiesCNF (triangleDefClauses n) τ) :
    SatisfiesCNF (nonColorableClauses n) τ ↔ ¬ (graphOfAssignment τ).Is010Colorable := by
  classical
  rw [nonColorableClauses_def, satisfiesCNF_map, SimpleGraph.Is010Colorable,
    PaperLib.SimpleGraph.is010Colorable_iff]
  simp only [Finset.mem_toList, Finset.mem_powerset, Finset.subset_univ, true_implies]
  constructor
  · rintro h ⟨c, hc⟩
    let V₁ : Finset (Fin n) := Finset.univ.filter fun v ↦ c v = true
    have hV₁ := (evalClause_nonColorableClause_iff htri V₁).mp (h V₁)
    apply hV₁
    have hceq : (fun v : Fin n ↦ decide (v ∈ V₁)) = c := by
      ext v
      simp [V₁]
    rwa [hceq]
  · intro hnc V₁
    rw [evalClause_nonColorableClause_iff htri V₁]
    intro hc
    exact hnc ⟨_, hc⟩

/-- Every non-`010`-colorable graph satisfies `nonColorableClauses n` under
`assignmentOfGraph G aux`. -/
theorem satisfiesCNF_nonColorableClauses_assignmentOfGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hnc : ¬ G.Is010Colorable) (aux : LexAuxPair n → Bool) :
    SatisfiesCNF (nonColorableClauses n) (assignmentOfGraph G aux) := by
  rw [satisfiesCNF_nonColorableClauses_iff
      (satisfiesCNF_triangleDefClauses_assignmentOfGraph G aux),
    graphOfAssignment_assignmentOfGraph]
  exact hnc

/-- Soundness of the relaxed non-`010`-colorability clauses: if `graphOfAssignment τ` is not
`010`-colorable (and `triangleDefClauses n` holds), then `τ` satisfies
`boundedNonColorableClauses n bound` for every `bound`. -/
theorem satisfiesCNF_boundedNonColorableClauses_of_not_is010Colorable {n bound : ℕ}
    {τ : Fin (totalKSVars n) → Bool} (htri : SatisfiesCNF (triangleDefClauses n) τ)
    (hnc : ¬ (graphOfAssignment τ).Is010Colorable) :
    SatisfiesCNF (boundedNonColorableClauses n bound) τ := by
  intro C hC
  exact (satisfiesCNF_nonColorableClauses_iff htri).mpr hnc C
    (mem_nonColorableClauses_of_mem_bounded hC)

/-- Every non-`010`-colorable graph satisfies `boundedNonColorableClauses n bound` under
`assignmentOfGraph G aux`. -/
theorem satisfiesCNF_boundedNonColorableClauses_assignmentOfGraph {n : ℕ} (bound : ℕ)
    {G : SimpleGraph (Fin n)} (hnc : ¬ G.Is010Colorable) (aux : LexAuxPair n → Bool) :
    SatisfiesCNF (boundedNonColorableClauses n bound) (assignmentOfGraph G aux) :=
  satisfiesCNF_boundedNonColorableClauses_of_not_is010Colorable
    (satisfiesCNF_triangleDefClauses_assignmentOfGraph G aux)
    (by rwa [graphOfAssignment_assignmentOfGraph])

end NonColorableConstraint

end Papers.arxiv_2306_13319
