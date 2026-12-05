module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wei, "Cohen-Macaulay weighted chordal
   graphs", arXiv:2309.02414, https://arxiv.org/abs/2309.02414. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02414.Defs
public import Papers.arxiv_2309_02414.WeightedCovers

import Mathlib.Algebra.Field.ULift

/-!
# Worked Examples from Sections 2 and 3

This module formalizes the three worked weighted-graph examples from Shuai Wei,
*Cohen-Macaulay Weighted Chordal Graphs* (`arXiv:2309.02414`):

- **Example 2.12** (`example212Graph`): a 4-vertex weighted chordal graph parameterized by
  `a > 0` admitting minimal weighted vertex covers of cardinalities `2` and `3`, hence not
  unmixed and not Cohen–Macaulay over any field.
- **Example 2.13** (`example213Graph`): an 8-vertex weighted chordal graph admitting minimal
  weighted vertex covers of cardinalities `5` and `6`, hence not unmixed and not Cohen–Macaulay
  over any field.
- **Example 3.2** (`example32Graph`): the 26-vertex weighted graph illustrating Theorem 3.1.
  We prove that it admits minimal weighted vertex covers of cardinality `22` and cardinality
  `≥ 23`, hence is neither unmixed nor Cohen–Macaulay, and we also record the erratum
  `example_3_2_not_isChordal`: the drawn graph contains the chordless 4-cycle
  `b–e–s–m–b` and is therefore not chordal.
-/

namespace Papers.arxiv_2309_02414

public section

/-! ### Shared helper for weighted vertex covers -/

section Helpers

private lemma forced_mem_of_lt_delta {V : Type*} {G : WeightedGraph V}
    {c c' : WeightedVertexCover G} (hle : c'.Le c)
    {u v : V} (hadj : G.graph.Adj u v) (hwt : G.weight u v < c.delta u) :
    v ∈ c'.verts := by
  obtain ⟨_, hdle⟩ := (WeightedVertexCover.le_def _ _).mp hle
  rcases c'.covers hadj with ⟨hu, hdu⟩ | ⟨hv, _⟩
  · have hcu : c.delta u ≤ c'.delta u := hdle u hu
    omega
  · exact hv

private lemma forced_mem_of_not_mem {V : Type*} {G : WeightedGraph V}
    {c c' : WeightedVertexCover G} (hle : c'.Le c)
    {u v : V} (hadj : G.graph.Adj u v) (hu : u ∉ c.verts) :
    v ∈ c'.verts := by
  obtain ⟨hsub, _⟩ := (WeightedVertexCover.le_def _ _).mp hle
  rcases c'.covers hadj with ⟨hu', _⟩ | ⟨hv, _⟩
  · exact (hu (hsub hu')).elim
  · exact hv

private lemma card_inter_clique_ge {V : Type*} [DecidableEq V] {G : WeightedGraph V}
    (c : WeightedVertexCover G) {S : Finset V} (hcl : G.graph.IsClique (S : Set V)) :
    S.card - 1 ≤ (c.verts ∩ S).card := by
  have hdiff_le : (S \ (c.verts ∩ S)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hxc : x ∉ c.verts := fun h ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨h, hxS⟩)
    have hyc : y ∉ c.verts := fun h ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr ⟨h, hyS⟩)
    rcases c.isVertexCover_verts (hcl hxS hyS hxy) with h | h
    · exact hxc h
    · exact hyc h
  have hsub : c.verts ∩ S ⊆ S := Finset.inter_subset_right
  have hsum : (S \ (c.verts ∩ S)).card + (c.verts ∩ S).card = S.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  omega

end Helpers

/-! ### Example 2.12 -/

section Example212

private def ex212AdjOrd (a b : ℕ) : Bool :=
  match a, b with
  | 0, 1 | 0, 2 | 1, 2 | 2, 3 => true
  | _, _ => false

private def ex212WeightOrd (a : ℕ) (x y : ℕ) : ℕ :=
  match x, y with
  | 0, 1 => 2
  | 0, 2 => a
  | 1, 2 => 4
  | 2, 3 => 6
  | _, _ => 1

private def ex212Weight (a : ℕ) (u v : Fin 4) : ℕ :=
  ex212WeightOrd a (min u.val v.val) (max u.val v.val)

/-- **Example 2.12** (`arXiv:2309.02414`, lines 125–134): the 4-vertex weighted chordal graph on
`Fin 4` (`0 = v_3`, `1 = v_2`, `2 = ν_1`, `3 = ν_0`) consisting of the triangle `{0, 1, 2}` and
pendant edge `2–3`, with weights `λ(0, 1) = 2`, `λ(0, 2) = a`, `λ(1, 2) = 4`, and
`λ(2, 3) = 6`. -/
def example212Graph (a : ℕ) (ha : 0 < a) : WeightedGraph (Fin 4) where
  graph :=
    { Adj := fun u v ↦ u ≠ v ∧ ex212AdjOrd (min u.val v.val) (max u.val v.val) = true
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by simpa [min_comm, max_comm] using h⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  weight := ex212Weight a
  weight_symm := fun u v ↦ by
    simp [ex212Weight, min_comm, max_comm]
  weight_pos := by
    intro u v _
    unfold ex212Weight ex212WeightOrd
    split <;> omega

private def ex212Cover2 (a : ℕ) (ha : 0 < a) : WeightedVertexCover (example212Graph a ha) where
  verts := {1, 2}
  delta := fun _ ↦ 1
  delta_pos := fun _ _ ↦ Nat.one_pos
  covers := by
    intro u v huv
    have hpos : 1 ≤ (example212Graph a ha).weight u v := (example212Graph a ha).weight_pos huv
    fin_cases u <;> fin_cases v
    all_goals first
      | exact (huv.1 rfl).elim
      | (exfalso; exact Bool.false_ne_true huv.2)
      | exact Or.inl ⟨by decide, hpos⟩
      | exact Or.inr ⟨by decide, hpos⟩

/-- **Example 2.12**: `example212Graph a ha` admits a minimal weighted vertex cover of cardinality
`2` (induced from `{ν_1^1, v_2^1}`). -/
theorem example_2_12_exists_minimal_card_two (a : ℕ) (ha : 0 < a) :
    ∃ c : WeightedVertexCover (example212Graph a ha), c.IsMinimal ∧ c.verts.card = 2 := by
  obtain ⟨c, hcmin, hcle⟩ := exists_minimal_weightedVertexCover_le (ex212Cover2 a ha)
  have h1 : (1 : Fin 4) ∈ c.verts :=
    forced_mem_of_not_mem hcle (u := (0 : Fin 4)) (v := (1 : Fin 4))
      ⟨by decide, rfl⟩ (by simp [ex212Cover2])
  have h2 : (2 : Fin 4) ∈ c.verts :=
    forced_mem_of_not_mem hcle (u := (3 : Fin 4)) (v := (2 : Fin 4))
      ⟨by decide, rfl⟩ (by simp [ex212Cover2])
  have hsub : c.verts ⊆ ({1, 2} : Finset (Fin 4)) := ((WeightedVertexCover.le_def _ _).mp hcle).1
  have hsup : ({1, 2} : Finset (Fin 4)) ⊆ c.verts := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  refine ⟨c, hcmin, ?_⟩
  rw [Finset.Subset.antisymm hsub hsup]
  decide

private def ex212Cover3Delta (a : ℕ) (v : Fin 4) : ℕ :=
  match v.val with
  | 0 => min 2 a
  | 1 => 4
  | 2 => 6
  | _ => 1

/-- The weighted vertex cover `{v_3^{min 2 a}, v_2^4, ν_1^6}` of `example212Graph a ha`. -/
def example212Cover3 (a : ℕ) (ha : 0 < a) : WeightedVertexCover (example212Graph a ha) where
  verts := {0, 1, 2}
  delta := ex212Cover3Delta a
  delta_pos := by
    intro v hv
    fin_cases v <;> simp only [ex212Cover3Delta] <;> omega
  covers := by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | exact (huv.1 rfl).elim
      | (exfalso; exact Bool.false_ne_true huv.2)
      | exact Or.inl ⟨by decide, Nat.min_le_left 2 a⟩
      | exact Or.inr ⟨by decide, Nat.min_le_left 2 a⟩
      | exact Or.inl ⟨by decide, Nat.min_le_right 2 a⟩
      | exact Or.inr ⟨by decide, Nat.min_le_right 2 a⟩
      | exact Or.inl ⟨by decide, le_rfl⟩
      | exact Or.inr ⟨by decide, le_rfl⟩

/-- **Example 2.12**: `{v_3^{min 2 a}, v_2^4, ν_1^6}` is a minimal weighted vertex cover of
`example212Graph a ha` of cardinality `3`. -/
theorem example_2_12_cover3_isMinimal (a : ℕ) (ha : 0 < a) :
    (example212Cover3 a ha).IsMinimal ∧ (example212Cover3 a ha).verts.card = 3 := by
  refine ⟨?_, by simp [example212Cover3]⟩
  rw [WeightedVertexCover.isMinimal_def]
  intro c' hle
  obtain ⟨hsub, hdle⟩ := (WeightedVertexCover.le_def _ _).mp hle
  have h23 : (example212Graph a ha).graph.Adj 2 3 := ⟨by decide, rfl⟩
  have h12 : (example212Graph a ha).graph.Adj 1 2 := ⟨by decide, rfl⟩
  have h01 : (example212Graph a ha).graph.Adj 0 1 := ⟨by decide, rfl⟩
  have h02 : (example212Graph a ha).graph.Adj 0 2 := ⟨by decide, rfl⟩
  have h3not : (3 : Fin 4) ∉ c'.verts := fun h ↦ by
    have := hsub h
    simp [example212Cover3] at this
  have h2 : (2 : Fin 4) ∈ c'.verts ∧ c'.delta 2 = 6 := by
    rcases c'.covers h23 with ⟨hmem, hle6⟩ | ⟨h3, _⟩
    · have hge6 : 6 ≤ c'.delta 2 := hdle 2 hmem
      have hwt : (example212Graph a ha).weight 2 3 = 6 := rfl
      rw [hwt] at hle6
      exact ⟨hmem, by omega⟩
    · exact (h3not h3).elim
  have h1 : (1 : Fin 4) ∈ c'.verts ∧ c'.delta 1 = 4 := by
    rcases c'.covers h12 with ⟨hmem, hle4⟩ | ⟨_, hle4⟩
    · have hge4 : 4 ≤ c'.delta 1 := hdle 1 hmem
      have hwt : (example212Graph a ha).weight 1 2 = 4 := rfl
      rw [hwt] at hle4
      exact ⟨hmem, by omega⟩
    · have hwt : (example212Graph a ha).weight 1 2 = 4 := rfl
      rw [hwt, h2.2] at hle4
      omega
  have h0_le2 : (0 : Fin 4) ∈ c'.verts ∧ c'.delta 0 ≤ 2 := by
    rcases c'.covers h01 with ⟨hmem, hle2⟩ | ⟨_, hle2⟩
    · have hwt : (example212Graph a ha).weight 0 1 = 2 := rfl
      rw [hwt] at hle2
      exact ⟨hmem, hle2⟩
    · have hwt : (example212Graph a ha).weight 0 1 = 2 := rfl
      rw [hwt, h1.2] at hle2
      omega
  have h0_eq : c'.delta 0 = min 2 a := by
    have hge : min 2 a ≤ c'.delta 0 := hdle 0 h0_le2.1
    by_cases ha6 : a < 6
    · have hle_a : c'.delta 0 ≤ a := by
        rcases c'.covers h02 with ⟨_, hlea⟩ | ⟨_, hlea⟩
        · have hwt : (example212Graph a ha).weight 0 2 = a := rfl
          rw [hwt] at hlea
          exact hlea
        · have hwt : (example212Graph a ha).weight 0 2 = a := rfl
          rw [hwt, h2.2] at hlea
          omega
      omega
    · omega
  have hveq : c'.verts = (example212Cover3 a ha).verts := by
    refine Finset.Subset.antisymm hsub fun x hx ↦ ?_
    simp only [example212Cover3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0_le2.1
    · exact h1.1
    · exact h2.1
  rw [WeightedVertexCover.equiv_def]
  refine ⟨hveq, fun v hv ↦ ?_⟩
  rw [hveq] at hv
  simp only [example212Cover3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact h0_eq
  · exact h1.2
  · exact h2.2

/-- **Example 2.12**: `example212Graph a ha` is not unmixed (its weighted edge ideal is mixed). -/
theorem example_2_12_not_isUnmixed (a : ℕ) (ha : 0 < a) :
    ¬ (example212Graph a ha).IsUnmixed := by
  intro hunm
  obtain ⟨c₂, hc₂min, hc₂card⟩ := example_2_12_exists_minimal_card_two a ha
  obtain ⟨hc₃min, hc₃card⟩ := example_2_12_cover3_isMinimal a ha
  have heq := (WeightedGraph.isUnmixed_def _).mp hunm c₂ (example212Cover3 a ha) hc₂min hc₃min
  omega

/-- **Example 2.12**: `example212Graph a ha` is not Cohen–Macaulay over any field `K`. -/
theorem example_2_12_not_isCohenMacaulayOver (a : ℕ) (ha : 0 < a) (K : Type*) [Field K] :
    ¬ (example212Graph a ha).IsCohenMacaulayOver K :=
  fun hCM ↦ example_2_12_not_isUnmixed a ha (isUnmixed_of_isCohenMacaulayOver K hCM)

end Example212

/-! ### Example 2.13 -/

section Example213

private def ex213AdjOrd (x y : ℕ) : Bool :=
  (x < 6 && y < 6) || (x == 4 && y == 6) || (x == 2 && y == 7)

private def ex213WeightOrd (x y : ℕ) : ℕ :=
  match x, y with
  | 4, 5 => 4
  | 4, 6 => 6
  | 3, 5 => 2
  | 2, 7 => 9
  | 1, 2 => 6
  | 0, 1 => 3
  | 1, 5 => 9
  | 2, 5 => 7
  | _, _ => 10

private def ex213Weight (u v : Fin 8) : ℕ :=
  ex213WeightOrd (min u.val v.val) (max u.val v.val)

/-- **Example 2.13** (`arXiv:2309.02414`, lines 136–165): the 8-vertex weighted chordal graph on
`Fin 8` (`0 = x`, `1 = v`, `2 = ν_1^T`, `3 = w`, `4 = ν_1^S`, `5 = u`, `6 = ν_0^S`, `7 = ν_0^T`)
consisting of a 6-clique on `{0, 1, 2, 3, 4, 5}` together with pendant edges `6–4` and `7–2`,
assigned the weights from lines 153–161 (and weight `10` on the remaining 6-clique edges). -/
def example213Graph : WeightedGraph (Fin 8) where
  graph :=
    { Adj := fun u v ↦ u ≠ v ∧ ex213AdjOrd (min u.val v.val) (max u.val v.val) = true
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by simpa [min_comm, max_comm] using h⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  weight := ex213Weight
  weight_symm := fun u v ↦ by
    simp [ex213Weight, min_comm, max_comm]
  weight_pos := by
    intro u v _
    unfold ex213Weight ex213WeightOrd
    split <;> omega

private def ex213Cover5 : WeightedVertexCover example213Graph where
  verts := {1, 2, 3, 4, 5}
  delta := fun _ ↦ 1
  delta_pos := fun _ _ ↦ Nat.one_pos
  covers := by
    intro u v huv
    have hpos : 1 ≤ example213Graph.weight u v := example213Graph.weight_pos huv
    have hmem : u ∈ ({1, 2, 3, 4, 5} : Finset (Fin 8)) ∨
        v ∈ ({1, 2, 3, 4, 5} : Finset (Fin 8)) := by
      have hcov : ∀ a b : Fin 8,
          a ≠ b → ex213AdjOrd (min a.val b.val) (max a.val b.val) = true →
          a ∈ ({1, 2, 3, 4, 5} : Finset (Fin 8)) ∨ b ∈ ({1, 2, 3, 4, 5} : Finset (Fin 8)) := by
        decide
      exact hcov u v huv.1 huv.2
    rcases hmem with hu | hv
    · exact Or.inl ⟨hu, hpos⟩
    · exact Or.inr ⟨hv, hpos⟩

/-- **Example 2.13**: `example213Graph` admits a minimal weighted vertex cover of cardinality `5`
(induced from `{v^1, (ν_1^T)^1, w^1, (ν_1^S)^1, u^1}`). -/
theorem example_2_13_exists_minimal_card_five :
    ∃ c : WeightedVertexCover example213Graph, c.IsMinimal ∧ c.verts.card = 5 := by
  obtain ⟨c, hcmin, hcle⟩ := exists_minimal_weightedVertexCover_le ex213Cover5
  have hsub : c.verts ⊆ ({1, 2, 3, 4, 5} : Finset (Fin 8)) :=
    ((WeightedVertexCover.le_def _ _).mp hcle).1
  have hsup : ({1, 2, 3, 4, 5} : Finset (Fin 8)) ⊆ c.verts := by
    intro x hx
    have hne : (0 : Fin 8) ≠ x := by
      revert x hx
      decide
    have hord : ex213AdjOrd (min (0 : Fin 8).val x.val) (max (0 : Fin 8).val x.val) = true := by
      revert x hx
      decide
    exact forced_mem_of_not_mem hcle (u := (0 : Fin 8)) (v := x) ⟨hne, hord⟩ (by decide)
  refine ⟨c, hcmin, ?_⟩
  rw [Finset.Subset.antisymm hsub hsup]
  decide

private def ex213Cover6Delta (v : Fin 8) : ℕ :=
  match v.val with
  | 0 => 1
  | 1 => 6
  | 2 => 9
  | 3 => 1
  | 4 => 6
  | 5 => 4
  | _ => 1

private def ex213Cover6 : WeightedVertexCover example213Graph where
  verts := {0, 1, 2, 3, 4, 5}
  delta := ex213Cover6Delta
  delta_pos := by
    intro v _
    unfold ex213Cover6Delta
    split <;> omega
  covers := by
    intro u v huv
    have hcov : ∀ a b : Fin 8,
        a ≠ b → ex213AdjOrd (min a.val b.val) (max a.val b.val) = true →
        (a ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) ∧ ex213Cover6Delta a ≤ ex213Weight a b) ∨
        (b ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) ∧ ex213Cover6Delta b ≤ ex213Weight a b) := by
      decide
    exact hcov u v huv.1 huv.2

/-- **Example 2.13**: `{(ν_1^S)^6, u^4, w^1, (ν_1^T)^9, v^6, x^1}` is cardinality-minimal, hence
`example213Graph` admits a minimal weighted vertex cover of cardinality `6`. -/
theorem example_2_13_exists_minimal_card_six :
    ∃ c : WeightedVertexCover example213Graph, c.IsMinimal ∧ c.verts.card = 6 := by
  obtain ⟨c, hcmin, hcle⟩ := exists_minimal_weightedVertexCover_le ex213Cover6
  have hsub : c.verts ⊆ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) :=
    ((WeightedVertexCover.le_def _ _).mp hcle).1
  have h4 : (4 : Fin 8) ∈ c.verts :=
    forced_mem_of_not_mem hcle (u := (6 : Fin 8)) (v := (4 : Fin 8))
      ⟨by decide, rfl⟩ (by decide)
  have h2 : (2 : Fin 8) ∈ c.verts :=
    forced_mem_of_not_mem hcle (u := (7 : Fin 8)) (v := (2 : Fin 8))
      ⟨by decide, rfl⟩ (by decide)
  have h5 : (5 : Fin 8) ∈ c.verts :=
    forced_mem_of_lt_delta hcle (u := (4 : Fin 8)) (v := (5 : Fin 8))
      ⟨by decide, rfl⟩ (by decide)
  have h3 : (3 : Fin 8) ∈ c.verts :=
    forced_mem_of_lt_delta hcle (u := (5 : Fin 8)) (v := (3 : Fin 8))
      ⟨by decide, rfl⟩ (by decide)
  have h1 : (1 : Fin 8) ∈ c.verts :=
    forced_mem_of_lt_delta hcle (u := (2 : Fin 8)) (v := (1 : Fin 8))
      ⟨by decide, rfl⟩ (by decide)
  have h0 : (0 : Fin 8) ∈ c.verts :=
    forced_mem_of_lt_delta hcle (u := (1 : Fin 8)) (v := (0 : Fin 8))
      ⟨by decide, rfl⟩ (by decide)
  have hsup : ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) ⊆ c.verts := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  refine ⟨c, hcmin, ?_⟩
  rw [Finset.Subset.antisymm hsub hsup]
  decide

/-- **Example 2.13**: `example213Graph` is not unmixed (its weighted edge ideal is mixed). -/
theorem example_2_13_not_isUnmixed : ¬ example213Graph.IsUnmixed := by
  intro hunm
  obtain ⟨c₅, hc₅min, hc₅card⟩ := example_2_13_exists_minimal_card_five
  obtain ⟨c₆, hc₆min, hc₆card⟩ := example_2_13_exists_minimal_card_six
  have heq := (WeightedGraph.isUnmixed_def _).mp hunm c₅ c₆ hc₅min hc₆min
  omega

/-- **Example 2.13**: `example213Graph` is not Cohen–Macaulay over any field `K`. -/
theorem example_2_13_not_isCohenMacaulayOver (K : Type*) [Field K] :
    ¬ example213Graph.IsCohenMacaulayOver K :=
  fun hCM ↦ example_2_13_not_isUnmixed (isUnmixed_of_isCohenMacaulayOver K hCM)

end Example213

/-! ### Example 3.2 -/

section Example32

private def ex32Clique (x : ℕ) : ℕ :=
  if x < 12 then 0 else if x < 18 then 1 else if x < 24 then 2 else 3

private def ex32CrossAdj (a b : ℕ) : Bool :=
  match a, b with
  | 1, 12 | 4, 18 | 4, 23 | 5, 18 | 5, 23 | 5, 24 | 6, 12 | 6, 14 | 6, 18 | 6, 22 | 6, 24
  | 7, 12 | 7, 13 | 7, 14 | 7, 24 | 8, 12 | 8, 17 | 9, 17 | 12, 18 | 13, 24 | 14, 24 | 22, 24
  | 23, 24 => true
  | _, _ => false

private def ex32WeightOrd (a b : ℕ) : ℕ :=
  match a, b with
  | 0, 1 => 2
  | 1, 4 => 4
  | 1, 6 => 4
  | 1, 8 => 6
  | 1, 11 => 3
  | 1, 12 => 5
  | 2, 6 => 5
  | 3, 4 => 3
  | 4, 6 => 5
  | 4, 8 => 4
  | 4, 9 => 3
  | 4, 18 => 4
  | 5, 8 => 5
  | 6, 8 => 8
  | 6, 12 => 6
  | 7, 13 => 3
  | 8, 9 => 4
  | 8, 12 => 7
  | 8, 17 => 4
  | 9, 10 => 2
  | 9, 17 => 3
  | 12, 13 => 5
  | 12, 17 => 9
  | 12, 18 => 5
  | 13, 17 => 6
  | _, _ => 10

private def ex32Weight (u v : Fin 26) : ℕ :=
  ex32WeightOrd (min u.val v.val) (max u.val v.val)

/-- **Example 3.2** (`arXiv:2309.02414`, lines 268–445): the 26-vertex weighted graph on
`Fin 26` (`a = 0, …, l = 11` forming `F_1`; `m = 12, …, r = 17` forming `F_2`;
`s = 18, …, x = 23` forming `F_3`; `y = 24, z = 25` forming `F_4`) with the 23 cross-edges and
25 labeled edge weights from the TikZ drawing (lines 275–338), and weight `10` on all remaining
unlabeled edges. -/
def example32Graph : WeightedGraph (Fin 26) where
  graph :=
    { Adj := fun u v ↦
        u ≠ v ∧
          (ex32Clique u.val = ex32Clique v.val ∨
            ex32CrossAdj (min u.val v.val) (max u.val v.val) = true)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦
        ⟨hne.symm, h.elim (fun hcl ↦ Or.inl hcl.symm)
          (fun hcr ↦ Or.inr (by simpa [min_comm, max_comm] using hcr))⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  weight := ex32Weight
  weight_symm := fun u v ↦ by
    simp [ex32Weight, min_comm, max_comm]
  weight_pos := by
    intro u v _
    unfold ex32Weight ex32WeightOrd
    split <;> omega

/-- **Erratum for Example 3.2** (`arXiv:2309.02414`, lines 269–339): contrary to the claim that the
drawn 26-vertex graph is chordal, `b (1) – e (4) – s (18) – m (12) – b (1)` is a chordless
4-cycle (`¬ Adj b s` and `¬ Adj e m`), so `example32Graph` is not chordal. -/
theorem example_3_2_not_isChordal : ¬ example32Graph.IsChordal := by
  intro hch
  rw [WeightedGraph.isChordal_def, SimpleGraph.isChordal_iff] at hch
  have h14 : example32Graph.graph.Adj (1 : Fin 26) 4 := ⟨by decide, Or.inl rfl⟩
  have h418 : example32Graph.graph.Adj (4 : Fin 26) 18 := ⟨by decide, Or.inr rfl⟩
  have h1812 : example32Graph.graph.Adj (18 : Fin 26) 12 := ⟨by decide, Or.inr rfl⟩
  have h121 : example32Graph.graph.Adj (12 : Fin 26) 1 := ⟨by decide, Or.inr rfl⟩
  let c : example32Graph.graph.Walk (1 : Fin 26) (1 : Fin 26) :=
    .cons h14 (.cons h418 (.cons h1812 (.cons h121 .nil)))
  have hc_trail : c.IsTrail := by
    refine ⟨?_⟩
    change [s((1 : Fin 26), 4), s(4, 18), s(18, 12), s(12, 1)].Nodup
    decide
  have hc_cyc : c.IsCycle := by
    refine ⟨⟨hc_trail, by simp [c]⟩, ?_⟩
    change [(4 : Fin 26), 18, 12, 1].Nodup
    decide
  have hc_len : 4 ≤ c.length := by
    simp [c]
  have hc_chordless : c.IsChordless := by
    rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
    intro x y hx hy hxy
    have hnot118 : ¬ example32Graph.graph.Adj (1 : Fin 26) 18 := by
      intro ⟨_, h⟩
      rcases h with h | h <;> exact absurd h (by decide)
    have hnot412 : ¬ example32Graph.graph.Adj (4 : Fin 26) 12 := by
      intro ⟨_, h⟩
      rcases h with h | h <;> exact absurd h (by decide)
    simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx hy
    simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (hxy.ne rfl).elim
      | exact (hnot118 hxy).elim
      | exact (hnot118 hxy.symm).elim
      | exact (hnot412 hxy).elim
      | exact (hnot412 hxy.symm).elim
      | (left; exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      | (left; exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))
      | (right; left; exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      | (right; left; exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))
      | (right; right; left; exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      | (right; right; left; exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))
      | (right; right; right; exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      | (right; right; right; exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))
  exact hch hc_cyc hc_len hc_chordless

private def ex32Omit4 : Finset (Fin 26) := {0, 15, 19, 25}

private lemma ex32_not_adj_omit4 (u v : Fin 26) (hu : u ∈ ex32Omit4) (hv : v ∈ ex32Omit4) :
    ¬ example32Graph.graph.Adj u v := by
  intro ⟨hne, hadj⟩
  simp only [ex32Omit4, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals first
    | exact hne rfl
    | (rcases hadj with h | h <;> exact absurd h (by decide))

private def ex32Cover22 : WeightedVertexCover example32Graph where
  verts := Finset.univ \ ex32Omit4
  delta := fun _ ↦ 1
  delta_pos := fun _ _ ↦ Nat.one_pos
  covers := by
    intro u v huv
    have hpos : 1 ≤ example32Graph.weight u v := example32Graph.weight_pos huv
    by_cases hu : u ∈ ex32Omit4
    · have hv : v ∉ ex32Omit4 := fun hv' ↦ ex32_not_adj_omit4 u v hu hv' huv
      exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, hpos⟩
    · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, hpos⟩

/-- **Example 3.2**: `example32Graph` admits a minimal weighted vertex cover of cardinality `22`
(induced from `V \ {a, p, t, z}` with unit weights). -/
theorem example_3_2_exists_minimal_card_22 :
    ∃ c : WeightedVertexCover example32Graph, c.IsMinimal ∧ c.verts.card = 22 := by
  obtain ⟨c, hcmin, hcle⟩ := exists_minimal_weightedVertexCover_le ex32Cover22
  have hsub : c.verts ⊆ Finset.univ \ ex32Omit4 :=
    ((WeightedVertexCover.le_def _ _).mp hcle).1
  have hsup : Finset.univ \ ex32Omit4 ⊆ c.verts := by
    intro v hv
    have hvnot : v ∉ ex32Omit4 := (Finset.mem_sdiff.mp hv).2
    by_cases h1 : v.val < 12
    · have hv0 : v ≠ 0 := fun h ↦ hvnot (h ▸ by decide)
      exact forced_mem_of_not_mem hcle (u := (0 : Fin 26)) (v := v)
        ⟨hv0.symm, Or.inl (by simp [ex32Clique, h1])⟩ (by decide)
    · by_cases h2 : v.val < 18
      · have hv15 : v ≠ 15 := fun h ↦ hvnot (h ▸ by decide)
        exact forced_mem_of_not_mem hcle (u := (15 : Fin 26)) (v := v)
          ⟨hv15.symm, Or.inl (by simp [ex32Clique, h1, h2])⟩ (by decide)
      · by_cases h3 : v.val < 24
        · have hv19 : v ≠ 19 := fun h ↦ hvnot (h ▸ by decide)
          exact forced_mem_of_not_mem hcle (u := (19 : Fin 26)) (v := v)
            ⟨hv19.symm, Or.inl (by simp [ex32Clique, h1, h2, h3])⟩ (by decide)
        · have hv25 : v ≠ 25 := fun h ↦ hvnot (h ▸ by decide)
          exact forced_mem_of_not_mem hcle (u := (25 : Fin 26)) (v := v)
            ⟨hv25.symm, Or.inl (by simp [ex32Clique, h1, h2, h3])⟩ (by decide)
  refine ⟨c, hcmin, ?_⟩
  rw [Finset.Subset.antisymm hsub hsup]
  decide

private def ex32Delta (v : Fin 26) : ℕ :=
  match v.val with
  | 0 => 1
  | 1 => 4
  | 2 => 1
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | 8 => 6
  | 9 => 3
  | 10 => 1
  | 11 => 3
  | 12 => 8
  | 13 => 4
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 4
  | 18 => 5
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | _ => 1

private lemma ex32Delta_le_eight (v : Fin 26) : ex32Delta v ≤ 8 := by
  unfold ex32Delta
  split <;> omega

private lemma ex32Delta_min_le_weightOrd (u v : Fin 26) :
    min (ex32Delta u) (ex32Delta v) ≤ ex32WeightOrd u.val v.val := by
  have hu : ex32Delta u ≤ 8 := ex32Delta_le_eight u
  unfold ex32WeightOrd
  split
  all_goals first
    | omega
    | (rename_i h1 h2; simp only [ex32Delta, h1, h2]; decide)

private lemma ex32_adj_25_eq_24 {v : Fin 26} (h : example32Graph.graph.Adj 25 v) : v = 24 := by
  rcases h with ⟨hne, hcl | hcr⟩
  · have hv24 : ¬ v.val < 24 := by
      intro hlt
      simp only [ex32Clique] at hcl
      split_ifs at hcl <;> omega
    have hvne : v.val ≠ 25 := fun heq ↦ hne (Fin.ext heq.symm)
    exact Fin.ext (by omega)
  · have hfalse : ∀ w : Fin 26,
        ex32CrossAdj (min (25 : Fin 26).val w.val) (max (25 : Fin 26).val w.val) = false := by
      decide
    exact (Bool.false_ne_true (hfalse v ▸ hcr)).elim

private def ex32Cover25 : WeightedVertexCover example32Graph where
  verts := Finset.univ.erase 25
  delta := ex32Delta
  delta_pos := by
    intro v _
    unfold ex32Delta
    split <;> omega
  covers := by
    intro u v huv
    by_cases hu25 : u = 25
    · subst hu25
      have hv24 : v = 24 := ex32_adj_25_eq_24 huv
      subst hv24
      exact Or.inr ⟨by decide, by decide⟩
    · by_cases hv25 : v = 25
      · subst hv25
        have hu24 : u = 24 := ex32_adj_25_eq_24 huv.symm
        subst hu24
        exact Or.inl ⟨by decide, by decide⟩
      · have humem : u ∈ Finset.univ.erase (25 : Fin 26) :=
          Finset.mem_erase.mpr ⟨hu25, Finset.mem_univ u⟩
        have hvmem : v ∈ Finset.univ.erase (25 : Fin 26) :=
          Finset.mem_erase.mpr ⟨hv25, Finset.mem_univ v⟩
        have hmin : min (ex32Delta u) (ex32Delta v) ≤ ex32Weight u v := by
          rcases le_total u.val v.val with hle | hle
          · simpa [ex32Weight, min_eq_left hle, max_eq_right hle] using
              ex32Delta_min_le_weightOrd u v
          · simpa [ex32Weight, min_eq_right hle, max_eq_left hle, min_comm] using
              ex32Delta_min_le_weightOrd v u
        rcases min_cases (ex32Delta u) (ex32Delta v) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl ⟨humem, h ▸ hmin⟩
        · exact Or.inr ⟨hvmem, h ▸ hmin⟩

private def ex32F1 : Finset (Fin 26) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}
private def ex32F2 : Finset (Fin 26) := {12, 13, 14, 15, 16, 17}
private def ex32F3 : Finset (Fin 26) := {18, 19, 20, 21, 22, 23}

private lemma ex32F2_isClique : example32Graph.graph.IsClique (ex32F2 : Set (Fin 26)) := by
  have hmem : ∀ w ∈ ex32F2, w.val < 18 ∧ ¬ w.val < 12 := by decide
  intro u hu v hv hne
  have hu' := hmem u hu
  have hv' := hmem v hv
  exact ⟨hne, Or.inl (by simp [ex32Clique, hu'.1, hu'.2, hv'.1, hv'.2])⟩

private lemma ex32F3_isClique : example32Graph.graph.IsClique (ex32F3 : Set (Fin 26)) := by
  have hmem : ∀ w ∈ ex32F3, w.val < 24 ∧ ¬ w.val < 18 ∧ ¬ w.val < 12 := by decide
  intro u hu v hv hne
  have hu' := hmem u hu
  have hv' := hmem v hv
  exact ⟨hne, Or.inl (by simp [ex32Clique, hu'.1, hu'.2.1, hu'.2.2, hv'.1, hv'.2.1, hv'.2.2])⟩

/-- **Example 3.2**: the paper's cover `(F_1 ⊔ W, δ)` induces a minimal weighted vertex cover of
`example32Graph` of cardinality at least `23`. -/
theorem example_3_2_exists_minimal_card_ge_23 :
    ∃ c : WeightedVertexCover example32Graph, c.IsMinimal ∧ 23 ≤ c.verts.card := by
  obtain ⟨c, hcmin, hcle⟩ := exists_minimal_weightedVertexCover_le ex32Cover25
  have hF1 : ex32F1 ⊆ c.verts := by
    intro v hv
    simp only [ex32F1, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forced_mem_of_lt_delta hcle (u := (1 : Fin 26)) ⟨by decide, Or.inl rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (6 : Fin 26)) ⟨by decide, Or.inl rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (6 : Fin 26)) ⟨by decide, Or.inl rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (4 : Fin 26)) ⟨by decide, Or.inl rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (18 : Fin 26)) ⟨by decide, Or.inr rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (8 : Fin 26)) ⟨by decide, Or.inl rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (12 : Fin 26)) ⟨by decide, Or.inr rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (13 : Fin 26)) ⟨by decide, Or.inr rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (12 : Fin 26)) ⟨by decide, Or.inr rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (17 : Fin 26)) ⟨by decide, Or.inr rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (9 : Fin 26)) ⟨by decide, Or.inl rfl⟩ (by decide)
    · exact forced_mem_of_lt_delta hcle (u := (1 : Fin 26)) ⟨by decide, Or.inl rfl⟩ (by decide)
  have h24 : (24 : Fin 26) ∈ c.verts :=
    forced_mem_of_not_mem hcle (u := (25 : Fin 26)) (v := (24 : Fin 26))
      ⟨by decide, Or.inl rfl⟩ (by decide)
  have hF2_card : 5 ≤ (c.verts ∩ ex32F2).card := by
    have h := card_inter_clique_ge c ex32F2_isClique
    have hc2 : ex32F2.card = 6 := by decide
    omega
  have hF3_card : 5 ≤ (c.verts ∩ ex32F3).card := by
    have h := card_inter_clique_ge c ex32F3_isClique
    have hc3 : ex32F3.card = 6 := by decide
    omega
  have hdisj12 : Disjoint ex32F1 (c.verts ∩ ex32F2) :=
    Finset.disjoint_of_subset_right Finset.inter_subset_right (by decide)
  have hdisj12_3 : Disjoint (ex32F1 ∪ (c.verts ∩ ex32F2)) (c.verts ∩ ex32F3) := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_of_subset_right Finset.inter_subset_right (by decide)
    · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
  have hnot24 : (24 : Fin 26) ∉ (ex32F1 ∪ (c.verts ∩ ex32F2)) ∪ (c.verts ∩ ex32F3) := by
    simp only [Finset.mem_union, Finset.mem_inter, not_or]
    refine ⟨⟨by decide, fun h ↦ absurd h.2 (by decide)⟩, fun h ↦ absurd h.2 (by decide)⟩
  have hsub_all :
      insert (24 : Fin 26) ((ex32F1 ∪ (c.verts ∩ ex32F2)) ∪ (c.verts ∩ ex32F3)) ⊆ c.verts := by
    refine Finset.insert_subset h24 ?_
    refine Finset.union_subset ?_ Finset.inter_subset_left
    exact Finset.union_subset hF1 Finset.inter_subset_left
  have hcard_le := Finset.card_le_card hsub_all
  rw [Finset.card_insert_of_notMem hnot24, Finset.card_union_of_disjoint hdisj12_3,
    Finset.card_union_of_disjoint hdisj12] at hcard_le
  have hc1 : ex32F1.card = 12 := by decide
  refine ⟨c, hcmin, by omega⟩

/-- **Example 3.2**: `example32Graph` is not unmixed. -/
theorem example_3_2_not_isUnmixed : ¬ example32Graph.IsUnmixed := by
  intro hunm
  obtain ⟨c₁, hc₁min, hc₁card⟩ := example_3_2_exists_minimal_card_22
  obtain ⟨c₂, hc₂min, hc₂card⟩ := example_3_2_exists_minimal_card_ge_23
  have heq := (WeightedGraph.isUnmixed_def _).mp hunm c₁ c₂ hc₁min hc₂min
  omega

/-- **Example 3.2**: `example32Graph` is not Cohen–Macaulay over any field `K`. -/
theorem example_3_2_not_isCohenMacaulayOver (K : Type*) [Field K] :
    ¬ example32Graph.IsCohenMacaulayOver K :=
  fun hCM ↦ example_3_2_not_isUnmixed (isUnmixed_of_isCohenMacaulayOver K hCM)

/-- **Example 3.2**: `example32Graph` is not Cohen–Macaulay (at any field universe `u`). -/
theorem example_3_2_not_isCohenMacaulay.{u} : ¬ example32Graph.IsCohenMacaulay.{u} := by
  intro hCM
  exact example_3_2_not_isCohenMacaulayOver (ULift.{u} ℚ)
    ((WeightedGraph.isCohenMacaulay_def.{u} _).mp hCM (ULift.{u} ℚ))

end Example32

end

end Papers.arxiv_2309_02414
